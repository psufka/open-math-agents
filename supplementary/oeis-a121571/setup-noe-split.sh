#!/usr/bin/env bash
set -euo pipefail
sudo mkdir -p /mnt/oma-compressed
sudo chown "$(id -u):$(id -g)" /mnt/oma-compressed
curl --fail --silent --show-error --location --retry 3 \
  "https://raw.githubusercontent.com/psufka/open-math-agents/$SOURCE_COMMIT/supplementary/oeis-a121571/A121571-proof.zip" \
  -o "$RUNNER_TEMP/noe-bundle.zip"
echo "56ee1f28a3a4eb9644b8b84c0cda15b542377f1f135072ee0f11b49298f0b68b  $RUNNER_TEMP/noe-bundle.zip" | sha256sum -c -
git init -q "$OMA_FC"
git -C "$OMA_FC" fetch -q --depth=1 https://github.com/google-deepmind/formal-conjectures.git "$FC_COMMIT"
git -C "$OMA_FC" checkout -q --detach FETCH_HEAD
test "$(git -C "$OMA_FC" rev-parse HEAD)" = "$FC_COMMIT"
curl --fail --silent --show-error --location --retry 3 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$RUNNER_TEMP/elan-init.sh"
sh "$RUNNER_TEMP/elan-init.sh" -y --default-toolchain none
export PATH="$ELAN_HOME/bin:$PATH"
echo "$ELAN_HOME/bin" >> "$GITHUB_PATH"
pushd "$OMA_FC" >/dev/null
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.33.1'
echo "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json" | sha256sum -c -
lake exe cache get || lake exe cache get
df -h /mnt/oma-compressed
popd >/dev/null
set -euo pipefail
if ! command -v mkfs.btrfs >/dev/null || ! command -v compsize >/dev/null || ! command -v zstd >/dev/null; then
  sudo apt-get update -qq
  sudo apt-get install -y --no-install-recommends btrfs-progs btrfs-compsize zstd
fi
for cmd in mkfs.btrfs btrfs compsize findmnt truncate stat mountpoint sync; do
  command -v "$cmd" >/dev/null
done
if ! grep -qw btrfs /proc/filesystems; then sudo modprobe btrfs; fi
volume="$RUNNER_TEMP/noe-btrfs"
mkdir "$volume" "$RUNNER_TEMP/noe-storage"
free=$(df -B1 --output=avail /mnt/oma-compressed | tail -1)
test "$free" -ge 49000000000
capacity=$((free - 14000000000))
truncate_bytes=$((capacity / 4096 * 4096))
echo "Post-cache backing free: $free bytes; sparse image ceiling: $truncate_bytes bytes"
test ! -e "$IMAGE"
truncate -s "$truncate_bytes" "$IMAGE"
test "$(stat -c %b "$IMAGE")" = 0
mkfs.btrfs -q --nodiscard --data single --metadata dup "$IMAGE"
sudo mount -o loop,nodiscard,compress-force=zstd:3 "$IMAGE" "$volume"
sudo chown "$(id -u):$(id -g)" "$volume"
test "$(findmnt -n -M "$volume" -o FSTYPE)" = btrfs
test "$(findmnt -n -M "$volume" -o SOURCE)" != "$(findmnt -n -T "$(dirname "$IMAGE")" -o SOURCE)"
python3 - "$volume/compression.fixture" <<'PYCODE'
from pathlib import Path
import sys
Path(sys.argv[1]).write_bytes(b'noe-source-only\n' * 262144)
PYCODE
sudo btrfs filesystem sync "$volume"
sudo compsize -b "$volume/compression.fixture" | tee "$RUNNER_TEMP/noe-storage/fixture.txt"
awk '$1 == "zstd" && $3 > 0 && $4 > $3 { found = 1 } END { exit !found }' "$RUNNER_TEMP/noe-storage/fixture.txt"
stat --format='Logical bytes %s, reported 512-byte blocks %b' "$volume/compression.fixture"
rm "$volume/compression.fixture"
python3 -I supplementary/oeis-a121571/storage_report.py "$volume" "$IMAGE" \
  "$RUNNER_TEMP/noe-storage/storage-before.json" before
