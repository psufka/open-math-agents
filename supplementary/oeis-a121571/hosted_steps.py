"""Cache accounting and small status receipts for the two split jobs."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

LIMIT = 3_500_000_000
CEILING = 9_000_000_000


def cache_api(endpoint, *args):
    return subprocess.check_output(["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/{endpoint}",
                                    *args], timeout=20)


def capacity():
    usage = json.loads(cache_api("cache/usage"))["active_caches_size_in_bytes"]
    pages = json.loads(cache_api("caches?per_page=100", "--paginate", "--slurp"))
    entries = [x for p in pages for x in p["actions_caches"]]
    ids = {x["id"] for x in entries}
    assert len(ids) == len(entries) and all(p["total_count"] == len(entries) for p in pages)
    assert type(usage) is int and usage >= 0
    assert all(type(x["size_in_bytes"]) is int and x["size_in_bytes"] >= 0 for x in entries)
    listed = sum(x["size_in_bytes"] for x in entries)
    print(f"Cache usage estimate: {usage}; current listed entries: {listed}; allowance: {LIMIT}", flush=True)
    assert max(usage, listed) + LIMIT <= CEILING, "included cache capacity gate failed"


def confirm(key):
    for attempt in range(8):
        rows = json.loads(cache_api("caches", "--method", "GET", "-f", f"key={key}",
                                    "-f", f"ref={os.environ['GITHUB_REF']}"))["actions_caches"]
        hits = [r for r in rows if r["key"] == key and r["ref"] == os.environ["GITHUB_REF"]]
        if hits:
            assert len(hits) == 1 and type(hits[0]["id"]) is int
            assert 0 < hits[0]["size_in_bytes"] <= LIMIT + 16_000_000
            print(f"Exact cache entry confirmed: {hits[0]['id']}", flush=True)
            return
        if attempt < 7:
            time.sleep(10)
    raise RuntimeError("cache save did not yield an exact visible entry")


def receipt(role):
    identity_fields = ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
                       "GITHUB_WORKFLOW_REF", "GITHUB_WORKFLOW_SHA", "GITHUB_JOB")
    steps = {key[5:].lower(): value for key,value in os.environ.items() if key.startswith("NOE_S_")}
    evidence = dict(role=role, identity={key:os.environ[key] for key in identity_fields},
                    steps=steps, exact_cache_hit=os.environ.get("NOE_EXACT_HIT"),
                    seed_key=os.environ.get("NOE_SEED_KEY"), seed_sha256=os.environ.get("NOE_SEED_SHA"))
    assert evidence["identity"]["GITHUB_JOB"] == role
    Path(os.environ["RUNNER_TEMP"], "noe-job.json").write_text(json.dumps(evidence)+"\n")


if __name__ == "__main__":
    command = sys.argv[1]
    if command == "capacity":
        capacity()
    elif command == "confirm":
        confirm(sys.argv[2])
    elif command == "receipt":
        receipt(sys.argv[2])
    else:
        raise ValueError(command)
