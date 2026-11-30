"""Collect synchronized physical and logical sizes for the disposable Btrfs pilot."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import shutil
import subprocess

def command(*argv):
    return subprocess.check_output(argv, text=True).strip()

def blocks(path):
    st = path.stat()
    return st.st_size, st.st_blocks * 512

def grouped(root):
    result = defaultdict(lambda: {"files": 0, "logical_bytes": 0, "allocated_bytes": 0})
    if not root.exists():
        return result
    for path in root.rglob('*'):
        if not path.is_file():
            continue
        suffix = next((ext for ext in ('.olean.private', '.olean.server', '.ir.sig', '.olean', '.ir')
                       if path.name.endswith(ext)), path.suffix)
        row = result[suffix]
        logical, allocated = blocks(path)
        row["files"] += 1
        row["logical_bytes"] += logical
        row["allocated_bytes"] += allocated
    return result

def compsize(report):
    rows = {}
    for line in report.splitlines():
        fields = line.split()
        if len(fields) == 5 and fields[1].endswith('%'):
            name, _, used, uncompressed, referenced = fields
            rows[name] = dict(disk_bytes=int(used), uncompressed_bytes=int(uncompressed),
                              referenced_bytes=int(referenced))
    if 'TOTAL' not in rows:
        raise RuntimeError('compsize did not report aggregate extent sizes')
    return rows

def collect(volume, image, phase):
    subprocess.run(['sudo', 'btrfs', 'filesystem', 'sync', str(volume)], check=True)
    subprocess.run(['sync', '-f', str(image)], check=True)
    objects = volume/'build'
    extent_report = command('sudo','compsize','-b',str(objects)) if objects.is_dir() and any(objects.rglob('*.olean')) else ''
    size,allocated = blocks(image)
    report = dict(phase=phase, github_head=os.getenv('GITHUB_SHA'),
        btrfs_mount=command('findmnt','-n','-M',str(volume),'-o','SOURCE,FSTYPE,OPTIONS'),
        object_files_by_extension=grouped(objects), image_logical_bytes=size,
        image_allocated_bytes=allocated, backing_space=shutil.disk_usage(image.parent)._asdict(),
        btrfs_statvfs=shutil.disk_usage(volume)._asdict(),
        btrfs_usage=command('sudo','btrfs','filesystem','usage','-b',str(volume)),
        btrfs_df=command('sudo','btrfs','filesystem','df','-b',str(volume)),
        object_extent_compression=compsize(extent_report) if extent_report else {},
        object_extent_compression_raw=extent_report)
    return report

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('volume',type=Path)
    parser.add_argument('image',type=Path)
    parser.add_argument('receipt',type=Path)
    parser.add_argument('phase',choices=('before','after'))
    args=parser.parse_args()
    report = collect(args.volume,args.image,args.phase)
    if args.phase == 'after':
        baseline = json.loads(args.receipt.with_name('storage-before.json').read_bytes())
        report['image_allocated_growth_bytes'] = report['image_allocated_bytes'] - baseline['image_allocated_bytes']
        report['backing_used_growth_bytes'] = report['backing_space']['used'] - baseline['backing_space']['used']
    args.receipt.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,sort_keys=True),flush=True)

if __name__ == '__main__':
    main()
