"""Compare a public GitHub Git tree with the verified local project."""
from collections import Counter
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def main():
    remote = json.loads((ROOT / '.tools/github-upload-tree.json').read_text(encoding='utf-8'))
    assert not remote['truncated'], 'GitHub returned only part of the tree'
    remote_files = {r['path']: r for r in remote['tree'] if r['type'] == 'blob'}
    files = {}
    candidates = []
    for entry in ROOT.iterdir():
        if entry.name in {'.lake', '.tools', '.git'}:
            continue
        if entry.is_file():
            candidates.append(entry)
        elif entry.is_dir():
            candidates.extend(p for p in entry.rglob('*') if p.is_file())
    for p in candidates:
        relative = p.relative_to(ROOT)
        if relative.parts[0] in {'.lake', '.tools', '.git'} or '__pycache__' in relative.parts:
            continue
        if p.is_file() and relative.as_posix() not in {
                'validation/local-build.log', 'validation/local-audit.log'}:
            files[relative.as_posix()] = p
    missing = sorted(files.keys() - remote_files.keys())
    extra = sorted(remote_files.keys() - files.keys())
    changed, newline_only, identical = [], [], []
    for name in sorted(files.keys() & remote_files.keys()):
        data = files[name].read_bytes()
        if git_blob(data) == remote_files[name]['sha']:
            identical.append(name)
        elif git_blob(data.replace(b'\r\n', b'\n')) == remote_files[name]['sha']:
            newline_only.append(name)
        else:
            changed.append(name)
    manifest = json.loads((ROOT / 'validation/proof-manifest.json').read_text(encoding='utf-8'))
    source_files = set(manifest['source_sha256'])
    source_missing = sorted(source_files - remote_files.keys())
    source_changed = sorted(source_files & set(changed + newline_only))
    source_extra = sorted(p for p in extra if p.endswith('.lean') and
                          p.startswith(('HardyNearZeros/', 'HardySupport/')))
    counts = dict(Counter(p.split('/')[0] for p in remote_files))
    result = dict(tree_sha=remote['sha'], local_project_files=len(files),
                  remote_files=len(remote_files), identical_files=len(identical),
                  newline_only=newline_only, missing=missing, extra=extra,
                  different=changed, expected_lean_sources=len(source_files),
                  missing_lean_sources=source_missing, changed_lean_sources=source_changed,
                  extra_lean_sources=source_extra, remote_file_counts=counts)
    (ROOT / '.tools/github-upload-comparison.json').write_text(
        json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
