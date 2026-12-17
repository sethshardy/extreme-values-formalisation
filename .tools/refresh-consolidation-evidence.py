from pathlib import Path
import hashlib
import json
import re
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    layout_file = ROOT / 'validation/module-layout.json'
    layout = json.loads(layout_file.read_text(encoding='utf-8'))
    original_manifest = json.loads((ROOT / 'validation/original-proof-manifest.json').read_text(encoding='utf-8'))
    with zipfile.ZipFile(ROOT / '.tools/before-upload-consolidation.zip') as original:
        for name, row in layout['sources'].items():
            raw = original.read(name)
            assert sha(raw) == original_manifest['source_sha256'][name], name
            old = raw.decode('utf-8').replace('\r\n', '\n')
            body = re.sub(r'^import\s+[\w.]+[^\n]*', '', old, flags=re.M)
            target = (ROOT / row['file']).read_text(encoding='utf-8')
            start = row['line_offset']
            if not start:
                actual_body = re.sub(r'^import\s+[\w.]+[^\n]*', '', target, flags=re.M)
            else:
                actual_body = ''.join(target.splitlines(keepends=True)[start:start + len(body.splitlines())])
            for old_name, new_name in row.get('parser_name_renames', {}).items():
                actual_body = actual_body.replace('(name := ' + new_name + ')', '(name := ' + old_name + ')')
            assert body.rstrip('\n') == actual_body.rstrip('\n'), name
            row['original_source_sha256'] = sha(raw)
            row['proof_body_sha256'] = sha(body.rstrip('\n').encode('utf-8'))
            row['body_lines'] = len(body.splitlines())
    layout['proof_bodies_preserved'] = len(layout['sources'])
    layout_file.write_text(json.dumps(layout, indent=2) + '\n', encoding='utf-8')
    print(f"All {layout['proof_bodies_preserved']} original proof bodies are unchanged.")
    for folder in ('HardyNearZeros', 'HardySupport'):
        for directory in sorted((ROOT / folder).rglob('*'), reverse=True):
            if directory.is_dir() and not any(directory.iterdir()):
                try:
                    directory.rmdir()
                except PermissionError:
                    pass  # OneDrive can keep an empty read-only directory in place.
    if '--artifacts' not in sys.argv:
        return
    manifest_file = ROOT / 'validation/proof-manifest.json'
    manifest = json.loads(manifest_file.read_text(encoding='utf-8'))
    for row in manifest['retained_declarations']:
        if row['visibility'] == 'private' and row['status'] == 'UNVERIFIED_SOURCE':
            row['status'] = 'COMPILED_WITHOUT_INDIVIDUAL_AXIOM_AUDIT'
    files = ['HardyNearZeros.lean'] + [p.relative_to(ROOT).as_posix()
        for d in ('HardyNearZeros', 'HardySupport') for p in (ROOT / d).rglob('*.lean')]
    manifest['source_sha256'] = {f: sha((ROOT / f).read_bytes()) for f in sorted(files)}
    artifacts = ['.lake/build/lib/lean/' + f[:-5] + '.olean' for f in files]
    manifest['artifact_sha256'] = {f: sha((ROOT / f).read_bytes()) for f in sorted(artifacts)}
    manifest_file.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    print(f'Recorded {len(files)} source and artifact hashes.')


if __name__ == '__main__':
    main()
