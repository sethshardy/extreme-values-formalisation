"""Check the reader edition and run standard Lean axiom reports.

Default: use the local, hash-checked artifacts. --build: build with Lake
first, suitable for a fresh checkout or another operating system.
Only the Python standard library is required.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name):
    return json.loads((ROOT / name).read_text(encoding='utf-8'))


def lean_code(text):
    """Ignore nested comments and string literals for source hygiene checks."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif string:
            if text[i] == '\\':
                i += 2
            elif text[i] == '"':
                string = False
                i += 1
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end == -1 else end
        elif text[i] == '"':
            string = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    if depth or string:
        raise ValueError('Unterminated Lean comment/string')
    return ''.join(out)


def run(command, env=None):
    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True,
                            text=True, encoding='utf-8')
    output = result.stdout + result.stderr
    if result.returncode:
        print(output)
        raise RuntimeError('Command failed: ' + ' '.join(map(str, command)))
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', action='store_true', help='Build from source with Lake before auditing')
    args = parser.parse_args()
    os.chdir(ROOT)
    manifest_hash = sha(ROOT / 'validation/proof-manifest.json')
    manifest = load('validation/proof-manifest.json')
    sources = manifest['source_sha256']
    modules = {p[:-5].replace('/', '.'): p for p in sources}
    for name, digest in manifest.get('project_files_sha256', {}).items():
        assert sha(ROOT / name) == digest, 'Build configuration differs: ' + name
    assert (ROOT / 'lean-toolchain').read_text().strip() == manifest['lean_toolchain']
    packages = load('lake-manifest.json')['packages']
    assert next(p for p in packages if p['name'] == 'mathlib')['rev'] == manifest['mathlib_commit']
    banned = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b')
    for name, digest in sources.items():
        path = ROOT / name
        assert sha(path) == digest, 'Source differs from checked baseline: ' + name
        code = lean_code(path.read_text(encoding='utf-8'))
        assert not banned.search(code), 'Forbidden proof shortcut: ' + name
        for imported in re.findall(r'^import\s+([\w.]+)', code, re.M):
            if imported.startswith(('HardyNearZeros', 'HardySupport')):
                assert imported in modules, 'Missing local import: ' + imported
    assert sha(ROOT / 'source/manuscript.tex') == manifest['manuscript_sha256']
    assert sha(ROOT / 'source/bibl.bib') == manifest['bibliography_sha256']
    assert sha(ROOT / manifest['baseline_axiom_log']) == manifest['baseline_axiom_log_sha256']
    retained_files = {'HardyNearZeros.lean'} | {
        p.relative_to(ROOT).as_posix() for directory in ('HardyNearZeros', 'HardySupport')
        for p in (ROOT / directory).rglob('*.lean')}
    assert retained_files == set(sources), 'Unexpected or missing active Lean source'
    layout = load('validation/module-layout.json')
    original = load('validation/original-proof-manifest.json')
    for name, row in layout['sources'].items():
        assert row['original_source_sha256'] == original['source_sha256'][name], name
        text = (ROOT / row['file']).read_text(encoding='utf-8')
        start = row['line_offset']
        if start:
            body = ''.join(text.splitlines(keepends=True)[start:start + row['body_lines']])
        else:
            body = re.sub(r'^import\s+[\w.]+[^\n]*', '', text, flags=re.M)
        for old_name, new_name in row.get('parser_name_renames', {}).items():
            body = body.replace('(name := ' + new_name + ')', '(name := ' + old_name + ')')
        assert hashlib.sha256(body.rstrip('\n').encode('utf-8')).hexdigest() == row['proof_body_sha256'], \
            'Original proof body changed during consolidation: ' + name
    folder_counts = {
        directory: sum(p.is_file() for p in (ROOT / directory).rglob('*'))
        for directory in ('HardyNearZeros', 'HardySupport')}
    assert all(count < 100 for count in folder_counts.values()), folder_counts
    for row in manifest['public_declarations']:
        assert set(row['axioms']) <= STANDARD, row['name']

    # Check reader navigation against actual declarations and LaTeX labels.
    paper_map = load('validation/paper-map.json')
    names = {row['name'] for row in manifest['retained_declarations']}
    manuscript = (ROOT / 'source/manuscript.tex').read_text(encoding='utf-8')
    for item in paper_map:
        assert item['declaration'] in names, item['declaration']
        assert item['proof'] in sources and item['statement'] in sources
        if item.get('latex_label'):
            assert '\\label{' + item['latex_label'] + '}' in manuscript, item['latex_label']
        assert re.search(r'\b(?:theorem|lemma)\s+' + re.escape(item['declaration'].split('.')[-1]) + r'\b',
                         (ROOT / item['proof']).read_text(encoding='utf-8')), item['declaration']
    for path in [ROOT / 'README.md', *(ROOT / 'docs').rglob('*.md'),
                 ROOT / 'archive/README.md', ROOT / 'validation/README.md']:
        text = path.read_text(encoding='utf-8')
        for target in re.findall(r'(?<!!)\[[^\]]*\]\(([^)]+)\)', text):
            target = target.strip('<>').split('#', 1)[0]
            if not target or re.match(r'[a-z]+:', target):
                continue
            destination = (path.parent / target).resolve()
            generated = {ROOT / 'validation/verification.json', ROOT / 'validation/axioms.log',
                         ROOT / 'validation/build.log'}
            assert destination.is_file() or destination in generated, (str(path.relative_to(ROOT)), target)

    toolchain = ROOT / '.tools/elan/toolchains/leanprover--lean4---v4.24.0/bin'
    local_lean = toolchain / ('lean.exe' if os.name == 'nt' else 'lean')
    local_lake = toolchain / ('lake.exe' if os.name == 'nt' else 'lake')
    audit = ROOT / 'scripts/AuditPaper.lean'
    if args.build:
        lake = str(local_lake) if local_lake.exists() else shutil.which('lake')
        assert lake, 'Install the toolchain specified in lean-toolchain first'
        print('Building the pinned project with Lake...', flush=True)
        build_env = os.environ.copy()
        build_env.setdefault('LEAN_NUM_THREADS', '2')
        build_output = run([lake, 'build'], build_env)
        (ROOT / 'validation/build.log').write_text(build_output, encoding='utf-8')
        command, env = [lake, 'env', 'lean', '-j1', '-DautoImplicit=false', str(audit)], build_env
    else:
        expected_artifacts = {'.lake/build/lib/lean/' + name[:-5] + '.olean' for name in sources}
        assert set(manifest['artifact_sha256']) == expected_artifacts, \
            'Cached artifact evidence is incomplete; use --build'
        for name, digest in manifest['artifact_sha256'].items():
            assert (ROOT / name).is_file() and sha(ROOT / name) == digest, \
                'Cached artifact differs or is missing; use --build: ' + name
        assert local_lean.exists(), 'Use --build to verify with an installed Lean/Lake toolchain'
        assert '4.24.0' in run([str(local_lean), '--version'])
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join([
            *(str(p / '.lake/build/lib/lean') for p in (ROOT / '.lake/packages').iterdir() if p.is_dir()),
            str(ROOT / '.lake/build/lib/lean')])
        command = [str(local_lean), '-j1', '-DautoImplicit=false', str(audit)]
    print('Source hashes, imports, paper map and documentation links pass. Running Lean...', flush=True)
    output = run(command, env)
    assert sha(ROOT / 'validation/proof-manifest.json') == manifest_hash, 'Manifest changed during verification'
    (ROOT / 'validation/axioms.log').write_text(output, encoding='utf-8')
    selected = re.findall(r'^#print axioms ([\w.]+)', audit.read_text(encoding='utf-8'), re.M)
    assert selected and len(selected) == len(set(selected))
    reports = []
    for name in selected:
        found = re.findall("'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", output)
        empty = re.findall("'" + re.escape(name) + "' does not depend on any axioms", output)
        assert len(found) + len(empty) == 1, name
        axioms = [] if empty else sorted(a.strip() for a in found[0].split(','))
        assert set(axioms) <= STANDARD, (name, axioms)
        reports.append(dict(name=name, axioms=axioms, uses_sorryAx=False))
    report = dict(compiler_exit_code=0, full_source_build=args.build,
        verified_source_files=len(sources), baseline_source_hashes_match=True,
        folder_file_counts=folder_counts,
        original_proof_bodies_preserved=layout['proof_bodies_preserved'],
        baseline_artifacts_hash_checked=not args.build, paper_map_entries=len(paper_map),
        documentation_links_checked=True,
        audit_source='scripts/AuditPaper.lean', audit_source_sha256=sha(audit),
        proof_manifest_sha256=manifest_hash,
        axiom_log='validation/axioms.log', axiom_log_sha256=sha(ROOT / 'validation/axioms.log'),
        selected_declarations=reports,
        scope='Fresh standard Lean axiom reports. In cached mode unchanged proof bodies '
              'retain their prior compilation evidence; this is not a fresh build of every module.')
    (ROOT / 'validation/verification.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(output)
    print(f'PASS: {len(sources)} proof sources retained; {len(reports)} fresh axiom reports, none using sorryAx.')


if __name__ == '__main__':
    main()
