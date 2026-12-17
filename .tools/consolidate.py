"""Plan and apply a reversible consolidation of the existing Lean modules."""
from pathlib import Path
from collections import defaultdict, Counter
import heapq
import hashlib
import json
import re
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from check import lean_code


def sha(data):
    return hashlib.sha256(data).hexdigest()


def family(module):
    folder, name = module.split('.', 1)
    if folder == 'HardySupport':
        for category, prefixes in {
            'Gamma': ('Gamma', 'ComplexGamma', 'Stirling'),
            'Gaussian': ('ComplexGaussian', 'Fresnel'),
            'Oscillatory': ('AFE', 'Amplitude', 'BoundedAmplitude', 'Curvature', 'IntegrableDerivative',
                            'IntervalSecond', 'MonotoneFirst', 'Nonstationary', 'Oscillatory',
                            'PositiveNonstationary', 'SecondDerivative', 'Stationary', 'WeightedPrimitive'),
            'Morse': ('LogarithmicMorse', 'LogarithmicPhase', 'LogarithmicStationary', 'Morse'),
            'LogDerivative': ('LocalLogDerivative', 'LogDerivative', 'WeightedLogDerivative'),
            'Pnt': ('Pnt', 'Chebyshev'),
            'Perron': ('Perron', 'ExponentialKernel'),
            'Bernoulli': ('Bernoulli', 'PeriodicBernoulli'),
            'Rectangle': ('Rectangle', 'HorizontalPole'),
            'PrimeArithmetic': ('Coprime', 'DoubleRankin', 'EulerProducts', 'Mangoldt', 'Multiplicative',
                                'Prime', 'Rankin', 'SignedRankin', 'Squarefree'),
            'Sums': ('Abel', 'LogProducts', 'LogarithmicWeights', 'ReciprocalSums', 'ShiftedReciprocal',
                     'SqrtWeights', 'SeriesInterchange'),
            'Analytic': ('AffineAnalytic', 'Analytic', 'Borel', 'ComplexTangent', 'DividedSlope',
                         'FiniteSingularity', 'Jensen', 'RegularizedReciprocal', 'ScalarComplexODE'),
            'Zeros': ('FiniteHeight', 'Multiplicity'),
            'Geometry': ('Dyadic', 'Landau', 'LogarithmicHeight', 'LogSeparation'),
            'Wiener': ('BoundedMellin', 'Wiener'),
        }.items():
            if name.startswith(prefixes):
                return category
    else:
        for category, prefixes in {
            'Gamma': ('Gamma', 'ClassicalInputs.Stirling'),
            'Chi': ('Chi',),
            'Numerator1': ('Numerator1',),
            'Numerator2': ('Numerator2',),
            'MilestoneA': ('MilestoneA',),
            'TwistedZeros': ('TwistedZeros', 'Twist'),
            'Zeta': ('Zeta', 'GoodHeight'),
            'Landau': ('Landau',),
            'AFE': ('AFE', 'NumeratorAFE', 'WeightedAFE', 'MovingCutoffs'),
            'Character': ('Character', 'Dirichlet', 'Perron'),
            'Prime': ('Mertens', 'Mangoldt', 'Pnt', 'Prime', 'Progression', 'ClassicalInputs.Mertens'),
            'Stationary': ('Stationary', 'Titchmarsh'),
            'Denominator': ('Denominator',),
            'EulerGain': ('EulerGain',),
            'Contour': ('Contour', 'RightContour', 'RawChi'),
            'Resonator': ('FiniteResonance', 'Residue', 'Resonator', 'ModelOperations', 'Taylor'),
            'Assembly': ('Analytic', 'ConditionalPaper', 'Main', 'PaperDeductions', 'Quantitative', 'Reduction'),
            'Zero': ('Zero',),
        }.items():
            if name.startswith(prefixes):
                return category
    return name


def main():
    files = {p.relative_to(ROOT).with_suffix('').as_posix().replace('/', '.'): p
             for d in ('HardyNearZeros', 'HardySupport')
             for p in (ROOT / d).rglob('*.lean')}
    texts = {m: p.read_text(encoding='utf-8') for m, p in files.items()}
    imports = {m: re.findall(r'^import\s+([\w.]+)', lean_code(t), re.M)
               for m, t in texts.items()}
    deps = {m: set(imps) & files.keys() for m, imps in imports.items()}
    reverse = defaultdict(set)
    for m, ds in deps.items():
        for d in ds:
            reverse[d].add(m)
    ready = {m for m in files if not deps[m]}
    order = []
    previous_family = None
    while ready:
        m = min(ready, key=lambda m: (not m.startswith('HardySupport.'),
                                      family(m) != previous_family, m))
        ready.remove(m)
        order.append(m)
        previous_family = family(m)
        for n in reverse[m]:
            deps[n].remove(m)
            if not deps[n]:
                ready.add(n)
    assert len(order) == len(files), 'Original import cycle'

    # Consecutive blocks in a topological ordering cannot introduce import cycles.
    # Keep the main reader entry points as separately named modules.
    anchors = {'Definitions', 'PaperStatements', 'PaperTargets', 'ClassicalInputs',
               'MainTheorem', 'MainConditional', 'Numerator1Proposition',
               'Numerator2Proposition', 'Numerator2Target', 'DenominatorProposition',
               'TwistedZerosProposition', 'PrimeProgression', 'EulerGainProposition',
               'LandauGonekComplete', 'MilestoneAComplete', 'AnalyticInputs'}
    groups = []
    for m in order:
        folder, stem = m.split('.', 1)
        anchor = folder == 'HardyNearZeros' and stem in anchors
        limit = 10 if folder == 'HardyNearZeros' else 2
        if (not groups or groups[-1]['folder'] != folder or anchor or
                groups[-1]['anchor'] or groups[-1]['family'] != family(m) or
                len(groups[-1]['members']) >= limit):
            groups.append(dict(folder=folder, anchor=anchor, family=family(m), members=[]))
        groups[-1]['members'].append(m)
    counts = Counter(g['folder'] for g in groups)
    print('New file counts:', dict(counts))
    assert all(n < 100 for n in counts.values())
    mapping = {}
    for g in groups:
        g['module'] = g['members'][-1]
        for m in g['members']:
            mapping[m] = g['module']
    layout = {}
    sources = {}
    for g in groups:
        target = g['module']
        dest = target.replace('.', '/') + '.lean'
        if len(g['members']) == 1:
            m = g['members'][0]
            source = re.sub(r'^(import\s+)([\w.]+)',
                            lambda x: x[1] + mapping.get(x[2], x[2]), texts[m], flags=re.M)
            sources[dest] = source
            layout[files[m].relative_to(ROOT).as_posix()] = dict(file=dest, line_offset=0)
            continue
        imps = []
        for m in g['members']:
            for imp in imports[m]:
                imp = mapping.get(imp, imp)
                if imp != target and imp not in imps:
                    imps.append(imp)
        source = ''.join(f'import {imp}\n' for imp in imps)
        source += '\n/-! Related proof modules, in dependency order. Each original source is\n'
        source += 'enclosed in a section to keep its local options and notation scoped. -/\n'
        for m in g['members']:
            old = files[m].relative_to(ROOT).as_posix()
            body = re.sub(r'^import\s+[\w.]+[^\n]*', '', texts[m], flags=re.M)
            # Modules commonly leave an anonymous `noncomputable section` open.
            code = lean_code(body)
            depth = 0
            for line in code.splitlines():
                if re.match(r'^(?:noncomputable\s+)?section\b|^namespace\b', line):
                    depth += 1
                elif re.match(r'^end(?:\s|$)', line):
                    depth -= 1
                    assert depth >= 0, (old, line)
            source += f'\n/-! ## {m} -/\nsection\n'
            layout[old] = dict(file=dest, line_offset=source.count('\n'))
            source += body
            if not source.endswith('\n'):
                source += '\n'
            source += 'end\n' * (depth + 1)
        sources[dest] = source
    plan = dict(original_files=len(files), files_by_folder=dict(counts), sources=layout)
    (ROOT / '.tools/consolidation-plan.json').write_text(
        json.dumps(plan, indent=2) + '\n', encoding='utf-8')
    for g in groups:
        print(g['module'], '<-', ', '.join(m.split('.', 1)[1] for m in g['members']))
    if '--apply' not in sys.argv:
        return
    backup = ROOT / '.tools/before-upload-consolidation.zip'
    assert not backup.exists(), 'Backup already exists; do not overwrite'
    paths = [p for d in ('HardyNearZeros', 'HardySupport', 'docs', 'scripts', 'validation')
             for p in (ROOT / d).rglob('*') if p.is_file() and '__pycache__' not in p.parts]
    paths += [ROOT / 'README.md', ROOT / 'HardyNearZeros.lean', ROOT / 'lakefile.lean']
    with zipfile.ZipFile(backup, 'w', zipfile.ZIP_DEFLATED) as z:
        for p in paths:
            z.write(p, p.relative_to(ROOT).as_posix())
    with zipfile.ZipFile(backup) as z:
        assert z.testzip() is None
        for p in files.values():
            assert z.read(p.relative_to(ROOT).as_posix()) == p.read_bytes()
    for dest, source in sources.items():
        (ROOT / dest).write_text(source, encoding='utf-8', newline='\n')
    for m, p in files.items():
        relative = p.relative_to(ROOT).as_posix()
        if relative not in sources:
            assert p.resolve().is_relative_to((ROOT / m.split('.')[0]).resolve())
            p.unlink()
    # Update other Lean entry points and audit programs, keeping declaration names.
    for p in [ROOT / 'HardyNearZeros.lean', *(ROOT / 'scripts').glob('*.lean')]:
        text = re.sub(r'^(import\s+)([\w.]+)',
                      lambda x: x[1] + mapping.get(x[2], x[2]),
                      p.read_text(encoding='utf-8'), flags=re.M)
        seen = set()
        lines = []
        for line in text.splitlines():
            if line.startswith('import '):
                if line in seen:
                    continue
                seen.add(line)
            lines.append(line)
        p.write_text('\n'.join(lines) + '\n', encoding='utf-8')
    # Rewrite links and paths, including line anchors in generated navigation.
    pattern = re.compile('|'.join(re.escape(f) for f in sorted(layout, key=len, reverse=True))
                         + r'(?:#L(?P<line>\d+))?')
    def relocate(match):
        old = match[0].split('#', 1)[0]
        row = layout[old]
        return row['file'] + (f"#L{int(match['line']) + row['line_offset']}" if match['line'] else '')
    for p in [ROOT / 'README.md', *(ROOT / 'docs').rglob('*.md')]:
        text = pattern.sub(relocate, p.read_text(encoding='utf-8'))
        p.write_text(text, encoding='utf-8')
    original = ROOT / 'validation/proof-manifest.json'
    (ROOT / 'validation/original-proof-manifest.json').write_bytes(original.read_bytes())
    manifest = json.loads(original.read_text(encoding='utf-8'))
    for row in manifest['retained_declarations']:
        relocated = layout[row['file']]
        row['file'] = relocated['file']
        row['line'] += relocated['line_offset']
    manifest['source_sha256'] = {f: sha((ROOT / f).read_bytes())
                                for f in sorted(['HardyNearZeros.lean', *sources])}
    manifest['artifact_sha256'] = {}
    manifest['module_consolidation'] = 'validation/module-layout.json'
    manifest['note'] = ('Proof modules consolidated for browser uploads. Public declaration names and '
                        'proof bodies are retained. Original evidence: original-proof-manifest.json. '
                        'Current compilation and axiom reports: verification.json.')
    original.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    (ROOT / 'validation/module-layout.json').write_text(
        json.dumps(plan, indent=2) + '\n', encoding='utf-8')
    print('Applied. Byte-verified backup:', backup)


if __name__ == '__main__':
    main()
