This folder contains an AI formalisation of *A Note on Extreme Values of the Riemann Zeta Function Near Zeros*, available at https://arxiv.org/abs/2612.26363

Below is an AI generated guide to the folder, detailing how the manuscript corresponds to the formalisation.

**Start with the [paper-to-Lean guide](docs/PAPER_GUIDE.md).** It follows the
manuscript's named results and points to each exact statement and proof.

| Looking for | Open |
| --- | --- |
| The paper | [LaTeX source](source/manuscript.tex) and [bibliography](source/bibl.bib) |
| Main theorem | [MainTheorem.lean](HardyNearZeros/MainTheorem.lean), statement in [Definitions.lean](HardyNearZeros/Definitions.lean) |
| Landau--Gonek / Zeros Result 1 | [ClassicalInputs.landau_gonek](HardyNearZeros/ClassicalInputs.lean), proved in [LandauGonekComplete.lean](HardyNearZeros/LandauGonekComplete.lean) |
| Zeros Result 2 | [TwistedZerosProposition.lean](HardyNearZeros/TwistedZerosProposition.lean) |
| Propositions 1, 2, 3 | [Numerator1Proposition.lean](HardyNearZeros/Numerator1Proposition.lean), [MainTheorem.lean](HardyNearZeros/MainTheorem.lean), [DenominatorProposition.lean](HardyNearZeros/DenominatorProposition.lean) |
| Classical estimates | [ClassicalInputs.lean](HardyNearZeros/ClassicalInputs.lean) and [classical-results guide](docs/CLASSICAL_RESULTS.md) |
| All auxiliary lemmas | [Declaration index](docs/DECLARATION_INDEX.md) |

The main theorem has type `HardyNearZeros.GRH → HardyNearZeros.MainConclusion`.
The checked conclusions have no `sorryAx` dependency. Read the [current status](docs/RESULT_STATUS.md)
for the verification scope and [source-fidelity notes](docs/ISSUES.md) for
manuscript corrections and differences in intermediate estimates.

## Reading the proof

The guide connects the paper to Lean; the [dependency blueprint](docs/DEPENDENCY_BLUEPRINT.md)
connects the results to each other. `HardyNearZeros/` contains the number-theoretic
development; `HardySupport/` contains general analytic and arithmetic tools.
Related modules have been combined into ordinary `.lean` files: 96 files in
`HardyNearZeros/` and 64 in `HardySupport/`, counting recursively. Public
declaration names are unchanged; local imports and navigation links use the
new module paths. The [module map](validation/module-layout.json) records
where each original file now lives.

The declaration index and machine-readable result map can be regenerated with
`python scripts/index.py`; generation does not certify new proofs.

The project retains all proofs from the original 518 sources in 161 Lean
source files, including the root module and standalone classical variants.
Old revision reports, failed build logs, exploratory drafts and
superseded audit programs have been removed from the active tree. An optional,
hash-verified [development archive](archive/README.md) preserves their provenance.

For GitHub's web uploader, upload `HardyNearZeros/` and `HardySupport/` in
separate batches. Also replace the updated root `HardyNearZeros.lean`, `README.md`,
`scripts/`, `docs/` and `validation/` files. Leave out `.lake/`, `.tools/`
and `__pycache__/` when using the web uploader. These generated dependencies,
tools and caches are also listed in `.gitignore`; the setup commands below
recreate the dependencies.

## Verification

The project pins Lean 4.24.0 and Mathlib commit
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7` in the Lake manifest.
Git attributes preserve the bytes covered by the saved hashes across platforms.
With Lean/Lake and Python 3 installed, check a fresh checkout with:

```sh
lake exe cache get
python scripts/check.py --build
```

This builds all retained modules with Lake and runs [the paper audit](scripts/AuditPaper.lean), including
explicit type checks and standard `#print axioms` reports. Use `python3` on
systems where that is the interpreter's name.
Build mode defaults to two threads to limit memory use; set `LEAN_NUM_THREADS`
to choose a different value.

In this existing Windows workspace, the faster check validates every retained
source and cached artifact against the saved evidence, then runs fresh Lean
axiom reports:

```powershell
.tools/python312/python.exe -X utf8 -S scripts/check.py
```

Both modes check local imports, the paper map and documentation links. Outputs
are saved in [validation/](validation/README.md). The cached check does not claim
to rebuild every unchanged module. The [manual CI workflow](.github/workflows/lean-verification.yml)
uses the source-build mode; it has not been run on GitHub.

Upstream attributions and licences are collected in [PROVENANCE.md](docs/PROVENANCE.md).
