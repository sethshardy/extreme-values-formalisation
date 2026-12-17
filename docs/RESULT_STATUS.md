# Current verification status

`HardyNearZeros.main : GRH → MainConclusion` is proved. Milestones A and B are
complete for the formalized main result. All eleven classical inputs, both
zero formulas, all three propositions, the prime progression formula and
Euler gain have proved bodies. See the [paper guide](PAPER_GUIDE.md) for locations.

| Result | Proved target | Analytic hypothesis |
| --- | --- | --- |
| Main theorem | `MainConclusion` | GRH, explicitly including RH |
| Proposition 1 | `PaperTargets.numerator1` | RH |
| Proposition 2 | `Numerator2Target.logSquared chiStandard` | GRH |
| Proposition 3 | `DenominatorObligation` | RH |
| Landau--Gonek / Zeros Result 1 | `LandauGonekObligation` | None |
| Zeros Result 2 | `TwistedZerosObligation chiStandard` | None |
| Prime Number Result 1 | `PrimeProgressionObligation` | GRH |
| Euler gain | `EulerGainObligation` | None |
| C01--C08, C10, C11 | Exact named classical statements | None |
| C09 character estimate | Uniform character-psi statement | GRH |

Standard `#print axioms` reports for these conclusions use only `propext`,
`Classical.choice` and `Quot.sound`, without `sorryAx` or custom axioms.
The [paper audit](../scripts/AuditPaper.lean) explicitly checks the latest P2
target. Its latest output is [axioms.log](../validation/axioms.log).

The [10 November 2026 integrity audit](INTEGRITY_AUDIT.md) additionally checked
5,144 stored theorem bodies and 847 definition/opaque bodies directly with the
Lean kernel, and collected axioms across all 6,015 retained declarations,
including private helpers. All passed; only the three standard axioms occurred.
That historical audit checked stored proof terms; its source rebuild stopped
after 131 completed modules without compiler errors. See
[integrity-audit.json](../validation/integrity-audit.json). Original hashes are
preserved in [original-proof-manifest.json](../validation/original-proof-manifest.json).

## Evidence and scope

The upload layout retains the proofs from **518 original Lean sources** in
**161 source files**: 96 under `HardyNearZeros/`, 64 under `HardySupport/`,
and the canonical root. Related proof modules share files, with sections
isolating their local notation and options. Public declaration names are
unchanged. The [module map](../validation/module-layout.json) records every
original file's destination; the [proof manifest](../validation/proof-manifest.json)
records current hashes and declaration locations.

The consolidated layout has completed a successful Lake build of both
libraries with the pinned Lean/Mathlib toolchain. The final verification
checks every current source hash, the preservation of all 517 original proof
module bodies, local imports, documentation links and the paper-result map,
then runs the selected axiom reports. Three private notation-parser identifiers
were renamed to avoid collisions when merging files; theorem statements and
proof scripts are retained.

- **2808 theorem/lemma declarations** retain individual admission-free audit status.
- **2806 public declarations** have saved cumulative axiom reports.
- Two additional private sieve proofs retain their earlier individual evidence.
- Three private helpers are in compiled files but lack separate individual
  axiom reports. They retain that qualification in the index.
- No active uncompiled public drafts remain in the retained proof set.

The three private helpers are `HardySupport.Ioc_zero_eq_Icc_one`,
`HardySupport.log_one_add_upper` and `HardySupport.log_one_add_lower`.
The [index](DECLARATION_INDEX.md) lists all 2811 retained theorem/lemma declarations.

The default verification checks source and artifact hashes, then runs fresh
Lean axiom reports. It does **not** rebuild every unchanged dependency.
Use `python scripts/check.py --build` for a source build. The
[latest record](../validation/verification.json) states which mode ran.
The [Lake configuration and build record](../validation/lake-config.json)
confirms that both libraries select all retained modules. The latest build
and audit outcome is recorded in
[verification.json](../validation/verification.json).

## Manuscript scope and removed drafts

Completion applies to the encoded theorem and dependencies, not every
sentence or auxiliary inequality in the manuscript. The coarser AFE cutoff
error, additional global curvature claim, constant dependence and corrected
typos are explained in [ISSUES.md](ISSUES.md).

The 64 former public drafts, 88 previously archived declarations, superseded
audits and revision reports now reside only in the [development archive](../archive/README.md).
They are not counted as proved. The three compiled private helpers above
are not extra assumptions or unfinished bodies in main.
