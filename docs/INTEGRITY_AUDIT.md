# Lean integrity audit — 10 November 2026

This is a historical report for the original 518-source layout. The December
upload layout combines those sources into 161 modules and updates the links
below. Original hashes are preserved in
[original-proof-manifest.json](../validation/original-proof-manifest.json);
current verification is recorded in [verification.json](../validation/verification.json).

The source and statement audit found no evidence of proof shortcuts or a
weakened main conclusion. The standard paper audit and the independent expanded
statement check both compiled successfully. Direct kernel checking passed for
5,144 theorem bodies and 847 definition/opaque bodies. The axiom audit passed for
all 6,015 retained declarations. A full Lake source rebuild was stopped after
131 completed module jobs under memory pressure; no full source re-elaboration
pass is claimed. The completed jobs had no compiler errors, but emitted style
warnings.

## Checks completed

- `scripts/check.py` passed: 518 source files and their cached artifacts matched
  the saved hashes; local imports, the paper map and documentation links passed.
  All 24 fresh axiom reports used only `propext`, `Classical.choice` and
  `Quot.sound`. See [verification.json](../validation/verification.json) and
  [axioms.log](../validation/axioms.log).
- [AuditIntegrity.lean](../scripts/AuditIntegrity.lean) compiled with Lean 4.24.0
  and `autoImplicit=false`. It checks the full main statement without using the
  project's aliases for the conclusion, shift interval, growth rate, critical
  point or shifted zeta function. It also checks symmetry under negating the
  shift and the standard Gamma ratio. Its axiom reports for `main`,
  `analytic_construction` and `canonicalZeroSample_complete` contain only the
  three standard axioms above. See
  [integrity-axioms.log](../validation/integrity-axioms.log).
- [AuditKernel.lean](../scripts/AuditKernel.lean) imports all 518 retained modules
  and sends each stored theorem, definition and opaque body through
  `Lean.Kernel.check`, checking it against its declared type. All **5,144 theorem
  bodies** and **847 definition/opaque bodies** passed. These totals include
  generated helpers, not just the 2,811 source theorem/lemma declarations.
  The 24 declarations without bodies were counted separately. This checks stored
  proof terms directly; it does not rerun every source tactic. See
  [kernel-audit.log](../validation/kernel-audit.log).
- [AuditAllAxioms.lean](../scripts/AuditAllAxioms.lean) uses Lean's axiom collector
  with a shared dependency traversal for **all 6,015 declarations**, including
  private helpers and the 24 declarations without bodies. Only `propext`,
  `Classical.choice` and `Quot.sound` occur. It selects declarations by their
  defining module, so private names and declarations outside the public project
  namespaces are covered. See [all-axioms-audit.log](../validation/all-axioms-audit.log).
- After stopping the source rebuild, all **518 compiled artifacts still matched
  the original hashes**, and all 518 proof sources were checked again against
  the manifest. The audit did not replace or relax the saved baseline. See
  [post-build-artifact-check.json](../validation/post-build-artifact-check.json)
  and the combined [integrity-audit.json](../validation/integrity-audit.json).
- The active source scan found no executable `sorry`, `admit`, custom `axiom`,
  `unsafe`, `native_decide`, `sorryAx`, custom elaborators or macros, external
  proof implementations, or local trust overrides. Historical comments mentioning
  these words were distinguished from declarations.
- The main theorem uses Mathlib's actual `riemannZeta`, `RiemannHypothesis` and
  Dirichlet L-functions. Its explicit hypothesis is GRH, including RH. The
  analytic certificates are constructed by proved theorems rather than supplied
  as an additional premise to `main`.
- The conclusion requires a positive constant chosen before T and delta, a
  positive epsilon range, both shift bounds, the coefficient `1/sqrt(5)-epsilon`,
  and an actual zero in `[T,2*T]` witnessing the lower bound. The lower shift
  bound is positive. For sufficiently small positive epsilon, the stated shift
  interval is eventually nonempty by the usual comparison of its explicit
  exponential and logarithmic bounds; that last asymptotic observation was
  reviewed mathematically, not added as a new Lean theorem in this audit.
- Complete zero samples are constructed in
  [ZeroEnumeration.lean](../HardyNearZeros/ZeroWindowSplit.lean), including analytic
  multiplicities. Their positive denominator is established in
  [AnalyticAssemblyBounds.lean](../HardyNearZeros/AnalyticAssembly.lean).
  The reduction therefore does not assume the nonempty sample needed for its
  final existence claim.

## Findings and scope

Several source comments are stale: in particular, the headers of
`MainTheorem.lean`, `MainConditional.lean`, `MilestoneAComplete.lean`,
`AnalyticInputs.lean`, `Definitions.lean` and `FiniteResonance.lean`, and the
dependency comment in `PrimeProgression.lean`, still refer to drafts, open
milestones or admitted inputs. The current theorem bodies and fresh axiom
reports supersede those comments. The comments were left unchanged to preserve
the source hashes used by this audit.

The known differences from intermediate manuscript claims remain those in
[ISSUES.md](ISSUES.md): a coarser final AFE bridge, curvature proved on the shift
interval used by the argument, and the documented dependence of constants.
These do not change the expanded main theorem checked here. This audit does
not certify every displayed formula or every sentence of the manuscript.

## Reproduction

With the pinned dependencies and toolchain available:

```text
.tools/python312/python.exe -X utf8 -S scripts/check.py
lake env lean -j1 -DautoImplicit=false scripts/AuditIntegrity.lean
lake env lean -j1 -DautoImplicit=false scripts/AuditKernel.lean
lake env lean -j1 -DautoImplicit=false scripts/AuditAllAxioms.lean
```

The first command is the existing Windows workspace check. A complete source
rebuild can instead be requested with `python scripts/check.py --build`.

The first Lake attempt encountered Git's ownership check on the copied
dependency checkouts. The retry uses process-local `safe.directory` entries for
the dependency directories only. No dependency pins or global Git settings were
changed. Mathlib's tracked source checkout was also checked for modifications;
none were reported.
