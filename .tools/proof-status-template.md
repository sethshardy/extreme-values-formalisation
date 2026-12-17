# Exact formalisation status

There are **__VERIFIED__ Lean-checked supporting declarations** out of
**__TOTAL__ theorem/lemma source declarations**. **None of the nine numbered
paper results is fully Lean-verified yet.** This describes the formalisation,
not the status of the paper's mathematical proof.

The exhaustive, declaration-by-declaration list is
[DECLARATION_INDEX.md](DECLARATION_INDEX.md). Each row gives the exact name,
source file and line, and either `COMPILED_AND_AXIOM_AUDITED` or
`UNVERIFIED_SOURCE`. The latter means that no matching successful compiler
and axiom evidence is recorded; it does not assert that the statement is false.
The index is source-based, and private entries use their source names.

## Numbered propositions and lemmas

| Paper result | Lean status | Precisely what remains |
| --- | --- | --- |
| Theorem 1 (`t:main`, lines 77--86) | Not proved in Lean | Construct the analytic package under GRH, including numerator/denominator estimates and the exponential resonator gain. `HardyNearZeros.main : MainClaim` is absent. |
| Proposition 1: Numerator estimate 1 (165--179; proof 438--566) | Partial supporting results checked; proposition not proved | The positive finite candidate, its slope bound, the negative correction and its explicit first/second derivative losses are checked. Still needed: uniform absorption of the loss, the positive candidate's second-derivative bound, explicit-formula reindexing, the diagonal contribution, and all approximation errors. |
| Proposition 2: Numerator estimate 2 (181--195; proof 568--696) | Not proved; existing derivative drafts unverified | GRH progression input, shifted zero formula, Ramanujan sums, reindexing/completion, E1/E2/E3 errors, and actual numerator approximation remain. The finite M2 derivative and reduction scripts have no successful compiler evidence. |
| Proposition 3: Denominator (201--207; proof 697--776) | Not proved | Zero-counting and off-diagonal estimates, quantitative prime sums, Rankin truncation error, and uniform error assembly remain. Existing algebra/Rankin drafts outside the checked subset are unverified. |
| Zeros Result 1: Landau--Gonek (270--280) | Statement only | `LandauGonekObligation` is a proposition definition, with no Lean proof of its explicit formula or uniform errors. |
| Zeros Result 2: shifted chi-twisted formula (282--288; proof 292--412) | Not proved; supporting drafts unverified | Residues/multiplicities, good heights, critical-strip logarithmic-derivative bounds, uniform chi/Stirling expansions, horizontal contours, stationary phase and the contour-to-zero identity remain. |
| Lemma 3.1: Titchmarsh integral estimate (339--344) | Printed lemma not proved; smooth-version drafts unverified | `titchmarsh_second_derivative_smooth` and its wrapper are uncompiled C²-phase/C¹-amplitude drafts. The printed weaker regularity and its application pipeline are not established. |
| Lemma 3.2: stationary phase (363--380) | Not yet formalised | The stationary main term, endpoint-uniform remainder and parameter uniformity have no complete formal statement and proof. |
| Prime Number Result 1: primes in progressions (416--436) | Statement only | `PrimeProgressionObligation` has no proof of the GRH character-sum estimate, twisted partial summation, orthogonality and modulus uniformity. |

The repeated unnumbered denominator proposition is Proposition 3 again.
Introduction background results and Conjecture 1 are not additional completed
proof targets. The numerator obligations in PaperStatements.lean also allow
constants to depend on c and epsilon; even a future proof of those versions
would need review against the manuscript's stronger constant-uniformity claims.

## What is proved and checked

The following are complete Lean proofs of supporting statements, with only
`propext`, `Classical.choice`, and `Quot.sound` in the recorded axiom lists:

| Supporting result | Exact principal declaration(s) |
| --- | --- |
| Finite Abel identity, upper comparison and summability bound | `HardySupport.AbelUpper.summation_by_parts`, `weighted_prefix_le`, `summable_and_tsum_le` |
| Finite lower Abel comparison with bounded prefix defect | `HardySupport.AbelLower.weighted_prefix_ge_sub` |
| Logarithmic-weight calculus, monotonicity and finite integral/harmonic comparisons | All nine declarations in `HardySupport.LogarithmicWeights` |
| Elementary upper and lower Chebyshev estimates for the real von Mangoldt sum | `Chebyshev.psi_le_const_mul_self`, `Chebyshev.psi_ge`, and the helper declarations in the two local Chebyshev-port modules |
| Actual finite Mangoldt bound W(x) >= log(x)^2/16 for x >= exp(128) | `HardyNearZeros.MangoldtLogMoment.moment_lower_of_exp_le` |
| Uniform lower bound at X=(T/(2*pi))^c/m | `HardyNearZeros.Numerator1PrimeInput.uniform_moment_at_cutoff` |
| Actual n'=1 positive-slice derivative and its uniform lower bound | `HardyNearZeros.Numerator1PositiveSlice.im_deriv_value_zero`, `uniform_slope_lower` |
| Positive main-term candidate including all n' terms and the taper | `HardyNearZeros.Numerator1PositiveMainTerm.taper_nonneg`, `slope_ge_positiveSlice`, `uniform_slope_lower` |
| Prime-support bound and weighted prime-divisor logarithmic moments | `HardyNearZeros.Numerator1Correction.log_prime_le_cap`, `weighted_primeLogMoment_le`, `mass_le` |
| Correction's actual first and second derivatives, its negative slope and explicit losses | `HardyNearZeros.Numerator1Correction.hasDerivAt_value`, `hasDerivAt_first`, `slope_loss_le`, `second_bound` |
| Combined candidate slope retaining the explicit negative correction | `HardyNearZeros.Numerator1Correction.eventually_combined_slope_lower` |
| Elementary facts about the existing definitions | Nine declarations in `HardyNearZeros.Definitions`, including coefficient nonnegativity, `eulerMass_pos`, `resonatorGain_nonneg` and `ZeroSample.numerator_zero` |

See [NUMERATOR1_CORRECTION.md](NUMERATOR1_CORRECTION.md) for the exact correction
bounds. In particular, its explicit loss is still present; a fixed positive
slope constant for the corrected candidate has not yet been obtained.

## Other unproved inputs and conditional reductions

`ApproximateFunctionalEquationObligation`, `EulerGainObligation`, and
`AnalyticConstruction` are unproved proposition definitions, not imported
theorems or axioms. `AtHeightData` and `AnalyticPackage` are certificate
structures; no inhabitant supplying the paper's analytic estimates has been
constructed.

The reduction file contains these **unverified conditional proof drafts**:

- `extreme_at_height`, assuming an `AtHeightData` certificate;
- `uniform_extreme_of_analytic_package`, assuming an `AnalyticPackage`;
- `main_from_analytic_construction`, assuming the unproved
  `AnalyticConstruction` in addition to GRH.

The finite resonance, Taylor, quantitative absorption, resonator algebra,
Numerator2, contour, interchange and Titchmarsh modules outside the checked
list remain unverified. Their individual declarations are explicitly marked
in DECLARATION_INDEX.md; a `theorem` keyword in a draft is not counted as a
successful Lean proof.

## Evidence and source fidelity

The successful audit logs and matching source/artifact fingerprints are in
`validation/local-*-status.json`. The inventory generator verifies the saved
source hashes and recognises the axiom reports before preserving a checked
status. It does not invoke Lean or certify new proofs by itself.

The manuscript and definitions in AnalyticInputs.lean remain unchanged. The
empty first range at manuscript line 502, Gamma-factor issue, and progression
sign issue remain documented in ISSUES.md. The checked positive candidate is
not asserted equal to the printed empty-range expression. None of the checked
finite estimates supplies the missing explicit-formula connection.
