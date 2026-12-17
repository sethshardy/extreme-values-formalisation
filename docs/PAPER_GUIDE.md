# Read the paper alongside Lean

Use the manuscript's names or LaTeX labels below. The **statement** column
points to the fully quantified proposition; the **proof** column points to a
theorem establishing it. A Lean `def ... : Prop` specifies a target; it is the
theorem in the proof column that proves it. Names are within `HardyNearZeros`
unless another namespace is written explicitly.

The author-supplied [manuscript](../source/manuscript.tex) and
[bibliography](../source/bibl.bib) are unchanged. Read [ISSUES.md](ISSUES.md)
for the corrections used by Lean and auxiliary claims outside its scope.

## Main theorem and propositions

| Paper result / LaTeX label | Exact statement | Proved declaration and file |
| --- | --- | --- |
| Main theorem, `t:main` | `GRH → MainConclusion`, expanded by `UniformExtreme` in [Definitions.lean](../HardyNearZeros/Definitions.lean) | `main` in [MainTheorem.lean](../HardyNearZeros/MainTheorem.lean) |
| Proposition 1, numerator estimate 1, `p:numerator1` | `PaperTargets.numerator1` in [PaperTargets.lean](../HardyNearZeros/PaperTargets.lean) | `Numerator1Proposition.proposition1` in [Numerator1Proposition.lean](../HardyNearZeros/Numerator1Proposition.lean) |
| Proposition 2, numerator estimate 2, `p:numerator2` | `Numerator2Target.logSquared chiStandard` in [Numerator2Target.lean](../HardyNearZeros/Numerator2Target.lean) | `proposition2` in [MainTheorem.lean](../HardyNearZeros/MainTheorem.lean) |
| Proposition 3, denominator, `p:denominator` | `DenominatorObligation` in [PaperStatements.lean](../HardyNearZeros/PaperStatements.lean) | `DenominatorProposition.proposition3` in [DenominatorProposition.lean](../HardyNearZeros/DenominatorProposition.lean) |

The main theorem preserves the coefficient `1 / sqrt 5 - epsilon`, window
`[T,2T]`, and shift range

\[
e^{-(1/\sqrt5-\varepsilon)\sqrt{\log T/\log\log T}}
\le |\delta|\le (\log T\log\log T)^{-1}.
\]

For each sufficiently small positive epsilon, one positive constant and one
threshold work for every later T and allowed shift. Lean produces a zero
witnessing the bound rather than writing a maximum. `GRH` explicitly includes
RH and GRH for positive-modulus Dirichlet L-functions in their open critical
strips; these are Mathlib's actual zeta and L-functions.

P2 is the latest manuscript's **log-squared** slope bound. `proposition2_previous`
proves the earlier weaker target. The old `Numerator1Obligation` and
`Numerator2Obligation` are also sufficient intermediate targets, rather than
the uniformity-sensitive current statements in the table.

## Zero and prime formulas

| Paper result / LaTeX label | Exact statement | Proved declaration and file |
| --- | --- | --- |
| Zeros Result 1, **Landau--Gonek formula**, `l:lg` | `LandauGonekObligation` in [PaperStatements.lean](../HardyNearZeros/PaperStatements.lean) | `ClassicalInputs.landau_gonek` in [ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean); underlying proof `LandauGonekComplete.landau_gonek` in [LandauGonekComplete.lean](../HardyNearZeros/LandauGonekComplete.lean) |
| Zeros Result 2, shifted chi-twisted formula, `l:chi term evaluation` | `TwistedZerosObligation chiStandard` in [PaperStatements.lean](../HardyNearZeros/PaperStatements.lean) | `TwistedZerosProposition.zeros_result2` in [TwistedZerosProposition.lean](../HardyNearZeros/TwistedZerosProposition.lean) |
| Prime Number Result 1 | `PrimeProgressionObligation` in [PaperStatements.lean](../HardyNearZeros/PaperStatements.lean) | `PrimeProgression.primes_in_progressions` in [PrimeProgression.lean](../HardyNearZeros/PrimeProgression.lean) |

Both zero results are unconditional and count actual analytic multiplicities.
Landau--Gonek retains all three errors, the range `T,x > 1`, and the distance
to the nearest *other* prime power. Z2 retains `(A,B]`, all original bounds on
T,A,B,x,delta, and error `C*(x*log T + sqrt T*(log T)^2)` with one absolute C.
The progression formula assumes GRH and retains the `+it` twist.

For example, the Landau--Gonek declaration proves that one absolute C>0 works
for every T,x>1:

\[
\left|\sum_{0<\gamma\le T}x^\rho+\frac{T}{2\pi}\Lambda(x)\right|
\le C\left[
x\log(2xT)\log\log(3x)
+\log x\min\left(T,\frac{x}{\langle x\rangle}\right)
+\log(2T)\min\left(T,\frac1{\log x}\right)\right].
\]

Here Lambda is zero on nonintegers, and angle-bracket x excludes x itself
when taking the distance to a prime power. Open `LandauGonekObligation` for
these definitions and `LandauGonekComplete.landau_gonek` for the proof.

## Classical lemmas appearing in the paper

| Manuscript item | Lean entry point |
| --- | --- |
| Approximate functional equation, `equ:AFE`, Titchmarsh Theorem 4.13 | `ClassicalInputs.approximate_functional_equation` in [ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean); [AFEUniformComplete.lean](../HardyNearZeros/AFEUniformComplete.lean) |
| Chi asymptotic, `equ:chi as exponential` | `ClassicalInputs.chi_stirling` in [ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean) |
| Stirling and differentiated Stirling | `ClassicalInputs.complex_stirling`, `gamma_log_derivative` in [ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean) |
| Zero counting and separated heights | `ClassicalInputs.riemann_von_mangoldt`, `local_zero_count`, `separated_height` in [ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean) |
| Local logarithmic derivative | `ClassicalInputs.zeta_log_derivative_local` in [ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean) |
| Stationary phase, `l:stationary phase` | `ClassicalInputs.stationary_phase` in [ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean); [StationaryPhaseComplete.lean](../HardyNearZeros/TitchmarshSecondDerivative.lean) |
| Titchmarsh Lemma 4.5 | `titchmarsh_second_derivative_bounded` in [TitchmarshBounded.lean](../HardyNearZeros/TitchmarshSecondDerivative.lean); stationary-point-compatible variant in [TitchmarshOnPieces.lean](../HardyNearZeros/TitchmarshSecondDerivative.lean) |
| GRH character estimate | `ClassicalInputs.grh_character_psi` in [ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean) |
| Weighted Mertens | `ClassicalInputs.weighted_mertens` in [ClassicalInputs/Mertens.lean](../HardyNearZeros/PntZetaContinuation.lean) |
| Qualitative prime number theorem, retained classical result | `ClassicalInputs.prime_number_theorem` in [ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean); not needed by main |

The [classical-results guide](CLASSICAL_RESULTS.md) records statements, library
reuse, proof routes and consumers. All eleven numbered classical inputs have
proved bodies; `Inputs` describes the organization, not extra assumptions.

## Follow the deductions

1. [Definitions.lean](../HardyNearZeros/Definitions.lean) defines the squarefree
   multiplicative resonator, real cutoffs, finite Euler product, gain sum and
   zero samples. [ZeroEnumeration.lean](../HardyNearZeros/ZeroWindowSplit.lean)
   constructs complete samples.
2. [Numerator1Proposition.lean](../HardyNearZeros/Numerator1Proposition.lean)
   assembles the Landau approximation, reindexing and explicit
   [M1 model](../HardyNearZeros/Numerator1Ranges.lean).
3. [Numerator2Proposition.lean](../HardyNearZeros/Numerator2Proposition.lean)
   assembles P2 with Z2 explicit; [MainTheorem.lean](../HardyNearZeros/MainTheorem.lean)
   supplies its proof. The [M2 model](../HardyNearZeros/Numerator2RankinWeights.lean)
   includes both cutoff blocks.
4. [DenominatorProposition.lean](../HardyNearZeros/DenominatorProposition.lean)
   proves the uniform denominator asymptotic; [EulerGainProposition.lean](../HardyNearZeros/EulerGainProposition.lean)
   proves the exponential resonator gain.
5. [AFEErrorBound.lean](../HardyNearZeros/AFEErrorBound.lean) connects the actual
   numerator to its pieces. [AnalyticAssembly.lean](../HardyNearZeros/AnalyticAssembly.lean)
   chooses c=4/5 and the resonator length. [Taylor.lean](../HardyNearZeros/Taylor.lean)
   and [FiniteResonance.lean](../HardyNearZeros/Taylor.lean) provide the
   norm remainder and weighted resonance inequality.
6. [Reduction.lean](../HardyNearZeros/Reduction.lean) and
   [MainTheorem.lean](../HardyNearZeros/MainTheorem.lean) finish the argument.

`Milestone...` files are retained checked wrappers in the existing import
graph. Some module comments describe their original development stage;
use [RESULT_STATUS.md](RESULT_STATUS.md) for current verification status.
Search the [declaration index](DECLARATION_INDEX.md) for other helpers.
The [machine-readable paper map](../validation/paper-map.json) is checked by
the verification script.
