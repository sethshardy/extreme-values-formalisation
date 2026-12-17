# Classical results: statements and proof routes

All C01--C11 entries are proved. The public interfaces are in
[ClassicalInputs.lean](../HardyNearZeros/ClassicalInputs.lean), except C11 in
[ClassicalInputs/Mertens.lean](../HardyNearZeros/PntZetaContinuation.lean).
These files state the exact constants, hypotheses and quantifier order.
`Inputs` does not mean that they are axioms or extra assumptions of main.

## Statements and consumers

| ID / public theorem | Mathematical statement, including uniformity | Consumers |
| --- | --- | --- |
| C01 `complex_stirling` | For each 0<eta<pi, one C_eta>0 bounds norm(Gamma(s)/S(s)-1)<=C_eta/norm(s) for norm(s)>=2 and abs(arg s)<=pi-eta, including closed sector boundaries. S(s)=sqrt(2*pi)*exp((s-1/2)*log s-s). | Chi asymptotics and classical Gamma estimates. |
| C02 `gamma_log_derivative` | On the same sector and range, one C_eta>0 gives norm(Gamma'/Gamma(s)-log s+1/(2s))<=C_eta/norm(s)^2. | Xi logarithmic derivative and Z2 estimates. |
| C03 `chi_stirling` | One absolute C>0 works for every abs(sigma)<=2,t>=1: norm(chiStandard(sigma+it)/chiMain(sigma,t)-1)<=C/t. chiMain=exp(i*pi/4)*(t/(2*pi))^(1/2-sigma)*exp(-it*log(t/(2*pi*e))). | Z2 contour sides and endpoint shifts. |
| C04 `riemann_von_mangoldt` | One C>0 works for every T>=2 and complete actual sample on (0,T]: abs(N(T)-(T/(2*pi)*log(T/(2*pi))-T/(2*pi)))<=C*log(2*T). | P3 and zero-count estimates. |
| C05 `zeta_log_derivative_local` | One C>0 works for abs(sigma)<=2,t>=4 and zeta(sigma+it) !=0: the difference between zeta'/zeta and the sum of multiplicity/(s-rho) over zeros with 0<=Re(rho)<=1 and abs(Im(rho)-t)<=1/2 has norm <=C*log t. The closed window is [ZetaLocalZeroCount.zeros](../HardyNearZeros/ZetaReflectionBound.lean). | Good-height bounds and Z2. |
| C06 `landau_gonek` | Exact [LandauGonekObligation](../HardyNearZeros/PaperStatements.lean), all T,x>1 and three error terms; one absolute C before all parameters and complete samples. This is Zeros Result 1. | P1 and P3. |
| C07 `stationary_phase` | For each natural m and sigma0>0, one C>0,T0>=4 work for sigma0<=sigma<=2,T>=T0,r>0,T/2<=A<=B<=10T. Error <=C*stationaryError(sigma,r,A,B)*(log B)^m, including the saddle endpoints. | Z2. |
| C08 `approximate_functional_equation` | One absolute C>0 works for all real t>=2,x,y>=1,2*pi*x*y=t: norm(zeta(1/2+it)-P_x(t)-chiStandard(1/2+it)*Q_y(t))<=C*(x^(-1/2)*log(abs(t))+y^(-1/2)). | Actual numerator decomposition and main. |
| C09 `grh_character_psi` | Under GRH, one C>0 works for all positive q, all Dirichlet characters chi mod q and all x>=2: norm(sum_(n<=x)Lambda(n)*chi(n)-principalMain(chi,x))<=C*sqrt x*(log(q*x))^2. | Prime progression formula and P2. |
| C10 `prime_number_theorem` | For every e>0 there exists X0>=2 before x such that x>=X0 implies abs(sum_(n<=x)Lambda(n)-x)<=e*x. | Retained standalone classical result; unused by main. |
| C11 `weighted_mertens` | One C>=1 works for all real 2<=x<=y: abs(sum_(x<=p<=y)1/(p*log p)-(1/log x-1/log y))<=C/(log x)^2. Both prime-interval endpoints are closed. | Resonator prime sums, P2 and Euler gain. |

The stationary integral, main term and error are defined in
[StationaryDefinitions.lean](../HardyNearZeros/StationaryPhysicalNormalization.lean).
Stirling normalizations are in [StirlingDefinitions.lean](../HardyNearZeros/GammaSectorConsequences.lean).
For Landau--Gonek, the nearest-other-prime-power distance and real extension of
Lambda are explicit in [PaperStatements.lean](../HardyNearZeros/PaperStatements.lean).

## Library reuse and local developments

No equivalent single theorem for the full quantitative C01--C09 or C11
interfaces was located in the pinned library during this development. This
records the searches performed, not a claim of exhaustive absence. Existing
library results were preferred for the components below.

| Results | Entry to the implementation | Library reuse / size of local work |
| --- | --- | --- |
| C01 | [GammaStirlingConsequences.lean](../HardyNearZeros/GammaStirlingConsequences.lean) | Substantial local closed-sector estimates; uses Gamma series, factorial Stirling normalization, analyticity and compactness. |
| C02 | [GammaSectorConsequences.lean](../HardyNearZeros/GammaSectorConsequences.lean) | Local sector remainder bounds from Gamma series and integral identities; not simply a formal differentiation of an O term. |
| C03 | [ChiStirlingConsequences.lean](../HardyNearZeros/ChiStirlingConsequences.lean) | Deduction from C01 and the exact standard Gamma ratio, with quantitative strip estimates. |
| C04 | [ZetaCountingComplete.lean](../HardyNearZeros/ZetaCountingComplete.lean) | Substantial argument-principle/contour and endpoint work with actual zero multiplicities. |
| C05 | [GammaVerticalConsequences.lean](../HardyNearZeros/GammaVerticalConsequences.lean) | Local zero factorization, logarithmic derivative and Gamma estimates; reuses Mathlib complex analysis. |
| C06 | [LandauGonekComplete.lean](../HardyNearZeros/LandauGonekComplete.lean) | Substantial contour proof with near-prime-power arithmetic, three error scales, small heights and endpoints. |
| C07 | [StationaryPhaseComplete.lean](../HardyNearZeros/TitchmarshSecondDerivative.lean) | Local saddle, nonstationary, amplitude and endpoint estimates, using library calculus/integration. |
| C08 | [AFEUniformComplete.lean](../HardyNearZeros/AFEUniformComplete.lean) | Substantial Euler--Maclaurin/Fourier/Abel proof. The library real-rate Gamma integral is extended to complex rates, then to the oscillatory limit. Finite-block errors give an integer-cutoff estimate with constant 1702; rounding and bounded-height arguments restore all real cutoffs. |
| C09 | [CharacterPsiBound.lean](../HardyNearZeros/CharacterPsiBound.lean) | Substantial uniform character Perron/contour estimates under GRH; actual Mathlib characters and L-functions. |
| C10 | [PrimeNumberTheoremComplete.lean](../HardyNearZeros/PrimeNumberTheoremComplete.lean) | Short final specialization after a substantial Wiener--Ikehara port to the pin. Attribution is in [PROVENANCE.md](PROVENANCE.md). |
| C11 | [MertensInterval.lean](../HardyNearZeros/MertensInterval.lean) | Elementary local Mangoldt/prime-power estimates and partial summation; no new resonator assumption. |

Character orthogonality, Abel summation, Ramanujan sums, finite products,
squarefree multiplicativity and Taylor estimates use pinned Mathlib APIs.
The paper-specific combinations are local proofs, not assumed consequences.

## Other classical interfaces

`ClassicalInputs.local_zero_count` and `separated_height` are proved with actual
analytic multiplicities. For Titchmarsh Lemma 4.5,
[TitchmarshBounded.lean](../HardyNearZeros/TitchmarshSecondDerivative.lean) proves an
absolute constant 14 under its explicit bounded-amplitude, curvature and
quotient-monotonicity hypotheses. [TitchmarshOnPieces.lean](../HardyNearZeros/TitchmarshSecondDerivative.lean)
allows a stationary point by requiring monotonicity on nonstationary pieces.
These retained variants are independently audited, not extra premises of main.

The wider-sector auxiliary xi logarithmic derivative and the stronger
all-real-shift P2 curvature assertion are not claimed as formalized here.
The used interfaces suffice for the exact paper conclusions; see [ISSUES.md](ISSUES.md).
