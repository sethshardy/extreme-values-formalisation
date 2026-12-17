# Mathematical dependency blueprint

This is the current mathematical map, replacing chronological progress notes.
The [paper guide](PAPER_GUIDE.md) locates the statements and proofs; the
[classical-results guide](CLASSICAL_RESULTS.md) spells out the classical estimates.
Every result below is now proved with its stated hypotheses. Exact Lean types
remain authoritative for endpoints, constants and uniformity.

## Notation and conventions

Write L=log T, P(N)=prod_p(1+r(p)^2), Q(N)=sum_(n<=N)r(n)/sqrt(n), and
H(N)=sum_(d<=N)r(d)^2 sum_(m<=N/d,(m,d)=1)r(m)/sqrt(m).
These are actual finite expressions in [Definitions.lean](../HardyNearZeros/Definitions.lean).
Zero samples count analytic multiplicity. O estimates mean a positive constant
and threshold chosen before the variables declared uniform. Complex estimates
use norms. Constant dependence is explained in [ISSUES.md](ISSUES.md).

## Paper deductions

| Result | Statement and uniformity | Proof dependencies / consumers |
| --- | --- | --- |
| P1 | RH. For fixed 0<c<1 and small epsilon>0, all large T and 1<=N<=min(T^(c-epsilon),T^(1-c)) admit a twice differentiable M1. For every abs(delta)<=1/L the actual first numerator differs by <=C(c)*T*L^2*Q(N)^2. Im M1'(0)>=a(epsilon)*T*L^2*H(N), a>0. On abs(xi)<=1/L, norm M1''(xi)<=B(c,epsilon)*T*L^3*H(N). | Landau--Gonek, squarefree coefficient identities, finite reindexing and prime estimates. Used by the final assembly. Exact target [PaperTargets.numerator1](../HardyNearZeros/PaperTargets.lean). |
| P2 | GRH. For fixed 0<c<1 and small epsilon>0, all large T and T^epsilon<=N<=min(T^(c/4),T^(1-c-epsilon)) admit a twice differentiable M2. Approximation error <=C(epsilon)*T*P(N), uniformly in c,delta. Im M2'(0)>=a(c,epsilon)*T*L^2*H(N), a>0. Curvature <=B(c,epsilon)*T*L^3*H(N) on abs(xi)<=1/L. | Z2, GRH progression formula, Ramanujan sums, finite completions and weighted Mertens. Used by the final assembly. Exact target [Numerator2Target.logSquared](../HardyNearZeros/Numerator2Target.lean). |
| P3 | RH. For every e>0 there exists T0 before T,N,delta such that T>=T0 and log T<N<=sqrt T imply abs(D-(T/(2*pi))*L*P(N))<=e*(T/(2*pi))*L*P(N), for every real delta. | Landau--Gonek, zero count, coefficient truncation. Used to ensure positivity and bound the denominator. Exact [DenominatorObligation](../HardyNearZeros/PaperStatements.lean). |
| Z1 | Unconditional Landau--Gonek for all T,x>1, actual multiplicities, all three errors and nearest-other-prime-power distance. | Contour residues, zeta bounds, arithmetic estimates and endpoint corrections. Used by P1 and P3. Exact [LandauGonekObligation](../HardyNearZeros/PaperStatements.lean). |
| Z2 | Unconditional. One C>0 works for T>=2, abs(delta)<=1/L, T/2<=A<=B<=10T, 1/(50T)<=x<=T/50. Error in sum_(A<gamma<=B)chi(rho+i*delta)x^(rho+i*delta) plus x times the twisted prime sum is <=C*(x*L+sqrt T*L^2). | Chi asymptotics, local log derivative, separated heights, functional equation, rectangle residues and stationary phase. Used by P2. Exact [TwistedZerosObligation](../HardyNearZeros/PaperStatements.lean). |
| Prime Number Result 1 | GRH. One C>0 works for all x>=2, real t, coprime a,q with q>0 and q<=sqrt x. The +it progression sum differs from x^(1+it)/(phi(q)*(1+it)) by <=C*(1+abs(t))*sqrt(x)*(log x)^2. | C09, character orthogonality and Abel summation. Used by P2. Exact [PrimeProgressionObligation](../HardyNearZeros/PaperStatements.lean). |
| Euler gain | For each sufficiently small epsilon>0 there exist 0<eta<1/10 and T0, before T, such that T>=T0, N=T^(1/5-eta) imply P(N)*exp(growthRate epsilon T)<=H(N). | Rankin truncation, prime sums and weighted Mertens. Used by the final assembly. Exact [EulerGainObligation](../HardyNearZeros/PaperStatements.lean). |
| AFE numerator bridge | One K>0 works for T>=10, all real N, abs(delta)<=1/L and every ZeroSample T: norm(actual numerator-first numerator-second numerator)<=K*D. | Full C08 and cutoff adjustment. This is deliberately coarser than the paper's displayed T^(-1/10)*D bound. |
| Main | GRH implies the fully quantified extreme-value conclusion, with coefficient 1/sqrt(5)-epsilon and both shift endpoints. | P1/P2/P3, AFE bridge, Taylor remainder, Euler gain and finite weighted resonance inequality. Exact [MainConclusion](../HardyNearZeros/Definitions.lean). |

## Proof structure

```mermaid
flowchart TD
  LG[Landau–Gonek] --> P1[Proposition 1]
  LG --> P3[Proposition 3]
  Count[Zero counting] --> P3
  Chi[Chi / logarithmic derivative / good heights] --> Z2[Zeros Result 2]
  SP[Stationary phase] --> Z2
  Z2 --> P2[Proposition 2]
  GRH[GRH character estimate] --> AP[Prime progression formula]
  AP --> P2
  Mertens[Weighted Mertens and coefficient estimates] --> P2
  Mertens --> Gain[Euler gain]
  AFE[Uniform AFE] --> Bridge[Numerator bridge]
  P1 --> Assemble[Analytic assembly]
  P2 --> Assemble
  P3 --> Assemble
  Bridge --> Assemble
  Gain --> Assemble
  Assemble --> Main[Taylor / resonance reduction / main theorem]
```

This is a mathematical dependency graph, not a claim about minimal imports.
The retained qualitative PNT is independently proved and is not needed by main.

## Library search and implementation

The pin is Lean 4.24.0 / Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
The paper-specific P1/P2/P3, Z2 and Euler-gain results have local proofs;
Mathlib supplies their finite algebra, arithmetic functions, differentiation,
integration, analytic continuation and zeta/L-function interfaces. The major
quantitative classical estimates required local developments rather than a
single equivalent theorem found in the pin. The
[classical-results guide](CLASSICAL_RESULTS.md) distinguishes these developments
from short deductions and ports. Original search receipts, with their then-current
blueprint hashes, are preserved in the [archive](../archive/README.md).

Milestone A's structures in [AnalyticInputs.lean](../HardyNearZeros/AnalyticInputs.lean)
are constructed by [AnalyticAssembly.lean](../HardyNearZeros/AnalyticAssembly.lean).
They are not additional assumptions of main. [MainTheorem.lean](../HardyNearZeros/MainTheorem.lean)
supplies the proved Z2 theorem to the conditional assembly.

## Verification and fidelity

All numbered classical inputs and paper conclusions have proved bodies.
No active classical admission remains. Fresh selected `#print axioms` reports
and the source-build evidence are described in
[RESULT_STATUS.md](RESULT_STATUS.md) and [validation](../validation/README.md).
This does not assert the stronger unused auxiliary estimates identified in
[ISSUES.md](ISSUES.md). Historical progress notes are preserved in the archive,
rather than interleaved with this current map.
