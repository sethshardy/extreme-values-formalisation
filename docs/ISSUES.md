# Manuscript corrections and formalisation fidelity

The repository [manuscript](../source/manuscript.tex) is preserved verbatim.
The corrections below were verified in the revised manuscript pasted on
10 November 2026; they have not been applied to the repository source.
These notes distinguish manuscript corrections from differences in
formalisation scope; they do not claim that every displayed formula has
been certified by Lean.

## Remaining manuscript correction

In the introduction's cancellation discussion, replace "when $\delta = 0$,
both sides are equal to zero" with "when $\delta = 0$, the left-hand side
is zero". The revised text correctly states that
$\mathcal{M}_1(0)+\mathcal{M}_2(0)=O(E(T))$; the models need not sum to zero
exactly.

## Corrections verified in the pasted revision

Locations use equation labels and surrounding text because line numbers
may change. Historical line numbers refer to the repository source.

| Location | Verified correction | Effect |
| --- | --- | --- |
| `equ:I1 chi expanded` (historical line 361) | The Gamma logarithm at c+i(delta-t) now contributes **-i*pi/4**. The prefactor correctly remains **exp(+i*pi/4)**. | Uses the lower-half-plane logarithm. The right-side +i*pi/4 at historical lines 331/336 is correct. |
| Both Taylor remainder displays (historical lines 140 and 236) | Both supremum ranges now use **abs(xi)<=abs(delta)**. | Covers either sign of delta. |
| High block after the Ramanujan-sum evaluation (historical line 623) | The lower endpoint is now strict: **(T/(2*pi))^(1-c)<k**. | Avoids overlap with the bulk at an integral cutoff and agrees with the initial split and final M2 display. |
| Sentence beginning "It remains to show that this final big Oh term..." (historical line 395) | The bound is now **x*log T+sqrt(T)*(log T)^2**. | Agrees with the later bound and the theorem. The stronger bound for an individual contribution remains valid. |
| Immediately after the stationary-phase lemma (historical line 382) | The text now explicitly bounds the **oscillatory integral in the second term** by O(sqrt(T)*log T). | Distinguishes that integral from the full error, which also contains sqrt(T)*(log T)^2. |

## Differences in formalisation scope

**Main statement.** GRH, the coefficient 1/sqrt(5)-epsilon and both ends of
the shift range are retained. A witnessing zero replaces a maximum.
Constants and thresholds precede T and delta.

**AFE cutoff error.** The full uniform classical AFE is proved. The final
Lean numerator bridge uses an error <=K*D, with D the actual denominator.
The manuscript displays the sharper O(T^(-1/10)*D); that sharper bridge is
not claimed as checked. The later reduction retains an extra logarithm in
the main term and proves error absorption for the same final conclusion.

**Curvature range.** P2's curvature bound is checked on abs(delta)<=1/log T.
The additional assertion for every real shift in its proof is not formalized.

**Constants.** Unspecified constants and thresholds may depend on fixed
c,epsilon. Explicit uniformity is preserved: P1's approximation constant
is independent of epsilon and delta, and its slope depends only on epsilon;
P2's approximation constant depends only on epsilon, independently of c and
delta. Curvature constants and thresholds may depend on c,epsilon. Requiring
absolute curvature constants would be a stronger target.

**Proof routes.** Classical theorems have independent proofs from the pinned
library and local tools, rather than necessarily reproducing a textbook
proof verbatim. Paper-specific models and deductions follow the resonator
argument in the [paper guide](PAPER_GUIDE.md).

**Latest P2.** Its slope is T*(log T)^2*H(N). The checked target is
`Numerator2Target.logSquared chiStandard`; the earlier log(T) target is
retained only as a separately proved consequence.

## Resolved historical issues

The current upload already uses the standard Gamma ratio for chi, repairs
the empty P1 bulk range and final P2 divisor ordering, and uses +it consistently
in the principal-character formula. Earlier uploads had other discrepancies,
including an extra zeta quotient in chi. They are not further current errors.
Their original records and older manuscripts are in the [archive](../archive/README.md).

`chiPrinted` and some module comments refer to earlier uploads. Current
chi-dependent conclusions use `chiStandard`, matching the active manuscript.
