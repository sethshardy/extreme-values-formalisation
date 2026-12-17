import HardyNearZeros.MainConditional
import HardyNearZeros.TwistedZerosHorizontal
import HardyNearZeros.TwistedZerosXiFactor
import HardyNearZeros.RightContourRegularity
import HardyNearZeros.RightContourMajorant
import HardyNearZeros.TwistedZerosLogApprox
import HardyNearZeros.TwistedZerosBoundedHeight

/-! Related proof modules, in dependency order. Each original source is
enclosed in a section to keep its local options and notation scoped. -/

/-! ## HardyNearZeros.MilestoneAExceptZeros2 -/
section


/-! Milestone A except Zeros Result 2: all main paper deductions and the
actual analytic-package construction are checked conditional on exact Z2.
The eleven registered classical admissions remain for Milestone B. -/
end

/-! ## HardyNearZeros.MilestoneAZeros2Contour -/
section







/-! Checked Z2 contour continuation. The actual weighted residue identity,
endpoint adjustment, xi identities and stationary main/remainder are connected.
The full contour and summed stationary-error bounds remain unfinished.
The main theorem continues to take exact Z2 explicitly. -/
end

/-! ## HardyNearZeros.MilestoneAZeros2StationarySum -/
section



/-! The uniform stationary endpoint-error summation is now checked, including
both infinite tails. The expanded left integral has the exact prime main and
paper error scale, conditional only on C07. The remaining full contour and
range assembly is not assumed; exact Z2 remains an explicit main-theorem premise. -/
end

/-! ## HardyNearZeros.MilestoneAZeros2Horizontal -/
section



/-! The literal weighted zeta contour now has uniformly bounded horizontal
sides, and the original zero sum reduces to its two vertical integrals.
The vertical chi/Stirling comparisons and the remaining range cases are
still open. Exact Z2 remains an explicit premise of the main theorem. -/
end

/-! ## HardyNearZeros.MilestoneAZeros2ShortWindow -/
section



/-! Z2 now has its exact original bound for T>=1000 and B-A<=1.
Wide windows reduce to the actual two vertical integrals; their chi/Stirling
comparison and the bounded-height cases remain open. No Z2 admission is used. -/
end

/-! ## HardyNearZeros.MilestoneAZeros2XiContour -/
section



/-! Exact transfer to the manuscript's xi contour and its reflected left
vertical logarithmic-derivative expansion. The Gamma logarithm remains
explicit. Quantitative xi horizontal bounds, chi expansion, endpoint
restoration and bounded heights are still open; exact Z2 is not assumed here. -/
end

/-! ## HardyNearZeros.MilestoneAZeros2XiHorizontal -/
section



/-! Quantitative xi horizontal bounds now connect the original zero sum
to the two literal xi vertical integrals and the reflected left model.
The right side, chi replacement, logarithmic oscillatory term, endpoint
restoration and bounded-height cases remain open. Exact Z2 is not admitted. -/
end

/-! ## HardyNearZeros.MilestoneAZeros2ChiReplacement -/
section



/-! The literal left chi weight is replaced with its C03 main term,
the phase and imaginary shift are identified exactly, and the expanded
integration endpoints are restored to A,B. The actual right side,
Gamma-log oscillatory term and bounded-height assembly remain open. -/
end

/-! ## HardyNearZeros.MilestoneAZeros2GammaOscillation -/
section



/-! The explicit Gamma-log oscillatory term is now bounded using C07.
The complete restored expanded left model has the exact prime main;
the original zero sum is controlled after subtracting the actual right xi
integral. That right-side bound and bounded heights remain open. -/
end

/-! ## HardyNearZeros.MilestoneAZeros2RightContour -/
section



/-! The actual right xi contour is O(x log T), and the complete Zeros Result 2
formula holds uniformly for all sufficiently large heights. The extension
to the original bounded-height range is still an explicit unfinished goal.
No Z2 admission is introduced. -/
end
