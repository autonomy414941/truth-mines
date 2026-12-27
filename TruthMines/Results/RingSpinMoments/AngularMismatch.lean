module

public import TruthMines.Results.RingSpinMoments.Responses
import Mathlib.Tactic.LinearCombination

/-! The angular and shift-square sectors cannot cancel each other to all orders. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


variable {S : Type*} [CommRing S] [IsDomain S] [Algebra ℂ S]

/-- The identities arise by restriction to t = 0 at fixed w after
cancelling the coordinate poles. R and T are the divided differences of
the two diagonal angular coefficients from one. H is the divided
mixed coefficient. The sign is absorbed in J, H and the second shift
component. -/
lemma angular_mismatch {u d w R T H b₁ b₂ f V : S} {a : ℂ}
    (hf : f ≠ 0) (hu : ¬ Ratio u d)
    (hL : Ratio u (w*d*(R-T)+d))
    (hJ : Ratio u (w^2*d*H))
    (h₁ : Ratio u (w*b₁)) (h₂ : Ratio u (w*b₂))
    (hF : Ratio u f) (hV : d*f*V = w*(b₁-b₂)^2)
    (he : R-T-2*w*H = algebraMap ℂ S a * V) : False := by
  have hB := h₁.sub h₂
  have hv : Ratio u (w*d*V) := by
    apply (hB.mul hB).remove hF hf
    linear_combination -w*hV
  apply hu
  have ht := (hL.sub (hJ.add hJ)).sub ((Ratio.scalar u a).mul hv)
  have e : w*d*(R-T)+d-(w^2*d*H+w^2*d*H) -
      algebraMap ℂ S a*(w*d*V) = d := by
    linear_combination w*d*he
  exact e ▸ ht

end TruthMines.Results.RingSpinMoments
