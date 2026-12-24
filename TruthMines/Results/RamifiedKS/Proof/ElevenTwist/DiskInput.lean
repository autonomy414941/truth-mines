module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Incoming

/-!
# The ordinary developed chart for the sphere construction

The conic is the diagonal of the two disk coordinates. A pair of
opposite signed motions has nonzero normal speed.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Cover

def diffCoord (β : ℂ) (f g : ℂ × ℂ → ℂ) (z : ℂ × ℂ) := β*(f z - g z)

def sumCoord (α β : ℂ) (f g : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :=
  α*(f z + g z)-diffCoord β f g z

variable {a b c α β : ℂ} {Y G f : ℂ → ℂ}

theorem developed_chart (hα : α ≠ 0) (hβ : β ≠ 0)
    (hY : RootAtZero a b c Y) (hG : RootAtInfinity a b c G) (hf : Develop f) :
    let l := first a b c Y G f
    let r := first a b c (-Y) G f
    OldChart (sumCoord α β l r) (diffCoord β l r) := by
  let l := first a b c Y G f
  let r := first a b c (-Y) G f
  have hl : AnalyticAt ℂ l 0 := first_analytic hY.analytic hG hf
  have hr : AnalyticAt ℂ r 0 := first_analytic hY.analytic.neg hG hf
  have hd : AnalyticAt ℂ (diffCoord β l r) 0 := analyticAt_const.mul (hl.sub hr)
  have he : central (sumCoord α β l r) = fun z => (2*α)*f z := by
    funext z
    simp [central,sumCoord,diffCoord,l,r,first_at_zero]
    ring
  refine ⟨(analyticAt_const.mul (hl.add hr)).sub hd,hd,?_,?_,?_,?_⟩
  · rw [he]
    dsimp only
    rw [hf.zero,mul_zero]
  · filter_upwards with z
    simp [central,diffCoord,first_at_zero]
  · rw [he,(hf.analytic.differentiableAt.hasDerivAt.const_mul _).deriv]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hα) hf.ne
  · have h₁ := first_transverse hG Y hf
    have h₂ := first_transverse hG (-Y) hf
    have ht := (h₁.sub h₂).const_mul β
    have hy := (hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ))
    have hh := hd.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f:=fun z : ℂ => ((0:ℂ),z)) 0 hy
    change fderiv ℂ (diffCoord β l r) 0 (0,1) ≠ 0
    rw [hh.unique ht,Pi.neg_apply]
    rw [show deriv f 0 * (2*Y 0) - deriv f 0 * (2 * -Y 0) =
      4 * deriv f 0 * Y 0 by ring]
    exact mul_ne_zero hβ (mul_ne_zero (mul_ne_zero (by norm_num) hf.ne) hY.ne)

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
