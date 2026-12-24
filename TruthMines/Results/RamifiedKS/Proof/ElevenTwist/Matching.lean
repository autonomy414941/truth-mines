module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.CenterLoop
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.SplitBand

/-!
# An analytic matching map with triangular derivative

The two equations solve for the two unknown loops t and y at once.
The actual exterior second coordinate is t*y. This formulation
avoids any choice of a pointwise reciprocal for a moving loop.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def matching (H G : L × L → L) (x : L × L) : L × L :=
  (x.1 + negative (H x - x.1), x.1*x.2 + negative (G x - x.1*x.2))

variable {h g : ℂ × ℂ → ℂ} {H G : L × L → L} {t : L} (c : Axis h g H G t)
include c

theorem matching_zero : matching H G (t,0) = (t,0) := by
  simp [matching,c.zero₁,c.zero₂]

theorem matching_analytic : AnalyticAt ℂ (matching H G) (t,0) := by
  have hh := c.left.1
  have hg := c.right.1
  have ht : AnalyticAt ℂ (fun v : L × L => v.1) (t,0) := analyticAt_fst
  have hy : AnalyticAt ℂ (fun v : L × L => v.2) (t,0) := analyticAt_snd
  have hd := ht.mul hy
  exact (ht.add ((negative.analyticAt _).comp (hh.sub ht))).prod
    (hd.add ((negative.analyticAt _).comp (hg.sub hd)))

theorem matching_deriv (x y : L) :
    fderiv ℂ (matching H G) (t,0) (x,y) =
      (x + negative (fderiv ℂ H (t,0) (0,y)),t*y) := by
  have ht : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ L L) (t,0) := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ L L) (t,0) := hasFDerivAt_snd
  have hd := ht.mul hy
  have h₁ := ht.add (negative.hasFDerivAt.comp (t,0) (c.left.1.differentiableAt.hasFDerivAt.sub ht))
  have h₂ := hd.add (negative.hasFDerivAt.comp (t,0) (c.right.1.differentiableAt.hasFDerivAt.sub hd))
  have he : fderiv ℂ H (t,0) (x,y) = x + fderiv ℂ H (t,0) (0,y) := by
    rw [show (x,y) = (x,(0:L)) + (0,y) by simp,map_add,c.d₁]
  erw [(h₁.prodMk h₂).fderiv]
  simp [he,c.d₂,smul_eq_mul]

theorem matching_bijective (hunit : IsUnit t) :
    Function.Bijective (fderiv ℂ (matching H G) (t,0)) := by
  obtain ⟨u,hu⟩ := hunit
  constructor
  · rintro ⟨x,y⟩ ⟨a,b⟩ he
    rw [matching_deriv c,matching_deriv c,Prod.mk.injEq] at he
    have h' := he.2
    rw [← hu] at h'
    have hb := u.mul_right_inj.mp h'
    subst b
    exact Prod.ext (add_right_cancel he.1) rfl
  · rintro ⟨a,b⟩
    let y := (↑(u⁻¹) : L)*b
    refine ⟨(a-negative (fderiv ℂ H (t,0) (0,y)),y),?_⟩
    rw [matching_deriv c,sub_add_cancel,← hu]
    simp [y]

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
