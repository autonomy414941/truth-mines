module

public import TruthMines.Results.FiveBody.VisitMomentum

/-!
# Reordering just the three internal labels
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (r : Fin 3 ≃ Fin 3) (q u : ℝ → Config ι) (t : ℝ)

def reorder : Fin 5 ≃ ι :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr r (Equiv.refl (Fin 2))).trans
    (finSumFinEquiv.trans p))

lemma reorder_inner (i : Fin 3) : reorder p r (Fin.castAdd 2 i) = p (Fin.castAdd 2 (r i)) := by
  simp [reorder]
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma reorder_outer (i : Fin 2) : reorder p r (Fin.natAdd 3 i) = p (Fin.natAdd 3 i) := by
  simp [reorder]
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma re_mass (i : Fin 3) :
    (labelMasses M hm (reorder p r)).internal i = (labelMasses M hm p).internal (r i) := by
  have he (f : Fin 5 ≃ ι) (j : Fin 3) :
      (labelMasses M hm f).internal j = M (f (Fin.castAdd 2 j)) := by fin_cases j <;> rfl
  rw [he,he,reorder_inner]

lemma re_mass_total :
    (labelMasses M hm (reorder p r)).triple.total = (labelMasses M hm p).triple.total := by
  rw [← Masses.internal_total,← Masses.internal_total]
  simp only [re_mass]
  exact r.sum_comp _

lemma re_positions (i : Fin 3) :
    (labeled q u (reorder p r)).internal t i = (labeled q u p).internal t (r i) := by
  have he (f : Fin 5 ≃ ι) (j : Fin 3) :
      (labeled q u f).internal t j = q t (f (Fin.castAdd 2 j)) := by fin_cases j <;> rfl
  rw [he,he,reorder_inner]

lemma re_velocities (i : Fin 3) :
    (labeled q u (reorder p r)).internalVelocity t i = (labeled q u p).internalVelocity t (r i) := by
  have he (f : Fin 5 ≃ ι) (j : Fin 3) :
      (labeled q u f).internalVelocity t j = u t (f (Fin.castAdd 2 j)) := by fin_cases j <;> rfl
  rw [he,he,reorder_inner]

lemma re_left : (labeled q u (reorder p r)).left = (labeled q u p).left :=
  congrArg (particle q u) (reorder_outer p r 0)

lemma re_right : (labeled q u (reorder p r)).right = (labeled q u p).right :=
  congrArg (particle q u) (reorder_outer p r 1)

lemma re_center : (labeled q u (reorder p r)).cluster (labelMasses M hm (reorder p r)) =
    (labeled q u p).cluster (labelMasses M hm p) := by
  let m := labelMasses M hm p
  let m' := labelMasses M hm (reorder p r)
  apply Motion.mk.injEq _ _ _ _ |>.mpr
  constructor
  · funext s
    change m'.barycenter ((labeled q u (reorder p r)).internal s) =
      m.barycenter ((labeled q u p).internal s)
    apply smul_right_injective Space m'.triple.total_pos.ne'
    dsimp only
    rw [← Masses.internal_moment,show m'.triple.total = m.triple.total from re_mass_total hm p r,
      ← Masses.internal_moment]
    simp only [moment,m',m,re_mass,re_positions]
    exact r.sum_comp (fun j => (labelMasses M hm p).internal j • (labeled q u p).internal s j)
  · funext s
    change m'.barycenter ((labeled q u (reorder p r)).internalVelocity s) =
      m.barycenter ((labeled q u p).internalVelocity s)
    apply smul_right_injective Space m'.triple.total_pos.ne'
    dsimp only
    rw [← Masses.internal_moment,show m'.triple.total = m.triple.total from re_mass_total hm p r,
      ← Masses.internal_moment]
    simp only [moment,m',m,re_mass,re_velocities]
    exact r.sum_comp (fun j => (labelMasses M hm p).internal j • (labeled q u p).internalVelocity s j)

end TruthMines.FiveBody
