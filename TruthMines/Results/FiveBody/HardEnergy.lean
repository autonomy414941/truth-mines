module

public import TruthMines.Results.FiveBody.TraceBounds

/-!
# Stability of hard binding under bounded tides

For the uncorrected binary energy the derivative costs one power of
the binary relative velocity. In the bound regime the product of this
velocity with separation is small even near a binary collision.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PairMass
variable (m : PairMass)

lemma bound_orbit {x z : Space} (hn : x ≠ 0) (he : m.energy x z ≤ 0) :
    ‖x‖ * ‖z‖^2 ≤ 2*m.total := by
  have hx := norm_pos_iff.mpr hn
  rw [energy,newton,mul_neg,← mul_div_assoc,mul_one,← sub_eq_add_neg,sub_nonpos] at he
  rw [le_div_iff₀ hx] at he
  apply le_of_mul_le_mul_left _ m.μ_pos
  linarith only [he,m.reduced]

lemma bound_spin {x z : Space} (hn : x ≠ 0) (he : m.energy x z ≤ 0)
    (hr : ‖x‖ ≤ 1) : ‖x‖ * ‖z‖ ≤ 1 + 2*m.total := by
  have hm := m.total_pos
  apply le_of_sq_le_sq _ (by positivity)
  have h := mul_le_mul hr (m.bound_orbit hn he) (by positivity) (by norm_num)
  nlinarith only [h,hm,sq_nonneg m.total]

lemma external_bound {ι : Type*} [Fintype ι] {w : ι → ℝ} {M d : ℝ} {x : Space}
    {y : ι → Space} (hw : ∀ i, 0 < w i) (hM : ∑ i, w i ≤ M)
    (hd : 0 < d) (hr : ‖x‖ ≤ d/2) (hy : ∀ i, d ≤ ‖y i‖) :
    ‖m.externalForce w x y‖ ≤ M * (44*‖x‖/d^3) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hw i)]
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  have hh := hy i
  exact (m.perturbation_bound (norm_pos_iff.mp (hd.trans_le hh))
    (hr.trans (by gcongr))).trans (by gcongr)

end PairMass

namespace System

def energyRate (m : Masses) (d : ℝ) :=
  m.pair.μ * m.total * (44/d^3) * (1+2*m.pair.total)

variable {X : System} {m : Masses} {d D δ t : ℝ}

lemma Newton.energy_deriv (h : X.Newton m t) (hn : X.x.q t ≠ 0) :
    HasDerivAt (X.energy m) (m.pair.μ *
      ⟪m.pair.externalForce m.external (X.x.q t) (X.offsets m t),X.x.u t⟫) t :=
  m.pair.energy_deriv h.inner h.inner_accel hn

lemma Apart.energy_rate (h : X.Apart m D δ t) (hn : X.Newton m t)
    (hx : X.x.q t ≠ 0) (hd : 0 < d) (hD : d ≤ D) (hr : ‖X.x.q t‖ ≤ d/2)
    (hr' : ‖X.x.q t‖ ≤ 1) (hy : d ≤ ‖(X.y m).q t‖) (he : X.energy m t ≤ 0) :
    ∃ e, HasDerivAt (X.energy m) e t ∧ ‖e‖ ≤ energyRate m d := by
  refine ⟨_,hn.energy_deriv hx,?_⟩
  have hf := m.pair.external_bound m.external_pos m.external_sum hd hr (h.offsets hD hy)
  have hu := m.pair.bound_spin hx he hr'
  have h₁ := m.pair.μ_pos
  have h₂ := m.total_pos
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos h₁]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) _ _) h₁.le).trans ?_
  calc
    _ ≤ m.pair.μ * (m.total * (44*‖X.x.q t‖/d^3) * ‖X.x.u t‖) := by gcongr
    _ = m.pair.μ * m.total * (44/d^3) * (‖X.x.q t‖ * ‖X.x.u t‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

end System
end TruthMines.FiveBody
