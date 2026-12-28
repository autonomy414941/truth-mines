module

public import TruthMines.Results.FiveBody.System

/-!
# Force bounds for separated groups
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma grav_le {d : ℝ} (hd : 0 < d) {x : Space} (h : d ≤ ‖x‖) :
    ‖grav x‖ ≤ 1/d^2 := by rw [grav_norm]; gcongr

lemma source_bound {d m : ℝ} {x : Space} (hm : 0 ≤ m) (hd : 0 < d) (h : d ≤ ‖x‖) :
    ‖m • grav x‖ ≤ m/d^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,← mul_one_div]
  exact mul_le_mul_of_nonneg_left (grav_le hd h) hm

lemma field_bound {ι : Type*} [Fintype ι] {d M : ℝ} {w : ι → ℝ} {Q : ι → Space} {P : Space}
    (hw : ∀ i, 0 < w i) (hM : ∑ i, w i ≤ M) (hd : 0 < d)
    (h : ∀ i, d ≤ ‖Q i - P‖) : ‖field w Q P‖ ≤ M/d^2 := by
  calc
    _ ≤ ∑ i, ‖w i • grav (Q i - P)‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i/d^2 := Finset.sum_le_sum fun i _ => source_bound (hw i).le hd (h i)
    _ ≤ _ := by rw [← Finset.sum_div]; gcongr

lemma PairMass.center_norm (m : PairMass) {x y : Space} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖m.center x y‖ ≤ R := by
  rw [← mul_le_mul_iff_right₀ m.total_pos,← abs_of_pos m.total_pos,
    ← Real.norm_eq_abs,← norm_smul,m.momentum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos m.ha,abs_of_pos m.hb,
    Real.norm_eq_abs,abs_of_pos m.total_pos,total,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx m.ha.le) (mul_le_mul_of_nonneg_left hy m.hb.le)

/-- Distance from a far source to each component, given the center distance. -/
lemma PairMass.source_gap (m : PairMass) {q₁ q₂ P : Space} {d : ℝ}
    (hr : ‖q₂ - q₁‖ ≤ d/2) (hd : d ≤ ‖P - m.center q₁ q₂‖) :
    d/2 ≤ ‖P-q₁‖ ∧ d/2 ≤ ‖P-q₂‖ := by
  have he (z : Space) (hz : ‖z‖ ≤ ‖q₂-q₁‖) :
      d/2 ≤ ‖P - m.center q₁ q₂ + z‖ := by
    have := norm_sub_norm_le (P - m.center q₁ q₂) (P - m.center q₁ q₂ + z)
    rw [sub_add_cancel_left,norm_neg] at this
    linarith
  exact ⟨by simpa only [m.particle_one] using he _ (m.left_norm _),
    by simpa only [m.particle_two] using he _ (m.right_norm _)⟩

namespace System

variable {X : System} {m : Masses} {t d : ℝ}

lemma Newton.bound_binary (h : X.Newton m t) (hd : 0 < d)
    (hr : ‖X.x.q t‖ ≤ d/2) (hgap : ∀ i, d ≤ ‖X.offsets m t i‖) :
    ∃ a, (X.binary m).Accel t a ∧ ‖a‖ ≤ 4*m.total/d^2 := by
  have he (i : Fin 3) := m.pair.source_gap (q₁ := X.first.q t) (q₂ := X.second.q t)
    (P := X.external t i) hr (hgap i)
  refine ⟨_,h.binary_accel,?_⟩
  rw [show 4*m.total/d^2 = m.total/(d/2)^2 by ring]
  exact m.pair.center_norm
    (field_bound m.external_pos m.external_sum (half_pos hd) fun i => (he i).1)
    (field_bound m.external_pos m.external_sum (half_pos hd) fun i => (he i).2)

lemma third_bound (hd : 0 < d) (hr : ‖X.x.q t‖ ≤ d/2)
    (hy : d ≤ ‖(X.y m).q t‖)
    (hl : d ≤ ‖X.left.q t - X.third.q t‖) (hz : d ≤ ‖X.right.q t - X.third.q t‖) :
    ‖X.thirdForce m t‖ ≤ 4*m.total/d^2 := by
  obtain ⟨h₁,h₂⟩ := m.pair.source_gap (q₁ := X.first.q t) (q₂ := X.second.q t)
    (P := X.third.q t) hr hy
  rw [norm_sub_rev] at h₁ h₂
  unfold thirdForce
  have h₃ := source_bound m.outer.ha.le (half_pos hd) ((half_le_self hd.le).trans hl)
  have h₄ := source_bound m.outer.hb.le (half_pos hd) ((half_le_self hd.le).trans hz)
  have h₅ := source_bound m.pair.ha.le (half_pos hd) h₁
  have h₆ := source_bound m.pair.hb.le (half_pos hd) h₂
  have hb := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h₅ h₆) h₃) h₄
  refine hb.trans ?_
  rw [← add_div,← add_div,← add_div,show 4*m.total/d^2 = m.total/(d/2)^2 by ring]
  exact div_le_div_of_nonneg_right (by
    unfold Masses.total PairMass.total; linarith [m.positive]) (by positivity)

end System
end TruthMines.FiveBody
