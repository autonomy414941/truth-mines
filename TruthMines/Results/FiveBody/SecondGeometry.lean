module

public import TruthMines.Results.FiveBody.DirectCap

/-!
# A third particle in either of the remaining two groups
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

open TruthMines.FiveBody.System

lemma two_proximity {m : Masses} {X : System} (hd : 0 ≤ D) (hx : ‖X.out.q t‖ ≤ D)
    {z : Space} (hz : z = X.third.q t ∨ z = X.left.q t ∨ z = X.right.q t)
    (hy : ‖z-(X.binary m).q t‖ ≤ D) :
    ∃ e : Arrangement, ‖(doubleOuter X m e t).2.1.1‖ ≤ 2*D := by
  rcases hz with rfl|hz
  · exact ⟨Equiv.refl _,hy.trans (by linarith)⟩
  let c := m.outer.center (X.left.q t) (X.right.q t)
  have he := pair_dist m.outer (X.left.q t) (X.right.q t)
  have hh : ‖c-z‖ ≤ D := by
    rw [norm_sub_rev]
    rcases hz with rfl|rfl
    · exact he.1.trans hx
    · exact he.2.trans hx
  refine ⟨Equiv.swap 1 2,?_⟩
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub c z ((X.binary m).q t)).trans (add_le_add hh hy)

lemma other_speed {m : Masses} {X : System} (hv : 0 < v) (hf : 2*U ≤ F)
    (hμ : m.outer.μ⁻¹ ≤ F)
    (hx : ‖(X.binary m).u t‖ ≤ U*v) (hy : ‖X.third.u t‖ ≤ U*v)
    (hz : ‖m.outer.center (X.left.u t) (X.right.u t)‖ ≤ U*v)
    {z : Space} (ha : z = X.third.u t ∨ z = X.left.u t ∨ z = X.right.u t) :
    ‖z-(X.binary m).u t‖ ≤ F*v*(1+‖secondMomentum X m t‖/v) := by
  let c := m.outer.center (X.left.u t) (X.right.u t)
  let P := ‖secondMomentum X m t‖
  have hp := m.outer.μ_pos
  have he : ‖X.right.u t-X.left.u t‖ ≤ F*P := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hμ (show 0 ≤ P from norm_nonneg _))
    change _ ≤ m.outer.μ⁻¹ * ‖m.outer.μ • (X.right.u t-X.left.u t)‖
    rw [norm_smul,Real.norm_of_nonneg hp.le,inv_mul_cancel_left₀ hp.ne']
  have hh : ‖z‖ ≤ F*P + U*v := by
    rcases ha with rfl|ha
    · exact hy.trans (le_add_of_nonneg_left ((norm_nonneg _).trans he))
    have hb := pair_dist m.outer (X.left.u t) (X.right.u t)
    refine (norm_le_norm_sub_add z c).trans (add_le_add ?_ hz)
    rcases ha with rfl|rfl
    · exact hb.1.trans he
    · exact hb.2.trans he
  refine (norm_sub_le_of_le hh hx).trans ?_
  rw [show F*v*(1+‖secondMomentum X m t‖/v) = F*v + F*P by unfold P; field_simp]
  linarith only [mul_le_mul_of_nonneg_right hf hv.le]

omit [Fintype ι] in
lemma remaining (p : Fin 5 ≃ ι) (hi : p 0 ≠ i) (hj : p 1 ≠ i) (x : Config ι) :
    x i = x (p 2) ∨ x i = x (p 3) ∨ x i = x (p 4) := by
  obtain ⟨a,rfl⟩ := p.surjective i
  fin_cases a
  · contradiction
  · contradiction
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end TruthMines.FiveBody
