module

public import TruthMines.Results.FiveBody.Splitting
public import TruthMines.Results.FiveBody.LocalError

/-!
# Propagating the error through one symplectic Euler step
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x u : ℝ → E} {F : E → E} {a h T A r ε : ℝ}

/-- Uniform estimates on one exact regular segment. The force is required
to obey a linear variation bound only relative to the points of this path. -/
structure Segment (F : E → E) (x u : ℝ → E) (T A r : ℝ) : Prop where
  large : 1 ≤ A
  radius : 0 < r
  position : ∀ t ∈ Icc 0 T, HasDerivAt x (u t) t
  velocity : ∀ t ∈ Icc 0 T, HasDerivAt u (F (x t)) t
  speed : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ A
  force : ∀ t ∈ Icc 0 T, ‖F (x t)‖ ≤ A
  variation : ∀ t ∈ Icc 0 T, ∀ y, ‖y - x t‖ ≤ r → ‖F y - F (x t)‖ ≤ A*‖y-x t‖

lemma nearby_step (hh : 0 ≤ h) (p q v w y : E) :
    ‖h • p + v - y‖ ≤ h*‖p-q‖ + ‖v-w‖ + ‖h • q + w - y‖ := by
  rw [show h • p + v - y = (h • (p-q) + (v-w)) + (h • q + w - y) by module]
  apply (norm_add_le _ _).trans
  apply add_le_add_left
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh] using norm_add_le (h • (p-q)) (v-w)

def nextError (A h ε : ℝ) := (1+2*A*h)*ε + 2*A^2*h^2

lemma Segment.step_bound (hs : Segment F x u T A r)
    (ha : 0 ≤ a) (hat : a+h ≤ T) (hh : 0 ≤ h) (hh' : h ≤ 1) (hr : A*h ≤ r)
    (he : nextError A h ε ≤ r) {z : E × E}
    (hz : ‖z.1-x a‖ ≤ ε ∧ ‖z.2-u a‖ ≤ ε) :
    ‖(step F h z).1-x (a+h)‖ ≤ nextError A h ε ∧
    ‖(step F h z).2-u (a+h)‖ ≤ nextError A h ε := by
  have hA := hs.large
  have hA' : 0 ≤ A := le_trans zero_le_one hA
  have hε := (norm_nonneg _).trans hz.1
  have hsub : Icc a (a+h) ⊆ Icc 0 T := Icc_subset_Icc ha hat
  have hx t ht := hs.position t (hsub ht)
  have hu t ht := hs.velocity t (hsub ht)
  have hl := hs.variation (a+h) ⟨add_nonneg ha hh,hat⟩
  have hd := drift_remainder hA' hh hx hu fun t ht => hs.force t (hsub ht)
  have hk := kick_remainder hA' hh hr hx hu (fun t ht => hs.speed t (hsub ht)) hl
  let y := (drift h z).1
  have hy : ‖y-x (a+h)‖ ≤ h*ε + ε + A*h^2 := by
    refine (nearby_step hh z.2 (u a) z.1 (x a) _).trans ?_
    gcongr
    · exact hz.2
    · exact hz.1
  have hq : ‖y-x (a+h)‖ ≤ nextError A h ε := by
    refine hy.trans ?_
    unfold nextError
    have hu' : A ≤ 2*A^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hu' (sq_nonneg h),
      mul_le_mul_of_nonneg_right (show 1 ≤ 2*A by linarith) (mul_nonneg hh hε)]
  refine ⟨hq,?_⟩
  have hf := (hl y (hq.trans he)).trans (mul_le_mul_of_nonneg_left hy hA')
  refine (nearby_step hh (F y) (F (x (a+h))) z.2 (u a) _).trans ?_
  calc
    _ ≤ h * (A * (h*ε + ε + A*h^2)) + ε + A^2*h^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf hh) hz.2) hk
    _ ≤ nextError A h ε := by
      unfold nextError
      nlinarith only [mul_le_mul_of_nonneg_right hh' (show 0 ≤ A*h*ε by positivity),
        mul_le_mul_of_nonneg_right hh' (show 0 ≤ A^2*h^2 by positivity)]

end Splitting
end TruthMines.FiveBody
