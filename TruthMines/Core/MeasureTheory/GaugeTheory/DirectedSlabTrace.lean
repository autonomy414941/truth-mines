module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlabBudget

/-!
# Trace powers after a rank-one shear

The assumptions on the complementary operator are bounds on the
unperturbed power traces and the operator norm. The trace change for
the shear is proved by summing the diagonals of rank-one terms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlab

open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bound on an absolutely summable power diagonal. -/
def Moment (b : HilbertBasis ι ℝ E) (D : E →L[ℝ] E) (n : ℕ) (L : ℝ) : Prop :=
  ∃ t : ℝ, HasSum (fun i => ⟪b i, (D^n) (b i)⟫_ℝ) t ∧ |t| ≤ L^n

theorem sum_rank (b : HilbertBasis ι ℝ E) (l : E →L[ℝ] ℝ) (x : E) :
    HasSum (fun i => ⟪b i, l (b i) • x⟫_ℝ) (l x) := by
  simpa only [real_inner_smul_right, map_smul, smul_eq_mul, b.repr_apply_apply, mul_comm]
    using (b.hasSum_repr x).mapL l

namespace Block

variable (K : Block E)

theorem rest_norm (x : E) : ‖K.rest x‖ ≤ ‖K.D‖ + ‖K.u‖*‖x‖ := by
  apply (norm_sub_le _ _).trans
  rw [ContinuousLinearMap.norm_smulRight_apply]

private theorem apply_power {L : ℝ} (h : ‖K.D‖ ≤ L) (n : ℕ) (x : E) :
    ‖(K.D^n) x‖ ≤ L^n * ‖x‖ := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc]
    exact (K.D.le_opNorm _).trans (mul_le_mul h ih (norm_nonneg _) ((norm_nonneg _).trans h))

theorem trace_change (b : HilbertBasis ι ℝ E) (x : E) {L : ℝ}
    (h : ‖K.D‖ ≤ L) (F : E →L[ℝ] E) (n : ℕ) :
    ∃ t : ℝ, HasSum (fun i => ⟪b i, F (((K.rest x)^n) (b i))⟫_ℝ -
        ⟪b i, F ((K.D^n) (b i))⟫_ℝ) t ∧
      |t| ≤ ‖F‖ * ((L+‖K.u‖*‖x‖)^n-L^n) := by
  have hL := (norm_nonneg _).trans h
  let M := L + ‖K.u‖*‖x‖
  have hm : L ≤ M := le_add_of_nonneg_right (by positivity)
  have hB : ‖K.rest x‖ ≤ M := (K.rest_norm x).trans (add_le_add h le_rfl)
  induction n generalizing F with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,ht'⟩ := ih (F.comp (K.rest x))
    let w := K.u.comp (K.D^n)
    refine ⟨t - w (F x), ?_, ?_⟩
    · have hn := ht.sub (sum_rank b w (F x))
      refine hn.congr_fun (fun i => ?_)
      rw [pow_succ', pow_succ']
      change ⟪b i, F (K.rest x (((K.rest x)^n) (b i)))⟫_ℝ -
        ⟪b i, F (K.D ((K.D^n) (b i)))⟫_ℝ = _
      simp only [w, ContinuousLinearMap.comp_apply, rest_apply, map_sub,
        map_smul, inner_sub_right]
      ring
    · have hw : |w (F x)| ≤ ‖K.u‖ * (L^n * (‖F‖ * ‖x‖)) := by
        rw [← Real.norm_eq_abs]
        exact (K.u.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((K.apply_power h n _).trans
            (mul_le_mul_of_nonneg_left (F.le_opNorm _) (by positivity))) (norm_nonneg _))
      have H : ‖F.comp (K.rest x)‖ ≤ ‖F‖ * M :=
        (F.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
      have H' := ht'.trans (mul_le_mul_of_nonneg_right H
        (sub_nonneg.mpr (pow_le_pow_left₀ hL hm n)))
      refine (abs_sub _ _).trans ((add_le_add H' hw).trans ?_)
      dsimp only [M]
      rw [pow_succ, pow_succ]
      exact le_of_eq (by ring)

theorem moment_rest {b : HilbertBasis ι ℝ E} {n : ℕ} {L : ℝ}
    (x : E) (h : ‖K.D‖ ≤ L) (hm : Moment b K.D n L) :
    Moment b (K.rest x) n (L + ‖K.u‖*‖x‖) := by
  obtain ⟨s,hs,hs'⟩ := hm
  obtain ⟨t,ht,ht'⟩ := K.trace_change b x h (ContinuousLinearMap.id ℝ E) n
  refine ⟨t+s, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.id_apply, Pi.add_apply, sub_add_cancel] using ht.add hs
  · have hL := (norm_nonneg _).trans h
    have hz := sub_nonneg.mpr
      (pow_le_pow_left₀ hL (le_add_of_nonneg_right (mul_nonneg (norm_nonneg K.u) (norm_nonneg x))) n)
    have h₀ := ht'.trans (mul_le_of_le_one_left hz ContinuousLinearMap.norm_id_le)
    exact (abs_add_le _ _).trans (by linarith only [h₀,hs'])

end Block

end TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlab
