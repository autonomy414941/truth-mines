module

public import TruthMines.Results.SquarefreeBoxes.Comparison
public import TruthMines.Core.NumberTheory.PowerFree.PeriodicCRT

/-!
# An average estimate for local root frequencies

At side length M² every square modulus up to M² has a complete period
inside the cube. We use the weighted bound on nonzero values and pay for
the zeros only once after normalization.
-/

@[expose] public section

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] {F : MvPolynomial α ℤ} {M : ℕ}

lemma weighted_raw (hF : MvPolynomial.map (Int.castRingHom ℚ) F ≠ 0)
    (hM : 0 < M) {s : Finset ℕ} (hs : s ⊆ Icc 1 M) :
    ∑ m ∈ s, (m : ℝ) * raw F (m^2) (M^2) ≤
      (∑ m ∈ s, min (m : ℝ) ((M^2 : ℕ) : ℝ) * actual F (M^2) m) +
        degree F * ((M^2 : ℕ) : ℝ)^Fintype.card α := by
  let V := ((M^2 : ℕ) : ℝ)^Fintype.card α
  let T := degree F * V / ((M^2 : ℕ) : ℝ)
  have ht : 0 ≤ T := by unfold T V; positivity
  have hn := pow_pos hM 2
  have hc : #s ≤ M := (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  calc
    _ ≤ ∑ m ∈ s, (min (m : ℝ) ((M^2 : ℕ) : ℝ) * actual F (M^2) m + M * T) := by
      apply sum_le_sum
      intro m hm
      have hl := (mem_Icc.mp (hs hm)).2
      have hr : (m : ℝ) ≤ M := by exact_mod_cast hl
      rw [min_eq_left (show (m : ℝ) ≤ ((M^2 : ℕ) : ℝ) by
        exact_mod_cast hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) M))]
      have h : raw F (m^2) (M^2) - actual F (M^2) m ≤ T := by
        rw [show T = _ from rfl, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
        apply le_trans _ (zero_error hF hn m)
        exact mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans_eq (abs_sub_comm ..))
          (Nat.cast_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m),
        mul_le_mul_of_nonneg_right hr ht]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      apply add_le_add le_rfl
      calc
        _ ≤ (M : ℝ) * (M * T) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = _ := by
          unfold T V
          rw [← mul_assoc, ← sq, ← Nat.cast_pow, mul_div_cancel₀ _ (by positivity)]

def localWeight (F : MvPolynomial α ℤ) (m : ℕ) : ℝ :=
  if Squarefree m then (m : ℝ)^2 * frequency F m else 0

lemma localWeight_nonneg (F : MvPolynomial α ℤ) (m : ℕ) : 0 ≤ localWeight F m := by
  have := frequency_nonneg F m
  unfold localWeight; split <;> positivity

theorem prefix_local [Nonempty α] (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F))
    {ε : ℝ} (he : 0 < ε) : TruthMines.Core.NumberTheory.PowerFree.Prefix (localWeight F) ε := by
  obtain ⟨C,hC,h⟩ := weighted hF (half_pos he)
  let d := Fintype.card α
  refine ⟨2^d * (C + degree F), by positivity, ?_⟩
  intro M hM s hs
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hmp := zero_lt_one.trans_le hm
  let t := s.filter Squarefree
  let V := ((M^2 : ℕ) : ℝ)^d
  have hv : 0 < V := by unfold V; positivity
  have ht : t ⊆ Icc 1 M := (filter_subset _ _).trans hs
  have hh := (weighted_raw hF.ne_zero hM ht).trans (add_le_add
    (h (M^2) (pow_pos hM 2) t (fun _ hx => (mem_filter.mp hx).2)) le_rfl)
  have hr : ((M^2 : ℕ) : ℝ)^(ε/2) = (M : ℝ)^ε := by
    rw [Nat.cast_pow, ← rpow_natCast_mul hmp.le]
    norm_num
    ring_nf
  rw [hr] at hh
  unfold localWeight
  rw [← sum_filter]
  apply le_of_mul_le_mul_left _ hv
  calc
    _ ≤ 2^d * M * (∑ m ∈ t, (m : ℝ) * raw F (m^2) (M^2)) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro m hmt
      obtain ⟨hl,hu⟩ := mem_Icc.mp (ht hmt)
      have hr := relative F hl (Nat.pow_le_pow_left hu 2)
      have hn : 0 ≤ raw F (m^2) (M^2) := Nat.cast_nonneg _
      calc
        _ = (m : ℝ)^2 * (V * frequency F m) := by ring
        _ ≤ ((M : ℝ)*m) * (2^d * raw F (m^2) (M^2)) := by
          exact mul_le_mul (by rw [sq]; gcongr) hr (mul_nonneg hv.le (frequency_nonneg ..))
            (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2^d * (M : ℝ))).trans
      rw [rpow_add hmp, rpow_one]
      have h₁ := one_le_rpow hm he.le
      change 2^d * M * (C * V * (M : ℝ)^ε + degree F * V) ≤ _
      linarith only [mul_le_mul_of_nonneg_left h₁
        (by positivity : 0 ≤ 2^d * M * degree F * V)]

end SquarefreeBoxes
