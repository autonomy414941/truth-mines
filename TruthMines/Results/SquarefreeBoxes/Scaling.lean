module

public import TruthMines.Results.SquarefreeBoxes.Average

/-! # A summable majorant on either side of the square root -/

@[expose] public section

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] {F : MvPolynomial α ℤ} {δ : ℝ}

def majorant (F : MvPolynomial α ℤ) (δ : ℝ) (m : ℕ) :=
  (degree F + (boundary (Fintype.card α) + 1) * localWeight F m) * (m : ℝ)^(-(1+δ))

lemma majorant_nonneg (F : MvPolynomial α ℤ) (δ : ℝ) (m : ℕ) : 0 ≤ majorant F δ m := by
  have := localWeight_nonneg F m
  unfold majorant boundary
  positivity

lemma majorant_summable [Nonempty α]
    (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (hd : 0 < δ) :
    Summable (majorant F δ) := by
  have hs : Summable (fun m : ℕ => (m : ℝ)^(-(1+δ))) := summable_nat_rpow.mpr (by linarith)
  have hw := TruthMines.Core.NumberTheory.PowerFree.summable_of_prefix _ (localWeight_nonneg F) hd
    (prefix_local hF (half_pos hd))
  refine ((hs.mul_left (degree F : ℝ)).add (hw.mul_left (boundary (Fintype.card α)+1))).congr ?_
  intro m
  unfold majorant
  ring

private lemma below {m b : ℝ} (hm : 0 < m) (hl : m ≤ b) (hd : 0 < δ) :
    1 ≤ b * (b^δ * m^(-(1+δ))) := by
  rw [← mul_assoc, show b*b^δ = b^(1+δ) by
    rw [rpow_add (hm.trans_le hl), rpow_one], rpow_neg hm.le, ← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr (rpow_le_rpow hm.le hl (by positivity))

private lemma above {m b : ℝ} (hb : 0 < b) (hl : b ≤ m) (hd : δ ≤ 1) :
    b ≤ b^δ * (m^2 * m^(-(1+δ))) := by
  have hm := hb.trans_le hl
  rw [← rpow_two, ← rpow_add hm, show 2 + -(1+δ) = 1-δ by ring]
  calc
    b = b^δ * b^(1-δ) := by rw [← rpow_add hb, add_sub_cancel, rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow hb.le hl (by linarith)) (by positivity)

theorem scale [Nonempty α] (hF : MvPolynomial.map (Int.castRingHom ℚ) F ≠ 0)
    {N m : ℕ} (hm : Squarefree m) (hd : 0 < δ) (hd' : δ ≤ 1) {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ N) (he : b^2 = N) :
    b * discrepancy F N m ≤ (N : ℝ)^Fintype.card α * b^δ * majorant F δ m +
      min (m : ℝ) (N : ℝ) * actual F N m := by
  have hu := Nat.pos_of_ne_zero hm.ne_zero
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hu
  have hf := frequency_nonneg F m
  have ha := actual_nonneg F N m
  let V := (N : ℝ)^Fintype.card α
  have hv : 0 ≤ V := by unfold V; positivity
  let D := boundary (Fintype.card α)
  have hD : 0 ≤ D := by unfold D boundary; positivity
  rw [majorant, localWeight, ite_eq_left hm]
  rcases le_total (m : ℝ) b with hl | hl
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hmn : m^2 ≤ N := by
      have hh := (pow_le_pow_left₀ hp.le hl 2).trans_eq he
      exact_mod_cast hh
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc, ← sq, he]
    apply (small_error hF hu hmn).trans
    have hh := mul_le_mul_of_nonneg_left (below hp hl hd)
      (by positivity : 0 ≤ V * (degree F + D * ((m : ℝ)^2 * frequency F m)))
    have hh' : 0 ≤ b * V * b^δ * (m : ℝ)^2 * frequency F m * (m : ℝ)^(-(1+δ)) := by positivity
    dsimp only [V,D] at hh hh'
    linarith only [hh,hh']
  · have hh : discrepancy F N m ≤ V * frequency F m + actual F N m := by
      unfold discrepancy
      have := mul_nonneg hv hf
      unfold V at this ⊢
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    apply (mul_le_mul_of_nonneg_left hh hb.le).trans
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (le_min hl hb') ha)
    have ht := mul_le_mul_of_nonneg_right (above hb hl hd') (mul_nonneg hv hf)
    have ht' : 0 ≤ V * b^δ * (degree F + D * ((m : ℝ)^2 * frequency F m)) *
        (m : ℝ)^(-(1+δ)) := by positivity
    dsimp only [V,D] at ht ht' ⊢
    linarith only [ht,ht']

end SquarefreeBoxes
