import TruthMines.CubicSurfaces.Smooth

/-! # Normalizing projective coordinates at one place -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
noncomputable section
namespace CubicSurfaces

lemma log_int_le {X K : ℕ} (v : Place ℚ) (z : ℤ)
    (hz : z ≠ 0) (h : z.natAbs ≤ X^K) : log (v.abv z) ≤ arch v (K*log X) := by
  cases v with
  | inf w =>
    rw [arch_eq (by simp [Place.IsInf]),AbcCounting.at_infinity, Rat.cast_intCast,
      ← Int.cast_abs, ← Nat.cast_natAbs, ← Real.log_pow,← Nat.cast_pow]
    exact log_le_log (by exact_mod_cast Int.natAbs_pos.mpr hz) (by exact_mod_cast h)
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf])]
    exact log_nonpos (w.abv.nonneg _) (SquarefreeBoxes.int_le w _)

lemma normalize {X K : ℕ} (v : Place ℚ) {x : Point}
    (h : Small (X^K) x) (hw : x 3 ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ log (v.abv (x 3)) - arch v (K*log X) ≤ log (v.abv t) ∧
      UnitBox v (fun j => t * frame x ℚ j) ∧ ∃ i, v.abv (t * frame x ℚ i) = 1 := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => v.abv (x j)) univ_nonempty
  have hw' : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  have hi' : 0 < v.abv (x i) := (v.abv.pos hw').trans_le (hi 3 (mem_univ _))
  have hi0 : (x i : ℚ) ≠ 0 := fun hh => hi'.ne' (by rw [hh,map_zero])
  have he (j) : (x 3 : ℚ) / x i * frame x ℚ j = x j / (x i : ℚ) := by
    unfold frame
    field_simp
  refine ⟨_,div_ne_zero hw' hi0,?_,?_,i,?_⟩
  · rw [map_div₀,log_div (v.abv.pos hw').ne' hi'.ne']
    exact sub_le_sub_left (log_int_le v _ (by exact_mod_cast hi0) (h i)) _
  · intro j
    dsimp only
    rw [he,map_div₀]
    exact (div_le_one hi').mpr (hi j (mem_univ _))
  · rw [he,div_self hi0,map_one]

end CubicSurfaces
