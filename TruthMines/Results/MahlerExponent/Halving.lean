module

public import TruthMines.Results.MahlerExponent.Separable
public import TruthMines.Results.MahlerExponent.SquarePart

/-!
# A recursion that includes arbitrary multiplicities
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter TruthMines.Results.MahlerCount


open Real

variable {T : ℝ} {D : ℕ}

theorem one_le_measure {p : Polynomial ℤ} (hp : p ≠ 0) : 1 ≤ (overC p).mahlerMeasure := by
  apply Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
  rw [overC_lead, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp)

theorem split_upTo (D : ℕ) (T : ℝ) :
    upTo D T ⊆ (fun ab : Polynomial ℤ × Polynomial ℤ => ab.1 * ab.2^2) ''
      (simple D T ×ˢ upTo (D/2) T) := by
  rintro p ⟨hp,hd,hm⟩
  obtain ⟨a,b,rfl,hs⟩ := square_factor hp
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  rw [Polynomial.natDegree_mul ha hb, Polynomial.natDegree_pow] at hd
  rw [Polynomial.map_mul, sq, Polynomial.map_mul, Polynomial.mahlerMeasure_mul,
    Polynomial.mahlerMeasure_mul] at hm
  have hma := one_le_measure ha
  have hmb := one_le_measure hb'
  have ha' := (le_mul_of_one_le_right (zero_le_one.trans hma)
    (one_le_mul_of_one_le_of_one_le hmb hmb)).trans hm
  have hb'' := (le_mul_of_one_le_left (zero_le_one.trans hmb) hmb).trans
    ((le_mul_of_one_le_left (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hmb hmb))
      hma).trans hm)
  exact ⟨(a,b),⟨⟨⟨ha, by dsimp; omega, ha'⟩,hs⟩,⟨hb', by dsimp; omega,hb''⟩⟩,rfl⟩

theorem halve_allowance (hT : 1 ≤ T) (hD : 0 < D) :
    √(allowance T (D/2)) ≤ (9/10) * √(allowance T D) := by
  have hh : ((D/2:ℕ):ℝ) * 2 ≤ D := by exact_mod_cast Nat.div_mul_le_self D 2
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have he : (((D/2:ℕ):ℝ)+1) ≤ (9/10:ℝ)^2 * (D+1) := by linarith
  have hl := log_nonneg (by linarith : 1 ≤ ((D/2:ℕ):ℝ)+2)
  have ht := log_nonneg hT
  rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (zero_le_one.trans (allowance_one hT D))]
  unfold allowance
  rw [← mul_assoc ((9/10:ℝ)^2), mul_left_comm ((9/10:ℝ)^2)]
  have hh' : ((D/2:ℕ):ℝ)+2 ≤ D+2 := by linarith
  gcongr

theorem degree_zero_simple (T : ℝ) : upTo 0 T = simple 0 T := by
  ext p
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  have hn := (Polynomial.map_eq_zero_iff (f := Int.castRingHom ℂ)
    (p := p) Int.cast_injective).not.mpr h.1
  change overC p ≠ 0 at hn
  have he := Polynomial.eq_C_of_natDegree_eq_zero
    ((overC_degree p).trans (Nat.eq_zero_of_le_zero h.2.1))
  rw [he, Polynomial.separable_C, ← Polynomial.isUnit_C, ← he]
  exact Polynomial.isUnit_iff_degree_eq_zero.mpr
    ((Polynomial.degree_eq_natDegree hn).trans (by rw [overC_degree, Nat.eq_zero_of_le_zero h.2.1]; rfl))

end TruthMines.Results.MahlerExponent
