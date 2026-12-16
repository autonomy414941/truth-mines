module

public import TruthMines.UniformCantor.Convolution
public import Mathlib.Analysis.Complex.Basic

/-!
# Uniform bounded length in Cantor’s rationality theorem
-/

@[expose] public noncomputable section

namespace TruthMines.UniformCantor

open scoped Classical
open Finset

open PowerSeries

/-- At the first nonzero coefficient the product is still a nonzero integer. -/
private theorem exact_zero {F : PowerSeries ℤ} {H : PowerSeries ℝ} (h : constantCoeff H = 1)
    (hs : ∀ n, |coeff n (castSeries F * H)| < 1) : F = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := hs n
    rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (castSeries F) * coeff j H),sum_range_succ,
      sum_eq_zero (fun k hk => by
        rw [castSeries,coeff_map,ih k (mem_range.mp hk),map_zero,zero_mul]),
      zero_add,Nat.sub_self,coeff_zero_eq_constantCoeff,h,mul_one,castSeries,
      coeff_map,Int.coe_castRingHom] at he
    change |((coeff n F:ℤ):ℝ)| < 1 at he
    by_contra hn
    exact he.not_ge (by exact_mod_cast Int.one_le_abs hn)

private theorem real_uniform (B : ℝ) :
    ∃ K : ℕ, ∀ (F : PowerSeries ℤ) (G H : PowerSeries ℝ), constantCoeff H = 1 →
      castSeries F * H = G → Bounded (joint G H) B →
      ∃ U V : Polynomial ℤ, V ≠ 0 ∧ length U + length V ≤ K ∧
        (U : PowerSeries ℤ) = ↑V * F := by
  obtain ⟨K,hK⟩ := approximate B
  refine ⟨K,?_⟩
  intro F G H h he hb
  obtain ⟨U,V,hn,hv,hs⟩ := hK G H hb
  have eq : (U : PowerSeries ℤ) = ↑V * F := by
    apply sub_eq_zero.mp
    apply exact_zero h
    rw [map_sub,map_mul castSeries,sub_mul,mul_assoc,he]
    exact hs
  refine ⟨U,V,?_,hv,eq⟩
  intro h0
  rw [h0,Polynomial.coe_zero,zero_mul] at eq
  exact hn.elim (fun h => h (Polynomial.coe_injective ℤ (by simpa using eq))) (fun h => h h0)

private def part (G : PowerSeries ℂ) : PowerSeries ℝ := mk fun i => (coeff i G).re

private theorem part_mul (F : PowerSeries ℤ) (H : PowerSeries ℂ) :
    castSeries F * part H = part (PowerSeries.map (Int.castRingHom ℂ) F * H) := by
  ext n
  simp [part,castSeries,coeff_mul,coeff_map,Complex.re_sum,Complex.mul_re]

private theorem part_bound {G H : PowerSeries ℂ} {B : ℝ}
    (hb : ∀ N, ∑ i ∈ range N, (‖coeff i G‖^2 + ‖coeff i H‖^2) ≤ B) :
    Bounded (joint (part G) (part H)) B := by
  intro s
  have hs : s ⊆ range (s.sup id + 1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by unfold joint; positivity))
    (le_trans ?_ (hb (s.sup id + 1)))
  refine sum_le_sum fun i _ => ?_
  rw [joint,add_comm,part,part,coeff_mk,coeff_mk]
  apply add_le_add <;> rw [← sq_abs] <;>
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- **Uniform form of Cantor's bounded characteristic theorem.**
An integral power series written as a quotient of two complex series of
bounded square norm, with denominator normalized at zero, is a quotient
of integer polynomials of uniformly bounded total coefficient length.
The degrees and common factors of U and V are unrestricted. -/
theorem uniform_cantor (B : ℝ) :
    ∃ K : ℕ, ∀ (F : PowerSeries ℤ) (G H : PowerSeries ℂ), constantCoeff H = 1 →
      PowerSeries.map (Int.castRingHom ℂ) F * H = G →
      (∀ N, ∑ i ∈ range N, (‖coeff i G‖^2 + ‖coeff i H‖^2) ≤ B) →
      ∃ U V : Polynomial ℤ, V ≠ 0 ∧ length U + length V ≤ K ∧
        (U : PowerSeries ℤ) = ↑V * F := by
  obtain ⟨K,hK⟩ := real_uniform B
  refine ⟨K,fun F G H h he hb => hK F (part G) (part H) ?_ ?_ (part_bound hb)⟩
  · rw [← coeff_zero_eq_constantCoeff,part,coeff_mk,coeff_zero_eq_constantCoeff,h,Complex.one_re]
  · rw [part_mul,he]

end TruthMines.UniformCantor
