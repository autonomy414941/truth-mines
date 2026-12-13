import TruthMines.Core.NumberTheory.Vojta.Unbounded.BelyiPolynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.Integral

/-!
# An integral two-fibre cover

A Belyi polynomial marked at the roots of F has precisely one more
distinct point over 0 and 1 together than its degree. Separable F divides
the polynomial of these marked fibres. Clear denominators without
increasing either degree. The two fixed nonzero integers D and B can
absorb all the bad primes for subsequent radical estimates.
-/

open Polynomial TruthMines.Core.NumberTheory
open scoped nonZeroDivisors

noncomputable section

namespace PolynomialPowerFree

/-- Rational separability lets F have arbitrary nonzero content. -/
def Simple (F : ℤ[X]) : Prop := (F.map (algebraMap ℤ ℚ)).Separable

/-- The arithmetic data of a marked Belyi polynomial. -/
structure Pullback (F : ℤ[X]) where
  P : ℤ[X]
  T : ℤ[X]
  D : ℤ
  B : ℤ
  w : ℕ
  d_ne : D ≠ 0
  b_ne : B ≠ 0
  positive : 0 < P.natDegree
  degree : T.natDegree = P.natDegree + 1
  marked : F ∣ T
  support : P * (P - C D) ∣ C B * T ^ w

private lemma integral_multiple (R : ℚ[X]) :
    ∃ (P : ℤ[X]) (d : ℤ), d ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (d : ℚ) * R := by
  obtain ⟨d,hd,h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ R
  refine ⟨_, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, h.trans ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]

private lemma clear_division {U V : ℤ[X]}
    (h : U.map (algebraMap ℤ ℚ) ∣ V.map (algebraMap ℤ ℚ)) :
    ∃ b : ℤ, b ≠ 0 ∧ U ∣ C b * V := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨G,b,hb,hG⟩ := integral_multiple H
  refine ⟨b,hb,G,?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hG, hH, eq_intCast]
  ring

private lemma marked_cover {F : ℚ[X]} (hF : F.Separable) :
    ∃ R E : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧ F ∣ E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree := by
  classical
  let f := algebraMap ℚ (AlgebraicClosure ℚ)
  obtain ⟨R,E,hR,hE,_,hdiv,hmarks⟩ := Vojta.Unbounded.exists_belyi (F.map f).roots.toFinset
  refine ⟨R,E,hR,hE,?_,hdiv⟩
  have hn : E.map f ≠ 0 :=
    ne_zero_of_natDegree_gt (show 0 < (E.map f).natDegree by rw [natDegree_map, hE]; omega)
  rw [← map_dvd_map' f, IsAlgClosed.dvd_iff_roots_le_roots hF.map.ne_zero hn,
    Multiset.le_iff_subset (nodup_roots hF.map)]
  intro x hx
  rw [mem_roots hn, IsRoot, eval_map]
  exact hmarks x (Multiset.mem_toFinset.mpr hx)

theorem Simple.cover {F : ℤ[X]} (hF : Simple F) : Nonempty (Pullback F) := by
  obtain ⟨R,E,hR,hE,⟨H,hH⟩,hdiv⟩ := marked_cover hF
  obtain ⟨P,d,hd,hP⟩ := integral_multiple R
  obtain ⟨G,g,hg,hG⟩ := integral_multiple H
  let T := F * G
  let w := (R * (R - 1)).natDegree
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have ht : T.map (algebraMap ℤ ℚ) = C (g : ℚ) * E := by
    rw [show T = F * G from rfl, Polynomial.map_mul, hH, hG]
    ring
  have hp : (P * (P - C d)).map (algebraMap ℤ ℚ) = C (d : ℚ) ^ 2 * (R * (R - 1)) := by
    rw [Polynomial.map_mul, Polynomial.map_sub, hP, map_C, eq_intCast]
    ring
  have hdvd : (P * (P - C d)).map (algebraMap ℤ ℚ) ∣ (T ^ w).map (algebraMap ℤ ℚ) := by
    rw [hp, Polynomial.map_pow, ht, mul_pow]
    exact mul_dvd_mul ((((isUnit_iff_ne_zero.mpr hd').map C).pow 2).dvd) hdiv
  obtain ⟨b,hb,hs⟩ := clear_division hdvd
  have hinj := FaithfulSMul.algebraMap_injective ℤ ℚ
  have he : P.natDegree = R.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hd']
  refine ⟨⟨P,T,d,b,w,hd,hb,he.symm ▸ hR,?_,dvd_mul_right ..,hs⟩⟩
  rw [← natDegree_map_eq_of_injective hinj T, ht, natDegree_C_mul hg', hE, he]

end PolynomialPowerFree
