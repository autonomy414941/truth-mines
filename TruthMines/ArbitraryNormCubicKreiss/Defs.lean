import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TruthMines.ArbitraryNormQuadraticKreiss.Defs

/-!
# Definitions and Divided Differences for Cubic Kreiss Power Bounds

Core definitions and algebraic identities for operators annihilated by a nonzero polynomial of
degree at most `3` (`IsAnnihilatedByCubic`) and second-order divided differences `dividedDiff3`
(`[a, b, c; X^k]`).
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open TruthMines.QuadraticKreissPowerBounds
open TruthMines.ArbitraryNormQuadraticKreiss

namespace TruthMines.ArbitraryNormCubicKreiss

section CubicAnnihilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An operator `A : E →L[ℂ] E` is annihilated by a nonzero complex polynomial of degree at most
`3`. Every operator on a complex normed space of dimension at most `3` satisfies this condition
via its characteristic polynomial. -/
def IsAnnihilatedByCubic (A : E →L[ℂ] E) : Prop :=
  ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 3 ∧ Polynomial.aeval A p = 0

/-- Linear factors `(A - r • 1)` and `(A - s • 1)` commute in `E →L[ℂ] E`. -/
theorem linear_factor_comm (A : E →L[ℂ] E) (r s : ℂ) :
    (A - r • (1 : E →L[ℂ] E)) * (A - s • (1 : E →L[ℂ] E)) =
      (A - s • (1 : E →L[ℂ] E)) * (A - r • (1 : E →L[ℂ] E)) := by
  simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_smul, mul_comm r s]
  abel

/-- Over `ℂ`, being annihilated by a nonzero polynomial of degree at most `3` is equivalent to
`(A - a • 1) * (A - b • 1) * (A - c • 1) = 0` for some `a, b, c : ℂ`. -/
theorem isAnnihilatedByCubic_iff_exists_roots (A : E →L[ℂ] E) :
    IsAnnihilatedByCubic A ↔
      ∃ a b c : ℂ,
        (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
          (A - c • (1 : E →L[ℂ] E)) = 0 := by
  constructor
  · rintro ⟨p, hp0, hdeg, hAp⟩
    by_cases hdeg2 : p.natDegree ≤ 2
    · have hquad : IsAnnihilatedByQuadratic A := ⟨p, hp0, hdeg2, hAp⟩
      obtain ⟨a, c, hfac⟩ := (isAnnihilatedByQuadratic_iff_exists_roots A).mp hquad
      exact ⟨a, c, c, by rw [hfac, zero_mul]⟩
    · have h3 : p.natDegree = 3 := by omega
      have hndeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp0, h3]; simp
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hndeg
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ha
      have hq0 : q ≠ 0 := fun h0 => hp0 (by rw [hq, h0, mul_zero])
      have hqdeg : q.natDegree = 2 := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq0
        rw [← hq, h3, Polynomial.natDegree_X_sub_C] at this
        omega
      have hqndeg : q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hq0, hqdeg]; simp
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_root q hqndeg
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 hb
      have hr0 : r ≠ 0 := fun h0 => hq0 (by rw [hr, h0, mul_zero])
      have hrdeg : r.natDegree = 1 := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero b) hr0
        rw [← hr, hqdeg, Polynomial.natDegree_X_sub_C] at this
        omega
      have hrndeg : r.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hr0, hrdeg]; simp
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root r hrndeg
      obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.2 hc
      have hs0 : s ≠ 0 := fun h0 => hr0 (by rw [hs, h0, mul_zero])
      have hsdeg : s.natDegree = 0 := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hs0
        rw [← hs, hrdeg, Polynomial.natDegree_X_sub_C] at this
        omega
      let s0 : ℂ := s.coeff 0
      have hsC : s = Polynomial.C s0 := Polynomial.eq_C_of_natDegree_eq_zero hsdeg
      have hs0ne : s0 ≠ 0 := fun h0 => hs0 (by rw [hsC, h0, map_zero])
      have hfac : p = Polynomial.C s0 *
          (((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) *
            (Polynomial.X - Polynomial.C c)) := by
        rw [hq, hr, hs, hsC]; ring
      rw [hfac, map_mul, map_mul, map_mul, Polynomial.aeval_C, map_sub, map_sub, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul] at hAp
      refine ⟨a, b, c, ?_⟩
      have := congrArg (s0⁻¹ • ·) hAp
      simpa [smul_smul, inv_mul_cancel₀ hs0ne] using this
  · rintro ⟨a, b, c, h⟩
    refine ⟨((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) *
        (Polynomial.X - Polynomial.C c), ?_, ?_, ?_⟩
    · exact mul_ne_zero
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b))
        (Polynomial.X_sub_C_ne_zero c)
    · have h1 : (((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) *
          (Polynomial.X - Polynomial.C c)).natDegree ≤
          ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)).natDegree +
          (Polynomial.X - Polynomial.C c).natDegree := Polynomial.natDegree_mul_le
      have h2 : ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)).natDegree ≤
          (Polynomial.X - Polynomial.C a).natDegree +
          (Polynomial.X - Polynomial.C b).natDegree := Polynomial.natDegree_mul_le
      simp only [Polynomial.natDegree_X_sub_C] at h1 h2
      omega
    · simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
      exact h

/-- Every continuous linear operator on a complex normed space of dimension at most `3` is
annihilated by a nonzero polynomial of degree at most `3` (via its characteristic polynomial). -/
theorem isAnnihilatedByCubic_of_finrank_le_three [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E ≤ 3) (A : E →L[ℂ] E) :
    IsAnnihilatedByCubic A := by
  let p : Polynomial ℂ := LinearMap.charpoly A.toLinearMap
  refine ⟨p, (LinearMap.charpoly_monic A.toLinearMap).ne_zero, ?_, ?_⟩
  · rw [LinearMap.charpoly_natDegree]
    exact hdim
  · have hch := LinearMap.aeval_self_charpoly A.toLinearMap
    let coeHom : (E →L[ℂ] E) →ₐ[ℂ] (E →ₗ[ℂ] E) :=
      { toFun := ContinuousLinearMap.toLinearMap
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have hcoe : coeHom (Polynomial.aeval A p) = 0 := by
      rw [← Polynomial.aeval_algHom_apply]
      exact hch
    ext x
    exact congrArg (fun (L : E →ₗ[ℂ] E) => L x) hcoe

end CubicAnnihilation

section SecondDividedDiff

theorem dividedDiff_comm (a b : ℂ) (k : ℕ) :
    dividedDiff a b k = dividedDiff b a k := by
  unfold dividedDiff
  refine Finset.sum_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj _
    have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
  · intro j hj
    have := Finset.mem_range.mp hj
    exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have := Finset.mem_range.mp hj
    have hsub : k - 1 - (k - 1 - j) = j := by omega
    rw [hsub, mul_comm]

/-- Second-order polynomial divided difference `[a, b, c; X^k] = ∑_{j < k} a^{k-1-j} [b, c; X^j]`,
valid unconditionally for all `a, b, c : ℂ` (including confluent triples). -/
def dividedDiff3 (a b c : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * dividedDiff b c j

@[simp]
theorem dividedDiff3_zero (a b c : ℂ) : dividedDiff3 a b c 0 = 0 := by
  simp [dividedDiff3]

@[simp]
theorem dividedDiff3_one (a b c : ℂ) : dividedDiff3 a b c 1 = 0 := by
  simp [dividedDiff3]

@[simp]
theorem dividedDiff3_two (a b c : ℂ) : dividedDiff3 a b c 2 = 1 := by
  unfold dividedDiff3 dividedDiff
  simp [Finset.sum_range_succ]

theorem dividedDiff3_succ (a b c : ℂ) (k : ℕ) :
    dividedDiff3 a b c (k + 1) = a * dividedDiff3 a b c k + dividedDiff b c k := by
  unfold dividedDiff3
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, tsub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hexp : k - j = (k - 1 - j) + 1 := by omega
  rw [hexp, pow_succ', ← mul_assoc]

theorem mul_dividedDiff3 (a b c : ℂ) (k : ℕ) :
    (a - c) * dividedDiff3 a b c k = dividedDiff a b k - dividedDiff b c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dividedDiff3_succ, dividedDiff_succ b c k]
    have hsucc_ab : dividedDiff a b (k + 1) = b * dividedDiff a b k + a ^ k := by
      rw [dividedDiff_comm a b (k + 1), dividedDiff_succ b a k, dividedDiff_comm b a k]
    have h1 : (a - c) * (a * dividedDiff3 a b c k + dividedDiff b c k) =
        a * ((a - c) * dividedDiff3 a b c k) + (a - c) * dividedDiff b c k := by ring
    have h2 : (b - c) * dividedDiff b c k = b ^ k - c ^ k := mul_dividedDiff b c k
    have h3 : (a - b) * dividedDiff a b k = a ^ k - b ^ k := mul_dividedDiff a b k
    rw [hsucc_ab, h1, ih]
    linear_combination h2 + h3

theorem dividedDiff3_swap23 (a b c : ℂ) (k : ℕ) :
    dividedDiff3 a b c k = dividedDiff3 a c b k := by
  unfold dividedDiff3
  refine Finset.sum_congr rfl fun j _ => by rw [dividedDiff_comm b c j]

theorem dividedDiff3_swap12 (a b c : ℂ) (k : ℕ) :
    dividedDiff3 a b c k = dividedDiff3 b a c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dividedDiff3_succ a b c k, dividedDiff3_succ b a c k, ← ih]
    have h1 : (a - b) * dividedDiff3 a c b k = dividedDiff a c k - dividedDiff c b k :=
      mul_dividedDiff3 a c b k
    rw [← dividedDiff3_swap23 a b c k, dividedDiff_comm c b k] at h1
    linear_combination h1

theorem dividedDiff3_swap13 (a b c : ℂ) (k : ℕ) :
    dividedDiff3 a b c k = dividedDiff3 c b a k := by
  rw [dividedDiff3_swap23, dividedDiff3_swap12, dividedDiff3_swap23]

end SecondDividedDiff

end TruthMines.ArbitraryNormCubicKreiss
