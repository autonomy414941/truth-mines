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

theorem norm_dividedDiff3_le_mul {a b c : ℂ} {ρ : ℝ}
    (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ) (k : ℕ) :
    ‖dividedDiff3 a b c k‖ ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * ρ ^ (k - 2) := by
  have hρ : 0 ≤ ρ := (norm_nonneg a).trans ha
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · rw [dividedDiff3_succ]
      have hdd : ‖dividedDiff b c (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ m := by
        simpa using norm_dividedDiff_le_mul hb hc (m + 1)
      have h1 : ‖a * dividedDiff3 a b c (m + 1) + dividedDiff b c (m + 1)‖ ≤
          ‖a‖ * ‖dividedDiff3 a b c (m + 1)‖ + ‖dividedDiff b c (m + 1)‖ := by
        calc ‖a * dividedDiff3 a b c (m + 1) + dividedDiff b c (m + 1)‖
            ≤ ‖a * dividedDiff3 a b c (m + 1)‖ + ‖dividedDiff b c (m + 1)‖ := norm_add_le _ _
          _ = ‖a‖ * ‖dividedDiff3 a b c (m + 1)‖ + ‖dividedDiff b c (m + 1)‖ := by rw [norm_mul]
      have h2 : ‖a‖ * ‖dividedDiff3 a b c (m + 1)‖ ≤
          ρ * ((((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * ρ ^ (m - 1)) := by
        exact mul_le_mul ha (by simpa using ih) (norm_nonneg _) hρ
      have hpow_eq : ρ * ((((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * ρ ^ (m - 1)) +
          ((m + 1 : ℕ) : ℝ) * ρ ^ m =
          ((((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2) * ρ ^ m) := by
        rcases m with _ | n
        · push_cast; ring
        · have hp : ρ * ρ ^ n = ρ ^ (n + 1) := (pow_succ' ρ n).symm
          calc ρ * ((((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2) * ρ ^ n) +
                ((n + 2 : ℕ) : ℝ) * ρ ^ (n + 1)
              = ((((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2)) * (ρ * ρ ^ n) +
                ((n + 2 : ℕ) : ℝ) * ρ ^ (n + 1) := by ring
            _ = ((((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2)) * ρ ^ (n + 1) +
                ((n + 2 : ℕ) : ℝ) * ρ ^ (n + 1) := by rw [hp]
            _ = ((((n + 3 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) - 1) / 2) * ρ ^ (n + 1)) := by
                push_cast; ring
      have hsub : m + 1 + 1 - 2 = m := by omega
      rw [hsub]
      linarith

end SecondDividedDiff

section SymmetriesAndInterpolants

/-- Unit-modulus complex rotation `u • A` (`‖u‖ = 1`) preserves `IsKreissBounded A K`. -/
theorem isKreissBounded_unit_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {K : ℝ} {u : ℂ} (hu : ‖u‖ = 1) (hA : IsKreissBounded A K) :
    IsKreissBounded (u • A) K := by
  intro z hz
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hznorm : 1 < ‖u⁻¹ * z‖ := by rw [norm_mul, norm_inv, hu, inv_one, one_mul]; exact hz
  obtain ⟨hres, hbound⟩ := hA (u⁻¹ * z) hznorm
  refine ⟨(TruthMines.Core.mem_resolventSet_smul_iff hu0).2 hres, ?_⟩
  rw [TruthMines.Core.resolvent_smul hu0 hres, norm_smul, norm_inv, hu, inv_one, one_mul]
  rw [norm_mul, norm_inv, hu, inv_one, one_mul] at hbound
  exact hbound

/-- Complex-conjugate normed space type synonym `ConjSpace E`: identical additive normed group
and metric structure as `E`, with complex scalar multiplication conjugated via `starRingEnd ℂ`. -/
def ConjSpace (E : Type*) : Type _ := E

namespace ConjSpace

variable {E : Type*}

/-- Map a vector from `E` into `ConjSpace E`. -/
def toConj (x : E) : ConjSpace E := x

/-- Map a vector from `ConjSpace E` back into `E`. -/
def ofConj (x : ConjSpace E) : E := x

@[simp] theorem ofConj_toConj (x : E) : ofConj (toConj x) = x := rfl
@[simp] theorem toConj_ofConj (x : ConjSpace E) : toConj (ofConj x) = x := rfl

instance [NormedAddCommGroup E] : NormedAddCommGroup (ConjSpace E) :=
  inferInstanceAs (NormedAddCommGroup E)

instance [NormedAddCommGroup E] [CompleteSpace E] : CompleteSpace (ConjSpace E) :=
  inferInstanceAs (CompleteSpace E)

@[simp] theorem ofConj_zero [NormedAddCommGroup E] : ofConj (0 : ConjSpace E) = 0 := rfl
@[simp] theorem ofConj_add [NormedAddCommGroup E] (x y : ConjSpace E) :
    ofConj (x + y) = ofConj x + ofConj y := rfl
@[simp] theorem ofConj_sub [NormedAddCommGroup E] (x y : ConjSpace E) :
    ofConj (x - y) = ofConj x - ofConj y := rfl
@[simp] theorem toConj_zero [NormedAddCommGroup E] : toConj (0 : E) = 0 := rfl
@[simp] theorem toConj_add [NormedAddCommGroup E] (x y : E) :
    toConj (x + y) = toConj x + toConj y := rfl
@[simp] theorem norm_toConj [NormedAddCommGroup E] (x : E) : ‖toConj x‖ = ‖x‖ := rfl
@[simp] theorem norm_ofConj [NormedAddCommGroup E] (x : ConjSpace E) : ‖ofConj x‖ = ‖x‖ := rfl

instance [NormedAddCommGroup E] [NormedSpace ℂ E] : SMul ℂ (ConjSpace E) where
  smul z x := toConj ((starRingEnd ℂ z) • ofConj x)

@[simp] theorem ofConj_smul [NormedAddCommGroup E] [NormedSpace ℂ E] (z : ℂ) (x : ConjSpace E) :
    ofConj (z • x) = (starRingEnd ℂ z) • ofConj x := rfl

instance [NormedAddCommGroup E] [NormedSpace ℂ E] : Module ℂ (ConjSpace E) where
  one_smul x := show toConj ((starRingEnd ℂ 1) • ofConj x) = x by simp
  mul_smul z w x := show toConj ((starRingEnd ℂ (z * w)) • ofConj x) =
      toConj ((starRingEnd ℂ z) • ((starRingEnd ℂ w) • ofConj x)) by
    simp [mul_smul]
  smul_zero z := show toConj ((starRingEnd ℂ z) • (0 : E)) = 0 by simp
  smul_add z x y := show toConj ((starRingEnd ℂ z) • (ofConj x + ofConj y)) =
      toConj ((starRingEnd ℂ z) • ofConj x) + toConj ((starRingEnd ℂ z) • ofConj y) by
    simp [smul_add]
  add_smul z w x := show toConj ((starRingEnd ℂ (z + w)) • ofConj x) =
      toConj ((starRingEnd ℂ z) • ofConj x) + toConj ((starRingEnd ℂ w) • ofConj x) by
    simp [add_smul]
  zero_smul x := show toConj ((starRingEnd ℂ 0) • ofConj x) = 0 by simp

instance [NormedAddCommGroup E] [NormedSpace ℂ E] : NormedSpace ℂ (ConjSpace E) where
  norm_smul_le z x := by
    change ‖(starRingEnd ℂ z) • ofConj x‖ ≤ ‖z‖ * ‖ofConj x‖
    rw [norm_smul, Complex.norm_conj]

/-- View `A : E →L[ℂ] E` as a continuous `ℂ`-linear operator on `ConjSpace E`. -/
def conjCLM [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) :
    ConjSpace E →L[ℂ] ConjSpace E where
  toFun x := toConj (A (ofConj x))
  map_add' x y := show toConj (A (ofConj x + ofConj y)) =
      toConj (A (ofConj x)) + toConj (A (ofConj y)) by simp
  map_smul' z x := show toConj (A ((starRingEnd ℂ z) • ofConj x)) =
      toConj ((starRingEnd ℂ z) • A (ofConj x)) by simp
  cont := A.continuous

@[simp] theorem ofConj_conjCLM_apply [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (x : ConjSpace E) : ofConj (conjCLM A x) = A (ofConj x) := rfl

@[simp] theorem conjCLM_one [NormedAddCommGroup E] [NormedSpace ℂ E] :
    conjCLM (1 : E →L[ℂ] E) = (1 : ConjSpace E →L[ℂ] ConjSpace E) := by
  ext x; rfl

@[simp] theorem conjCLM_zero [NormedAddCommGroup E] [NormedSpace ℂ E] :
    conjCLM (0 : E →L[ℂ] E) = (0 : ConjSpace E →L[ℂ] ConjSpace E) := by
  ext x; rfl

theorem conjCLM_add [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) :
    conjCLM (A + B) = conjCLM A + conjCLM B := by
  ext x; rfl

theorem conjCLM_sub [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) :
    conjCLM (A - B) = conjCLM A - conjCLM B := by
  ext x; rfl

theorem conjCLM_mul [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) :
    conjCLM (A * B) = conjCLM A * conjCLM B := by
  ext x; rfl

theorem conjCLM_smul [NormedAddCommGroup E] [NormedSpace ℂ E] (z : ℂ) (A : E →L[ℂ] E) :
    conjCLM (z • A) = (starRingEnd ℂ z) • conjCLM A := by
  ext x
  rw [← toConj_ofConj ((conjCLM (z • A)) x), ← toConj_ofConj (((starRingEnd ℂ z) • conjCLM A) x)]
  congr 1
  simp

theorem conjCLM_pow [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) :
    ∀ k : ℕ, conjCLM (A ^ k) = (conjCLM A) ^ k
  | 0 => conjCLM_one
  | k + 1 => by rw [pow_succ, conjCLM_mul, conjCLM_pow A k, pow_succ]

theorem norm_conjCLM [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) :
    ‖conjCLM A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    exact A.le_opNorm (ofConj x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conjCLM A)) fun x => ?_
    exact (conjCLM A).le_opNorm (toConj x)

theorem isKreissBounded_conjCLM [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {K : ℝ} (hA : IsKreissBounded A K) :
    IsKreissBounded (conjCLM A) K := by
  intro z hz
  have hzc : 1 < ‖starRingEnd ℂ z‖ := by rwa [Complex.norm_conj]
  obtain ⟨hres, hbound⟩ := hA (starRingEnd ℂ z) hzc
  let R : ConjSpace E →L[ℂ] ConjSpace E := conjCLM (resolvent A (starRingEnd ℂ z))
  have hlin : algebraMap ℂ (ConjSpace E →L[ℂ] ConjSpace E) z - conjCLM A =
      conjCLM (algebraMap ℂ (E →L[ℂ] E) (starRingEnd ℂ z) - A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      conjCLM_sub, conjCLM_smul, conjCLM_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hm1 : (algebraMap ℂ (ConjSpace E →L[ℂ] ConjSpace E) z - conjCLM A) * R = 1 := by
    rw [hlin, ← conjCLM_mul, TruthMines.Core.mul_resolvent_eq_one hres, conjCLM_one]
  have hm2 : R * (algebraMap ℂ (ConjSpace E →L[ℂ] ConjSpace E) z - conjCLM A) = 1 := by
    rw [hlin, ← conjCLM_mul, TruthMines.Core.resolvent_mul_eq_one hres, conjCLM_one]
  have hres' : z ∈ resolventSet ℂ (conjCLM A) := ⟨⟨_, R, hm1, hm2⟩, rfl⟩
  have hreq : resolvent (conjCLM A) z = R :=
    TruthMines.Core.ringInverse_eq_of_mul_eq_one hm1 hm2
  refine ⟨hres', ?_⟩
  rw [hreq, norm_conjCLM]
  rwa [Complex.norm_conj] at hbound

end ConjSpace

/-- Exact Newton divided-difference operator identity for any operator annihilated by
`(A - a • 1) * (A - b • 1) * (A - c • 1) = 0`, valid unconditionally for all `a, b, c : ℂ`. -/
theorem cubic_newton_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a b c : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0) :
    ∀ k : ℕ, A ^ k = a ^ k • (1 : E →L[ℂ] E) +
      dividedDiff a b k • (A - a • (1 : E →L[ℂ] E)) +
      dividedDiff3 a b c k • ((A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)))
  | 0 => by simp
  | k + 1 => by
    set U : E →L[ℂ] E := A - a • (1 : E →L[ℂ] E)
    set V : E →L[ℂ] E := U * (A - b • (1 : E →L[ℂ] E))
    have hA_eq : A = a • (1 : E →L[ℂ] E) + U := by dsimp [U]; abel
    have hAU : A * U = b • U + V := by
      have hcomm : (A - b • (1 : E →L[ℂ] E)) * U = V := by
        dsimp [U, V]; exact linear_factor_comm A b a
      calc A * U = (b • (1 : E →L[ℂ] E) + (A - b • (1 : E →L[ℂ] E))) * U := by
            congr 1; abel
        _ = b • U + (A - b • (1 : E →L[ℂ] E)) * U := by
            rw [add_mul, smul_mul_assoc, one_mul]
        _ = b • U + V := by rw [hcomm]
    have hAV : A * V = c • V := by
      have hcommV : (A - c • (1 : E →L[ℂ] E)) * V = 0 := by
        dsimp [V, U]
        calc (A - c • (1 : E →L[ℂ] E)) * ((A - a • 1) * (A - b • 1))
            = ((A - c • 1) * (A - a • 1)) * (A - b • 1) := (mul_assoc _ _ _).symm
          _ = ((A - a • 1) * (A - c • 1)) * (A - b • 1) := by rw [linear_factor_comm A c a]
          _ = (A - a • 1) * ((A - c • 1) * (A - b • 1)) := mul_assoc _ _ _
          _ = (A - a • 1) * ((A - b • 1) * (A - c • 1)) := by rw [linear_factor_comm A c b]
          _ = (A - a • 1) * (A - b • 1) * (A - c • 1) := (mul_assoc _ _ _).symm
          _ = 0 := hfac
      calc A * V = (c • (1 : E →L[ℂ] E) + (A - c • (1 : E →L[ℂ] E))) * V := by
            congr 1; abel
        _ = c • V + (A - c • (1 : E →L[ℂ] E)) * V := by
            rw [add_mul, smul_mul_assoc, one_mul]
        _ = c • V := by rw [hcommV, add_zero]
    have ih := cubic_newton_pow hfac k
    have hdd1 : dividedDiff a b (k + 1) = a ^ k + b * dividedDiff a b k := by
      rw [dividedDiff_comm a b (k + 1), dividedDiff_succ b a k, dividedDiff_comm b a k, add_comm]
    have hdd2 : dividedDiff3 a b c (k + 1) =
        dividedDiff a b k + c * dividedDiff3 a b c k := by
      have h1 : dividedDiff3 a b c (k + 1) = dividedDiff3 c a b (k + 1) := by
        rw [dividedDiff3_swap23 a b c (k + 1), dividedDiff3_swap12 a c b (k + 1)]
      have h2 : dividedDiff3 a b c k = dividedDiff3 c a b k := by
        rw [dividedDiff3_swap23 a b c k, dividedDiff3_swap12 a c b k]
      rw [h1, dividedDiff3_succ c a b k, ← h2, add_comm]
    calc A ^ (k + 1) = A * A ^ k := pow_succ' A k
      _ = A * (a ^ k • (1 : E →L[ℂ] E) + dividedDiff a b k • U + dividedDiff3 a b c k • V) := by
          rw [ih]
      _ = a ^ k • A + dividedDiff a b k • (A * U) + dividedDiff3 a b c k • (A * V) := by
          simp only [mul_add, mul_smul_comm, mul_one]
      _ = a ^ k • (a • (1 : E →L[ℂ] E) + U) + dividedDiff a b k • (b • U + V) +
            dividedDiff3 a b c k • (c • V) := by
          rw [hAU, hAV, hA_eq]
      _ = a ^ (k + 1) • (1 : E →L[ℂ] E) + (a ^ k + b * dividedDiff a b k) • U +
            (dividedDiff a b k + c * dividedDiff3 a b c k) • V := by
          simp only [smul_add, smul_smul, pow_succ, add_smul, mul_comm (dividedDiff a b k) b,
            mul_comm (dividedDiff3 a b c k) c]
          abel
      _ = a ^ (k + 1) • (1 : E →L[ℂ] E) + dividedDiff a b (k + 1) • U +
            dividedDiff3 a b c (k + 1) • V := by
          rw [hdd1, hdd2]

/-- Bilinear probe numerator `Ψ_k(a, b, c; zp, zq)` defined unconditionally for all `a, b, c : ℂ`
via polynomial divided differences. -/
def cubicPsi (a b c : ℂ) (k : ℕ) (zp zq : ℂ) : ℂ :=
  (b ^ k + (c - a) * dividedDiff b c k) -
    dividedDiff b c k * ((zp - a) + (zq - a)) +
    dividedDiff3 a b c k * ((zp - a) * (zq - a))

/-- Affine probe numerator `Φ_k(a, b, c; zw)` for two-point resolvent interpolation. -/
def cubicPhi (a b c : ℂ) (k : ℕ) (zw : ℂ) : ℂ :=
  dividedDiff b c k - dividedDiff3 a b c k * (zw - a)

/-- Telescoping resolvent decomposition in the Newton basis `{1, A - a, (A - a)(A - b)}`. -/
theorem cubic_mul_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a b c z : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hz : z ∈ resolventSet ℂ A) :
    ((z - a) * (z - b) * (z - c)) • resolvent A z =
      ((z - b) * (z - c)) • (1 : E →L[ℂ] E) +
        (z - c) • (A - a • (1 : E →L[ℂ] E)) +
        (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) := by
  have h1 : (algebraMap ℂ (E →L[ℂ] E) z - A) *
      (((z - b) * (z - c)) • (1 : E →L[ℂ] E) +
        (z - c) • (A - a • (1 : E →L[ℂ] E)) +
        (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E))) =
      ((z - a) * (z - b) * (z - c)) • (1 : E →L[ℂ] E) := by
    rw [Algebra.algebraMap_eq_smul_one]
    set U : E →L[ℂ] E := A - a • (1 : E →L[ℂ] E)
    set V : E →L[ℂ] E := U * (A - b • (1 : E →L[ℂ] E))
    have hz1 : (z • (1 : E →L[ℂ] E) - A) * (1 : E →L[ℂ] E) =
        (z - a) • (1 : E →L[ℂ] E) - U := by
      dsimp [U]; rw [mul_one, sub_smul]; abel
    have hz2 : (z • (1 : E →L[ℂ] E) - A) * U = (z - b) • U - V := by
      have hcomm : (A - b • (1 : E →L[ℂ] E)) * U = V := by
        dsimp [U, V]; exact linear_factor_comm A b a
      calc (z • (1 : E →L[ℂ] E) - A) * U
          = ((z - b) • (1 : E →L[ℂ] E) - (A - b • (1 : E →L[ℂ] E))) * U := by
            congr 1; rw [sub_smul]; abel
        _ = (z - b) • U - (A - b • (1 : E →L[ℂ] E)) * U := by
            rw [sub_mul, smul_mul_assoc, one_mul]
        _ = (z - b) • U - V := by rw [hcomm]
    have hz3 : (z • (1 : E →L[ℂ] E) - A) * V = (z - c) • V := by
      have hcommV : (A - c • (1 : E →L[ℂ] E)) * V = 0 := by
        dsimp [U, V]
        calc (A - c • (1 : E →L[ℂ] E)) * ((A - a • 1) * (A - b • 1))
            = ((A - c • 1) * (A - a • 1)) * (A - b • 1) := (mul_assoc _ _ _).symm
          _ = ((A - a • 1) * (A - c • 1)) * (A - b • 1) := by rw [linear_factor_comm A c a]
          _ = (A - a • 1) * ((A - c • 1) * (A - b • 1)) := mul_assoc _ _ _
          _ = (A - a • 1) * ((A - b • 1) * (A - c • 1)) := by rw [linear_factor_comm A c b]
          _ = (A - a • 1) * (A - b • 1) * (A - c • 1) := (mul_assoc _ _ _).symm
          _ = 0 := hfac
      calc (z • (1 : E →L[ℂ] E) - A) * V
          = ((z - c) • (1 : E →L[ℂ] E) - (A - c • (1 : E →L[ℂ] E))) * V := by
            congr 1; rw [sub_smul]; abel
        _ = (z - c) • V - (A - c • (1 : E →L[ℂ] E)) * V := by
            rw [sub_mul, smul_mul_assoc, one_mul]
        _ = (z - c) • V := by rw [hcommV, sub_zero]
    rw [mul_add, mul_add, mul_smul_comm, hz1, mul_smul_comm, hz2, hz3]
    simp only [smul_sub, smul_smul]
    have hsc1 : (z - b) * (z - c) * (z - a) = (z - a) * (z - b) * (z - c) := by ring
    have hsc2 : (z - c) * (z - b) = (z - b) * (z - c) := by ring
    rw [hsc1, hsc2]
    abel
  have hmul := congrArg (resolvent A z * ·) h1
  rw [← mul_assoc, TruthMines.Core.resolvent_mul_eq_one hz, one_mul,
    mul_smul_comm, mul_one] at hmul
  exact hmul.symm

/-- Exact two-point resolvent interpolation identity for any cubic-annihilated operator `A`,
valid unconditionally for all `a, b, c : ℂ` and any distinct `z₁, z₂ ∈ resolventSet ℂ A`. -/
theorem cubic_resolvent_two_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a b c z₁ z₂ : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (k : ℕ) (h12 : z₁ ≠ z₂)
    (hz₁ : z₁ ∈ resolventSet ℂ A) (hz₂ : z₂ ∈ resolventSet ℂ A) :
    A ^ k = cubicPsi a b c k z₁ z₂ • (1 : E →L[ℂ] E) +
      (cubicPhi a b c k z₂ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) / (z₁ - z₂)) • resolvent A z₁ +
      (cubicPhi a b c k z₁ * ((z₂ - a) * (z₂ - b) * (z₂ - c)) / (z₂ - z₁)) • resolvent A z₂ := by
  have hd12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd21 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hr1 : (cubicPhi a b c k z₂ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) / (z₁ - z₂)) •
      resolvent A z₁ =
      (cubicPhi a b c k z₂ / (z₁ - z₂)) •
        (((z₁ - a) * (z₁ - b) * (z₁ - c)) • resolvent A z₁) := by
    rw [smul_smul, mul_div_right_comm]
  have hr2 : (cubicPhi a b c k z₁ * ((z₂ - a) * (z₂ - b) * (z₂ - c)) / (z₂ - z₁)) •
      resolvent A z₂ =
      (cubicPhi a b c k z₁ / (z₂ - z₁)) •
        (((z₂ - a) * (z₂ - b) * (z₂ - c)) • resolvent A z₂) := by
    rw [smul_smul, mul_div_right_comm]
  rw [cubic_newton_pow hfac k, hr1, hr2, cubic_mul_resolvent hfac hz₁,
    cubic_mul_resolvent hfac hz₂]
  have hdd3_cab : (c - a) * dividedDiff3 a b c k = dividedDiff b c k - dividedDiff a b k := by
    have h := mul_dividedDiff3 c b a k
    rw [dividedDiff_comm c b k, dividedDiff_comm b a k, dividedDiff3_swap13 c b a k] at h
    exact h
  have hab_eq : dividedDiff a b k = dividedDiff b c k - (c - a) * dividedDiff3 a b c k := by
    linear_combination hdd3_cab
  have ha_eq : a ^ k = b ^ k + (a - b) * dividedDiff a b k := by
    linear_combination -mul_dividedDiff a b k
  have hc0 : a ^ k = cubicPsi a b c k z₁ z₂ +
      (cubicPhi a b c k z₂ / (z₁ - z₂)) * ((z₁ - b) * (z₁ - c)) +
      (cubicPhi a b c k z₁ / (z₂ - z₁)) * ((z₂ - b) * (z₂ - c)) := by
    rw [ha_eq, hab_eq]
    dsimp [cubicPsi, cubicPhi]
    field_simp [hd12, hd21]
    ring
  have hc1 : dividedDiff a b k =
      (cubicPhi a b c k z₂ / (z₁ - z₂)) * (z₁ - c) +
      (cubicPhi a b c k z₁ / (z₂ - z₁)) * (z₂ - c) := by
    rw [hab_eq]
    dsimp [cubicPhi]
    field_simp [hd12, hd21]
    ring
  have hc2 : dividedDiff3 a b c k =
      cubicPhi a b c k z₂ / (z₁ - z₂) + cubicPhi a b c k z₁ / (z₂ - z₁) := by
    dsimp [cubicPhi]
    field_simp [hd12, hd21]
    ring
  simp only [smul_add, smul_smul]
  rw [hc0, hc1, hc2]
  simp only [add_smul]
  abel

/-- Exact three-point resolvent interpolation identity for any cubic-annihilated operator `A`,
valid unconditionally for all `a, b, c : ℂ` and pairwise distinct `z₁, z₂, z₃ ∈ resolventSet ℂ A`. -/
theorem cubic_resolvent_three_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a b c z₁ z₂ z₃ : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (k : ℕ) (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hz₁ : z₁ ∈ resolventSet ℂ A) (hz₂ : z₂ ∈ resolventSet ℂ A)
    (hz₃ : z₃ ∈ resolventSet ℂ A) :
    A ^ k =
      (cubicPsi a b c k z₂ z₃ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) /
        ((z₁ - z₂) * (z₁ - z₃))) • resolvent A z₁ +
      (cubicPsi a b c k z₃ z₁ * ((z₂ - a) * (z₂ - b) * (z₂ - c)) /
        ((z₂ - z₃) * (z₂ - z₁))) • resolvent A z₂ +
      (cubicPsi a b c k z₁ z₂ * ((z₃ - a) * (z₃ - b) * (z₃ - c)) /
        ((z₃ - z₁) * (z₃ - z₂))) • resolvent A z₃ := by
  have hd12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd21 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd13 : z₁ - z₃ ≠ 0 := sub_ne_zero.mpr h13
  have hd31 : z₃ - z₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have hd23 : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
  have hd32 : z₃ - z₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  have hr1 : (cubicPsi a b c k z₂ z₃ * ((z₁ - a) * (z₁ - b) * (z₁ - c)) /
      ((z₁ - z₂) * (z₁ - z₃))) • resolvent A z₁ =
      (cubicPsi a b c k z₂ z₃ / ((z₁ - z₂) * (z₁ - z₃))) •
        (((z₁ - a) * (z₁ - b) * (z₁ - c)) • resolvent A z₁) := by
    rw [smul_smul, mul_div_right_comm]
  have hr2 : (cubicPsi a b c k z₃ z₁ * ((z₂ - a) * (z₂ - b) * (z₂ - c)) /
      ((z₂ - z₃) * (z₂ - z₁))) • resolvent A z₂ =
      (cubicPsi a b c k z₃ z₁ / ((z₂ - z₃) * (z₂ - z₁))) •
        (((z₂ - a) * (z₂ - b) * (z₂ - c)) • resolvent A z₂) := by
    rw [smul_smul, mul_div_right_comm]
  have hr3 : (cubicPsi a b c k z₁ z₂ * ((z₃ - a) * (z₃ - b) * (z₃ - c)) /
      ((z₃ - z₁) * (z₃ - z₂))) • resolvent A z₃ =
      (cubicPsi a b c k z₁ z₂ / ((z₃ - z₁) * (z₃ - z₂))) •
        (((z₃ - a) * (z₃ - b) * (z₃ - c)) • resolvent A z₃) := by
    rw [smul_smul, mul_div_right_comm]
  rw [cubic_newton_pow hfac k, hr1, hr2, hr3,
    cubic_mul_resolvent hfac hz₁, cubic_mul_resolvent hfac hz₂, cubic_mul_resolvent hfac hz₃]
  have hdd3_cab : (c - a) * dividedDiff3 a b c k = dividedDiff b c k - dividedDiff a b k := by
    have h := mul_dividedDiff3 c b a k
    rw [dividedDiff_comm c b k, dividedDiff_comm b a k, dividedDiff3_swap13 c b a k] at h
    exact h
  have hab_eq : dividedDiff a b k = dividedDiff b c k - (c - a) * dividedDiff3 a b c k := by
    linear_combination hdd3_cab
  have ha_eq : a ^ k = b ^ k + (a - b) * dividedDiff a b k := by
    linear_combination -mul_dividedDiff a b k
  have hc0 : a ^ k =
      (cubicPsi a b c k z₂ z₃ / ((z₁ - z₂) * (z₁ - z₃))) * ((z₁ - b) * (z₁ - c)) +
      (cubicPsi a b c k z₃ z₁ / ((z₂ - z₃) * (z₂ - z₁))) * ((z₂ - b) * (z₂ - c)) +
      (cubicPsi a b c k z₁ z₂ / ((z₃ - z₁) * (z₃ - z₂))) * ((z₃ - b) * (z₃ - c)) := by
    rw [ha_eq, hab_eq]
    dsimp [cubicPsi]
    field_simp [hd12, hd21, hd13, hd31, hd23, hd32]
    ring
  have hc1 : dividedDiff a b k =
      (cubicPsi a b c k z₂ z₃ / ((z₁ - z₂) * (z₁ - z₃))) * (z₁ - c) +
      (cubicPsi a b c k z₃ z₁ / ((z₂ - z₃) * (z₂ - z₁))) * (z₂ - c) +
      (cubicPsi a b c k z₁ z₂ / ((z₃ - z₁) * (z₃ - z₂))) * (z₃ - c) := by
    rw [hab_eq]
    dsimp [cubicPsi]
    field_simp [hd12, hd21, hd13, hd31, hd23, hd32]
    ring
  have hc2 : dividedDiff3 a b c k =
      cubicPsi a b c k z₂ z₃ / ((z₁ - z₂) * (z₁ - z₃)) +
      cubicPsi a b c k z₃ z₁ / ((z₂ - z₃) * (z₂ - z₁)) +
      cubicPsi a b c k z₁ z₂ / ((z₃ - z₁) * (z₃ - z₂)) := by
    dsimp [cubicPsi]
    field_simp [hd12, hd21, hd13, hd31, hd23, hd32]
    ring
  simp only [smul_add, smul_smul]
  rw [hc0, hc1, hc2]
  simp only [add_smul]
  abel

end SymmetriesAndInterpolants

end TruthMines.ArbitraryNormCubicKreiss
