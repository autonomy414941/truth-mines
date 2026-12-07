import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.ENNReal.Real
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import TruthMines.Core.Resolvent

/-!
# Definitions for the Sharp Quadratic Kreiss Power Bound

Core definitions and basic structural properties for the discrete-time Kreiss constant, power
supremum, sharp fixed-`K` envelope `P_2(2, K) = 2(K + √(K^2 - 1))`, Euclidean Kreiss multiplier
`C_2(2)`, and quadratic-annihilation predicate.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal

namespace TruthMines.QuadraticKreissPowerBounds

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A bounded complex linear operator `A` satisfies the discrete-time Kreiss bound with constant
`K` if every `z : ℂ` with `‖z‖ > 1` lies in `resolventSet ℂ A` and satisfies
`(‖z‖ - 1) * ‖resolvent A z‖ ≤ K`. -/
def IsKreissBounded (A : E →L[ℂ] E) (K : ℝ) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A ∧ (‖z‖ - 1) * ‖resolvent A z‖ ≤ K

/-- The discrete-time Kreiss constant `𝒦(A) ∈ [0, ∞]`: equal to `⊤` if `spectrum ℂ A` meets
`{z | 1 < ‖z‖}`, and `sup_{|z| > 1} (|z| - 1) ‖(z I - A)⁻¹‖` otherwise. -/
noncomputable def kreissConstant (A : E →L[ℂ] E) : ℝ≥0∞ :=
  open Classical in
  if ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A then
    ⨆ (z : ℂ) (_ : 1 < ‖z‖), ENNReal.ofReal ((‖z‖ - 1) * ‖resolvent A z‖)
  else
    ⊤

/-- The power-norm supremum `M(A) = sup_{k ≥ 0} ‖A ^ k‖ ∈ [0, ∞]`. -/
noncomputable def powerSup (A : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal ‖A ^ k‖

/-- The sharp fixed-`K` Kreiss power bound `2(K + √(K^2 - 1))`. -/
noncomputable def sharpKreissBound (K : ℝ) : ℝ :=
  2 * (K + Real.sqrt (K ^ 2 - 1))

/-- An operator `A : E →L[ℂ] E` is annihilated by a quadratic polynomial if there exists a nonzero
complex polynomial `p` of degree at most `2` such that `p(A) = 0`. -/
def IsAnnihilatedByQuadratic (A : E →L[ℂ] E) : Prop :=
  ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 2 ∧ Polynomial.aeval A p = 0

/-- The fixed-`K` two-dimensional Euclidean Kreiss power envelope `P_2(2, K)`. -/
noncomputable def euclideanFixedKEnvelope (K : ℝ) : ℝ≥0∞ :=
  ⨆ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (_ : kreissConstant A ≤ ENNReal.ofReal K), powerSup A

/-- The two-dimensional Euclidean Kreiss multiplier `C_2(2) = sup_{𝒦(A) < ∞} M(A) / 𝒦(A)`. -/
noncomputable def euclideanKreissMultiplier : ℝ≥0∞ :=
  ⨆ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (_ : kreissConstant A ≠ ⊤), powerSup A / kreissConstant A

/-- The power divided difference `q_k(a, c) = ∑_{j=0}^{k-1} a^{k-1-j} c^j`. -/
def dividedDiff (a c : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * c ^ j

end Definitions

section BasicProperties

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For `0 ≤ K`, `kreissConstant A ≤ ENNReal.ofReal K` is equivalent to `IsKreissBounded A K`. -/
theorem kreissConstant_le_ofReal_iff {A : E →L[ℂ] E} {K : ℝ} (hK : 0 ≤ K) :
    kreissConstant A ≤ ENNReal.ofReal K ↔ IsKreissBounded A K := by
  unfold kreissConstant IsKreissBounded
  split_ifs with hres
  · rw [iSup_le_iff]
    constructor
    · intro h z hz
      refine ⟨hres z hz, ?_⟩
      have hle : ENNReal.ofReal ((‖z‖ - 1) * ‖resolvent A z‖) ≤ ENNReal.ofReal K := by
        simpa [hz] using h z
      exact (ENNReal.ofReal_le_ofReal_iff hK).mp hle
    · intro h z
      refine iSup_le fun hz => ?_
      exact ENNReal.ofReal_le_ofReal (h z hz).2
  · simp only [top_le_iff, ENNReal.ofReal_ne_top, false_iff]
    intro h
    exact hres fun z hz => (h z hz).1

/-- If `kreissConstant A ≠ ⊤`, then `A` is Kreiss bounded by `(kreissConstant A).toReal`. -/
theorem isKreissBounded_toReal {A : E →L[ℂ] E} (hfin : kreissConstant A ≠ ⊤) :
    IsKreissBounded A (kreissConstant A).toReal := by
  rw [← kreissConstant_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]

/-- For a nontrivial normed space, every Kreiss bound satisfies `1 ≤ K`. -/
theorem one_le_of_isKreissBounded [Nontrivial E] {A : E →L[ℂ] E} {K : ℝ}
    (hK : IsKreissBounded A K) : 1 ≤ K := by
  by_contra hlt
  push Not at hlt
  have hK0 : 0 ≤ K := by
    have ⟨_, h2⟩ := hK (2 : ℂ) (by norm_num)
    have hnn : 0 ≤ (‖(2 : ℂ)‖ - 1) * ‖resolvent A (2 : ℂ)‖ := by
      have : (0 : ℝ) ≤ ‖(2 : ℂ)‖ - 1 := by norm_num
      exact mul_nonneg this (norm_nonneg _)
    exact hnn.trans h2
  let R : ℝ := max (‖A‖ + 2) ((1 + K * ‖A‖) / (1 - K) + 1)
  have hR1 : 1 < R := by
    have : ‖A‖ + 2 ≤ R := le_max_left _ _
    linarith [norm_nonneg A]
  have hR_norm : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have ⟨hres, hbound⟩ := hK (R : ℂ) (by rwa [hR_norm])
  rw [hR_norm] at hbound
  have hmul := TruthMines.Core.mul_resolvent_eq_one hres
  have h1 : (1 : ℝ) ≤ ‖algebraMap ℂ (E →L[ℂ] E) (R : ℂ) - A‖ * ‖resolvent A (R : ℂ)‖ := by
    calc (1 : ℝ) = ‖(1 : E →L[ℂ] E)‖ := by
          rw [show (1 : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E from rfl,
            ContinuousLinearMap.norm_id]
      _ = ‖(algebraMap ℂ (E →L[ℂ] E) (R : ℂ) - A) * resolvent A (R : ℂ)‖ := by rw [hmul]
      _ ≤ ‖algebraMap ℂ (E →L[ℂ] E) (R : ℂ) - A‖ * ‖resolvent A (R : ℂ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
  have htri : ‖algebraMap ℂ (E →L[ℂ] E) (R : ℂ) - A‖ ≤ R + ‖A‖ := by
    calc ‖algebraMap ℂ (E →L[ℂ] E) (R : ℂ) - A‖
        ≤ ‖algebraMap ℂ (E →L[ℂ] E) (R : ℂ)‖ + ‖A‖ := norm_sub_le _ _
      _ = R + ‖A‖ := by
          rw [Algebra.algebraMap_eq_smul_one, norm_smul, hR_norm,
            show (1 : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E from rfl,
            ContinuousLinearMap.norm_id, mul_one]
  have h1' : (1 : ℝ) ≤ (R + ‖A‖) * ‖resolvent A (R : ℂ)‖ :=
    h1.trans (mul_le_mul_of_nonneg_right htri (norm_nonneg _))
  have hRpos : 0 < R + ‖A‖ := by linarith [norm_nonneg A]
  have hinv_le : 1 / (R + ‖A‖) ≤ ‖resolvent A (R : ℂ)‖ := by
    rw [div_le_iff₀ hRpos]
    linarith
  have hfrac : (R - 1) / (R + ‖A‖) ≤ K := by
    calc (R - 1) / (R + ‖A‖) = (R - 1) * (1 / (R + ‖A‖)) := by ring
      _ ≤ (R - 1) * ‖resolvent A (R : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hinv_le (by linarith)
      _ ≤ K := hbound
  have hcontra : R - 1 ≤ K * (R + ‖A‖) := (div_le_iff₀ hRpos).mp hfrac
  have hRbig : (1 + K * ‖A‖) / (1 - K) + 1 ≤ R := le_max_right _ _
  have h1K : 0 < 1 - K := by linarith
  have hRbig' : 1 + K * ‖A‖ < (1 - K) * R := by
    have : (1 + K * ‖A‖) / (1 - K) < R := by linarith
    have hmul' := (div_lt_iff₀ h1K).mp this
    linarith
  nlinarith

/-- On a nontrivial normed space, `1 ≤ kreissConstant A`. -/
theorem one_le_kreissConstant [Nontrivial E] (A : E →L[ℂ] E) :
    1 ≤ kreissConstant A := by
  by_cases htop : kreissConstant A = ⊤
  · rw [htop]; exact le_top
  · have hK : IsKreissBounded A (kreissConstant A).toReal := isKreissBounded_toReal htop
    have h1 : 1 ≤ (kreissConstant A).toReal := one_le_of_isKreissBounded hK
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (kreissConstant A).toReal := ENNReal.ofReal_le_ofReal h1
      _ = kreissConstant A := ENNReal.ofReal_toReal htop

/-- Scaling an operator by `η ∈ (0, 1)` preserves any Kreiss bound `K`. -/
theorem isKreissBounded_smul_of_mem_Ioo {A : E →L[ℂ] E} {K η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hK : IsKreissBounded A K) :
    IsKreissBounded ((η : ℂ) • A) K := by
  intro z hz
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0.ne'
  have hznorm : 1 < ‖(η : ℂ)⁻¹ * z‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη0.le]
    have : 1 < ‖z‖ / η := by
      rw [one_lt_div hη0]
      linarith
    simpa [div_eq_inv_mul] using this
  have ⟨hres, hbound⟩ := hK ((η : ℂ)⁻¹ * z) hznorm
  refine ⟨(TruthMines.Core.mem_resolventSet_smul_iff hηc).2 hres, ?_⟩
  rw [TruthMines.Core.resolvent_smul hηc hres, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hη0.le]
  have hfactor : (‖z‖ - 1) * η⁻¹ ≤ ‖(η : ℂ)⁻¹ * z‖ - 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη0.le]
    have h1 : (1 : ℝ) < η⁻¹ := one_lt_inv₀ hη0 |>.2 hη1
    nlinarith
  calc (‖z‖ - 1) * (η⁻¹ * ‖resolvent A ((η : ℂ)⁻¹ * z)‖)
      = ((‖z‖ - 1) * η⁻¹) * ‖resolvent A ((η : ℂ)⁻¹ * z)‖ := by ring
    _ ≤ (‖(η : ℂ)⁻¹ * z‖ - 1) * ‖resolvent A ((η : ℂ)⁻¹ * z)‖ :=
        mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
    _ ≤ K := hbound

/-- Conjugation by a linear isometry equivalence preserves `IsKreissBounded`. -/
theorem isKreissBounded_conjIsometry (U : E ≃ₗᵢ[ℂ] F) {A : E →L[ℂ] E} {K : ℝ} :
    IsKreissBounded (TruthMines.Core.conjIsometry U A) K ↔ IsKreissBounded A K := by
  constructor <;> intro h z hz
  · have ⟨hres, hbound⟩ := h z hz
    rw [TruthMines.Core.resolventSet_conjIsometry] at hres
    rw [TruthMines.Core.norm_resolvent_conjIsometry U A hres] at hbound
    exact ⟨hres, hbound⟩
  · have ⟨hres, hbound⟩ := h z hz
    refine ⟨?_, ?_⟩
    · rwa [TruthMines.Core.resolventSet_conjIsometry]
    · rwa [TruthMines.Core.norm_resolvent_conjIsometry U A hres]

/-- Conjugation by a linear isometry equivalence preserves `kreissConstant`. -/
theorem kreissConstant_conjIsometry (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    kreissConstant (TruthMines.Core.conjIsometry U A) = kreissConstant A := by
  classical
  unfold kreissConstant
  have hiff : (∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ (TruthMines.Core.conjIsometry U A)) ↔
      (∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A) := by
    simp [TruthMines.Core.resolventSet_conjIsometry]
  by_cases hres : ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A
  · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.2 hres) h),
      ite_eq_left_iff.mpr (fun h => absurd hres h)]
    refine iSup_congr fun z => iSup_congr fun hz => ?_
    rw [TruthMines.Core.norm_resolvent_conjIsometry U A (hres z hz)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.1 h) hres),
      ite_eq_right_iff.mpr (fun h => absurd h hres)]

/-- Conjugation by a linear isometry equivalence preserves `powerSup`. -/
theorem powerSup_conjIsometry (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    powerSup (TruthMines.Core.conjIsometry U A) = powerSup A := by
  unfold powerSup
  refine iSup_congr fun k => ?_
  rw [← map_pow, TruthMines.Core.norm_conjIsometry]

/-- Restriction to a finite-dimensional invariant subspace preserves `IsKreissBounded`. -/
theorem isKreissBounded_restrictInvariant {A : E →L[ℂ] E} {W : Submodule ℂ E}
    [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, A x ∈ W) {K : ℝ} (hK : IsKreissBounded A K) :
    IsKreissBounded (TruthMines.Core.restrictInvariant A hW) K := by
  intro z hz
  have ⟨hres, hbound⟩ := hK z hz
  refine ⟨TruthMines.Core.mem_resolventSet_restrictInvariant A hW hres, ?_⟩
  have hle := TruthMines.Core.norm_resolvent_restrictInvariant_le A hW hres
  exact (mul_le_mul_of_nonneg_left hle (by linarith)).trans hbound

/-- For a Kreiss-bounded operator, every element of `spectrum ℂ A` has norm at most `1`. -/
theorem norm_le_one_of_mem_spectrum_of_isKreissBounded {A : E →L[ℂ] E} {K : ℝ}
    (hK : IsKreissBounded A K) {a : ℂ} (ha : a ∈ spectrum ℂ A) : ‖a‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  exact ha (hK a hgt).1

/-- Over `ℂ`, being annihilated by a nonzero polynomial of degree at most `2` is equivalent to
`(A - a • 1) * (A - c • 1) = 0` for some `a, c : ℂ`. -/
theorem isAnnihilatedByQuadratic_iff_exists_roots (A : E →L[ℂ] E) :
    IsAnnihilatedByQuadratic A ↔ ∃ a c : ℂ, (A - a • 1) * (A - c • 1) = 0 := by
  constructor
  · rintro ⟨p, hp0, hdeg, hAp⟩
    have hcases : p.natDegree = 0 ∨ p.natDegree = 1 ∨ p.natDegree = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · refine ⟨0, 0, ?_⟩
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : p.coeff 0 ≠ 0 := by
        intro hc
        apply hp0
        rw [hpC, hc, map_zero]
      rw [hpC, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hAp
      have h10 : (1 : E →L[ℂ] E) = 0 := by
        have := congrArg ((p.coeff 0)⁻¹ • ·) hAp
        simpa [smul_smul, inv_mul_cancel₀ hc0] using this
      calc (A - (0 : ℂ) • 1) * (A - (0 : ℂ) • 1)
          = (A - (0 : ℂ) • 1) * (A - (0 : ℂ) • 1) * 1 := (mul_one _).symm
        _ = 0 := by rw [h10, mul_zero]
    · have hndeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp0, h1]
        simp
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hndeg
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ha
      have hq0 : q ≠ 0 := by
        intro hq0; exact hp0 (by rw [hq, hq0, mul_zero])
      have hqdeg : q.natDegree = 0 := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq0
        rw [← hq, h1, Polynomial.natDegree_X_sub_C] at this
        omega
      let q0 : ℂ := q.coeff 0
      have hqC : q = Polynomial.C q0 := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
      have hq0ne : q0 ≠ 0 := by
        intro h0; exact hq0 (by rw [hqC, h0, map_zero])
      have hlin : p = Polynomial.C q0 * (Polynomial.X - Polynomial.C a) := by
        rw [hq, hqC, mul_comm]
      have hAa : A - a • 1 = 0 := by
        rw [hlin, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul] at hAp
        have := congrArg (q0⁻¹ • ·) hAp
        simpa [smul_smul, inv_mul_cancel₀ hq0ne] using this
      exact ⟨a, a, by rw [hAa, zero_mul]⟩
    · have hndeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp0, h2]
        simp
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hndeg
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ha
      have hq0 : q ≠ 0 := by
        intro hq0; exact hp0 (by rw [hq, hq0, mul_zero])
      have hqdeg : q.natDegree = 1 := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq0
        rw [← hq, h2, Polynomial.natDegree_X_sub_C] at this
        omega
      have hqndeg : q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hq0, hqdeg]
        simp
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q hqndeg
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 hc
      have hr0 : r ≠ 0 := by
        intro hr0; exact hq0 (by rw [hr, hr0, mul_zero])
      have hrdeg : r.natDegree = 0 := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hr0
        rw [← hr, hqdeg, Polynomial.natDegree_X_sub_C] at this
        omega
      let r0 : ℂ := r.coeff 0
      have hrC : r = Polynomial.C r0 := Polynomial.eq_C_of_natDegree_eq_zero hrdeg
      have hrc0 : r0 ≠ 0 := by
        intro h0
        exact hr0 (by rw [hrC, h0, map_zero])
      have hfac : p = Polynomial.C r0 *
          ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C c)) := by
        rw [hq, hr, hrC]
        ring
      rw [hfac, map_mul, map_mul, Polynomial.aeval_C, map_sub, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hAp
      have h0 : (A - a • 1) * (A - c • 1) = 0 := by
        have := congrArg (r0⁻¹ • ·) hAp
        simpa [smul_smul, inv_mul_cancel₀ hrc0] using this
      exact ⟨a, c, h0⟩
  · rintro ⟨a, c, h⟩
    refine ⟨(Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C c), ?_, ?_, ?_⟩
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero c)
    · calc ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C c)).natDegree
          ≤ (Polynomial.X - Polynomial.C a).natDegree +
              (Polynomial.X - Polynomial.C c).natDegree := Polynomial.natDegree_mul_le
        _ = 1 + 1 := by simp
        _ = 2 := rfl
    · simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
      exact h

/-- Every continuous linear operator on a complex normed space of dimension at most `2` is
annihilated by a nonzero polynomial of degree at most `2` (via its characteristic polynomial). -/
theorem isAnnihilatedByQuadratic_of_finrank_le_two [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E ≤ 2) (A : E →L[ℂ] E) :
    IsAnnihilatedByQuadratic A := by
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

end BasicProperties

section DividedDiff

@[simp]
theorem dividedDiff_zero (a c : ℂ) : dividedDiff a c 0 = 0 := by
  simp [dividedDiff]

@[simp]
theorem dividedDiff_one (a c : ℂ) : dividedDiff a c 1 = 1 := by
  simp [dividedDiff]

theorem dividedDiff_succ (a c : ℂ) (k : ℕ) :
    dividedDiff a c (k + 1) = a * dividedDiff a c k + c ^ k := by
  unfold dividedDiff
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, tsub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hexp : k - j = (k - 1 - j) + 1 := by omega
  rw [hexp, pow_succ', mul_assoc]

theorem mul_dividedDiff (a c : ℂ) (k : ℕ) :
    (a - c) * dividedDiff a c k = a ^ k - c ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dividedDiff_succ, mul_add, ← mul_assoc, mul_comm (a - c) a, mul_assoc, ih]
    ring

theorem norm_dividedDiff_le_mul {a c : ℂ} {ρ : ℝ} (ha : ‖a‖ ≤ ρ) (hc : ‖c‖ ≤ ρ) (k : ℕ) :
    ‖dividedDiff a c k‖ ≤ (k : ℝ) * ρ ^ (k - 1) := by
  have hρ : 0 ≤ ρ := (norm_nonneg a).trans ha
  unfold dividedDiff
  calc ‖∑ j ∈ Finset.range k, a ^ (k - 1 - j) * c ^ j‖
      ≤ ∑ j ∈ Finset.range k, ‖a ^ (k - 1 - j) * c ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, ρ ^ (k - 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖a‖ ^ (k - 1 - j) * ‖c‖ ^ j
            ≤ ρ ^ (k - 1 - j) * ρ ^ j :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _)
                (pow_le_pow_left₀ (norm_nonneg _) hc _) (pow_nonneg (norm_nonneg _) _)
                (pow_nonneg hρ _)
          _ = ρ ^ ((k - 1 - j) + j) := (pow_add ρ _ _).symm
          _ = ρ ^ (k - 1) := by congr 1; omega
    _ = (k : ℝ) * ρ ^ (k - 1) := by simp

theorem norm_dividedDiff_le_div {a c : ℂ} {ρ : ℝ} (ha : ‖a‖ ≤ ρ) (hc : ‖c‖ ≤ ρ)
    (hne : a ≠ c) (k : ℕ) :
    ‖dividedDiff a c k‖ ≤ 2 * ρ ^ k / ‖a - c‖ := by
  have hpos : 0 < ‖a - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [le_div_iff₀ hpos, mul_comm, ← norm_mul, mul_dividedDiff]
  calc ‖a ^ k - c ^ k‖ ≤ ‖a ^ k‖ + ‖c ^ k‖ := norm_sub_le _ _
    _ = ‖a‖ ^ k + ‖c‖ ^ k := by rw [norm_pow, norm_pow]
    _ ≤ ρ ^ k + ρ ^ k :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha _)
          (pow_le_pow_left₀ (norm_nonneg _) hc _)
    _ = 2 * ρ ^ k := by ring

end DividedDiff

end TruthMines.QuadraticKreissPowerBounds
