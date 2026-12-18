module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TruthMines.Core.Resolvent

/-!
# Discrete-Time Kreiss Constants, Divided Differences, and Banach Power Bounds

Shared operator-theoretic foundations for discrete-time Kreiss power bounds across complex normed
and Banach spaces (LeVeque–Trefethen, *BIT* 24, 1984; Spijker, *BIT* 31, 1991):

- **Kreiss constants and arbitrary-norm multipliers**: `IsKreissBounded`, `kreissConstant`,
  `powerSup`, `normKreissMultiplier`, `arbitraryNormKreissConstant`, lower bound `1 ≤ K` on
  nontrivial spaces, radial contraction stability `η • A` (`η ∈ (0, 1)`), spectral disk containment,
  eigenvector/annihilator root localization (`norm_le_one_of_mul_eq_zero_of_isKreissBounded`),
  radial scaling limit (`le_of_mul_pow_le_for_Ioo`), and finite-dimensional ratio reductions
  (`powerSup_div_kreissConstant_le_of_norm_pow_le`, `normKreissMultiplier_le_of_norm_pow_le`,
  `arbitraryNormKreissConstant_eq_of_normKreissMultiplier_eq`).
- **Commuting linear factors, quadratic annihilation, and divided differences**:
  `linear_factor_comm`, `IsAnnihilatedByQuadratic`, `isAnnihilatedByQuadratic_iff_exists_roots`,
  `isAnnihilatedByQuadratic_of_finrank_le_two`, first-order power divided differences `dividedDiff`
  with symmetry, telescoping, norm bounds, and Newton/resolvent operator identities
  (`pow_eq_smul_one_add_dividedDiff`, `sub_smul_eq_resolvent`), plus radial optimization and
  quadratic binomial tail estimates (`banach_radial_bound`, `pow_le_inv_sq_of_ge_two`).
- **All-dimension Banach first-power Cauchy bound and nilpotent shift lower bounds**:
  `norm_le_four_mul_of_banach` (`‖A‖ ≤ 4 * K`) and universal finite-dimensional index-`(m + 1)`
  nilpotent rescaling lower bounds (`normKreissMultiplier_ge_of_finrank_ge`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal Real

namespace TruthMines.Core.OperatorTheory.Kreiss

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A bounded complex linear operator `A` satisfies the discrete-time Kreiss bound with constant
`K` if every `z : ℂ` with `1 < ‖z‖` lies in `resolventSet ℂ A` and satisfies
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

/-- The operator-norm Kreiss multiplier `C_{‖·‖}(E) = sup_{𝒦(A) < ∞} M(A) / 𝒦(A)` on a complex
normed space `E`. -/
noncomputable def normKreissMultiplier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℝ≥0∞ :=
  ⨆ (A : E →L[ℂ] E) (_ : kreissConstant A ≠ ⊤), powerSup A / kreissConstant A

/-- The universal `d`-dimensional arbitrary-norm Kreiss constant
`C(d) = sup_{dim_ℂ E = d} C_{‖·‖}(E)`, ranging over all `d`-dimensional complex normed spaces
`E : Type`. -/
noncomputable def arbitraryNormKreissConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ (E : Type) (ng : NormedAddCommGroup E)
    (ns : @NormedSpace ℂ E _ ng.toSeminormedAddCommGroup)
    (_ : @FiniteDimensional ℂ E _ ng.toAddCommGroup ns.toModule)
    (_ : @Module.finrank ℂ E _ ng.toAddCommGroup.toAddCommMonoid ns.toModule = d),
    @normKreissMultiplier E ng ns

/-- An operator `A : E →L[ℂ] E` is annihilated by a quadratic polynomial if there exists a nonzero
complex polynomial `p` of degree at most `2` such that `p(A) = 0`. -/
def IsAnnihilatedByQuadratic (A : E →L[ℂ] E) : Prop :=
  ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 2 ∧ Polynomial.aeval A p = 0

/-- The first-order power divided difference `q_k(a, c) = ∑_{j=0}^{k-1} a^{k-1-j} c^j`. -/
def dividedDiff (a c : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * c ^ j

end Definitions

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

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

/-- For a Kreiss-bounded operator, every element of `spectrum ℂ A` has norm at most `1`. -/
theorem norm_le_one_of_mem_spectrum_of_isKreissBounded {A : E →L[ℂ] E} {K : ℝ}
    (hK : IsKreissBounded A K) {a : ℂ} (ha : a ∈ spectrum ℂ A) : ‖a‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  exact ha (hK a hgt).1

/-- If `(A - r • 1) * B = 0` for a nonzero operator `B` and `IsKreissBounded A K`, then any
nonzero vector in the range of `B` is an `r`-eigenvector of `A`, forcing `‖r‖ ≤ 1`. -/
theorem norm_le_one_of_mul_eq_zero_of_isKreissBounded {A B : E →L[ℂ] E} {K : ℝ} {r : ℂ}
    (hA : IsKreissBounded A K) (hzero : (A - r • (1 : E →L[ℂ] E)) * B = 0) (hB : B ≠ 0) :
    ‖r‖ ≤ 1 := by
  have hex : ∃ x : E, B x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hB (ContinuousLinearMap.ext hall)
  obtain ⟨x, hx⟩ := hex
  have heig : A (B x) = r • (B x) := by
    have h0 := congrArg (fun (L : E →L[ℂ] E) => L x) hzero
    change A (B x) - r • (B x) = 0 at h0
    exact sub_eq_zero.mp h0
  exact norm_le_one_of_mem_spectrum_of_isKreissBounded hA
    (TruthMines.Core.mem_spectrum_of_eigenvector A hx heig)

private theorem one_sub_mul_le_pow {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * ε ≤ (1 - ε) ^ n
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_mul_le_pow hε0 hε1 m
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - ε)
      have hquad : 0 ≤ (m : ℝ) * ε ^ 2 := by positivity
      calc 1 - ((m + 1 : ℕ) : ℝ) * ε
          ≤ (1 - (m : ℝ) * ε) * (1 - ε) := by push_cast; linarith
        _ ≤ (1 - ε) ^ m * (1 - ε) := hmul
        _ = (1 - ε) ^ (m + 1) := by rw [pow_succ]

/-- Radial scaling limit: if `η ^ k * x ≤ M` for all `η ∈ (0, 1)` with `0 ≤ M`, then `x ≤ M`. -/
theorem le_of_mul_pow_le_for_Ioo {x M : ℝ} (k : ℕ) (hM : 0 ≤ M)
    (h : ∀ η : ℝ, 0 < η → η < 1 → η ^ k * x ≤ M) : x ≤ M := by
  by_contra hgt
  push Not at hgt
  have hxpos : 0 < x := by linarith
  rcases k with _ | m
  · have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    simp only [pow_zero, one_mul] at hhalf
    linarith
  · set n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos m
    set ε : ℝ := min (1 / 2) ((x - M) / (2 * (n : ℝ) * x))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_rhs : ε ≤ (x - M) / (2 * (n : ℝ) * x) := min_le_right _ _
    have hbound := h (1 - ε) (by linarith) (by linarith)
    have hbern := one_sub_mul_le_pow hε_pos.le (by linarith) n
    have hstep1 : (1 - (n : ℝ) * ε) * x ≤ (1 - ε) ^ n * x :=
      mul_le_mul_of_nonneg_right hbern hxpos.le
    have hmul_ε : (n : ℝ) * ε * x ≤ (x - M) / 2 := by
      have hden : 0 < 2 * (n : ℝ) * x := by positivity
      have h1 : ε * (2 * (n : ℝ) * x) ≤ x - M := (le_div_iff₀ hden).mp hε_le_rhs
      linarith
    linarith

/-- Uniform linear power bound `‖A ^ k‖ ≤ C * K` across all `1 ≤ K` implies
`powerSup A / kreissConstant A ≤ ENNReal.ofReal C` for every finite-Kreiss-constant operator `A`
(handling subsingleton spaces automatically). -/
theorem powerSup_div_kreissConstant_le_of_norm_pow_le {A : E →L[ℂ] E} {C : ℝ}
    (hfin : kreissConstant A ≠ ⊤)
    (hbound : ∀ K : ℝ, 1 ≤ K → IsKreissBounded A K → ∀ k : ℕ, ‖A ^ k‖ ≤ C * K) :
    powerSup A / kreissConstant A ≤ ENNReal.ofReal C := by
  by_cases hnt : Nontrivial E
  · set K : ℝ := (kreissConstant A).toReal
    have hA : IsKreissBounded A K := isKreissBounded_toReal hfin
    have hK1 : 1 ≤ K := one_le_of_isKreissBounded hA
    have hKpos : 0 < K := by linarith
    have hKA_eq : kreissConstant A = ENNReal.ofReal K := (ENNReal.ofReal_toReal hfin).symm
    have hpow_le : powerSup A ≤ ENNReal.ofReal (C * K) :=
      iSup_le fun k => ENNReal.ofReal_le_ofReal (hbound K hK1 hA k)
    calc powerSup A / kreissConstant A
        ≤ ENNReal.ofReal (C * K) / ENNReal.ofReal K := by
          rw [hKA_eq]; exact ENNReal.div_le_div_right hpow_le (ENNReal.ofReal K)
      _ = ENNReal.ofReal ((C * K) / K) := (ENNReal.ofReal_div_of_pos hKpos).symm
      _ = ENNReal.ofReal C := by rw [mul_div_cancel_right₀ _ hKpos.ne']
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hpow0 : powerSup A = 0 := by
      unfold powerSup
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have h0 : A ^ k = 0 := Subsingleton.elim _ _
      simp [h0]
    rw [hpow0, ENNReal.zero_div]
    exact bot_le

/-- Uniform linear power bound `‖A ^ k‖ ≤ C * K` on `E` implies
`normKreissMultiplier E ≤ ENNReal.ofReal C`. -/
theorem normKreissMultiplier_le_of_norm_pow_le (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] {C : ℝ}
    (hbound : ∀ (A : E →L[ℂ] E) (K : ℝ), 1 ≤ K → IsKreissBounded A K →
      ∀ k : ℕ, ‖A ^ k‖ ≤ C * K) :
    normKreissMultiplier E ≤ ENNReal.ofReal C :=
  iSup_le fun A => iSup_le fun hfin =>
    powerSup_div_kreissConstant_le_of_norm_pow_le hfin (hbound A)

/-- If every `d`-dimensional complex normed space `E : Type` has `normKreissMultiplier E = C`,
then `arbitraryNormKreissConstant d = C` (witnessed by `EuclideanSpace ℂ (Fin d)`). -/
theorem arbitraryNormKreissConstant_eq_of_normKreissMultiplier_eq (d : ℕ) (C : ℝ≥0∞)
    (h : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = d → normKreissMultiplier E = C) :
    arbitraryNormKreissConstant d = C := by
  apply le_antisymm
  · refine iSup_le fun E => iSup_le fun ng => iSup_le fun ns =>
      iSup_le fun fd => iSup_le fun hdim => ?_
    exact (@h E ng ns fd hdim).le
  · let E₀ : Type := EuclideanSpace ℂ (Fin d)
    have hdim₀ : Module.finrank ℂ E₀ = d := by simp [E₀]
    have heq₀ : normKreissMultiplier E₀ = C := h E₀ hdim₀
    rw [← heq₀]
    exact le_iSup_of_le E₀ <|
      le_iSup_of_le inferInstance <|
        le_iSup_of_le inferInstance <|
          le_iSup_of_le inferInstance <|
            le_iSup_of_le hdim₀ le_rfl

end BasicProperties

section AnnihilationAndDividedDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Linear factors `(A - r • 1)` and `(A - s • 1)` commute in `E →L[ℂ] E`. -/
theorem linear_factor_comm (A : E →L[ℂ] E) (r s : ℂ) :
    (A - r • (1 : E →L[ℂ] E)) * (A - s • (1 : E →L[ℂ] E)) =
      (A - s • (1 : E →L[ℂ] E)) * (A - r • (1 : E →L[ℂ] E)) := by
  simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_smul, mul_comm r s]
  abel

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
      have hc0 : p.coeff 0 ≠ 0 := fun hc => hp0 (by rw [hpC, hc, map_zero])
      rw [hpC, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hAp
      have h10 : (1 : E →L[ℂ] E) = 0 := by
        have := congrArg ((p.coeff 0)⁻¹ • ·) hAp
        simpa [smul_smul, inv_mul_cancel₀ hc0] using this
      calc (A - (0 : ℂ) • 1) * (A - (0 : ℂ) • 1)
          = (A - (0 : ℂ) • 1) * (A - (0 : ℂ) • 1) * 1 := (mul_one _).symm
        _ = 0 := by rw [h10, mul_zero]
    · have hndeg : p.degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree hp0, h1]; simp
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hndeg
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ha
      have hq0 : q ≠ 0 := fun h0 => hp0 (by rw [hq, h0, mul_zero])
      have hqdeg : q.natDegree = 0 := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq0
        rw [← hq, h1, Polynomial.natDegree_X_sub_C] at this
        omega
      let q0 : ℂ := q.coeff 0
      have hqC : q = Polynomial.C q0 := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
      have hq0ne : q0 ≠ 0 := fun h0 => hq0 (by rw [hqC, h0, map_zero])
      have hlin : p = Polynomial.C q0 * (Polynomial.X - Polynomial.C a) := by
        rw [hq, hqC, mul_comm]
      have hAa : A - a • 1 = 0 := by
        rw [hlin, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul] at hAp
        have := congrArg (q0⁻¹ • ·) hAp
        simpa [smul_smul, inv_mul_cancel₀ hq0ne] using this
      exact ⟨a, a, by rw [hAa, zero_mul]⟩
    · have hndeg : p.degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree hp0, h2]; simp
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hndeg
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ha
      have hq0 : q ≠ 0 := fun h0 => hp0 (by rw [hq, h0, mul_zero])
      have hqdeg : q.natDegree = 1 := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq0
        rw [← hq, h2, Polynomial.natDegree_X_sub_C] at this
        omega
      have hqndeg : q.degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree hq0, hqdeg]; simp
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q hqndeg
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 hc
      have hr0 : r ≠ 0 := fun h0 => hq0 (by rw [hr, h0, mul_zero])
      have hrdeg : r.natDegree = 0 := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hr0
        rw [← hr, hqdeg, Polynomial.natDegree_X_sub_C] at this
        omega
      let r0 : ℂ := r.coeff 0
      have hrC : r = Polynomial.C r0 := Polynomial.eq_C_of_natDegree_eq_zero hrdeg
      have hrc0 : r0 ≠ 0 := fun h0 => hr0 (by rw [hrC, h0, map_zero])
      have hfac : p = Polynomial.C r0 *
          ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C c)) := by
        rw [hq, hr, hrC]; ring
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

/-- Exact Newton divided-difference power identity for any operator annihilated by
`(A - a • 1) * (A - c • 1) = 0`. -/
theorem pow_eq_smul_one_add_dividedDiff {A : E →L[ℂ] E} {a c : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0) (n : ℕ) :
    A ^ n = c ^ n • (1 : E →L[ℂ] E) + dividedDiff a c n • (A - c • (1 : E →L[ℂ] E)) := by
  have hmul : A * (A - c • (1 : E →L[ℂ] E)) = a • (A - c • (1 : E →L[ℂ] E)) := by
    have h1 : A * (A - c • (1 : E →L[ℂ] E)) - a • (A - c • (1 : E →L[ℂ] E)) = 0 := by
      simpa [sub_mul, smul_mul_assoc, one_mul] using hfac
    exact sub_eq_zero.mp h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_add, mul_smul_comm, mul_one, mul_smul_comm, hmul, smul_smul,
      dividedDiff_succ, add_smul, pow_succ']
    have hA : c ^ n • A = (c * c ^ n) • (1 : E →L[ℂ] E) + c ^ n • (A - c • (1 : E →L[ℂ] E)) := by
      rw [smul_sub, smul_smul, mul_comm c (c ^ n), add_sub_cancel]
    rw [hA, mul_comm (dividedDiff a c n) a]
    abel

/-- Single-point resolvent expression for `A - c • 1` when `(A - a • 1) * (A - c • 1) = 0`. -/
theorem sub_smul_eq_resolvent {A : E →L[ℂ] E} {a c z : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hz : z ∈ resolventSet ℂ A) :
    A - c • (1 : E →L[ℂ] E) =
      ((z - a) * (z - c)) • resolvent A z - (z - a) • (1 : E →L[ℂ] E) := by
  have hident :
      (algebraMap ℂ (E →L[ℂ] E) z - A) * (A - c • (1 : E →L[ℂ] E)) =
        ((z - a) * (z - c)) • (1 : E →L[ℂ] E) -
          (z - a) • (algebraMap ℂ (E →L[ℂ] E) z - A) := by
    have h1 : algebraMap ℂ (E →L[ℂ] E) z - A =
        (z - a) • (1 : E →L[ℂ] E) - (A - a • (1 : E →L[ℂ] E)) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_smul]
      abel
    rw [h1, sub_mul, hfac, sub_zero, smul_mul_assoc, one_mul, ← h1,
      Algebra.algebraMap_eq_smul_one, mul_smul, smul_sub, smul_sub, sub_smul z c, smul_sub]
    abel
  have hmul := congrArg (resolvent A z * ·) hident
  rw [← mul_assoc, TruthMines.Core.resolvent_mul_eq_one hz, one_mul, mul_sub, mul_smul_comm,
    mul_one, mul_smul_comm, TruthMines.Core.resolvent_mul_eq_one hz] at hmul
  exact hmul

/-- Optimal radial probe choice minimizing `(h + s)(h + D + s) / s + (h + s)` over `s > 0`
at `s = √(h (h + D) / 2)`. -/
theorem banach_radial_bound {h D B : ℝ}
    (hh : 0 < h) (hD : 0 ≤ D)
    (hB : ∀ s : ℝ, 0 < s → B ≤ (h + s) * (h + D + s) / s + (h + s)) :
    B ≤ 3 * h + D + 2 * Real.sqrt (2 * h * (h + D)) := by
  have hhD : 0 < h + D := by linarith
  have harg : 0 < h * (h + D) / 2 := by positivity
  set s : ℝ := Real.sqrt (h * (h + D) / 2)
  have hspos : 0 < s := Real.sqrt_pos.mpr harg
  have hssq : s ^ 2 = h * (h + D) / 2 := Real.sq_sqrt harg.le
  have hBs := hB s hspos
  have heq : (h + s) * (h + D + s) / s + (h + s) = 3 * h + D + 4 * s := by
    field_simp [hspos.ne']
    nlinarith [hssq]
  have h4s : 4 * s = 2 * Real.sqrt (2 * h * (h + D)) := by
    have h4eq : 2 * Real.sqrt (h * (h + D) / 2) = Real.sqrt (2 * h * (h + D)) := by
      calc 2 * Real.sqrt (h * (h + D) / 2)
          = Real.sqrt (2 ^ 2) * Real.sqrt (h * (h + D) / 2) := by rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (2 ^ 2 * (h * (h + D) / 2)) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt (2 * h * (h + D)) := by congr 1; ring
    dsimp [s]
    linarith
  linarith

private theorem one_add_quad_le_pow {t : ℝ} (ht : 0 ≤ t) :
    ∀ k : ℕ, 1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 2 ≤ (1 + t) ^ k
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_quad_le_pow ht m
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + t)
      have hcub : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 3 := by
        rcases m with _ | n
        · norm_num
        · push_cast
          exact mul_nonneg
            (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num))
            (by positivity)
      rw [pow_succ (1 + t) m, Nat.cast_add, Nat.cast_one]
      linarith [show (1 + (m : ℝ) * t + ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 2) * (1 + t) =
        (1 + ((m : ℝ) + 1) * t + ((((m : ℝ) + 1) * (((m : ℝ) + 1) - 1)) / 2) * t ^ 2) +
          ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 3 by ring]

/-- Quadratic binomial tail bound `ρ ^ k ≤ 1 / (1 + (k (1 - ρ) / ρ) / 2) ^ 2` for `2 ≤ k` and
`0 < ρ < 1`. -/
theorem pow_le_inv_sq_of_ge_two {ρ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ρ ^ k ≤ 1 / (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2 := by
  set t : ℝ := (1 - ρ) / ρ
  have ht : 0 ≤ t := by positivity
  have h1t : 1 + t = ρ⁻¹ := by
    dsimp [t]; field_simp; ring
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbin := one_add_quad_le_pow ht k
  rw [h1t, inv_pow] at hbin
  have hquad :
      (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2
        ≤ 1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 2 := by
    have hdiff :
        1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 2
          - (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2
          = ((k : ℝ) * ((k : ℝ) - 2) / 4) * t ^ 2 := by
      have hkt : (k : ℝ) * (1 - ρ) / ρ = (k : ℝ) * t := by dsimp [t]; ring
      rw [hkt]; ring
    have hnn : 0 ≤ ((k : ℝ) * ((k : ℝ) - 2) / 4) * t ^ 2 := by
      have hksub : 0 ≤ (k : ℝ) - 2 := by linarith
      positivity
    linarith
  have hle_inv : (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2 ≤ (ρ ^ k)⁻¹ := hquad.trans hbin
  have hden_pos : 0 < (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2 := by positivity
  have hpow_pos : 0 < ρ ^ k := pow_pos hρ0 k
  rw [le_div_iff₀ hden_pos]
  calc ρ ^ k * (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2
      ≤ ρ ^ k * (ρ ^ k)⁻¹ := mul_le_mul_of_nonneg_left hle_inv hpow_pos.le
    _ = 1 := mul_inv_cancel₀ hpow_pos.ne'

end AnnihilationAndDividedDiff

section BanachFirstPowerAndNilpotentLowerBounds

/-- All-dimension Banach-space first-power Kreiss bound: if `A` is a bounded operator on a
complex Banach space with `IsKreissBounded A K` and `1 ≤ K`, then `‖A‖ ≤ 4 * K`. -/
theorem norm_le_four_mul_of_banach {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} {K : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) :
    ‖A‖ ≤ 4 * K := by
  have _ : 0 ≤ K := zero_le_one.trans hK
  let g : ℂ → (E →L[ℂ] E) := fun w => Ring.inverse (1 - (w / 2) • A)
  have hunit : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, IsUnit (1 - (w / 2) • A) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw2_ne : w / 2 ≠ 0 := div_ne_zero hw0 (by norm_num)
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hnorm : ‖(w / 2)⁻¹‖ = 2 / ‖w‖ := by
        rw [norm_inv, norm_div, Complex.norm_ofNat, inv_div]
      have hgt : 1 < ‖(w / 2)⁻¹‖ := by
        rw [hnorm, one_lt_div hwpos]
        linarith
      exact (TruthMines.Core.isUnit_one_sub_smul_iff hw2_ne).mpr (hA _ hgt).1
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    have hinv : DifferentiableAt ℂ (fun ζ : ℂ => Ring.inverse (1 - ζ • A)) (w / 2) :=
      TruthMines.Core.differentiableAt_ringInverse_one_sub_smul A (hunit w hw)
    have hdiv : DifferentiableAt ℂ (fun z : ℂ => z / 2) w :=
      differentiableAt_id.div_const (2 : ℂ)
    exact (hinv.comp w hdiv).differentiableWithinAt
  have hcauchy : ∮ z in C((0 : ℂ), 1), (1 / (z - 0) ^ 2) • g z =
      (2 * ↑π * Complex.I) • deriv g 0 :=
    hg_diff.deriv_eq_smul_circleIntegral zero_lt_one
  have hderiv_eq : deriv g 0 =
      (2 * ↑π * Complex.I)⁻¹ • ∮ z in C((0 : ℂ), 1), (1 / (z - 0) ^ 2) • g z := by
    rw [hcauchy, inv_smul_smul₀ Complex.two_pi_I_ne_zero]
  have hcircle_bound : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖(1 / (z - 0) ^ 2) • g z‖ ≤ 2 * K := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; norm_num at hz
    have hz2_ne : z / 2 ≠ 0 := div_ne_zero hz0 (by norm_num)
    have hinv_norm : ‖(z / 2)⁻¹‖ = 2 := by
      rw [norm_inv, norm_div, hz, Complex.norm_ofNat]; norm_num
    have hgt : 1 < ‖(z / 2)⁻¹‖ := by rw [hinv_norm]; norm_num
    obtain ⟨hres, hbound⟩ := hA _ hgt
    rw [hinv_norm] at hbound
    have hgz : g z = (z / 2)⁻¹ • resolvent A (z / 2)⁻¹ :=
      TruthMines.Core.ringInverse_one_sub_smul hz2_ne hres
    rw [norm_smul, sub_zero, norm_div, norm_one, norm_pow, hz, one_pow, div_one, one_mul,
      hgz, norm_smul, hinv_norm]
    linarith
  have hderiv_norm : ‖deriv g 0‖ ≤ 2 * K := by
    rw [hderiv_eq]
    simpa using circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      zero_le_one hcircle_bound
  have hg_deriv : HasDerivAt g ((1 / 2 : ℂ) • A) 0 := by
    have h0 := TruthMines.Core.hasDerivAt_ringInverse_one_sub_smul_zero A
    have hdiv : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
    exact h0.scomp_of_eq (0 : ℂ) hdiv (by simp)
  rw [hg_deriv.deriv, norm_smul] at hderiv_norm
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf] at hderiv_norm
  linarith

private theorem poly_amgm_bound :
    ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → x ^ m * ((m : ℝ) + 1 - (m : ℝ) * x) ≤ 1
  | 0, x, _ => by simp
  | m + 1, x, hx => by
      have ih := poly_amgm_bound m hx
      have h1 : 0 ≤ x * (1 - x ^ m * ((m : ℝ) + 1 - (m : ℝ) * x)) :=
        mul_nonneg hx (sub_nonneg.mpr ih)
      have h2 : 0 ≤ (1 - x) * (1 - x ^ (m + 1)) := by
        rcases le_total x 1 with hle | hge
        · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (pow_le_one₀ hx hle))
        · have hge_pow : 1 ≤ x ^ (m + 1) := one_le_pow₀ hge
          nlinarith
      have hid : 1 - x ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) * x) =
          x * (1 - x ^ m * ((m : ℝ) + 1 - (m : ℝ) * x)) + (1 - x) * (1 - x ^ (m + 1)) := by
        push_cast
        ring
      linarith

private theorem nilpotent_radial_envelope (m : ℕ) {r : ℝ} (hr : 1 < r) :
    (r - 1) * r⁻¹ ^ (m + 1) ≤ (m : ℝ) ^ m / ((m + 1 : ℝ) ^ (m + 1)) := by
  have hr0 : 0 < r := by linarith
  rcases m with _ | n
  · simp only [Nat.cast_zero, pow_zero, zero_add, pow_one, div_one]
    rw [← div_eq_mul_inv, div_le_one hr0]
    linarith
  · set k : ℕ := n + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hk1_pos : (0 : ℝ) < ((k : ℝ) + 1) := by linarith
    let x : ℝ := ((k : ℝ) + 1) / ((k : ℝ) * r)
    have hx_nn : 0 ≤ x := by positivity
    have hpoly := poly_amgm_bound k hx_nn
    have hscale_pos : 0 < (k : ℝ) ^ k / (((k : ℝ) + 1) ^ (k + 1)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpoly hscale_pos.le
    rw [mul_one] at hmul
    have hrew : ((k : ℝ) ^ k / (((k : ℝ) + 1) ^ (k + 1))) *
        (x ^ k * ((k : ℝ) + 1 - (k : ℝ) * x)) = (r - 1) * r⁻¹ ^ (k + 1) := by
      dsimp only [x]
      rw [div_pow, mul_pow]
      have hkp_ne : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk_pos.ne'
      have hk1p_ne : ((k : ℝ) + 1) ^ k ≠ 0 := pow_ne_zero k hk1_pos.ne'
      have hrp_ne : r ^ k ≠ 0 := pow_ne_zero k hr0.ne'
      rw [pow_succ ((k : ℝ) + 1) k, pow_succ r⁻¹ k, inv_pow]
      field_simp [hk_pos.ne', hk1_pos.ne', hr0.ne', hkp_ne, hk1p_ne, hrp_ne]
    rw [← hrew]
    simpa [k] using hmul

private theorem mul_truncGeom_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : E →L[ℂ] E) {z : ℂ} (hz : z ≠ 0) :
    ∀ d : ℕ,
      (algebraMap ℂ (E →L[ℂ] E) z - N) *
          (∑ j ∈ Finset.range d, (z⁻¹ ^ (j + 1)) • N ^ j) =
        1 - (z⁻¹ ^ d) • N ^ d ∧
      (∑ j ∈ Finset.range d, (z⁻¹ ^ (j + 1)) • N ^ j) *
          (algebraMap ℂ (E →L[ℂ] E) z - N) =
        1 - (z⁻¹ ^ d) • N ^ d
  | 0 => by simp
  | d + 1 => by
      obtain ⟨ihl, ihr⟩ := mul_truncGeom_eq N hz d
      have hc : z * z⁻¹ ^ (d + 1) = z⁻¹ ^ d := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      have hc' : z⁻¹ ^ (d + 1) * z = z⁻¹ ^ d := by
        rw [pow_succ, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      constructor
      · rw [Finset.sum_range_succ, mul_add, ihl, Algebra.algebraMap_eq_smul_one,
          sub_mul, smul_mul_smul_comm, one_mul, hc, mul_smul_comm, ← pow_succ']
        abel
      · rw [Finset.sum_range_succ, add_mul, ihr, Algebra.algebraMap_eq_smul_one,
          mul_sub, smul_mul_smul_comm, mul_one, hc', smul_mul_assoc, ← pow_succ]
        abel

private theorem resolvent_of_pow_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {N : E →L[ℂ] E} (hNd : N ^ d = 0) {z : ℂ} (hz : z ≠ 0) :
    z ∈ resolventSet ℂ N ∧
      resolvent N z = ∑ j ∈ Finset.range d, (z⁻¹ ^ (j + 1)) • N ^ j := by
  let Rz : E →L[ℂ] E := ∑ j ∈ Finset.range d, (z⁻¹ ^ (j + 1)) • N ^ j
  obtain ⟨hl, hr⟩ := mul_truncGeom_eq N hz d
  rw [hNd, smul_zero, sub_zero] at hl hr
  have hres : z ∈ resolventSet ℂ N := ⟨⟨_, Rz, hl, hr⟩, rfl⟩
  exact ⟨hres, TruthMines.Core.ringInverse_eq_of_mul_eq_one hl hr⟩

private theorem normKreissMultiplier_ge_of_pow_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (hm : 1 ≤ m) {N : E →L[ℂ] E} (hNm1 : N ^ (m + 1) = 0) (hNm : N ^ m ≠ 0) :
    ENNReal.ofReal (((m + 1 : ℝ) ^ (m + 1)) / ((m : ℝ) ^ m)) ≤ normKreissMultiplier E := by
  have hNm_pos : 0 < ‖N ^ m‖ := norm_pos_iff.mpr hNm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
  set Cm : ℝ := ((m + 1 : ℝ) ^ (m + 1)) / ((m : ℝ) ^ m)
  have hCm_pos : 0 < Cm := by positivity
  have hCm_inv : (m : ℝ) ^ m / ((m + 1 : ℝ) ^ (m + 1)) = Cm⁻¹ := by
    dsimp only [Cm]; rw [inv_div]
  by_contra hlt
  push Not at hlt
  have hfin : normKreissMultiplier E ≠ ⊤ := ne_top_of_lt hlt
  set μ : ℝ := (normKreissMultiplier E).toReal
  have hμ_nn : 0 ≤ μ := ENNReal.toReal_nonneg
  have hμ_eq : normKreissMultiplier E = ENNReal.ofReal μ := (ENNReal.ofReal_toReal hfin).symm
  have hμ_lt : μ < Cm := by
    rw [hμ_eq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hCm_pos).mp hlt
  let δ : ℝ := (1 - μ * Cm⁻¹) * ‖N ^ m‖
  have h1μ : 0 < 1 - μ * Cm⁻¹ := by
    have : μ * Cm⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hCm_pos]; exact hμ_lt
    linarith
  have hδ_pos : 0 < δ := mul_pos h1μ hNm_pos
  let c : ℕ → ℝ := fun j => (j : ℝ) ^ j / ((j + 1 : ℝ) ^ (j + 1))
  have hc_nn : ∀ j, 0 ≤ c j := fun j => by dsimp only [c]; positivity
  let L : ℝ := ∑ j ∈ Finset.range m, c j * ‖N ^ j‖
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun j _ => mul_nonneg (hc_nn j) (norm_nonneg _)
  let b : ℝ := max 1 ((μ * L + 1) / δ + 1)
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hb_gt : (μ * L + 1) / δ < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let A : E →L[ℂ] E := (b : ℂ) • N
  have hAm1 : A ^ (m + 1) = 0 := by dsimp only [A]; rw [smul_pow, hNm1, smul_zero]
  let Kb : ℝ := L * b ^ (m - 1) + Cm⁻¹ * b ^ m * ‖N ^ m‖
  have hKb_pos : 0 < Kb := by
    have h1 : 0 ≤ L * b ^ (m - 1) := by positivity
    have h2 : 0 < Cm⁻¹ * b ^ m * ‖N ^ m‖ := by positivity
    linarith
  have hA_K : IsKreissBounded A Kb := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    obtain ⟨hres, hreq⟩ := resolvent_of_pow_eq_zero hAm1 hz0
    refine ⟨hres, ?_⟩
    rw [hreq]
    set r : ℝ := ‖z‖
    have hr1 : 1 < r := hz
    have hsum_norm :
        ‖∑ j ∈ Finset.range (m + 1), (z⁻¹ ^ (j + 1)) • A ^ j‖ ≤
          ∑ j ∈ Finset.range (m + 1), r⁻¹ ^ (j + 1) * (b ^ j * ‖N ^ j‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      dsimp only [A, r]
      rw [smul_pow, norm_smul, norm_pow, norm_inv, norm_smul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
    calc (r - 1) * ‖∑ j ∈ Finset.range (m + 1), (z⁻¹ ^ (j + 1)) • A ^ j‖
        ≤ (r - 1) * ∑ j ∈ Finset.range (m + 1), r⁻¹ ^ (j + 1) * (b ^ j * ‖N ^ j‖) :=
          mul_le_mul_of_nonneg_left hsum_norm (by linarith)
      _ = ∑ j ∈ Finset.range (m + 1), ((r - 1) * r⁻¹ ^ (j + 1)) * (b ^ j * ‖N ^ j‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range (m + 1), c j * (b ^ j * ‖N ^ j‖) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (nilpotent_radial_envelope j hr1) (by positivity)
      _ = (∑ j ∈ Finset.range m, c j * (b ^ j * ‖N ^ j‖)) + c m * (b ^ m * ‖N ^ m‖) :=
          Finset.sum_range_succ _ m
      _ ≤ L * b ^ (m - 1) + Cm⁻¹ * b ^ m * ‖N ^ m‖ := by
          have hcm : c m * (b ^ m * ‖N ^ m‖) = Cm⁻¹ * b ^ m * ‖N ^ m‖ := by
            dsimp only [c]; rw [hCm_inv]; ring
          rw [hcm]
          refine add_le_add ?_ le_rfl
          rw [show L * b ^ (m - 1) = ∑ j ∈ Finset.range m, (c j * ‖N ^ j‖) * b ^ (m - 1) from
            Finset.sum_mul _ _ _]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m - 1 := by
            have := Finset.mem_range.mp hj; omega
          have hbj : b ^ j ≤ b ^ (m - 1) := pow_le_pow_right₀ hb1 hjm
          calc c j * (b ^ j * ‖N ^ j‖) = (c j * ‖N ^ j‖) * b ^ j := by ring
            _ ≤ (c j * ‖N ^ j‖) * b ^ (m - 1) :=
                mul_le_mul_of_nonneg_left hbj (mul_nonneg (hc_nn j) (norm_nonneg _))
  have hKA_le : kreissConstant A ≤ ENNReal.ofReal Kb :=
    (kreissConstant_le_ofReal_iff hKb_pos.le).mpr hA_K
  have hKA_fin : kreissConstant A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKA_le
  have hPA_ge : ENNReal.ofReal (b ^ m * ‖N ^ m‖) ≤ powerSup A := by
    have hAm_norm : ‖A ^ m‖ = b ^ m * ‖N ^ m‖ := by
      dsimp only [A]
      rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
    rw [← hAm_norm]
    exact le_iSup (fun k : ℕ => ENNReal.ofReal ‖A ^ k‖) m
  have hdiv_ge : ENNReal.ofReal ((b ^ m * ‖N ^ m‖) / Kb) ≤ powerSup A / kreissConstant A := by
    rw [ENNReal.ofReal_div_of_pos hKb_pos]
    exact ENNReal.div_le_div hPA_ge hKA_le
  have hle_μ : ENNReal.ofReal ((b ^ m * ‖N ^ m‖) / Kb) ≤ ENNReal.ofReal μ := by
    rw [← hμ_eq]
    exact hdiv_ge.trans (le_iSup₂
      (f := fun (T : E →L[ℂ] E) (_ : kreissConstant T ≠ ⊤) => powerSup T / kreissConstant T)
      A hKA_fin)
  have hreal_le : (b ^ m * ‖N ^ m‖) / Kb ≤ μ :=
    (ENNReal.ofReal_le_ofReal_iff hμ_nn).mp hle_μ
  have hmul_le : b ^ m * ‖N ^ m‖ ≤ μ * Kb := (div_le_iff₀ hKb_pos).mp hreal_le
  have hpow_split : b ^ m = b ^ (m - 1) * b := by
    have hsub : m - 1 + 1 = m := by omega
    rw [← pow_succ, hsub]
  have hbm1_pos : 0 < b ^ (m - 1) := pow_pos hb_pos (m - 1)
  have hlin_le : δ * b * b ^ (m - 1) ≤ (μ * L) * b ^ (m - 1) := by
    dsimp only [δ, Kb] at hmul_le ⊢
    rw [hpow_split] at hmul_le
    linarith
  have hδb_le : δ * b ≤ μ * L := le_of_mul_le_mul_right hlin_le hbm1_pos
  have hδb_gt : μ * L + 1 < δ * b := by
    have := (div_lt_iff₀ hδ_pos).mp hb_gt
    linarith
  linarith

/-- **Universal finite-dimensional nilpotent shift lower bound**: on every finite-dimensional
complex normed space `E` with `1 ≤ m` and `m + 1 ≤ Module.finrank ℂ E`,
`(m + 1)^{m + 1} / m^m ≤ normKreissMultiplier E`. -/
theorem normKreissMultiplier_ge_of_finrank_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (hm : 1 ≤ m) (hdim : m + 1 ≤ Module.finrank ℂ E) :
    ENNReal.ofReal (((m + 1 : ℝ) ^ (m + 1)) / ((m : ℝ) ^ m)) ≤ normKreissMultiplier E := by
  let B := Module.finBasis ℂ E
  let L : E →ₗ[ℂ] E := B.constr ℂ fun i =>
    if h : 0 < (i : ℕ) ∧ (i : ℕ) ≤ m then B ⟨(i : ℕ) - 1, by omega⟩ else 0
  let N : E →L[ℂ] E := L.toContinuousLinearMap
  have hL_apply : ∀ i : Fin (Module.finrank ℂ E),
      L (B i) = if h : 0 < (i : ℕ) ∧ (i : ℕ) ≤ m then B ⟨(i : ℕ) - 1, by omega⟩ else 0 :=
    fun i => B.constr_basis ℂ _ i
  have hpow_le_m : ∀ (t : ℕ) (k : ℕ) (hk : k ≤ m),
      (L ^ t) (B ⟨k, by omega⟩) =
        if ht : t ≤ k then B ⟨k - t, by omega⟩ else 0 := by
    intro t
    induction t with
    | zero =>
        intro k hk
        simp
    | succ t ih =>
        intro k hk
        rw [pow_succ', Module.End.mul_apply, ih k hk]
        by_cases ht : t ≤ k
        · simp only [ht, ↓reduceDIte]
          rw [hL_apply]
          by_cases ht1 : t + 1 ≤ k
          · have hpos : 0 < k - t ∧ k - t ≤ m := by omega
            simp only [hpos, ht1, ↓reduceDIte]
            congr 1
          · have hnot : ¬ (0 < k - t ∧ k - t ≤ m) := by omega
            simp only [hnot, ht1, ↓reduceDIte]
        · have ht1 : ¬ (t + 1 ≤ k) := by omega
          simp only [ht, ht1, ↓reduceDIte, map_zero]
  have hLm1 : L ^ (m + 1) = 0 := by
    refine B.ext fun i => ?_
    rw [LinearMap.zero_apply]
    by_cases him : (i : ℕ) ≤ m
    · have hi_eq : i = ⟨(i : ℕ), i.isLt⟩ := Fin.ext rfl
      rw [hi_eq, hpow_le_m (m + 1) (i : ℕ) him]
      have hnot : ¬ (m + 1 ≤ (i : ℕ)) := by omega
      simp only [hnot, ↓reduceDIte]
    · rw [pow_succ, Module.End.mul_apply, hL_apply]
      have hnot : ¬ (0 < (i : ℕ) ∧ (i : ℕ) ≤ m) := by omega
      simp only [hnot, ↓reduceDIte, map_zero]
  have hclm_pow : ∀ (t : ℕ) (x : E), (N ^ t) x = (L ^ t) x := by
    intro t
    induction t with
    | zero => intro x; rfl
    | succ t ih =>
        intro x
        rw [pow_succ', pow_succ']
        change N ((N ^ t) x) = L ((L ^ t) x)
        rw [ih]
        rfl
  have hNm1 : N ^ (m + 1) = 0 := by
    ext x
    rw [hclm_pow, hLm1, LinearMap.zero_apply, zero_apply]
  have hNm : N ^ m ≠ 0 := by
    intro h0
    let im : Fin (Module.finrank ℂ E) := ⟨m, by omega⟩
    have happ := congrArg (fun (T : E →L[ℂ] E) => T (B im)) h0
    rw [hclm_pow, zero_apply] at happ
    have hval := hpow_le_m m m le_rfl
    simp only [le_refl, ↓reduceDIte, Nat.sub_self] at hval
    dsimp only [im] at happ
    rw [hval] at happ
    exact B.ne_zero ⟨0, by omega⟩ happ
  exact normKreissMultiplier_ge_of_pow_eq_zero hm hNm1 hNm

end BanachFirstPowerAndNilpotentLowerBounds

end TruthMines.Core.OperatorTheory.Kreiss
