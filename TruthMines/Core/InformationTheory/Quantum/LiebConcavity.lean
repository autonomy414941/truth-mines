module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TruthMines.Core.InformationTheory.Quantum.GeometricMean

/-!
# Lieb's Concavity Theorem and the Wigner–Yanase–Dyson Conjecture

Unconditional finite-dimensional proof of the complementary-exponent case of **Lieb's joint
concavity theorem** (Lieb 1973, *Adv. Math.* **11**, 267–288, Corollary 1.1). The proof uses the
Kubo–Ando geometric-mean bisection method (Ando 1979) without numerical integration or custom
axioms, and serves Target 2 of the `quantum-many-body-info` Core track:
- Spectral and continuity properties of Mathlib's `CFC.rpow` on complex matrices
  (`cfc_rpow_eq_spectral`, `continuous_rpow_exp_of_posDef`, `continuousOn_matrix_rpow_of_pos`,
  `transpose_rpow`);
- Kronecker compatibility of `CFC.sqrt` and `Ring.inverse`, yielding the exact geometric-mean
  exponent-bisection identity `geomMean_kronecker_rpow_of_posDef`:
  `(A^p ⊗ B^{1-p}) # (A^q ⊗ B^{1-q}) = A^{(p+q)/2} ⊗ B^{1-(p+q)/2}`;
- **Lieb's Concavity Theorem — Operator Kronecker Form (`lieb_concavity_kronecker`)**: for every
  `p ∈ [0, 1]`, `t ∈ [0, 1]`, and positive-semidefinite `A₁, A₂ ∈ M_ι(ℂ)_+`, `B₁, B₂ ∈ M_κ(ℂ)_+`,
  `(1 - t) (A₁^p ⊗ B₁^{1-p}) + t (A₂^p ⊗ B₂^{1-p}) ≤ ((1 - t) A₁ + t A₂)^p ⊗ ((1 - t) B₁ + t B₂)^{1-p}`;
- **Lieb's Concavity Theorem — Trace Form (`lieb_concavity_trace`, `lieb_concavity_trace_mul`)** and
  **Resolution of the Wigner–Yanase–Dyson Conjecture (`wigner_yanase_dyson_trace_concave`)**: for
  every rectangular `K : Matrix ι κ ℂ` and `p ∈ [0, 1]`,
  `(A, B) ↦ Re Tr(Kᴴ A^p K B^{1-p})` is jointly concave on `M_ι(ℂ)_+ × M_κ(ℂ)_+`; setting
  `B = A` gives the trace concavity underlying Wigner–Yanase–Dyson skew information.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder NNReal
open Filter Topology

namespace TruthMines.Core.InformationTheory.Quantum

section SpectralRpowAndKronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Spectral diagonalization of Mathlib's `CFC.rpow` (`A ^ p`) for positive-semidefinite `A`. -/
theorem cfc_rpow_eq_spectral {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (p : ℝ) :
    A ^ p =
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ p : ℝ) : ℂ)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

/-- Strict positivity is preserved under arbitrary real powers `A ^ p`. -/
theorem posDef_rpow_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (p : ℝ) :
    (A ^ p).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow A p hA.isStrictlyPositive)

/-- For fixed positive-definite `A`, `p ↦ A ^ p` is continuous on all of `ℝ`. -/
theorem continuous_rpow_exp_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    Continuous (fun p : ℝ => A ^ p) := by
  have hEq : (fun p : ℝ => A ^ p) =
      fun p =>
        (hA.posSemidef.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun i => (((hA.posSemidef.isHermitian.eigenvalues i) ^ p : ℝ) : ℂ)) *
          (hA.posSemidef.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    ext p i j
    rw [cfc_rpow_eq_spectral hA.posSemidef p]
  rw [hEq]
  refine Continuous.mul (Continuous.mul continuous_const ?_) continuous_const
  refine continuous_matrix fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    exact Complex.continuous_ofReal.comp
      (Real.continuous_const_rpow (hA.eigenvalues_pos i).ne')
  · simp [Matrix.diagonal, hij, continuous_const]

/-- For fixed `p > 0`, `A ↦ A ^ p` is continuous on the positive-semidefinite cone `{A | 0 ≤ A}`. -/
theorem continuousOn_matrix_rpow_of_pos {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun A : Matrix ι ι ℂ => A ^ p) {A | 0 ≤ A} := by
  let q : ℝ≥0 := ⟨p, hp.le⟩
  have hq : 0 < q := hp
  have hcont : ContinuousOn (fun A : Matrix ι ι ℂ => A ^ q) {A | 0 ≤ A} :=
    CFC.continuousOn_nnrpow q
  refine hcont.congr fun A _ => ?_
  exact (CFC.nnrpow_eq_rpow (a := A) hq).symm

/-- Matrix transpose commutes with `CFC.rpow` on positive-semidefinite matrices. -/
theorem transpose_rpow {B : Matrix κ κ ℂ} (hB : B.PosSemidef) (p : ℝ) :
    (B ^ p)ᵀ = (Bᵀ) ^ p := by
  let φ : Matrix κ κ ℂ →⋆ₐ[ℝ] Matrix κ κ ℂ :=
    { toFun := fun M => M.map star
      map_one' := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      map_mul' := fun M N => by ext i j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; simp
      map_add' := fun M N => by ext i j; simp
      commutes' := fun r => by
        ext i j
        by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h]
      map_star' := fun M => by
        ext i j; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }
  have hcont_φ : Continuous φ := by
    change Continuous (fun M : Matrix κ κ ℂ => M.map star)
    refine continuous_matrix fun i j => ?_
    have hentry : Continuous (fun M : Matrix κ κ ℂ => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact continuous_star.comp hentry
  have hcont_f : ContinuousOn (fun x : ℝ => x ^ p) (spectrum ℝ B) := by
    rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  have hφB_psd : (Bᵀ).PosSemidef := hB.transpose
  have hBt_eq : B.map star = Bᵀ := by
    ext i j
    have h := congrFun (congrFun hB.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using h
  have hBpt_eq : (B ^ p).map star = (B ^ p)ᵀ := by
    have hBp_herm : (B ^ p).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := B) (y := p))).isHermitian
    ext i j
    have h := congrFun (congrFun hBp_herm.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using h
  have hφB_sa : IsSelfAdjoint (φ B) := by
    change (B.map star)ᴴ = B.map star
    rw [hBt_eq]
    exact hφB_psd.isHermitian.eq
  have hmap := StarAlgHomClass.map_cfc (S := ℝ) φ (fun x : ℝ => x ^ p) B
    hcont_f hcont_φ hB.isHermitian.isSelfAdjoint hφB_sa
  rw [CFC.rpow_eq_cfc_real hφB_psd.nonneg, ← hBt_eq, ← hBpt_eq]
  change φ (B ^ p) = cfc (fun x : ℝ => x ^ p) (φ B)
  rw [CFC.rpow_eq_cfc_real hB.nonneg]
  exact hmap

/-- `CFC.sqrt` distributes over Kronecker products of positive-semidefinite matrices. -/
theorem cfc_sqrt_kronecker {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    CFC.sqrt (X ⊗ₖ Y) = CFC.sqrt X ⊗ₖ CFC.sqrt Y := by
  have hRX : (CFC.sqrt X).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have hRY : (CFC.sqrt Y).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)
  have hnn : 0 ≤ CFC.sqrt X ⊗ₖ CFC.sqrt Y := (hRX.kronecker hRY).nonneg
  have hsq : (CFC.sqrt X ⊗ₖ CFC.sqrt Y) * (CFC.sqrt X ⊗ₖ CFC.sqrt Y) = X ⊗ₖ Y := by
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self X hX, CFC.sqrt_mul_sqrt_self Y hY]
  exact CFC.sqrt_unique hsq hnn

-- The bisection uses arbitrary exponents, including the zero cases excluded by the CFC lemmas.
private theorem ringInverse_rpow_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (p : ℝ) :
    Ring.inverse (A ^ p) = A ^ (-p) := by
  by_cases hp : p = 0
  · subst p
    rw [neg_zero, CFC.rpow_zero A hA.posSemidef.nonneg, Ring.inverse_one]
  · exact CFC.inverse_rpow A p hp hA.isStrictlyPositive

private theorem cfc_sqrt_rpow_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (p : ℝ) :
    CFC.sqrt (A ^ p) = A ^ (p / 2) := by
  by_cases hp : p = 0
  · subst p
    rw [zero_div, CFC.rpow_zero A hA.posSemidef.nonneg, CFC.sqrt_one]
  · exact CFC.sqrt_rpow hA.isUnit hp

/-- **Geometric-Mean Exponent Bisection on Kronecker Powers**:
For positive-definite `A ∈ M_ι(ℂ)` and `B ∈ M_κ(ℂ)` and any `p, q ∈ ℝ`,
`geomMean (A^p ⊗ B^{1-p}) (A^q ⊗ B^{1-q}) = A^{(p+q)/2} ⊗ B^{1-(p+q)/2}`. -/
theorem geomMean_kronecker_rpow_of_posDef
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosDef) (hB : B.PosDef) (p q : ℝ) :
    geomMean ((A ^ p) ⊗ₖ (B ^ (1 - p))) ((A ^ q) ⊗ₖ (B ^ (1 - q))) =
      (A ^ ((p + q) / 2)) ⊗ₖ (B ^ (1 - (p + q) / 2)) := by
  let X : Matrix (ι × κ) (ι × κ) ℂ := (A ^ p) ⊗ₖ (B ^ (1 - p))
  let Y : Matrix (ι × κ) (ι × κ) ℂ := (A ^ q) ⊗ₖ (B ^ (1 - q))
  let M : Matrix (ι × κ) (ι × κ) ℂ := (A ^ ((q - p) / 2)) ⊗ₖ (B ^ ((p - q) / 2))
  have hAp : (A ^ p).PosDef := posDef_rpow_of_posDef hA p
  have hBp : (B ^ (1 - p)).PosDef := posDef_rpow_of_posDef hB (1 - p)
  have hM_nn : 0 ≤ M :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := (q - p) / 2))).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := B) (y := (p - q) / 2)))).nonneg
  have hsqrtX : CFC.sqrt X = (A ^ (p / 2)) ⊗ₖ (B ^ ((1 - p) / 2)) := by
    change CFC.sqrt ((A ^ p) ⊗ₖ (B ^ (1 - p))) = _
    rw [cfc_sqrt_kronecker (CFC.rpow_nonneg (a := A) (y := p))
        (CFC.rpow_nonneg (a := B) (y := 1 - p)),
      cfc_sqrt_rpow_of_posDef hA p, cfc_sqrt_rpow_of_posDef hB (1 - p)]
  have hsqrtX_inv : CFC.sqrt (Ring.inverse X) = (A ^ (-p / 2)) ⊗ₖ (B ^ (-(1 - p) / 2)) := by
    change CFC.sqrt (Ring.inverse ((A ^ p) ⊗ₖ (B ^ (1 - p)))) = _
    have hinv : Ring.inverse ((A ^ p) ⊗ₖ (B ^ (1 - p))) =
        Ring.inverse (A ^ p) ⊗ₖ Ring.inverse (B ^ (1 - p)) := by
      simpa only [Matrix.nonsing_inv_eq_ringInverse] using Matrix.inv_kronecker (A ^ p) (B ^ (1 - p))
    rw [hinv,
      ringInverse_rpow_of_posDef hA p, ringInverse_rpow_of_posDef hB (1 - p),
      cfc_sqrt_kronecker (CFC.rpow_nonneg (a := A) (y := -p))
        (CFC.rpow_nonneg (a := B) (y := -(1 - p))),
      cfc_sqrt_rpow_of_posDef hA (-p), cfc_sqrt_rpow_of_posDef hB (-(1 - p))]
  have hM_sq : M * M = CFC.conjSqrt (Ring.inverse X) Y := by
    simp only [CFC.conjSqrt_apply, hsqrtX_inv, M, Y]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← CFC.rpow_add hA.isUnit, ← CFC.rpow_add hB.isUnit,
      ← CFC.rpow_add hA.isUnit, ← CFC.rpow_add hB.isUnit,
      ← CFC.rpow_add hA.isUnit, ← CFC.rpow_add hB.isUnit]
    have he1 : (q - p) / 2 + (q - p) / 2 = -p / 2 + q + -p / 2 := by ring
    have he2 : (p - q) / 2 + (p - q) / 2 = -(1 - p) / 2 + (1 - q) + -(1 - p) / 2 := by ring
    rw [he1, he2]
  rw [geomMean_eq_of_conjSqrt_sq hM_nn hM_sq]
  simp only [CFC.conjSqrt_apply, hsqrtX, M]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← CFC.rpow_add hA.isUnit, ← CFC.rpow_add hA.isUnit,
    ← CFC.rpow_add hB.isUnit, ← CFC.rpow_add hB.isUnit]
  have hf1 : p / 2 + (q - p) / 2 + p / 2 = (p + q) / 2 := by ring
  have hf2 : (1 - p) / 2 + (p - q) / 2 + (1 - p) / 2 = 1 - (p + q) / 2 := by ring
  rw [hf1, hf2]

end SpectralRpowAndKronecker

section LiebConcavityTheorem

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Any closed subset of `ℝ` containing `0` and `1` and closed under midpoints `(p + q) / 2`
contains the entire unit interval `[0, 1]`. -/
private theorem mem_of_closed_midpoint_Icc {S : Set ℝ}
    (hClosed : IsClosed S) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hMid : ∀ {p q : ℝ}, p ∈ S → q ∈ S → (p + q) / 2 ∈ S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ∈ S := by
  have hDyadic : ∀ (m : ℕ) (k : ℕ), k ≤ 2 ^ m → ((k : ℝ) / (2 : ℝ) ^ m) ∈ S := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
      · simpa using h0
      · simpa using h1
    | succ m ih =>
      intro k hk
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · have hj : j ≤ 2 ^ m := by omega
        have heq : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (j : ℝ) / (2 : ℝ) ^ m := by
          push_cast; rw [pow_succ']; ring
        rw [heq]
        exact ih j hj
      · have hj1 : j + 1 ≤ 2 ^ m := by omega
        have hj0 : j ≤ 2 ^ m := Nat.le_of_succ_le hj1
        have heq :
            ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) =
              (((j : ℝ) / (2 : ℝ) ^ m) + (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) / 2 := by
          push_cast; rw [pow_succ']; ring
        rw [heq]
        exact hMid (ih j hj0) (ih (j + 1) hj1)
  let seq : ℕ → ℝ := fun m => ((Nat.floor (p * (2 : ℝ) ^ m) : ℕ) : ℝ) / (2 : ℝ) ^ m
  have hseq_mem : ∀ m : ℕ, seq m ∈ S := by
    intro m
    apply hDyadic m (Nat.floor (p * (2 : ℝ) ^ m))
    apply Nat.floor_le_of_le
    calc p * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hp1 (by positivity)
      _ = ((2 ^ m : ℕ) : ℝ) := by push_cast; ring
  have hseq_tendsto : Tendsto seq atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow0 : Tendsto (fun m : ℕ => ((1 / 2 : ℝ)) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at hpow0
    obtain ⟨N, hN⟩ := hpow0 ε hε
    refine ⟨N, fun m hm => ?_⟩
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hfl_le : ((Nat.floor (p * (2 : ℝ) ^ m) : ℕ) : ℝ) ≤ p * (2 : ℝ) ^ m :=
      Nat.floor_le (mul_nonneg hp0 h2m_pos.le)
    have hlt_fl : p * (2 : ℝ) ^ m - 1 < ((Nat.floor (p * (2 : ℝ) ^ m) : ℕ) : ℝ) := by
      linarith [Nat.lt_floor_add_one (p * (2 : ℝ) ^ m)]
    have hsub_le : seq m ≤ p := by
      dsimp [seq]
      exact (div_le_iff₀ h2m_pos).mpr hfl_le
    have hgt : p - (1 / 2 : ℝ) ^ m < seq m := by
      dsimp [seq]
      have h1 : (p * (2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m <
          ((Nat.floor (p * (2 : ℝ) ^ m) : ℕ) : ℝ) / (2 : ℝ) ^ m :=
        div_lt_div_of_pos_right hlt_fl h2m_pos
      have h2 : (p * (2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m = p - (1 / 2 : ℝ) ^ m := by
        rw [sub_div, mul_div_cancel_right₀ p h2m_pos.ne', one_div_pow]
      linarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsub_le), neg_sub]
    have hNm := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNm
    linarith
  exact hClosed.mem_of_tendsto hseq_tendsto (Eventually.of_forall hseq_mem)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem continuous_kronecker_pair :
    Continuous (fun P : Matrix ι ι ℂ × Matrix κ κ ℂ => P.1 ⊗ₖ P.2) := by
  refine continuous_matrix fun p q => ?_
  have hentry1 : Continuous (fun X : Matrix ι ι ℂ => X p.1 q.1) :=
    (continuous_apply q.1).comp (continuous_apply p.1)
  have hentry2 : Continuous (fun Y : Matrix κ κ ℂ => Y p.2 q.2) :=
    (continuous_apply q.2).comp (continuous_apply p.2)
  have h1 : Continuous (fun P : Matrix ι ι ℂ × Matrix κ κ ℂ => P.1 p.1 q.1) :=
    hentry1.comp continuous_fst
  have h2 : Continuous (fun P : Matrix ι ι ℂ × Matrix κ κ ℂ => P.2 p.2 q.2) :=
    hentry2.comp continuous_snd
  exact h1.mul h2

/-- Positive-definite case of Lieb's Kronecker concavity theorem. -/
theorem lieb_concavity_kronecker_posDef
    {A₁ A₂ : Matrix ι ι ℂ} {B₁ B₂ : Matrix κ κ ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • ((A₁ ^ p) ⊗ₖ (B₁ ^ (1 - p))) + t • ((A₂ ^ p) ⊗ₖ (B₂ ^ (1 - p))) ≤
      (((1 - t) • A₁ + t • A₂) ^ p) ⊗ₖ (((1 - t) • B₁ + t • B₂) ^ (1 - p)) := by
  let A : Matrix ι ι ℂ := (1 - t) • A₁ + t • A₂
  let B : Matrix κ κ ℂ := (1 - t) • B₁ + t • B₂
  have hA : A.PosDef := posDef_convex_comb hA₁ hA₂ ht0 ht1
  have hB : B.PosDef := posDef_convex_comb hB₁ hB₂ ht0 ht1
  let LHS : ℝ → Matrix (ι × κ) (ι × κ) ℂ :=
    fun q => (1 - t) • ((A₁ ^ q) ⊗ₖ (B₁ ^ (1 - q))) + t • ((A₂ ^ q) ⊗ₖ (B₂ ^ (1 - q)))
  let RHS : ℝ → Matrix (ι × κ) (ι × κ) ℂ :=
    fun q => (A ^ q) ⊗ₖ (B ^ (1 - q))
  have hcont_term : ∀ {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ},
      X.PosDef → Y.PosDef → Continuous (fun q : ℝ => (X ^ q) ⊗ₖ (Y ^ (1 - q))) := by
    intro X Y hX hY
    exact continuous_kronecker_pair.comp
      ((continuous_rpow_exp_of_posDef hX).prodMk
        ((continuous_rpow_exp_of_posDef hY).comp (continuous_const.sub continuous_id)))
  have hClosed : IsClosed {q : ℝ | LHS q ≤ RHS q} :=
    isClosed_le
      (((hcont_term hA₁ hB₁).const_smul (1 - t)).add ((hcont_term hA₂ hB₂).const_smul t))
      (hcont_term hA hB)
  have hZero : (0 : ℝ) ∈ {q : ℝ | LHS q ≤ RHS q} := by
    change LHS 0 ≤ RHS 0
    dsimp [LHS, RHS]
    rw [sub_zero,
      CFC.rpow_zero A₁ hA₁.posSemidef.nonneg, CFC.rpow_one B₁ hB₁.posSemidef.nonneg,
      CFC.rpow_zero A₂ hA₂.posSemidef.nonneg, CFC.rpow_one B₂ hB₂.posSemidef.nonneg,
      CFC.rpow_zero A hA.posSemidef.nonneg, CFC.rpow_one B hB.posSemidef.nonneg,
      ← Matrix.kronecker_smul, ← Matrix.kronecker_smul, ← Matrix.kronecker_add]
  have hOne : (1 : ℝ) ∈ {q : ℝ | LHS q ≤ RHS q} := by
    change LHS 1 ≤ RHS 1
    dsimp [LHS, RHS]
    rw [sub_self,
      CFC.rpow_one A₁ hA₁.posSemidef.nonneg, CFC.rpow_zero B₁ hB₁.posSemidef.nonneg,
      CFC.rpow_one A₂ hA₂.posSemidef.nonneg, CFC.rpow_zero B₂ hB₂.posSemidef.nonneg,
      CFC.rpow_one A hA.posSemidef.nonneg, CFC.rpow_zero B hB.posSemidef.nonneg,
      ← Matrix.smul_kronecker, ← Matrix.smul_kronecker, ← Matrix.add_kronecker]
  have hMid : ∀ {q₁ q₂ : ℝ},
      q₁ ∈ {q : ℝ | LHS q ≤ RHS q} → q₂ ∈ {q : ℝ | LHS q ≤ RHS q} →
        (q₁ + q₂) / 2 ∈ {q : ℝ | LHS q ≤ RHS q} := by
    intro q₁ q₂ hq₁ hq₂
    change LHS ((q₁ + q₂) / 2) ≤ RHS ((q₁ + q₂) / 2)
    have hX₁ : ((A₁ ^ q₁) ⊗ₖ (B₁ ^ (1 - q₁))).PosDef :=
      (posDef_rpow_of_posDef hA₁ q₁).kronecker (posDef_rpow_of_posDef hB₁ (1 - q₁))
    have hY₁ : ((A₁ ^ q₂) ⊗ₖ (B₁ ^ (1 - q₂))).PosDef :=
      (posDef_rpow_of_posDef hA₁ q₂).kronecker (posDef_rpow_of_posDef hB₁ (1 - q₂))
    have hX₂ : ((A₂ ^ q₁) ⊗ₖ (B₂ ^ (1 - q₁))).PosDef :=
      (posDef_rpow_of_posDef hA₂ q₁).kronecker (posDef_rpow_of_posDef hB₂ (1 - q₁))
    have hY₂ : ((A₂ ^ q₂) ⊗ₖ (B₂ ^ (1 - q₂))).PosDef :=
      (posDef_rpow_of_posDef hA₂ q₂).kronecker (posDef_rpow_of_posDef hB₂ (1 - q₂))
    have hLHS₁ : (LHS q₁).PosDef := posDef_convex_comb hX₁ hX₂ ht0 ht1
    have hLHS₂ : (LHS q₂).PosDef := posDef_convex_comb hY₁ hY₂ ht0 ht1
    have hRHS₁ : (RHS q₁).PosDef :=
      (posDef_rpow_of_posDef hA q₁).kronecker (posDef_rpow_of_posDef hB (1 - q₁))
    have hRHS₂ : (RHS q₂).PosDef :=
      (posDef_rpow_of_posDef hA q₂).kronecker (posDef_rpow_of_posDef hB (1 - q₂))
    calc LHS ((q₁ + q₂) / 2)
        = (1 - t) • geomMean ((A₁ ^ q₁) ⊗ₖ (B₁ ^ (1 - q₁))) ((A₁ ^ q₂) ⊗ₖ (B₁ ^ (1 - q₂))) +
            t • geomMean ((A₂ ^ q₁) ⊗ₖ (B₂ ^ (1 - q₁))) ((A₂ ^ q₂) ⊗ₖ (B₂ ^ (1 - q₂))) := by
            dsimp [LHS]
            rw [geomMean_kronecker_rpow_of_posDef hA₁ hB₁ q₁ q₂,
              geomMean_kronecker_rpow_of_posDef hA₂ hB₂ q₁ q₂]
      _ ≤ geomMean (LHS q₁) (LHS q₂) :=
            geomMean_concave hX₁ hX₂ hY₁ hY₂ ht0 ht1
      _ ≤ geomMean (RHS q₁) (RHS q₂) :=
            geomMean_mono hLHS₁ hRHS₁ hLHS₂ hRHS₂ hq₁ hq₂
      _ = RHS ((q₁ + q₂) / 2) :=
            geomMean_kronecker_rpow_of_posDef hA hB q₁ q₂
  exact mem_of_closed_midpoint_Icc hClosed hZero hOne hMid hp0 hp1

private theorem posDef_add_pos_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (M + δ • (1 : Matrix α α ℂ)).PosDef := by
  have h1 : (δ • (1 : Matrix α α ℂ)).PosDef := Matrix.PosDef.one.smul hδ
  rw [add_comm]
  exact h1.add_posSemidef hM

private theorem tendsto_rpow_add_inv_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : 0 ≤ M) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (M + ((n : ℝ) + 1)⁻¹ • (1 : Matrix α α ℂ)) ^ r) atTop (𝓝 (M ^ r)) := by
  have hε_tendsto : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpert :
      Tendsto (fun n : ℕ => M + ((n : ℝ) + 1)⁻¹ • (1 : Matrix α α ℂ)) atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add (hε_tendsto.smul_const (1 : Matrix α α ℂ))
  have hmem : ∀ n : ℕ,
      M + ((n : ℝ) + 1)⁻¹ • (1 : Matrix α α ℂ) ∈ {X : Matrix α α ℂ | 0 ≤ X} := fun n =>
    (posDef_add_pos_smul_one (Matrix.nonneg_iff_posSemidef.mp hM) (by positivity)).posSemidef.nonneg
  have hcont := (continuousOn_matrix_rpow_of_pos (ι := α) hr).continuousWithinAt hM
  exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hpert (Eventually.of_forall hmem))

/-- **Kronecker operator form of complementary-exponent Lieb concavity**.
This is the operator form of the trace inequality in the case `p + q = 1` of Lieb (1973),
Corollary 1.1.
For every `p ∈ [0, 1]`, `t ∈ [0, 1]`, and positive-semidefinite `A₁, A₂ ∈ M_ι(ℂ)_+`,
`B₁, B₂ ∈ M_κ(ℂ)_+`,
`(1 - t) (A₁^p ⊗ B₁^{1-p}) + t (A₂^p ⊗ B₂^{1-p}) ≤ ((1 - t) A₁ + t A₂)^p ⊗ ((1 - t) B₁ + t B₂)^{1-p}`. -/
theorem lieb_concavity_kronecker
    {A₁ A₂ : Matrix ι ι ℂ} {B₁ B₂ : Matrix κ κ ℂ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • ((A₁ ^ p) ⊗ₖ (B₁ ^ (1 - p))) + t • ((A₂ ^ p) ⊗ₖ (B₂ ^ (1 - p))) ≤
      (((1 - t) • A₁ + t • A₂) ^ p) ⊗ₖ (((1 - t) • B₁ + t • B₂) ^ (1 - p)) := by
  have hA : 0 ≤ (1 - t) • A₁ + t • A₂ :=
    add_nonneg (smul_nonneg (sub_nonneg.mpr ht1) hA₁) (smul_nonneg ht0 hA₂)
  have hB : 0 ≤ (1 - t) • B₁ + t • B₂ :=
    add_nonneg (smul_nonneg (sub_nonneg.mpr ht1) hB₁) (smul_nonneg ht0 hB₂)
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [sub_zero,
      CFC.rpow_zero A₁ hA₁, CFC.rpow_one B₁ hB₁,
      CFC.rpow_zero A₂ hA₂, CFC.rpow_one B₂ hB₂,
      CFC.rpow_zero _ hA, CFC.rpow_one _ hB,
      ← Matrix.kronecker_smul, ← Matrix.kronecker_smul, ← Matrix.kronecker_add]
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · rw [sub_self,
      CFC.rpow_one A₁ hA₁, CFC.rpow_zero B₁ hB₁,
      CFC.rpow_one A₂ hA₂, CFC.rpow_zero B₂ hB₂,
      CFC.rpow_one _ hA, CFC.rpow_zero _ hB,
      ← Matrix.smul_kronecker, ← Matrix.smul_kronecker, ← Matrix.add_kronecker]
  · have hq_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp [ε]; positivity
    have htend_kron : ∀ {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ} (hX : 0 ≤ X) (hY : 0 ≤ Y),
        Tendsto (fun n : ℕ =>
            ((X + ε n • (1 : Matrix ι ι ℂ)) ^ p) ⊗ₖ ((Y + ε n • (1 : Matrix κ κ ℂ)) ^ (1 - p)))
          atTop (𝓝 ((X ^ p) ⊗ₖ (Y ^ (1 - p)))) := by
      intro X Y hX hY
      exact (continuous_kronecker_pair.tendsto _).comp
        ((tendsto_rpow_add_inv_smul_one hX hp_pos).prodMk_nhds
          (tendsto_rpow_add_inv_smul_one hY hq_pos))
    have htend_LHS :
        Tendsto (fun n : ℕ =>
            (1 - t) • (((A₁ + ε n • 1) ^ p) ⊗ₖ ((B₁ + ε n • 1) ^ (1 - p))) +
              t • (((A₂ + ε n • 1) ^ p) ⊗ₖ ((B₂ + ε n • 1) ^ (1 - p))))
          atTop (𝓝 ((1 - t) • ((A₁ ^ p) ⊗ₖ (B₁ ^ (1 - p))) + t • ((A₂ ^ p) ⊗ₖ (B₂ ^ (1 - p))))) :=
      ((htend_kron hA₁ hB₁).const_smul (1 - t)).add ((htend_kron hA₂ hB₂).const_smul t)
    have htend_RHS :
        Tendsto (fun n : ℕ =>
            ((((1 - t) • A₁ + t • A₂) + ε n • 1) ^ p) ⊗ₖ
              ((((1 - t) • B₁ + t • B₂) + ε n • 1) ^ (1 - p)))
          atTop (𝓝 ((((1 - t) • A₁ + t • A₂) ^ p) ⊗ₖ (((1 - t) • B₁ + t • B₂) ^ (1 - p)))) :=
      htend_kron hA hB
    refine le_of_tendsto_of_tendsto htend_LHS htend_RHS (Eventually.of_forall fun n => ?_)
    dsimp only
    have hconvA :
        (1 - t) • (A₁ + ε n • (1 : Matrix ι ι ℂ)) + t • (A₂ + ε n • (1 : Matrix ι ι ℂ)) =
          ((1 - t) • A₁ + t • A₂) + ε n • (1 : Matrix ι ι ℂ) := by
      rw [smul_add, smul_add, smul_smul, smul_smul]
      ext i j
      simp [Complex.real_smul]
      ring
    have hconvB :
        (1 - t) • (B₁ + ε n • (1 : Matrix κ κ ℂ)) + t • (B₂ + ε n • (1 : Matrix κ κ ℂ)) =
          ((1 - t) • B₁ + t • B₂) + ε n • (1 : Matrix κ κ ℂ) := by
      rw [smul_add, smul_add, smul_smul, smul_smul]
      ext k₁ k₂
      simp [Complex.real_smul]
      ring
    rw [← hconvA, ← hconvB]
    exact lieb_concavity_kronecker_posDef
      (posDef_add_pos_smul_one (Matrix.nonneg_iff_posSemidef.mp hA₁) (hε_pos n))
      (posDef_add_pos_smul_one (Matrix.nonneg_iff_posSemidef.mp hA₂) (hε_pos n))
      (posDef_add_pos_smul_one (Matrix.nonneg_iff_posSemidef.mp hB₁) (hε_pos n))
      (posDef_add_pos_smul_one (Matrix.nonneg_iff_posSemidef.mp hB₂) (hε_pos n))
      hp0 hp1 ht0 ht1

omit [DecidableEq ι] [DecidableEq κ] in
/-- Vectorization quadratic-form identity:
`⟨vec(K), (X ⊗ Yᵀ) vec(K)⟩ = Tr(Kᴴ X K Y)` for any rectangular `K : Matrix ι κ ℂ`. -/
theorem vec_dotProduct_kronecker_transpose
    (K : Matrix ι κ ℂ) (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    star (fun q : ι × κ => K q.1 q.2) ⬝ᵥ ((X ⊗ₖ Yᵀ) *ᵥ fun q : ι × κ => K q.1 q.2) =
      (Kᴴ * X * K * Y).trace := by
  change star (Matrix.vec Kᵀ) ⬝ᵥ ((X ⊗ₖ Yᵀ) *ᵥ Matrix.vec Kᵀ) = _
  rw [Matrix.kronecker_mulVec_vec, Matrix.star_vec_dotProduct_vec]
  have htr : ((Kᵀ)ᴴ)ᵀ = Kᴴ := by ext i j; rfl
  calc
    _ = ((((Kᵀ)ᴴ) * (Yᵀ * Kᵀ * Xᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = ((X * (K * Y)) * Kᴴ).trace := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, htr]
    _ = _ := by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (X * (K * Y)) Kᴴ

/-- **Rectangular trace form of Lieb's joint concavity theorem** (Lieb 1973, Corollary 1.1,
complementary exponents `p` and `1 - p`).
For every rectangular matrix `K : Matrix ι κ ℂ`, `p ∈ [0, 1]`, `t ∈ [0, 1]`, and
positive-semidefinite `A₁, A₂ ∈ M_ι(ℂ)_+`, `B₁, B₂ ∈ M_κ(ℂ)_+`,
`(1 - t) Re Tr(Kᴴ A₁^p K B₁^{1-p}) + t Re Tr(Kᴴ A₂^p K B₂^{1-p}) ≤ Re Tr(Kᴴ ((1 - t) A₁ + t A₂)^p K ((1 - t) B₁ + t B₂)^{1-p})`. -/
theorem lieb_concavity_trace
    (K : Matrix ι κ ℂ)
    {A₁ A₂ : Matrix ι ι ℂ} {B₁ B₂ : Matrix κ κ ℂ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (Kᴴ * (A₁ ^ p) * K * (B₁ ^ (1 - p))).trace.re +
        t * (Kᴴ * (A₂ ^ p) * K * (B₂ ^ (1 - p))).trace.re ≤
      (Kᴴ * (((1 - t) • A₁ + t • A₂) ^ p) * K * (((1 - t) • B₁ + t • B₂) ^ (1 - p))).trace.re := by
  have hB₁_psd : B₁.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hB₁
  have hB₂_psd : B₂.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hB₂
  have hB_psd : ((1 - t) • B₁ + t • B₂).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp
      (add_nonneg (smul_nonneg (sub_nonneg.mpr ht1) hB₁) (smul_nonneg ht0 hB₂))
  have hkron := lieb_concavity_kronecker hA₁ hA₂ hB₁_psd.transpose.nonneg hB₂_psd.transpose.nonneg
    hp0 hp1 ht0 ht1
  have hconv_tr :
      (1 - t) • B₁ᵀ + t • B₂ᵀ = ((1 - t) • B₁ + t • B₂)ᵀ := by
    ext k₁ k₂
    simp [Complex.real_smul]
  rw [hconv_tr, ← transpose_rpow hB₁_psd (1 - p), ← transpose_rpow hB₂_psd (1 - p),
    ← transpose_rpow hB_psd (1 - p)] at hkron
  let v : ι × κ → ℂ := fun q => K q.1 q.2
  have hpsd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hkron)
  have hquad : 0 ≤ (star v ⬝ᵥ
      ((((((1 - t) • A₁ + t • A₂) ^ p) ⊗ₖ (((1 - t) • B₁ + t • B₂) ^ (1 - p))ᵀ) -
        ((1 - t) • ((A₁ ^ p) ⊗ₖ (B₁ ^ (1 - p))ᵀ) + t • ((A₂ ^ p) ⊗ₖ (B₂ ^ (1 - p))ᵀ))) *ᵥ v)).re :=
    (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
  have hsmul_vec : ∀ (r : ℝ) (M : Matrix (ι × κ) (ι × κ) ℂ),
      (star v ⬝ᵥ ((r • M) *ᵥ v)).re = r * (star v ⬝ᵥ (M *ᵥ v)).re := by
    intro r M
    have hrc : r • M = ((r : ℝ) : ℂ) • M := by ext q₁ q₂; simp [Complex.real_smul]
    rw [hrc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp [Complex.mul_re]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.add_mulVec, dotProduct_add,
    Complex.sub_re, Complex.add_re, hsmul_vec (1 - t), hsmul_vec t,
    vec_dotProduct_kronecker_transpose, vec_dotProduct_kronecker_transpose,
    vec_dotProduct_kronecker_transpose] at hquad
  linarith

/-- Specialization of `lieb_concavity_trace` to `K = 1`:
`(A, B) ↦ Re Tr(A^p B^{1-p})` is jointly concave on `M_ι(ℂ)_+ × M_ι(ℂ)_+` for `p ∈ [0, 1]`. -/
theorem lieb_concavity_trace_mul
    {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (A₁ ^ p * B₁ ^ (1 - p)).trace.re + t * (A₂ ^ p * B₂ ^ (1 - p)).trace.re ≤
      (((1 - t) • A₁ + t • A₂) ^ p * ((1 - t) • B₁ + t • B₂) ^ (1 - p)).trace.re := by
  simpa using lieb_concavity_trace (1 : Matrix ι ι ℂ) hA₁ hA₂ hB₁ hB₂ hp0 hp1 ht0 ht1

/-- **Trace concavity in the Wigner–Yanase–Dyson conjecture** (the diagonal specialization
of complementary-exponent Lieb joint concavity).
For every `K : Matrix ι ι ℂ` and `p ∈ [0, 1]`, the Wigner–Yanase–Dyson correlation functional
`ρ ↦ Re Tr(Kᴴ ρ^p K ρ^{1-p})` is concave on `{ρ : Matrix ι ι ℂ | 0 ≤ ρ}`. -/
theorem wigner_yanase_dyson_trace_concave
    (K : Matrix ι ι ℂ) {ρ₁ ρ₂ : Matrix ι ι ℂ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (Kᴴ * (ρ₁ ^ p) * K * (ρ₁ ^ (1 - p))).trace.re +
        t * (Kᴴ * (ρ₂ ^ p) * K * (ρ₂ ^ (1 - p))).trace.re ≤
      (Kᴴ * (((1 - t) • ρ₁ + t • ρ₂) ^ p) * K * (((1 - t) • ρ₁ + t • ρ₂) ^ (1 - p))).trace.re :=
  lieb_concavity_trace K hρ₁ hρ₂ hρ₁ hρ₂ hp0 hp1 ht0 ht1

end LiebConcavityTheorem

end TruthMines.Core.InformationTheory.Quantum
