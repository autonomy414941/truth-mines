/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Finset.Powerset
public import TruthMines.GapMeasureUniqueness.GapProperties

/-!
# Tensor-Power Indexing, Discrete Fourier Product Frames, and Histogram Fibers

This module constructs the combinatorial and linear-algebraic infrastructure on `(m + 2)`-fold
tensor powers `ℂ^d ⊗ ℂ^{tensorPowDim d m}` (`N = m + 2` copies of `ℂ^d`, with copy `0` as the
system and copies `1, …, m + 1` as the environment):

1. **Discrete Fourier Transform Basis** (`dftFrame d`): the orthonormal basis of `ℂ^d` whose entries
   all satisfy `‖(dftFrame d j).ofLp a‖² = 1 / d`, together with its `(m + 1)`-fold product basis
   `dftProdFrame d m = productOrthonormalFrame (fun _ => dftFrame d)` satisfying
   `‖(dftProdFrame d m j).ofLp k‖² = (1 / d)^{m + 1}` for all `j, k`.
2. **Tuple Equivalences and Diagonal Tensor Powers** (`envTupleEquiv`, `totTupleEquiv`,
   `kron_tensorPowDensity_diag_mat`): explicit bijections `Fin (tensorPowDim d m) ≃ (Fin (m + 1) → Fin d)`
   and `Fin (d * tensorPowDim d m) ≃ (Fin (m + 2) → Fin d)` under which
   `(diag p).kron (tensorPowDensity (diag p) m)` is diagonal with `(idx, idx)` entry
   `∏ t : Fin (m + 2), p (totTupleEquiv d m idx t) = ∏ a : Fin d, (p a)^{histOfIdx d m idx a}`.
3. **Inhabited Histogram Fibers and Block-Diagonal Unitaries** (`ActiveHist`, `Fiber`,
   `fiberSlice`, `assembleFibers`, `blockUnitary`, `conj_blockUnitary_kron_tensorPow_diag`):
   partition of `Fin (d * tensorPowDim d m)` into nonempty histogram fibers `Fiber d m w` on which
   `ρ_tot` acts as a scalar, so every `blockUnitary U` commutes with `ρ_tot`.
4. **Fiber Counting, Permutation Symmetry, and Multinomial Variance** (`card_fiber_ge_of_nonmono`,
   `card_fiber_sysIdx_mul_eq`, `sum_multinomial_var_eq`):
   * Non-monochromatic fibers satisfy `m + 2 ≤ Fintype.card (Fiber d m w)`.
   * First-coordinate incidence satisfies
     `(m + 2) * #{x ∈ Fiber d m w : sysIdx x.1 = a} = |Fiber d m w| * w.1 a`.
   * Exact multinomial variance identity
     `∑ idx, (∏ t, p (τ_idx t)) * (histOfIdx idx a / (m + 2) - p a)² = p a * (1 - p a) / (m + 2)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Set Finset
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder ENNReal NNReal

namespace TruthMines.GapMeasureUniqueness

/-! ## Discrete Fourier Transform Orthonormal Basis `dftFrame d` -/

/-- The `j`-th Discrete Fourier Transform vector in `ℂ^d` (`d ≥ 1`):
`(dftVec d j)_a = d^{-1/2} exp(2πi a j / d)`. -/
noncomputable def dftVec (d : ℕ) (j : Fin d) : CHilbert d :=
  WithLp.toLp 2 fun a : Fin d =>
    (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp ((((2 * Real.pi * ((a.1 : ℝ) * (j.1 : ℝ)) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)

theorem norm_sq_dftVec_apply {d : ℕ} [NeZero d] (j a : Fin d) :
    ‖(dftVec d j).ofLp a‖ ^ 2 = 1 / (d : ℝ) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  dsimp only [dftVec]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt hd_pos.le, one_div]

private theorem geom_sum_mul_sub_one (z : ℂ) :
    ∀ n : ℕ, (z - 1) * (∑ r ∈ Finset.range n, z ^ r) = z ^ n - 1
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_sum_mul_sub_one z n]
    ring

theorem orthonormal_dftVec (d : ℕ) [NeZero d] : Orthonormal ℂ (dftVec d) := by
  have hd_ne : d ≠ 0 := NeZero.ne d
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd_ne)
  have hd_cne : ((d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  let Δ : ℝ := (j₂.1 : ℝ) - (j₁.1 : ℝ)
  let ω : ℂ := Complex.exp ((((2 * Real.pi * Δ / (d : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hterm : ∀ a : Fin d,
      (dftVec d j₂).ofLp a * star ((dftVec d j₁).ofLp a) =
        ((1 / (d : ℝ) : ℝ) : ℂ) * ω ^ a.1 := by
    intro a
    dsimp only [dftVec, ω, Δ]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hconj_exp :
        (starRingEnd ℂ) (Complex.exp
          ((((2 * Real.pi * ((a.1 : ℝ) * (j₁.1 : ℝ)) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp
          ((-(((2 * Real.pi * ((a.1 : ℝ) * (j₁.1 : ℝ)) / (d : ℝ)) : ℝ)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [hconj_exp]
    have hmul_scale : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) =
        ((1 / (d : ℝ) : ℝ) : ℂ) := by
      norm_cast
      rw [← sq, inv_pow, Real.sq_sqrt hd_pos.le, one_div]
    have hexp_pow :
        Complex.exp ((((2 * Real.pi * ((a.1 : ℝ) * (j₂.1 : ℝ)) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp
            ((-(((2 * Real.pi * ((a.1 : ℝ) * (j₁.1 : ℝ)) / (d : ℝ)) : ℝ)) : ℂ) * Complex.I) =
        (Complex.exp
          ((((2 * Real.pi * ((j₂.1 : ℝ) - (j₁.1 : ℝ)) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ a.1 := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hd_cne]
      ring
    calc
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp ((((2 * Real.pi * ((a.1 : ℝ) * (j₂.1 : ℝ)) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) *
        ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp
            ((-(((2 * Real.pi * ((a.1 : ℝ) * (j₁.1 : ℝ)) / (d : ℝ)) : ℝ)) : ℂ) * Complex.I))
          = ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) *
              (Complex.exp
                ((((2 * Real.pi * ((a.1 : ℝ) * (j₂.1 : ℝ)) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) *
              Complex.exp
                ((-(((2 * Real.pi * ((a.1 : ℝ) * (j₁.1 : ℝ)) / (d : ℝ)) : ℝ)) : ℂ) * Complex.I)) := by
            ring
      _ = ((1 / (d : ℝ) : ℝ) : ℂ) *
            (Complex.exp
              ((((2 * Real.pi * ((j₂.1 : ℝ) - (j₁.1 : ℝ)) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ a.1 := by
            rw [hmul_scale, hexp_pow]
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r => ω ^ r)]
  by_cases hj : j₁ = j₂
  · subst hj
    have hω1 : ω = 1 := by
      dsimp only [ω, Δ]
      simp
    rw [hω1]
    simp only [↓reduceIte, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    field_simp [hd_cne]
  · simp only [hj, ↓reduceIte]
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      dsimp only [ω] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have him := congr_arg Complex.im hn
      have hlhs : ((((2 * Real.pi * Δ / (d : ℝ)) : ℝ) : ℂ) * Complex.I).im =
          2 * Real.pi * Δ / (d : ℝ) := by simp
      have hnr : ((n : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
        have : (n : ℂ) * (2 * ↑Real.pi * Complex.I) =
            (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this]; simp
      rw [hlhs, hnr] at him
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hΔ_eq : Δ = (n : ℝ) * (d : ℝ) := by
        have h2 : Δ / (d : ℝ) = (n : ℝ) := by
          apply mul_left_cancel₀ hpi_ne
          linear_combination him
        exact (div_eq_iff hd_pos.ne').mp h2
      have hΔ_lt : |Δ| < (d : ℝ) := by
        dsimp only [Δ]
        rw [abs_sub_lt_iff]
        have h1lt : (j₁.1 : ℝ) < d := Nat.cast_lt.mpr j₁.2
        have h2lt : (j₂.1 : ℝ) < d := Nat.cast_lt.mpr j₂.2
        have h1nn : 0 ≤ (j₁.1 : ℝ) := Nat.cast_nonneg _
        have h2nn : 0 ≤ (j₂.1 : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
      by_cases hn0 : n = 0
      · rw [hn0, Int.cast_zero, zero_mul] at hΔ_eq
        have hj_val : (j₂.1 : ℝ) = (j₁.1 : ℝ) := sub_eq_zero.mp hΔ_eq
        exact hj (Fin.ext (Nat.cast_injective hj_val).symm)
      · have hn_ge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
          exact_mod_cast this
        have hge : (d : ℝ) ≤ |Δ| := by
          rw [hΔ_eq, abs_mul, abs_of_pos hd_pos]
          nlinarith
        linarith
    have hω_pow : ω ^ d = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(j₂.1 : ℤ) - (j₁.1 : ℤ), ?_⟩
      dsimp only [Δ]
      push_cast
      field_simp [hd_cne]
    have hgeom := geom_sum_mul_sub_one ω d
    rw [hω_pow, sub_self] at hgeom
    have hsum0 : ∑ r ∈ Finset.range d, ω ^ r = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne1)
    rw [hsum0, mul_zero]

/-- The Discrete Fourier Transform orthonormal basis of `ℂ^d` (`d ≥ 1`). -/
noncomputable def dftFrame (d : ℕ) [NeZero d] : OrthonormalFrame d :=
  have hon := orthonormal_dftVec d
  OrthonormalBasis.mk hon
    (by
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne d))
      rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank]
      simp)

@[simp]
theorem dftFrame_apply {d : ℕ} [NeZero d] (j : Fin d) :
    dftFrame d j = dftVec d j := by
  simp [dftFrame]

theorem norm_sq_dftFrame_apply {d : ℕ} [NeZero d] (j a : Fin d) :
    ‖(dftFrame d j).ofLp a‖ ^ 2 = 1 / (d : ℝ) := by
  rw [dftFrame_apply, norm_sq_dftVec_apply]

/-- Homogeneous `(m + 1)`-fold DFT product orthonormal basis `B_DFT^{⊗(m+1)}` on
`ℂ^{tensorPowDim d m}`. -/
noncomputable def dftProdFrame (d : ℕ) [NeZero d] (m : ℕ) :
    OrthonormalFrame (tensorPowDim d m) :=
  productOrthonormalFrame (fun _ : Fin (m + 1) => dftFrame d)

/-- **Self-Copy DFT Product-Basis Hereditary Covariant Family** (restricted finite-dimensional
self-copy heredity): requires Born-rule conditional heredity **only** when a `d`-dimensional state
`ρ : DensityMatrix d` is coupled to homogeneous i.i.d. replicas `ρ^{⊗(m+1)}` of the **same** state `ρ`
and the environment is measured in the fixed canonical discrete Fourier transform product basis
`dftProdFrame d m = (dftFrame d)^{⊗(m+1)}`.

Note on unitary covariance: under exact unitary covariance (`U_* μ(σ) = μ(U σ U*)`), applying the
fixed-DFT rule to `U ρ U*` with `U B = dftFrame d` transports `dftProdFrame d m` to homogeneous
i.i.d. product frames `B^{⊗(m+1)}`. What this hypothesis genuinely restricts is that (i) no
independent environment state `ρ₂ ≠ ρ` can be chosen independently of `ρ`, and (ii) neither
heterogeneous per-copy product frames `B^{(0)} ⊗ ⋯ ⊗ B^{(m)}` nor entangled joint bath frames on
`(ℂ^d)^{⊗(m+1)}` are postulated directly. -/
structure IsSelfCopyDFTHereditaryCovariantFamily (μ : MeasureFamily) : Prop
    extends IsCovariantFirstMomentFamily μ where
  self_dft_hereditary : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (m : ℕ),
    bornConditionalMeasure (dftProdFrame d m)
      (μ (ρ.kron (tensorPowDensity ρ m))) = μ ρ

theorem IsHereditaryCovariantFamily.toIsSelfCopyDFTHereditaryCovariantFamily
    {μ : MeasureFamily} (hμ : IsHereditaryCovariantFamily μ) :
    IsSelfCopyDFTHereditaryCovariantFamily μ where
  toIsCovariantFirstMomentFamily := hμ.toIsCovariantFirstMomentFamily
  self_dft_hereditary := fun ρ m =>
    hμ.hereditary ρ (tensorPowDensity ρ m) (dftProdFrame _ m)

theorem card_tensorPowDim (d m : ℕ) :
    tensorPowDim d m = d ^ (m + 1) := by
  induction m with
  | zero => simp [tensorPowDim]
  | succ m ih =>
    rw [tensorPowDim, ih, ← pow_succ]

theorem orthonormalFrame_kron_apply {d₁ d₂ : ℕ}
    (B₁ : OrthonormalFrame d₁) (B₂ : OrthonormalFrame d₂) (j : Fin (d₁ * d₂)) :
    B₁.kron B₂ j = kronVec (B₁ (finProdFinEquiv.symm j).1) (B₂ (finProdFinEquiv.symm j).2) := by
  simp [OrthonormalFrame.kron]

theorem norm_sq_dftProdFrame_apply {d : ℕ} [NeZero d] :
    ∀ (m : ℕ) (j k : Fin (tensorPowDim d m)),
      ‖(dftProdFrame d m j).ofLp k‖ ^ 2 = (1 / (d : ℝ)) ^ (m + 1)
  | 0, j, k => by
    let j' : Fin d := j
    let k' : Fin d := k
    change ‖(dftFrame d j').ofLp k'‖ ^ 2 = (1 / (d : ℝ)) ^ 1
    rw [pow_one, norm_sq_dftFrame_apply]
  | m + 1, j, k => by
    let j' : Fin (tensorPowDim d m * d) := j
    let k' : Fin (tensorPowDim d m * d) := k
    obtain ⟨⟨k₁, k₂⟩, hk'⟩ := finProdFinEquiv.surjective k'
    have hstep : (dftProdFrame d (m + 1) j).ofLp k =
        ((dftProdFrame d m).kron (dftFrame d) j').ofLp k' := rfl
    rw [hstep, ← hk', orthonormalFrame_kron_apply, kronVec_apply, norm_mul, mul_pow,
      norm_sq_dftProdFrame_apply m, norm_sq_dftFrame_apply, ← pow_succ]

/-! ## Tuple Equivalences and Diagonal `(m + 2)`-Copy Density Matrices -/

/-- Bijection `Fin (tensorPowDim d m) ≃ (Fin (m + 1) → Fin d)` indexing the `(m + 1)` environment
copies of `ℂ^d`. -/
def envTupleEquiv (d : ℕ) : ∀ (m : ℕ), Fin (tensorPowDim d m) ≃ (Fin (m + 1) → Fin d)
  | 0 =>
    { toFun := fun i _ => i
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun r => by fin_cases r; rfl }
  | m + 1 =>
    finProdFinEquiv.symm.trans
      (((envTupleEquiv d m).prodCongr (Equiv.refl (Fin d))).trans
        ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (m + 2) => Fin d))))

/-- Bijection `Fin (d * tensorPowDim d m) ≃ (Fin (m + 2) → Fin d)` indexing copy `0` (system)
followed by copies `1, …, m + 1` (environment). -/
def totTupleEquiv (d m : ℕ) : Fin (d * tensorPowDim d m) ≃ (Fin (m + 2) → Fin d) :=
  finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin d)).prodCongr (envTupleEquiv d m)).trans
      (Fin.consEquiv (fun _ : Fin (m + 2) => Fin d)))

/-- System coordinate `0`-th copy of `idx : Fin (d * tensorPowDim d m)`. -/
def sysIdx {d m : ℕ} (idx : Fin (d * tensorPowDim d m)) : Fin d :=
  (finProdFinEquiv.symm idx).1

/-- Environment coordinate of `idx : Fin (d * tensorPowDim d m)`. -/
def envIdx {d m : ℕ} (idx : Fin (d * tensorPowDim d m)) : Fin (tensorPowDim d m) :=
  (finProdFinEquiv.symm idx).2

@[simp]
theorem totTupleEquiv_zero {d m : ℕ} (idx : Fin (d * tensorPowDim d m)) :
    totTupleEquiv d m idx 0 = sysIdx idx := rfl

@[simp]
theorem sysIdx_finProdFinEquiv {d m : ℕ} (a : Fin d) (k : Fin (tensorPowDim d m)) :
    sysIdx (finProdFinEquiv (a, k)) = a := by
  simp [sysIdx]

theorem tensorPowDensity_diag_mat {d : ℕ} (p : Fin d → ℝ)
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) :
    ∀ (m : ℕ) (k₁ k₂ : Fin (tensorPowDim d m)),
      (tensorPowDensity (DensityMatrix.diag p hp_nn hp_sum) m).mat k₁ k₂ =
        if k₁ = k₂ then ∏ r : Fin (m + 1), (p (envTupleEquiv d m k₁ r) : ℂ) else 0
  | 0, k₁, k₂ => by
    let k₁' : Fin d := k₁
    let k₂' : Fin d := k₂
    have hk_iff : k₁ = k₂ ↔ k₁' = k₂' := Iff.rfl
    change Matrix.diagonal (fun a : Fin d => (p a : ℂ)) k₁' k₂' = _
    by_cases hk : k₁' = k₂'
    · have hk0 : k₁ = k₂ := hk
      subst hk0
      change Matrix.diagonal (fun a : Fin d => (p a : ℂ)) k₁' k₁' = _
      rw [Matrix.diagonal_apply_eq, Fin.prod_univ_one]
      simp only [↓reduceIte]
      rfl
    · have hk0 : k₁ ≠ k₂ := hk
      simp only [hk0, ↓reduceIte, Matrix.diagonal_apply_ne _ hk]
  | m + 1, k₁, k₂ => by
    let k₁' : Fin (tensorPowDim d m * d) := k₁
    let k₂' : Fin (tensorPowDim d m * d) := k₂
    obtain ⟨⟨u₁, v₁⟩, hk₁⟩ := finProdFinEquiv.surjective k₁'
    obtain ⟨⟨u₂, v₂⟩, hk₂⟩ := finProdFinEquiv.surjective k₂'
    have hstep : (tensorPowDensity (DensityMatrix.diag p hp_nn hp_sum) (m + 1)).mat k₁ k₂ =
        kronMatrix (tensorPowDensity (DensityMatrix.diag p hp_nn hp_sum) m).mat
          (diagMat p) k₁' k₂' := rfl
    rw [hstep, ← hk₁, ← hk₂, kronMatrix_apply,
      tensorPowDensity_diag_mat p hp_nn hp_sum m u₁ u₂]
    simp only [diagMat, Matrix.diagonal_apply]
    by_cases hu : u₁ = u₂
    · subst hu
      by_cases hv : v₁ = v₂
      · subst hv
        have heq12 : k₁ = k₂ := hk₁.symm.trans hk₂
        subst heq12
        simp only [↓reduceIte]
        conv_rhs => rw [Fin.prod_univ_castSucc]
        have hcast : ∀ r : Fin (m + 1),
            envTupleEquiv d (m + 1) k₁ r.castSucc = envTupleEquiv d m u₁ r := by
          intro r
          change Fin.snoc (α := fun _ : Fin (m + 2) => Fin d)
            (envTupleEquiv d m (finProdFinEquiv.symm k₁').1)
            (finProdFinEquiv.symm k₁').2 r.castSucc = _
          rw [← hk₁, Equiv.symm_apply_apply, Fin.snoc_castSucc]
        have hlast : envTupleEquiv d (m + 1) k₁ (Fin.last (m + 1)) = v₁ := by
          change Fin.snoc (α := fun _ : Fin (m + 2) => Fin d)
            (envTupleEquiv d m (finProdFinEquiv.symm k₁').1)
            (finProdFinEquiv.symm k₁').2 (Fin.last (m + 1)) = v₁
          rw [← hk₁, Equiv.symm_apply_apply, Fin.snoc_last]
        simp_rw [hcast, hlast]
      · have hk_ne : k₁ ≠ k₂ := by
          intro h
          have : k₁' = k₂' := h
          rw [← hk₁, ← hk₂] at this
          exact hv (Prod.mk.inj (finProdFinEquiv.injective this)).2
        simp [hv, hk_ne]
    · have hk_ne : k₁ ≠ k₂ := by
        intro h
        have : k₁' = k₂' := h
        rw [← hk₁, ← hk₂] at this
        exact hu (Prod.mk.inj (finProdFinEquiv.injective this)).1
      simp [hu, hk_ne]

theorem kron_tensorPowDensity_diag_mat {d : ℕ} (p : Fin d → ℝ)
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) (m : ℕ)
    (idx₁ idx₂ : Fin (d * tensorPowDim d m)) :
    ((DensityMatrix.diag p hp_nn hp_sum).kron
      (tensorPowDensity (DensityMatrix.diag p hp_nn hp_sum) m)).mat idx₁ idx₂ =
      if idx₁ = idx₂ then ∏ t : Fin (m + 2), (p (totTupleEquiv d m idx₁ t) : ℂ) else 0 := by
  obtain ⟨⟨a₁, k₁⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨a₂, k₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  change kronMatrix (diagMat p)
      (tensorPowDensity (DensityMatrix.diag p hp_nn hp_sum) m).mat
      (finProdFinEquiv (a₁, k₁)) (finProdFinEquiv (a₂, k₂)) = _
  rw [kronMatrix_apply, tensorPowDensity_diag_mat p hp_nn hp_sum m k₁ k₂]
  simp only [diagMat, Matrix.diagonal_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte]
      conv_rhs => rw [Fin.prod_univ_succ]
      simp [totTupleEquiv, Fin.consEquiv]
    · have hak : finProdFinEquiv (a₁, k₁) ≠ finProdFinEquiv (a₁, k₂) :=
        fun h => hk (Prod.mk.inj (finProdFinEquiv.injective h)).2
      simp [hk, hak]
  · have hak : finProdFinEquiv (a₁, k₁) ≠ finProdFinEquiv (a₂, k₂) :=
      fun h => ha (Prod.mk.inj (finProdFinEquiv.injective h)).1
    simp [ha, hak]

/-! ## Histograms (Types), Inhabited Fibers, and Block-Diagonal Unitary Matrices -/

/-- Histogram (letter-count vector) of a tuple `τ : Fin N → Fin d`. -/
def histOfTuple {N d : ℕ} (τ : Fin N → Fin d) : Fin d → ℕ :=
  fun a => (Finset.univ.filter fun t : Fin N => τ t = a).card

theorem sum_histOfTuple {N d : ℕ} (τ : Fin N → Fin d) :
    ∑ a : Fin d, histOfTuple τ a = N := by
  dsimp only [histOfTuple]
  have hcard := Finset.card_biUnion
    (s := (Finset.univ : Finset (Fin d)))
    (t := fun a : Fin d => Finset.univ.filter fun t : Fin N => τ t = a)
    (by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t hta htb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hta htb
      exact hab (hta.symm.trans htb))
  have hunion : Finset.univ.biUnion
      (fun a : Fin d => Finset.univ.filter fun t : Fin N => τ t = a) = Finset.univ := by
    ext t
    simp
  rw [hunion, Finset.card_fin] at hcard
  exact hcard.symm

theorem prod_tuple_eq_prod_pow_histOfTuple {N d : ℕ} {R : Type*} [CommMonoid R]
    (g : Fin d → R) (τ : Fin N → Fin d) :
    ∏ t : Fin N, g (τ t) = ∏ a : Fin d, (g a) ^ (histOfTuple τ a) := by
  have hunion : (Finset.univ : Finset (Fin N)) =
      Finset.univ.biUnion (fun a : Fin d => Finset.univ.filter fun t : Fin N => τ t = a) := by
    ext t; simp
  conv_lhs => rw [hunion]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun a _ => ?_
    have hconst : ∀ t ∈ (Finset.univ.filter fun t : Fin N => τ t = a), g (τ t) = g a := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [ht]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    rfl
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t hta htb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hta htb
    exact hab (hta.symm.trans htb)

/-- Histogram of a tensor-power basis index `idx : Fin (d * tensorPowDim d m)`. -/
def histOfIdx (d m : ℕ) (idx : Fin (d * tensorPowDim d m)) : Fin d → ℕ :=
  histOfTuple (totTupleEquiv d m idx)

/-- The finite type of inhabited histograms on `Fin (d * tensorPowDim d m)`. -/
abbrev ActiveHist (d m : ℕ) := Set.range (histOfIdx d m)

/-- Canonical active histogram of `idx : Fin (d * tensorPowDim d m)`. -/
def activeHistOf (d m : ℕ) (idx : Fin (d * tensorPowDim d m)) : ActiveHist d m :=
  ⟨histOfIdx d m idx, ⟨idx, rfl⟩⟩

/-- The nonempty weight fiber `{idx | histOfIdx d m idx = w.1}` associated to `w : ActiveHist d m`. -/
abbrev Fiber (d m : ℕ) (w : ActiveHist d m) :=
  { idx : Fin (d * tensorPowDim d m) // histOfIdx d m idx = w.1 }

instance instNonemptyFiber {d m : ℕ} (w : ActiveHist d m) : Nonempty (Fiber d m w) := by
  rcases w with ⟨_, ⟨idx, rfl⟩⟩
  exact ⟨⟨idx, rfl⟩⟩

/-- Restriction (orthogonal slice) of `Ψ ∈ ℂ^{d * tensorPowDim d m}` to fiber `w`. -/
def fiberSlice {d m : ℕ} (w : ActiveHist d m)
    (Ψ : CHilbert (d * tensorPowDim d m)) : EuclideanSpace ℂ (Fiber d m w) :=
  WithLp.toLp 2 fun x : Fiber d m w => Ψ.ofLp x.1

/-- Orthogonal assembly of fiber vectors `Φ : ∀ w, ℂ^{Fiber d m w}` into `ℂ^{d * tensorPowDim d m}`. -/
def assembleFibers {d m : ℕ}
    (Φ : ∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w)) :
    CHilbert (d * tensorPowDim d m) :=
  WithLp.toLp 2 fun idx => (Φ (activeHistOf d m idx)).ofLp ⟨idx, rfl⟩

@[simp]
theorem assembleFibers_ofLp {d m : ℕ}
    (Φ : ∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w))
    (idx : Fin (d * tensorPowDim d m)) :
    (assembleFibers Φ).ofLp idx = (Φ (activeHistOf d m idx)).ofLp ⟨idx, rfl⟩ := rfl

@[simp]
theorem assembleFibers_fiberSlice {d m : ℕ} (Ψ : CHilbert (d * tensorPowDim d m)) :
    assembleFibers (fun w => fiberSlice w Ψ) = Ψ := by
  ext idx; rfl

@[simp]
theorem fiberSlice_assembleFibers {d m : ℕ}
    (Φ : ∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w)) (w : ActiveHist d m) :
    fiberSlice w (assembleFibers Φ) = Φ w := by
  ext ⟨idx, hidx⟩
  dsimp only [fiberSlice, assembleFibers]
  have hw : activeHistOf d m idx = w := Subtype.ext hidx
  subst hw
  rfl

/-- Equivalence `(Σ w : ActiveHist d m, Fiber d m w) ≃ Fin (d * tensorPowDim d m)` partitioning
all basis indices by histogram. -/
def sigmaFiberEquiv (d m : ℕ) :
    (Σ w : ActiveHist d m, Fiber d m w) ≃ Fin (d * tensorPowDim d m) where
  toFun := fun p => p.2.1
  invFun := fun idx => ⟨activeHistOf d m idx, ⟨idx, rfl⟩⟩
  left_inv := fun ⟨w, ⟨idx, hidx⟩⟩ => by
    have hw : activeHistOf d m idx = w := Subtype.ext hidx
    subst hw
    rfl
  right_inv := fun _ => rfl

theorem sum_over_fibers {d m : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin (d * tensorPowDim d m) → M) :
    (∑ w : ActiveHist d m, ∑ x : Fiber d m w, g x.1) =
      ∑ idx : Fin (d * tensorPowDim d m), g idx := by
  have hsig : (∑ w : ActiveHist d m, ∑ x : Fiber d m w, g x.1) =
      ∑ p : (Σ w : ActiveHist d m, Fiber d m w), g p.2.1 :=
    (Fintype.sum_sigma (f := fun p : (Σ w : ActiveHist d m, Fiber d m w) => g p.2.1)).symm
  rw [hsig]
  exact (sigmaFiberEquiv d m).sum_comp g

theorem norm_sq_assembleFibers {d m : ℕ}
    (Φ : ∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w)) :
    ‖assembleFibers Φ‖ ^ 2 = ∑ w : ActiveHist d m, ‖Φ w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_over_fibers]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with ⟨idx, hidx⟩
  have hw : activeHistOf d m idx = w := Subtype.ext hidx
  subst hw
  rfl

theorem sum_norm_sq_fiberSlice {d m : ℕ} (Ψ : CHilbert (d * tensorPowDim d m)) :
    ∑ w : ActiveHist d m, ‖fiberSlice w Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  conv_rhs => rw [← assembleFibers_fiberSlice Ψ]
  rw [norm_sq_assembleFibers]

@[fun_prop]
theorem continuous_assembleFibers {d m : ℕ} :
    Continuous (assembleFibers (d := d) (m := m)) := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  rw [continuous_pi_iff]
  intro idx
  let w := activeHistOf d m idx
  let x : Fiber d m w := ⟨idx, rfl⟩
  exact (PiLp.continuous_apply 2 (fun _ : Fiber d m w => ℂ) x).comp (continuous_apply w)

/-- Block-diagonal matrix acting as `(U w).1` on each histogram fiber `Fiber d m w` and `0`
between distinct fibers. -/
def blockMatrix {d m : ℕ}
    (A : ∀ w : ActiveHist d m, Matrix (Fiber d m w) (Fiber d m w) ℂ) :
    Matrix (Fin (d * tensorPowDim d m)) (Fin (d * tensorPowDim d m)) ℂ :=
  Matrix.of fun idx₁ idx₂ =>
    if h : activeHistOf d m idx₁ = activeHistOf d m idx₂ then
      A (activeHistOf d m idx₁) ⟨idx₁, rfl⟩ ⟨idx₂, congr_arg Subtype.val h.symm⟩
    else 0

private theorem blockEntry_cast_eq {d m : ℕ}
    (A : ∀ w : ActiveHist d m, Matrix (Fiber d m w) (Fiber d m w) ℂ)
    {w₁ w₂ : ActiveHist d m} (hw : w₁ = w₂)
    (i j : Fin (d * tensorPowDim d m))
    (hi₁ : histOfIdx d m i = w₁.1) (hj₁ : histOfIdx d m j = w₁.1)
    (hi₂ : histOfIdx d m i = w₂.1) (hj₂ : histOfIdx d m j = w₂.1) :
    A w₁ ⟨i, hi₁⟩ ⟨j, hj₁⟩ = A w₂ ⟨i, hi₂⟩ ⟨j, hj₂⟩ := by
  subst hw; rfl

theorem blockMatrix_conjTranspose {d m : ℕ}
    (A : ∀ w : ActiveHist d m, Matrix (Fiber d m w) (Fiber d m w) ℂ) :
    (blockMatrix A)ᴴ = blockMatrix (fun w => (A w)ᴴ) := by
  ext idx₁ idx₂
  simp only [Matrix.conjTranspose_apply, blockMatrix, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · exact congr_arg star (blockEntry_cast_eq A h1 idx₂ idx₁ rfl _ _ _)
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · exact star_zero _

theorem blockMatrix_mul {d m : ℕ}
    (A B : ∀ w : ActiveHist d m, Matrix (Fiber d m w) (Fiber d m w) ℂ) :
    blockMatrix A * blockMatrix B = blockMatrix (fun w => A w * B w) := by
  ext idx₁ idx₂
  simp only [Matrix.mul_apply, blockMatrix, Matrix.of_apply]
  rw [← sum_over_fibers]
  split_ifs with h
  · rw [Finset.sum_eq_single (activeHistOf d m idx₁)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rcases x with ⟨k, hk⟩
      have hk1 : activeHistOf d m idx₁ = activeHistOf d m k := Subtype.ext hk.symm
      have hk2 : activeHistOf d m k = activeHistOf d m idx₂ := hk1.symm.trans h
      split_ifs <;> try contradiction
      congr 1
      exact blockEntry_cast_eq B hk1.symm k idx₂ rfl _ hk _
    · intro w _ hw
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases x with ⟨k, hk⟩
      have hkw : activeHistOf d m k = w := Subtype.ext hk
      have hk1 : activeHistOf d m idx₁ ≠ activeHistOf d m k := by
        rw [hkw]; exact hw.symm
      split_ifs <;> first | contradiction | ring
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨k, _hk⟩
    split_ifs with h1 h2
    · exact False.elim (h (h1.trans h2))
    · ring
    · ring
    · ring

theorem blockMatrix_one {d m : ℕ} :
    blockMatrix (fun w : ActiveHist d m => (1 : Matrix (Fiber d m w) (Fiber d m w) ℂ)) = 1 := by
  ext idx₁ idx₂
  simp only [blockMatrix, Matrix.of_apply]
  by_cases h12 : idx₁ = idx₂
  · subst h12
    simp
  · by_cases hw : activeHistOf d m idx₁ = activeHistOf d m idx₂
    · simp only [hw, ↓reduceDIte]
      have hne : (⟨idx₁, rfl⟩ : Fiber d m (activeHistOf d m idx₁)) ≠
          ⟨idx₂, congr_arg Subtype.val hw.symm⟩ := fun e => h12 (congr_arg Subtype.val e)
      simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne h12]
    · simp only [hw, ↓reduceDIte, Matrix.one_apply_ne h12]

/-- Block-diagonal unitary matrix built from a tuple of fiber unitaries
`U : ∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ`. -/
def blockUnitary {d m : ℕ}
    (U : ∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) :
    UnitaryMat (d * tensorPowDim d m) :=
  ⟨blockMatrix (fun w => (U w).1), by
    rw [Matrix.mem_unitaryGroup_iff]
    change blockMatrix (fun w => (U w).1) * (blockMatrix (fun w => (U w).1))ᴴ = 1
    rw [blockMatrix_conjTranspose, blockMatrix_mul]
    have hunit : (fun w : ActiveHist d m => (U w).1 * ((U w).1)ᴴ) =
        fun w => (1 : Matrix (Fiber d m w) (Fiber d m w) ℂ) := by
      ext1 w
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp (U w).2)
    rw [hunit, blockMatrix_one]⟩

@[fun_prop]
theorem continuous_blockUnitary {d m : ℕ} :
    Continuous (blockUnitary (d := d) (m := m)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun idx₁ => continuous_pi fun idx₂ => ?_
  by_cases h : activeHistOf d m idx₁ = activeHistOf d m idx₂
  · let w₁ := activeHistOf d m idx₁
    let x₁ : Fiber d m w₁ := ⟨idx₁, rfl⟩
    let x₂ : Fiber d m w₁ := ⟨idx₂, congr_arg Subtype.val h.symm⟩
    have heq : (fun U : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) =>
        blockMatrix (fun w => (U w).1) idx₁ idx₂) =
        fun U => (U w₁).1 x₁ x₂ := by
      ext1 U; simp [blockMatrix, h, w₁, x₁, x₂]
    rw [heq]
    have hUw : Continuous (fun U : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) =>
        (U w₁ : Matrix (Fiber d m w₁) (Fiber d m w₁) ℂ)) :=
      (continuous_subtype_val (p := fun M : Matrix (Fiber d m w₁) (Fiber d m w₁) ℂ =>
        M ∈ Matrix.unitaryGroup (Fiber d m w₁) ℂ)).comp (continuous_apply w₁)
    exact (continuous_apply x₂).comp ((continuous_apply x₁).comp hUw)
  · have heq : (fun U : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) =>
        blockMatrix (fun w => (U w).1) idx₁ idx₂) = fun _ => 0 := by
      ext1 U; simp [blockMatrix, h]
    rw [heq]
    exact continuous_const

theorem matApply_blockUnitary {d m : ℕ}
    (U : ∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ)
    (Ψ : CHilbert (d * tensorPowDim d m)) :
    matApply (blockUnitary U).1 Ψ =
      assembleFibers (fun w => genMatApply (U w).1 (fiberSlice w Ψ)) := by
  ext idx₁
  simp only [matApply_ofLp, Matrix.mulVec, dotProduct, blockUnitary, blockMatrix, Matrix.of_apply,
    assembleFibers_ofLp, genMatApply_ofLp, fiberSlice]
  rw [← sum_over_fibers, Finset.sum_eq_single (activeHistOf d m idx₁)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with ⟨idx₂, hidx₂⟩
    have hw : activeHistOf d m idx₁ = activeHistOf d m idx₂ := Subtype.ext hidx₂.symm
    simp only [hw, ↓reduceDIte]
  · intro w _ hw
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨idx₂, hidx₂⟩
    have hkw : activeHistOf d m idx₂ = w := Subtype.ext hidx₂
    have hne : activeHistOf d m idx₁ ≠ activeHistOf d m idx₂ := by
      rw [hkw]; exact hw.symm
    simp only [hne, ↓reduceDIte, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Every `blockUnitary U` commutes with `(diag p) ⊗ (diag p)^{⊗(m+1)}`, fixing it under
`DensityMatrix.conj`. -/
theorem conj_blockUnitary_kron_tensorPow_diag {d : ℕ} (p : Fin d → ℝ)
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) (m : ℕ)
    (U : ∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) :
    ((DensityMatrix.diag p hp_nn hp_sum).kron
      (tensorPowDensity (DensityMatrix.diag p hp_nn hp_sum) m)).conj (blockUnitary U) =
      (DensityMatrix.diag p hp_nn hp_sum).kron
        (tensorPowDensity (DensityMatrix.diag p hp_nn hp_sum) m) := by
  set ρ_tot := (DensityMatrix.diag p hp_nn hp_sum).kron
    (tensorPowDensity (DensityMatrix.diag p hp_nn hp_sum) m)
  have hρ_block : ρ_tot.mat =
      blockMatrix (fun w : ActiveHist d m =>
        (∏ a : Fin d, (p a : ℂ) ^ (w.1 a)) •
          (1 : Matrix (Fiber d m w) (Fiber d m w) ℂ)) := by
    ext idx₁ idx₂
    rw [kron_tensorPowDensity_diag_mat p hp_nn hp_sum m idx₁ idx₂]
    simp only [blockMatrix, Matrix.of_apply]
    by_cases h12 : idx₁ = idx₂
    · subst h12
      simp only [↓reduceIte, ↓reduceDIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      exact prod_tuple_eq_prod_pow_histOfTuple (fun a => (p a : ℂ)) (totTupleEquiv d m idx₁)
    · simp only [h12, ↓reduceIte]
      by_cases hw : activeHistOf d m idx₁ = activeHistOf d m idx₂
      · simp only [hw, ↓reduceDIte, Matrix.smul_apply]
        have hne : (⟨idx₁, rfl⟩ : Fiber d m (activeHistOf d m idx₁)) ≠
            ⟨idx₂, congr_arg Subtype.val hw.symm⟩ := fun e => h12 (congr_arg Subtype.val e)
        rw [Matrix.one_apply_ne hne, smul_zero]
      · simp only [hw, ↓reduceDIte]
  ext1
  change (blockUnitary U).1 * ρ_tot.mat * ((blockUnitary U).1)ᴴ = ρ_tot.mat
  change blockMatrix (fun w => (U w).1) * ρ_tot.mat * (blockMatrix (fun w => (U w).1))ᴴ = ρ_tot.mat
  rw [hρ_block, blockMatrix_conjTranspose, blockMatrix_mul, blockMatrix_mul]
  congr 1
  ext1 w
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hUw : (U w).1 * ((U w).1)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp (U w).2)
  rw [hUw]

/-! ## Fiber Cardinality Lower Bound, First-Coordinate Incidence, and Multinomial Variance -/

private theorem nat_le_choose : ∀ {N k : ℕ}, 1 ≤ k → k < N → N ≤ Nat.choose N k
  | 0, _, _, hkN => absurd hkN (Nat.not_lt_zero _)
  | 1, k, hk1, hkN => by omega
  | N + 1, 1, _, _ => by simp
  | N + 1, k + 2, _, hkN => by
    rw [Nat.choose_succ_succ]
    change N + 1 ≤ Nat.choose N (k + 1) + Nat.choose N (k + 2)
    by_cases hlt : k + 2 < N
    · have h1 : N ≤ Nat.choose N (k + 2) := nat_le_choose (by omega : 1 ≤ k + 2) hlt
      have h2 : 1 ≤ Nat.choose N (k + 1) := Nat.choose_pos (by omega : k + 1 ≤ N)
      omega
    · have hkN_eq : k + 2 = N := by omega
      have hself : Nat.choose N (k + 2) = 1 := by rw [hkN_eq]; exact Nat.choose_self N
      have h1 : N ≤ Nat.choose N (k + 1) := by
        rcases Nat.eq_or_lt_of_le (by omega : 2 ≤ N) with hN2 | hN2
        · subst hN2
          have hk0 : k = 0 := by omega
          subst hk0; decide
        · exact nat_le_choose (by omega : 1 ≤ k + 1) (by omega : k + 1 < N)
      omega

/-- Every non-monochromatic active histogram fiber (`∀ a, w.1 a < m + 2`) has cardinality at least
`m + 2`. -/
theorem card_fiber_ge_of_nonmono {d m : ℕ} (w : ActiveHist d m)
    (hnonmono : ∀ a : Fin d, w.1 a < m + 2) :
    m + 2 ≤ Fintype.card (Fiber d m w) := by
  classical
  obtain ⟨⟨idx₀, hidx₀⟩⟩ := instNonemptyFiber w
  let τ₀ : Fin (m + 2) → Fin d := totTupleEquiv d m idx₀
  let a₀ : Fin d := τ₀ 0
  let S₀ : Finset (Fin (m + 2)) := Finset.univ.filter fun t => τ₀ t = a₀
  have hS₀_card : S₀.card = w.1 a₀ := by
    rw [← hidx₀]; rfl
  have hk_ge1 : 1 ≤ w.1 a₀ := by
    rw [← hS₀_card]
    exact Finset.card_pos.mpr ⟨0, by simp [S₀, a₀]⟩
  have hk_lt : w.1 a₀ < m + 2 := hnonmono a₀
  let P := (Finset.univ : Finset (Fin (m + 2))).powersetCard (w.1 a₀)
  have hP_card : P.card = Nat.choose (m + 2) (w.1 a₀) := by
    simp [P, Finset.card_powersetCard]
  have hinj_fun : ∃ f : {S // S ∈ P} → Fiber d m w, Function.Injective f := by
    let f : {S // S ∈ P} → Fiber d m w := fun ⟨S, hS⟩ =>
      have hScard : S.card = S₀.card := by
        rw [Finset.mem_powersetCard] at hS
        rw [hS.2, hS₀_card]
      have hSc_card : (Sᶜ : Finset (Fin (m + 2))).card = (S₀ᶜ : Finset (Fin (m + 2))).card := by
        simp [Finset.card_compl, hScard]
      let e₁ : {t // t ∈ S} ≃ {t // t ∈ S₀} := Finset.equivOfCardEq hScard
      let e₂ : {t // t ∈ (Sᶜ : Finset (Fin (m + 2)))} ≃
          {t // t ∈ (S₀ᶜ : Finset (Fin (m + 2)))} := Finset.equivOfCardEq hSc_card
      let π : Fin (m + 2) ≃ Fin (m + 2) :=
        { toFun := fun t =>
            if ht : t ∈ S then (e₁ ⟨t, ht⟩).1 else (e₂ ⟨t, Finset.mem_compl.mpr ht⟩).1
          invFun := fun u =>
            if hu : u ∈ S₀ then (e₁.symm ⟨u, hu⟩).1 else (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩).1
          left_inv := fun t => by
            by_cases ht : t ∈ S
            · simp only [ht, (e₁ ⟨t, ht⟩).2, ↓reduceDIte, Subtype.coe_eta,
                Equiv.symm_apply_apply]
            · have hnot : (e₂ ⟨t, Finset.mem_compl.mpr ht⟩).1 ∉ S₀ :=
                Finset.mem_compl.mp (e₂ ⟨t, Finset.mem_compl.mpr ht⟩).2
              simp only [ht, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          right_inv := fun u => by
            by_cases hu : u ∈ S₀
            · simp only [hu, (e₁.symm ⟨u, hu⟩).2, ↓reduceDIte, Subtype.coe_eta,
                Equiv.apply_symm_apply]
            · have hnot : (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩).1 ∉ S :=
                Finset.mem_compl.mp (e₂.symm ⟨u, Finset.mem_compl.mpr hu⟩).2
              simp only [hu, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
      ⟨(totTupleEquiv d m).symm (τ₀ ∘ π), by
        dsimp only [histOfIdx, histOfTuple]
        rw [Equiv.apply_symm_apply, ← hidx₀]
        ext a
        dsimp only [histOfIdx, histOfTuple]
        refine Finset.card_bij (fun t _ => π t) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ht ⊢
          exact ht
        · intro t₁ _ t₂ _ h12; exact π.injective h12
        · intro u hu
          refine ⟨π.symm u, ?_, π.apply_symm_apply u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            Equiv.apply_symm_apply] at hu ⊢
          exact hu⟩
    refine ⟨f, ?_⟩
    intro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hfeq
    have hrec : ∀ (S : Finset (Fin (m + 2))) (hS : S ∈ P),
        (Finset.univ.filter fun t : Fin (m + 2) =>
          totTupleEquiv d m (f ⟨S, hS⟩).1 t = a₀) = S := by
      intro S hS
      ext t
      simp only [f, Equiv.apply_symm_apply, Function.comp_apply, Finset.mem_filter,
        Finset.mem_univ, true_and]
      simp only [Equiv.coe_fn_mk]
      by_cases ht : t ∈ S
      · simp only [ht, ↓reduceDIte, iff_true]
        have hScard : S.card = S₀.card := by
          rw [Finset.mem_powersetCard] at hS; rw [hS.2, hS₀_card]
        have hmem := (Finset.equivOfCardEq (s := S) (t := S₀) hScard ⟨t, ht⟩).2
        exact (Finset.mem_filter.mp hmem).2
      · simp only [ht, ↓reduceDIte, iff_false]
        have hSc_card : (Sᶜ : Finset (Fin (m + 2))).card =
            (S₀ᶜ : Finset (Fin (m + 2))).card := by
          rw [Finset.mem_powersetCard] at hS
          simp [Finset.card_compl, hS.2, hS₀_card]
        have hmem := (Finset.equivOfCardEq (s := Sᶜ) (t := S₀ᶜ) hSc_card
          ⟨t, Finset.mem_compl.mpr ht⟩).2
        have hnotS₀ := Finset.mem_compl.mp hmem
        simpa [S₀] using hnotS₀
    apply Subtype.ext
    change S₁ = S₂
    rw [← hrec S₁ hS₁, ← hrec S₂ hS₂, hfeq]
  obtain ⟨f, hf⟩ := hinj_fun
  calc
    m + 2 ≤ Nat.choose (m + 2) (w.1 a₀) := nat_le_choose hk_ge1 hk_lt
    _ = Fintype.card {S // S ∈ P} := by rw [Fintype.card_coe, hP_card]
    _ ≤ Fintype.card (Fiber d m w) := Fintype.card_le_of_injective f hf

/-- Monochromatic fibers (`w.1 a₀ = m + 2`) have cardinality `1` and consist solely of the constant
tuple `(fun _ => a₀)`. -/
theorem fiber_eq_singleton_of_mono {d m : ℕ} {w : ActiveHist d m} {a₀ : Fin d}
    (hmono : w.1 a₀ = m + 2) (x : Fiber d m w) :
    x.1 = (totTupleEquiv d m).symm (fun _ => a₀) := by
  have hcard : (Finset.univ.filter fun t : Fin (m + 2) =>
      totTupleEquiv d m x.1 t = a₀).card = (Finset.univ : Finset (Fin (m + 2))).card := by
    have hx : histOfIdx d m x.1 a₀ = w.1 a₀ := congr_fun x.2 a₀
    simpa [histOfIdx, histOfTuple, hmono] using hx
  have hall : Finset.univ.filter (fun t : Fin (m + 2) => totTupleEquiv d m x.1 t = a₀) =
      Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
  apply (totTupleEquiv d m).injective
  rw [Equiv.apply_symm_apply]
  funext t
  have ht : t ∈ Finset.univ.filter (fun r : Fin (m + 2) => totTupleEquiv d m x.1 r = a₀) := by
    rw [hall]; exact Finset.mem_univ t
  exact (Finset.mem_filter.mp ht).2

/-- Permutation symmetry of first-coordinate incidence on each histogram fiber:
`(m + 2) * #{x ∈ Fiber d m w : sysIdx x.1 = a} = |Fiber d m w| * w.1 a`. -/
theorem card_fiber_sysIdx_mul_eq {d m : ℕ} (w : ActiveHist d m) (a : Fin d) :
    (m + 2) * (Finset.univ.filter fun x : Fiber d m w => sysIdx x.1 = a).card =
      Fintype.card (Fiber d m w) * w.1 a := by
  classical
  have hswap_hist : ∀ (t : Fin (m + 2)) (τ : Fin (m + 2) → Fin d),
      histOfTuple (τ ∘ Equiv.swap 0 t) = histOfTuple τ := by
    intro t τ
    ext b
    dsimp only [histOfTuple]
    refine Finset.card_bij (fun r _ => Equiv.swap 0 t r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h12; exact (Equiv.swap 0 t).injective h12
    · intro u hu
      refine ⟨Equiv.swap 0 t u, ?_, (Equiv.swap 0 t).apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.swap_apply_self] at hu ⊢
      exact hu
  have ht_eq : ∀ t : Fin (m + 2),
      (Finset.univ.filter fun x : Fiber d m w => totTupleEquiv d m x.1 t = a).card =
        (Finset.univ.filter fun x : Fiber d m w => sysIdx x.1 = a).card := by
    intro t
    refine Finset.card_bij
      (fun x _ => ⟨(totTupleEquiv d m).symm ((totTupleEquiv d m x.1) ∘ Equiv.swap 0 t), by
        dsimp only [histOfIdx]
        rw [Equiv.apply_symm_apply, hswap_hist]
        exact x.2⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [ ← totTupleEquiv_zero, Equiv.apply_symm_apply, Function.comp_apply,
        Equiv.swap_apply_left]
      exact hx
    · intro x₁ _ x₂ _ h12
      apply Subtype.ext
      apply (totTupleEquiv d m).injective
      have hval := congr_arg (fun y : Fiber d m w => totTupleEquiv d m y.1) h12
      simp only [Equiv.apply_symm_apply] at hval
      funext r
      have hr := congr_fun hval (Equiv.swap 0 t r)
      simpa [Function.comp_apply, Equiv.swap_apply_self] using hr
    · intro y hy
      have hy0 : totTupleEquiv d m y.1 0 = a := by
        rw [totTupleEquiv_zero]
        exact (Finset.mem_filter.mp hy).2
      refine ⟨⟨(totTupleEquiv d m).symm ((totTupleEquiv d m y.1) ∘ Equiv.swap 0 t), by
        dsimp only [histOfIdx]
        rw [Equiv.apply_symm_apply, hswap_hist]
        exact y.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply,
          Function.comp_apply, Equiv.swap_apply_right]
        exact hy0
      · apply Subtype.ext
        apply (totTupleEquiv d m).injective
        simp only [Equiv.apply_symm_apply]
        funext r
        simp [Function.comp_apply, Equiv.swap_apply_self]
  calc
    (m + 2) * (Finset.univ.filter fun x : Fiber d m w => sysIdx x.1 = a).card
        = ∑ t : Fin (m + 2),
            (Finset.univ.filter fun x : Fiber d m w => sysIdx x.1 = a).card := by
          simp
    _ = ∑ t : Fin (m + 2),
          (Finset.univ.filter fun x : Fiber d m w => totTupleEquiv d m x.1 t = a).card := by
          refine Finset.sum_congr rfl fun t _ => (ht_eq t).symm
    _ = ∑ t : Fin (m + 2), ∑ x : Fiber d m w,
          (if totTupleEquiv d m x.1 t = a then 1 else 0) := by
          refine Finset.sum_congr rfl fun t _ => Finset.card_filter _ _
    _ = ∑ x : Fiber d m w, ∑ t : Fin (m + 2),
          (if totTupleEquiv d m x.1 t = a then 1 else 0) := Finset.sum_comm
    _ = ∑ x : Fiber d m w, w.1 a := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.card_filter]
          exact congr_fun x.2 a
    _ = Fintype.card (Fiber d m w) * w.1 a := by simp

/-- Multinomial product-sum identity over all tuples `τ : Fin N → Fin d`:
`∑ τ : Fin N → Fin d, ∏ t : Fin N, f t (τ t) = ∏ t : Fin N, (∑ a : Fin d, f t a)`. -/
theorem sum_prod_pi_fin {N d : ℕ} (f : Fin N → Fin d → ℝ) :
    (∑ τ : Fin N → Fin d, ∏ t : Fin N, f t (τ t)) =
      ∏ t : Fin N, (∑ a : Fin d, f t a) :=
  (Fintype.prod_sum f).symm

/-- Exact multinomial variance identity for `(N = m + 2)` i.i.d. draws from `p : Fin d → ℝ`
(`∑_a p a = 1`):
`∑ idx : Fin (d * tensorPowDim d m), (∏ t, p (τ_idx t)) * (histOfIdx idx a / (m + 2) - p a)² = p a * (1 - p a) / (m + 2)`. -/
theorem sum_multinomial_var_eq {d : ℕ} {p : Fin d → ℝ} (hp_sum : ∑ b : Fin d, p b = 1)
    (m : ℕ) (a : Fin d) :
    (∑ idx : Fin (d * tensorPowDim d m),
      (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t)) *
        ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2) =
      p a * (1 - p a) / ((m + 2 : ℕ) : ℝ) := by
  set N : ℕ := m + 2
  have hN_pos : 0 < (N : ℝ) := by dsimp only [N]; positivity
  dsimp only [histOfIdx]
  change (∑ idx : Fin (d * tensorPowDim d m),
      (∏ t : Fin N, p (totTupleEquiv d m idx t)) *
        ((histOfTuple (totTupleEquiv d m idx) a : ℝ) / (N : ℝ) - p a) ^ 2) =
      p a * (1 - p a) / (N : ℝ)
  rw [(totTupleEquiv d m).sum_comp
    (fun τ : Fin N → Fin d => (∏ t : Fin N, p (τ t)) * ((histOfTuple τ a : ℝ) / (N : ℝ) - p a) ^ 2)]
  let X : Fin N → (Fin N → Fin d) → ℝ := fun r τ => (if τ r = a then (1 : ℝ) else 0) - p a
  have hhist_sub : ∀ τ : Fin N → Fin d,
      (histOfTuple τ a : ℝ) / (N : ℝ) - p a = (∑ r : Fin N, X r τ) / (N : ℝ) := by
    intro τ
    dsimp only [histOfTuple, X]
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_sub_distrib]
    have hconst : ∑ _r : Fin N, p a = (N : ℝ) * p a := by simp
    rw [hconst]
    have hind_cast : (∑ r : Fin N, ((if τ r = a then (1 : ℕ) else 0 : ℕ) : ℝ)) =
        ∑ r : Fin N, (if τ r = a then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [hind_cast]
    field_simp [hN_pos.ne']
  simp_rw [hhist_sub, div_pow, ← mul_div_assoc]
  rw [← Finset.sum_div]
  have hsingle_mean : ∑ b : Fin d, ((if b = a then (1 : ℝ) else 0) - p a) * p b = 0 := by
    simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
    simp
  have hsingle_var : ∑ b : Fin d, ((if b = a then (1 : ℝ) else 0) - p a) ^ 2 * p b =
      p a * (1 - p a) := by
    have hexp : ∀ b : Fin d,
        ((if b = a then (1 : ℝ) else 0) - p a) ^ 2 * p b =
          (if b = a then p a else 0) - 2 * p a * (if b = a then p a else 0) +
            (p a) ^ 2 * p b := by
      intro b
      by_cases hba : b = a
      · subst hba; simp; ring
      · simp [hba]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
    simp
    ring
  have hpair : ∀ r₁ r₂ : Fin N,
      (∑ τ : Fin N → Fin d, (∏ t : Fin N, p (τ t)) * (X r₁ τ * X r₂ τ)) =
        if r₁ = r₂ then p a * (1 - p a) else 0 := by
    intro r₁ r₂
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceIte]
      let f : Fin N → Fin d → ℝ := fun t b =>
        if t = r₁ then ((if b = a then (1 : ℝ) else 0) - p a) ^ 2 * p b else p b
      have hpt : ∀ τ : Fin N → Fin d,
          (∏ t : Fin N, p (τ t)) * (X r₁ τ * X r₁ τ) = ∏ t : Fin N, f t (τ t) := by
        intro τ
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r₁)]
        conv_rhs => rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r₁)]
        have herase : ∏ t ∈ Finset.univ.erase r₁, f t (τ t) =
            ∏ t ∈ Finset.univ.erase r₁, p (τ t) := by
          refine Finset.prod_congr rfl fun t ht => ?_
          simp [f, Finset.ne_of_mem_erase ht]
        rw [herase]
        dsimp only [f, X]
        simp only [↓reduceIte]
        ring
      simp_rw [hpt]
      rw [sum_prod_pi_fin, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r₁)]
      have herase_one : ∏ t ∈ Finset.univ.erase r₁, (∑ b : Fin d, f t b) = 1 := by
        refine Finset.prod_eq_one fun t ht => ?_
        have hne : t ≠ r₁ := Finset.ne_of_mem_erase ht
        have hfb : ∀ b : Fin d, f t b = p b := fun b => by simp only [f, hne, ↓reduceIte]
        simp_rw [hfb]
        exact hp_sum
      rw [herase_one, one_mul]
      dsimp only [f]
      simp only [↓reduceIte]
      exact hsingle_var
    · simp only [hr, ↓reduceIte]
      let f : Fin N → Fin d → ℝ := fun t b =>
        if t = r₁ then ((if b = a then (1 : ℝ) else 0) - p a) * p b
        else if t = r₂ then ((if b = a then (1 : ℝ) else 0) - p a) * p b
        else p b
      have hpt : ∀ τ : Fin N → Fin d,
          (∏ t : Fin N, p (τ t)) * (X r₁ τ * X r₂ τ) = ∏ t : Fin N, f t (τ t) := by
        intro τ
        have hm1 : r₁ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ r₁
        have hm2 : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨Ne.symm hr, Finset.mem_univ r₂⟩
        rw [← Finset.prod_erase_mul Finset.univ _ hm1,
          ← Finset.prod_erase_mul (Finset.univ.erase r₁) _ hm2]
        conv_rhs =>
          rw [← Finset.prod_erase_mul Finset.univ _ hm1,
            ← Finset.prod_erase_mul (Finset.univ.erase r₁) _ hm2]
        have herase : ∏ t ∈ (Finset.univ.erase r₁).erase r₂, f t (τ t) =
            ∏ t ∈ (Finset.univ.erase r₁).erase r₂, p (τ t) := by
          refine Finset.prod_congr rfl fun t ht => ?_
          have ht2 : t ≠ r₂ := (Finset.mem_erase.mp ht).1
          have ht1 : t ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [f, ht1, ht2]
        rw [herase]
        dsimp only [f, X]
        simp only [↓reduceIte, Ne.symm hr]
        ring
      simp_rw [hpt]
      rw [sum_prod_pi_fin, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r₁)]
      have hfac0 : ∑ b : Fin d, f r₁ b = 0 := by
        dsimp only [f]; simp only [↓reduceIte]; exact hsingle_mean
      rw [hfac0, mul_zero]
  have hnum : (∑ τ : Fin N → Fin d, (∏ t : Fin N, p (τ t)) * (∑ r : Fin N, X r τ) ^ 2) =
      (N : ℝ) * (p a * (1 - p a)) := by
    have hexp : ∀ τ : Fin N → Fin d,
        (∏ t : Fin N, p (τ t)) * (∑ r : Fin N, X r τ) ^ 2 =
          ∑ r₁ : Fin N, ∑ r₂ : Fin N, (∏ t : Fin N, p (τ t)) * (X r₁ τ * X r₂ τ) := by
      intro τ
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => by rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap2 : (∑ r₁ : Fin N, ∑ τ : Fin N → Fin d, ∑ r₂ : Fin N,
        (∏ t : Fin N, p (τ t)) * (X r₁ τ * X r₂ τ)) =
        ∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ τ : Fin N → Fin d,
          (∏ t : Fin N, p (τ t)) * (X r₁ τ * X r₂ τ) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap2]
    simp_rw [hpair]
    simp
  rw [hnum]
  field_simp [hN_pos.ne']

end TruthMines.GapMeasureUniqueness
