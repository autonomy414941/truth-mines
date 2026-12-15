module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Spectrum
public import TruthMines.YangMills4DMassGap.SUNHaar

/-!
# `𝔰𝔲(N)` Generators, Determinant-`1` Curves, and Quadratic Casimir Completeness

Traceless Hermitian `𝔰𝔲(N)` Lie-algebra calculus for 4D `SU(N)` Dyson–Schwinger loop equations:
- Orthonormal-projected traceless Hermitian generators `suGenerator N α`;
- Exact determinant-`1` proof `(unitaryExp B t).det = 1` for traceless Hermitian `B`, yielding
  smooth curves `sunExp B hB htr t : SUN N`;
- Exact `SU(N)` quadratic Casimir completeness `∑ α, (suGenerator N α)^2 = ((N - 1 / N : ℝ) : ℂ) • 1`
  and sharp unitary Lie-derivative trace inequality
  `∑ α, (Im Tr(suGenerator N α * W))^2 ≤ 2 * (N - Re Tr W)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 3: `𝔰𝔲(N)` Generators, Determinant-`1` Curves, and Quadratic Casimir -/

/-- Traceless Hermitian generator `T_α = E_α - (Tr(E_α) / N) I_N` of `𝔰𝔲(N)` built from the
orthonormal `N × N` Hermitian basis `TruthMines.Core.hermitianBasis N`. -/
noncomputable def suGenerator (N : ℕ) (α : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  TruthMines.Core.hermitianBasis N α -
    ((TruthMines.Core.hermitianBasis N α).trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

theorem trace_hermitianBasis (N : ℕ) (α : Fin N × Fin N) :
    (TruthMines.Core.hermitianBasis N α).trace = if α.1 = α.2 then 1 else 0 := by
  have h := TruthMines.Core.hsInner_hermitianBasis_eq N α (1 : Matrix (Fin N) (Fin N) ℂ)
  have hhs : TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) 1 =
      (TruthMines.Core.hermitianBasis N α).trace := by
    unfold TruthMines.Core.hsInner
    rw [(TruthMines.Core.hermitianBasis_isHermitian N α).eq, mul_one]
  rw [hhs] at h
  rcases α with ⟨i, j⟩
  dsimp only at h ⊢
  split_ifs with hdiag
  · subst hdiag
    simp [h]
  · by_cases hlt : i < j
    · have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) j i = 0 :=
        Matrix.one_apply_ne (Ne.symm (ne_of_lt hlt))
      have h2 : (1 : Matrix (Fin N) (Fin N) ℂ) i j = 0 :=
        Matrix.one_apply_ne (ne_of_lt hlt)
      simp [h, hdiag, hlt, h1, h2]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hdiag)
      have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) j i = 0 :=
        Matrix.one_apply_ne (ne_of_lt hgt)
      have h2 : (1 : Matrix (Fin N) (Fin N) ℂ) i j = 0 :=
        Matrix.one_apply_ne (Ne.symm (ne_of_lt hgt))
      simp [h, hdiag, hlt, h1, h2]

theorem suGenerator_isHermitian (N : ℕ) (α : Fin N × Fin N) :
    (suGenerator N α).IsHermitian := by
  unfold suGenerator
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub,
    (TruthMines.Core.hermitianBasis_isHermitian N α).eq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, trace_hermitianBasis]
  split_ifs <;> simp

theorem suGenerator_trace_eq_zero {N : ℕ} (hN : 1 ≤ N) (α : Fin N × Fin N) :
    (suGenerator N α).trace = 0 := by
  unfold suGenerator
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_cancel₀ _ hNc, sub_self]

/-- For every Hermitian matrix `B` with `Tr(B) = 0`, `exp(t i B)` has determinant `1` and thus
lies in `SU(N)`. -/
theorem det_unitaryExp_eq_one_of_trace_eq_zero {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) :
    (TruthMines.Core.unitaryExp B t).det = 1 := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hBH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N) ℂ := hBH.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let lam : Fin N → ℂ := Complex.ofReal ∘ hBH.eigenvalues
  have hB_spec : B = U * Matrix.diagonal lam * Uᴴ := by
    have hs := hBH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hs
  let g : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    U * Matrix.diagonal (fun k => Complex.exp ((s : ℂ) * Complex.I * lam k)) * Uᴴ
  have hg_mul : ∀ s₁ s₂ : ℝ, g s₁ * g s₂ = g (s₁ + s₂) := by
    intro s₁ s₂
    dsimp only [g]
    calc
      (U * Matrix.diagonal (fun k => Complex.exp ((s₁ : ℂ) * Complex.I * lam k)) * Uᴴ) *
          (U * Matrix.diagonal (fun k => Complex.exp ((s₂ : ℂ) * Complex.I * lam k)) * Uᴴ)
          = U * (Matrix.diagonal (fun k => Complex.exp ((s₁ : ℂ) * Complex.I * lam k)) *
              ((Uᴴ * U) *
                Matrix.diagonal (fun k => Complex.exp ((s₂ : ℂ) * Complex.I * lam k)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k =>
            Complex.exp (((s₁ + s₂ : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
            rw [hUhU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            have hdiag : (fun i => Complex.exp ((s₁ : ℂ) * Complex.I * lam i) *
                Complex.exp ((s₂ : ℂ) * Complex.I * lam i)) =
                (fun k => Complex.exp (((s₁ + s₂ : ℝ) : ℂ) * Complex.I * lam k)) := by
              funext k
              rw [← Complex.exp_add]
              push_cast
              ring_nf
            rw [hdiag]
  have hg_zero : g 0 = 1 := by
    dsimp only [g]
    simp [hUUh]
  have hg_deriv : ∀ (s : ℝ) (i j : Fin N),
      HasDerivAt (fun r => g (-r) i j) ((-((Complex.I • B) * g (-s))) i j) s := by
    intro s i j
    have hprod : (Complex.I • B) * g (-s) =
        U * Matrix.diagonal (fun k =>
          Complex.I * lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
      dsimp only [g]
      rw [Matrix.smul_mul, hB_spec]
      calc
        Complex.I • ((U * Matrix.diagonal lam * Uᴴ) *
            (U * Matrix.diagonal (fun k =>
              Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ))
            = Complex.I • (U * (Matrix.diagonal lam *
                ((Uᴴ * U) * Matrix.diagonal (fun k =>
                  Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)))) * Uᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k =>
              Complex.I * lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
              rw [hUhU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              have hsm : Complex.I • (U * Matrix.diagonal (fun k =>
                  lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ) =
                  U * (Complex.I • Matrix.diagonal (fun k =>
                    lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k))) * Uᴴ := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
              rw [hsm]
              congr 2
              ext a b
              simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero]
              split_ifs <;> ring
    have hentry : ∀ r : ℝ, g (-r) i j =
        ∑ k : Fin N, U i k * Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k) * (Uᴴ) k j := by
      intro r
      dsimp only [g]
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [hentry]
    have hrhs : (-((Complex.I • B) * g (-s))) i j =
        ∑ k : Fin N, U i k *
          ((-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) *
          (Uᴴ) k j := by
      rw [Matrix.neg_apply, hprod, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hrhs]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k))
        ((-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) s := by
      have h1 := hasDerivAt_exp_smul_const (-Complex.I * lam k) s
      have hfn : (fun r : ℝ => NormedSpace.exp (r • (-Complex.I * lam k))) =
          fun r : ℝ => Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k) := by
        funext r
        rw [Complex.exp_eq_exp_ℂ]
        congr 1
        simp only [Complex.real_smul]
        push_cast
        ring
      have hval : NormedSpace.exp (s • (-Complex.I * lam k)) * (-Complex.I * lam k) =
          (-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k) := by
        rw [Complex.exp_eq_exp_ℂ, mul_comm]
        congr 2
        simp only [Complex.real_smul]
        push_cast
        ring
      rwa [hfn, hval] at h1
    simpa [mul_assoc] using (hexp.const_mul (U i k)).mul_const ((Uᴴ) k j)
  have hf_eq_g : TruthMines.Core.unitaryExp B t = g t := by
    let H : ℝ → Matrix (Fin N) (Fin N) ℂ := fun r => TruthMines.Core.unitaryExp B r * g (-r)
    have hH_const : ∀ i j : Fin N, H t i j = H 0 i j := by
      intro i j
      have hH_deriv : ∀ s : ℝ, HasDerivAt (fun r => H r i j) 0 s := by
        intro s
        have hentry : (fun r => H r i j) =
            fun r => ∑ k : Fin N, TruthMines.Core.unitaryExp B r i k * g (-r) k j := by
          funext r
          simp [H, Matrix.mul_apply]
        rw [hentry]
        have hsum : HasDerivAt
            (fun r => ∑ k : Fin N, TruthMines.Core.unitaryExp B r i k * g (-r) k j)
            (∑ k : Fin N,
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j +
                TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j)) s := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          have hd1 : HasDerivAt (fun r => TruthMines.Core.unitaryExp B r i k)
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k) s := by
            have hcurve := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B i k s
            simpa [TruthMines.Core.unitaryExpCurve] using hcurve
          have hd2 := hg_deriv s k j
          exact hd1.mul hd2
        have hzero : (∑ k : Fin N,
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j +
                TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j)) = 0 := by
          rw [Finset.sum_add_distrib]
          have hleft : (∑ k : Fin N,
              (TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j) =
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) * g (-s)) i j := by
            simp only [Matrix.mul_apply]
          have hright : (∑ k : Fin N,
              TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j) =
              -(TruthMines.Core.unitaryExp B s * ((Complex.I • B) * g (-s))) i j := by
            simp [Matrix.mul_apply, ← Finset.sum_neg_distrib]
          rw [hleft, hright, Matrix.mul_assoc, add_neg_cancel]
        rwa [hzero] at hsum
      exact is_const_of_deriv_eq_zero (𝕜 := ℝ) (fun s => (hH_deriv s).differentiableAt)
        (fun s => (hH_deriv s).deriv) t 0
    have hH_eq : H t = 1 := by
      ext i j
      rw [hH_const i j]
      simp [H, hg_zero, TruthMines.Core.unitaryExp_zero]
    calc
      TruthMines.Core.unitaryExp B t = TruthMines.Core.unitaryExp B t * (g (-t) * g t) := by
        rw [hg_mul, neg_add_cancel, hg_zero, Matrix.mul_one]
      _ = H t * g t := by rw [← Matrix.mul_assoc]
      _ = g t := by rw [hH_eq, Matrix.one_mul]
  rw [hf_eq_g]
  dsimp only [g]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUUh, Matrix.det_one,
    one_mul, Matrix.det_diagonal, ← Complex.exp_sum]
  have hsum_lam : (∑ k : Fin N, lam k) = B.trace := by
    rw [hB_spec, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]
  have hexp_sum : (∑ k : Fin N, (t : ℂ) * Complex.I * lam k) =
      (t : ℂ) * Complex.I * (∑ k : Fin N, lam k) := by
    rw [Finset.mul_sum]
  rw [hexp_sum, hsum_lam, hBtr, mul_zero, Complex.exp_zero]

/-- `exp(t i B)` as an element of `SU(N)` for traceless Hermitian `B`. -/
noncomputable def sunExp {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) : SUN N :=
  ⟨TruthMines.Core.unitaryExp B t, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t,
      det_unitaryExp_eq_one_of_trace_eq_zero hBH hBtr t⟩⟩

/-- Exact `SU(N)` quadratic Casimir completeness identity:
`∑ α : Fin N × Fin N, (suGenerator N α)^2 = (N - 1/N) I_N`. -/
theorem sum_suGenerator_sq {N : ℕ} (hN : 1 ≤ N) :
    ∑ α : Fin N × Fin N, (suGenerator N α) ^ 2 =
      (((N : ℝ) - 1 / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ α : Fin N × Fin N,
      (suGenerator N α) ^ 2 =
        (TruthMines.Core.hermitianBasis N α) ^ 2 -
        ((2 * (TruthMines.Core.hermitianBasis N α).trace / (N : ℂ))) •
          TruthMines.Core.hermitianBasis N α +
        (((TruthMines.Core.hermitianBasis N α).trace ^ 2 / ((N : ℂ) ^ 2))) •
          (1 : Matrix (Fin N) (Fin N) ℂ) := by
    intro α
    unfold suGenerator
    set E := TruthMines.Core.hermitianBasis N α
    set c : ℂ := E.trace / (N : ℂ)
    calc
      (E - c • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ 2
          = (E - c • 1) * (E - c • 1) := sq _
      _ = E ^ 2 - (2 * c) • E + (c ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
          simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, sq, smul_smul, two_mul, add_smul]
          abel
      _ = E ^ 2 - (2 * E.trace / (N : ℂ)) • E +
            (E.trace ^ 2 / (N : ℂ) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
          have hc1 : 2 * c = 2 * E.trace / (N : ℂ) := by dsimp [c]; ring
          have hc2 : c ^ 2 = E.trace ^ 2 / (N : ℂ) ^ 2 := by dsimp [c]; ring
          rw [hc1, hc2]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [TruthMines.Core.sum_hermitianBasis_sq]
  have hdiag_E : ∑ α : Fin N × Fin N,
      (2 * (TruthMines.Core.hermitianBasis N α).trace / (N : ℂ)) •
        TruthMines.Core.hermitianBasis N α =
      ((2 : ℂ) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have h1 := (TruthMines.Core.hermitianBasis_expand N (1 : Matrix (Fin N) (Fin N) ℂ)).symm
    have hcoeff : ∀ α : Fin N × Fin N,
        TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) 1 =
          (TruthMines.Core.hermitianBasis N α).trace := by
      intro α
      unfold TruthMines.Core.hsInner
      rw [(TruthMines.Core.hermitianBasis_isHermitian N α).eq, mul_one]
    simp_rw [hcoeff] at h1
    calc
      ∑ α : Fin N × Fin N,
          (2 * (TruthMines.Core.hermitianBasis N α).trace / (N : ℂ)) •
            TruthMines.Core.hermitianBasis N α
          = ((2 : ℂ) / (N : ℂ)) •
              ∑ α : Fin N × Fin N,
                (TruthMines.Core.hermitianBasis N α).trace •
                  TruthMines.Core.hermitianBasis N α := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [smul_smul]
            congr 1
            ring
      _ = ((2 : ℂ) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by rw [h1]
  have hdiag_sq : ∑ α : Fin N × Fin N,
      ((TruthMines.Core.hermitianBasis N α).trace ^ 2 / (N : ℂ) ^ 2) •
        (1 : Matrix (Fin N) (Fin N) ℂ) =
      ((1 : ℂ) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [← Finset.sum_smul]
    congr 1
    simp_rw [trace_hermitianBasis]
    have hcard : (∑ α : Fin N × Fin N,
        ((if α.1 = α.2 then (1 : ℂ) else 0) ^ 2 / (N : ℂ) ^ 2)) =
        (N : ℂ) / (N : ℂ) ^ 2 := by
      rw [← Finset.sum_div]
      congr 1
      have hite : ∀ α : Fin N × Fin N,
          (if α.1 = α.2 then (1 : ℂ) else 0) ^ 2 = if α.1 = α.2 then 1 else 0 := by
        intro α
        split_ifs <;> norm_num
      simp_rw [hite, Fintype.sum_prod_type]
      simp [Fintype.card_fin]
    rw [hcard]
    field_simp [hNc]
  rw [hdiag_E, hdiag_sq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, mul_one]
    field_simp [hNc]
    ring
  · simp [Matrix.one_apply_ne hij]

/-- Unitary Lie-derivative trace bound: for every `W ∈ U(N)`,
`∑ α, (Im Tr(suGenerator N α * W))^2 ≤ 2 * (N - Re Tr W)`. -/
theorem sum_im_trace_suGenerator_mul_sq_le {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∑ α : Fin N × Fin N, ((suGenerator N α * W).trace.im) ^ 2 ≤
      2 * ((N : ℝ) - W.trace.re) := by
  by_cases hN0 : N = 0
  · subst hN0
    have : IsEmpty (Fin 0) := Fin.isEmpty
    simp
  have hWW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hW'W : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  let H : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℝ) : ℂ) • (W + Wᴴ)
  let M : Matrix (Fin N) (Fin N) ℂ := (-(Complex.I / 2)) • (W - Wᴴ)
  have hMH : M.IsHermitian := by
    dsimp only [M]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp [Complex.conj_I]
    ring
  have hHH : H.IsHermitian := by
    dsimp only [H]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp
  have him_eq : ∀ {T : Matrix (Fin N) (Fin N) ℂ}, T.IsHermitian →
      (T * W).trace.im = (TruthMines.Core.hsInner T M).re := by
    intro T hTH
    unfold TruthMines.Core.hsInner
    rw [hTH.eq]
    dsimp only [M]
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul]
    have hconj : (T * Wᴴ).trace = star (T * W).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hTH.eq, Matrix.trace_mul_comm]
    rw [hconj]
    set z : ℂ := (T * W).trace
    have hz : (-(Complex.I / 2) * (z - star z)).re = z.im := by
      simp [Complex.mul_re]
      ring
    exact hz.symm
  have hparseval_E : ∑ α : Fin N × Fin N,
      (TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M).re ^ 2 =
      TruthMines.Core.hsNormSq M := by
    have hexp := TruthMines.Core.hermitianBasis_expand_real hMH
    have hnorm := (TruthMines.Core.hsInner_self_eq_hsNormSq M).symm
    have hinner_eq : TruthMines.Core.hsInner M M =
        ∑ α : Fin N × Fin N,
          ((TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M).re : ℂ) *
            TruthMines.Core.hsInner M (TruthMines.Core.hermitianBasis N α) := by
      conv_lhs =>
        arg 2
        rw [hexp]
      rw [TruthMines.Core.hsInner_sum_right]
      refine Finset.sum_congr rfl fun α _ => TruthMines.Core.hsInner_smul_right _ _ _
    have hre := congrArg (fun z : ℂ => Complex.reAddGroupHom z) hinner_eq
    rw [map_sum Complex.reAddGroupHom] at hre
    change (TruthMines.Core.hsInner M M).re =
      ∑ α : Fin N × Fin N,
        (((TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M).re : ℂ) *
          TruthMines.Core.hsInner M (TruthMines.Core.hermitianBasis N α)).re at hre
    rw [← hnorm, Complex.ofReal_re] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun α _ => ?_
    have him0 : (TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M).im = 0 :=
      TruthMines.Core.hsInner_hermitian_im_eq_zero
        (TruthMines.Core.hermitianBasis_isHermitian N α) hMH
    have hsym : TruthMines.Core.hsInner M (TruthMines.Core.hermitianBasis N α) =
        star (TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M) :=
      (TruthMines.Core.hsInner_conj_symm _ _).symm
    rw [hsym]
    set z := TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M
    simp [Complex.mul_re, sq]
  have hsu_le_E : ∑ α : Fin N × Fin N, ((suGenerator N α * W).trace.im) ^ 2 ≤
      TruthMines.Core.hsNormSq M := by
    simp_rw [him_eq (suGenerator_isHermitian N _)]
    have hterm : ∀ α : Fin N × Fin N,
        (TruthMines.Core.hsInner (suGenerator N α) M).re =
          (TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M).re -
          (if α.1 = α.2 then M.trace.re / (N : ℝ) else 0) := by
      intro α
      unfold suGenerator TruthMines.Core.hsInner
      rw [Matrix.conjTranspose_sub,
        (TruthMines.Core.hermitianBasis_isHermitian N α).eq,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, trace_hermitianBasis,
        Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
      split_ifs with hdiag
      · simp only [one_div, smul_eq_mul, Complex.sub_re, sub_right_inj]
        change ((star ((N : ℂ)⁻¹)) * M.trace).re = M.trace.re / (N : ℝ)
        have hstarN : star ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
          push_cast
          simp
        rw [hstarN, Complex.re_ofReal_mul, div_eq_inv_mul]
      · simp
    simp_rw [hterm]
    have hident : (∑ α : Fin N × Fin N,
        ((TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M).re -
          (if α.1 = α.2 then M.trace.re / (N : ℝ) else 0)) ^ 2) =
        (∑ α : Fin N × Fin N,
          (TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M).re ^ 2) -
        M.trace.re ^ 2 / (N : ℝ) := by
      have hsub : ∀ a b : ℝ, (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := fun a b => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      have hcross : (∑ α : Fin N × Fin N,
          2 * (TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M).re *
            (if α.1 = α.2 then M.trace.re / (N : ℝ) else 0)) =
          2 * M.trace.re ^ 2 / (N : ℝ) := by
        have h1 : ∀ α : Fin N × Fin N,
            2 * (TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) M).re *
              (if α.1 = α.2 then M.trace.re / (N : ℝ) else 0) =
            if α.1 = α.2 then (2 * M.trace.re / (N : ℝ)) * (M α.1 α.1).re else 0 := by
          rintro ⟨i, j⟩
          dsimp only
          split_ifs with hdiag
          · subst hdiag
            have hhs := TruthMines.Core.hsInner_hermitianBasis_eq N (i, i) M
            simp only [↓reduceIte] at hhs
            rw [hhs]
            ring
          · ring
        simp_rw [h1, Fintype.sum_prod_type]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        have htrM : (∑ i : Fin N, (M i i).re) = M.trace.re := by
          change (∑ i : Fin N, Complex.reAddGroupHom (M i i)) =
            Complex.reAddGroupHom (∑ i : Fin N, M i i)
          exact (map_sum Complex.reAddGroupHom _ _).symm
        rw [htrM]
        ring
      have hsq_diag : (∑ α : Fin N × Fin N,
          (if α.1 = α.2 then M.trace.re / (N : ℝ) else 0) ^ 2) =
          M.trace.re ^ 2 / (N : ℝ) := by
        have hite : ∀ α : Fin N × Fin N,
            (if α.1 = α.2 then M.trace.re / (N : ℝ) else 0) ^ 2 =
            if α.1 = α.2 then M.trace.re ^ 2 / (N : ℝ) ^ 2 else 0 := by
          intro α
          split_ifs <;> ring
        simp_rw [hite, Fintype.sum_prod_type]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNr]
      rw [hcross, hsq_diag]
      ring
    rw [hident, hparseval_E]
    have hnonneg : 0 ≤ M.trace.re ^ 2 / (N : ℝ) :=
      div_nonneg (sq_nonneg _) (Nat.cast_nonneg N)
    linarith
  have hMH_sq : M ^ 2 + (1 - H) ^ 2 = (2 : ℂ) • (1 - H) := by
    have hH2_M2 : H ^ 2 + M ^ 2 = 1 := by
      dsimp only [H, M]
      simp only [sq, Matrix.smul_mul, Matrix.mul_smul,
        add_mul, mul_add, sub_mul, mul_sub, hWW', hW'W]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hlhs : (1 : ℂ) / 2 * ((1 : ℂ) / 2 * ((W * W) i j + (1 : Matrix (Fin N) (Fin N) ℂ) i j) +
            (1 : ℂ) / 2 * ((1 : Matrix (Fin N) (Fin N) ℂ) i j + (Wᴴ * Wᴴ) i j)) +
          -(Complex.I / 2) * (-(Complex.I / 2) * ((W * W) i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j) -
            -(Complex.I / 2) * ((1 : Matrix (Fin N) (Fin N) ℂ) i j - (Wᴴ * Wᴴ) i j)) =
          ((1 + Complex.I ^ 2) / 4) * ((W * W) i j + (Wᴴ * Wᴴ) i j) +
            ((1 - Complex.I ^ 2) / 2) * (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
        ring
      rw [hlhs, Complex.I_sq]
      ring
    have h1H : (1 - H) ^ 2 = 1 - (2 : ℂ) • H + H ^ 2 := by
      simp only [sq, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul]
      abel
    ext i j
    have h1 := congrFun (congrFun hH2_M2 i) j
    have h2 := congrFun (congrFun h1H i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h2]
    linear_combination h1
  have htr_M2 : ((M ^ 2).trace).re = TruthMines.Core.hsNormSq M := by
    have h1 := TruthMines.Core.hsInner_self_eq_hsNormSq M
    unfold TruthMines.Core.hsInner at h1
    rw [hMH.eq, ← sq] at h1
    rw [h1]
    simp
  have htr_1H2 : (((1 - H) ^ 2).trace).re = TruthMines.Core.hsNormSq (1 - H) := by
    have h1HH : (1 - H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHH.eq]
    have h1 := TruthMines.Core.hsInner_self_eq_hsNormSq (1 - H)
    unfold TruthMines.Core.hsInner at h1
    rw [h1HH.eq, ← sq] at h1
    rw [h1]
    simp
  have htr_rhs : (((2 : ℂ) • (1 - H)).trace).re = 2 * ((N : ℝ) - W.trace.re) := by
    dsimp only [H]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose]
    simp [smul_eq_mul]
    ring
  have hsum_norm : TruthMines.Core.hsNormSq M + TruthMines.Core.hsNormSq (1 - H) =
      2 * ((N : ℝ) - W.trace.re) := by
    have htr := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => X.trace.re) hMH_sq
    rw [Matrix.trace_add, Complex.add_re, htr_M2, htr_1H2, htr_rhs] at htr
    exact htr
  linarith [TruthMines.Core.hsNormSq_nonneg (1 - H)]

end TruthMines.YangMills4DMassGap
