import TruthMines.AbsolutePPTSeparability.SymmetricExtensionDefs

/-!
# Universal Identity-Minus-Pure-State Extension, Boundary Singular APPT Non-Detection, and `3 ⊗ 3` PPT Bound-Entangled Separation

Establishes three foundational structural results for two-copy Bose-symmetric extensions
(`IsTwoBoseExtendible`, `[DPS04]` Section II, Eq. (3)):

1. **`isTwoBoseExtendible_one_sub_pureStateProj`**: for arbitrary local dimensions `m, n` and every
   normalized pure state vector `u : Fin m × Fin n → ℂ` (`∑_p ‖u p‖² = 1`), the rank-`(mn - 1)`
   complementary projection `1 - |u⟩⟨u|` admits an explicit two-copy Bose-symmetric extension.
2. **`isTwoBoseExtendible_of_isAbsolutelyPPT_of_det_eq_zero`**: for all `m, n ≥ 2`, every boundary
   (singular, `ρ.det = 0`) absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n` admits a two-copy Bose-symmetric
   extension (proved by combining Hildebrand's `2 × 2` necessary condition at minimum eigenvalue `0`
   with `isTwoBoseExtendible_one_sub_pureStateProj`).
3. **`exists_isPPT_not_isTwoBoseExtendible`**: strict separation beyond PPT on `ℂ^3 ⊗ ℂ^3` via an
   explicit rational Choi–Horodecki PPT bound-entangled quantum state `choiPPTBoundState` certified
   as non-extendible (`¬ IsTwoBoseExtendible choiPPTBoundState`, expectation `-5 / 421 < 0`) by an
   integer two-copy Bose-symmetric witness `choiBoseWitness`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Explicit Bose-symmetric tripartite vector
`Φ_{k, l} = s_l |ŵ_k⟩ ⊗ (|v_k, v_l⟩ + |v_l, v_k⟩) - s_k |ŵ_l⟩ ⊗ |v_l, v_l⟩`
driving the cross-term cancellation in `1 - |u⟩⟨u|`. -/
private def pairBoseVec {m n : ℕ}
    (s : Fin n → ℝ) (what : Fin n → Fin m → ℂ) (v : Fin n → Fin n → ℂ)
    (k l : Fin n) : (Fin m × Fin n) × Fin n → ℂ :=
  fun p =>
    (s l : ℂ) * what k p.1.1 * (v k p.1.2 * v l p.2 + v l p.1.2 * v k p.2) -
      (s k : ℂ) * what l p.1.1 * (v l p.1.2 * v l p.2)

private theorem pureStateProj_pairBoseVec_isBoseSymmetric {m n : ℕ}
    (s : Fin n → ℝ) (what : Fin n → Fin m → ℂ) (v : Fin n → Fin n → ℂ)
    (k l : Fin n) :
    IsBoseSymmetricTwoCopy (pureStateProj (pairBoseVec s what v k l)) := by
  have hvec : ∀ p : (Fin m × Fin n) × Fin n,
      pairBoseVec s what v k l (swapB12 p) = pairBoseVec s what v k l p := fun p => by
    rcases p with ⟨⟨a, b₁⟩, b₂⟩
    dsimp only [pairBoseVec, swapB12]
    ring
  constructor
  · intro p q; simp only [pureStateProj, Matrix.of_apply, hvec p]
  · intro p q; simp only [pureStateProj, Matrix.of_apply, hvec q]

private theorem partialTraceB_pureStateProj_pairBoseVec {m n : ℕ}
    (s : Fin n → ℝ) (what : Fin n → Fin m → ℂ) (v : Fin n → Fin n → ℂ)
    (horth_v : ∀ p q : Fin n, (∑ b : Fin n, v p b * star (v q b)) = if p = q then 1 else 0)
    {k l : Fin n} (hkl : k ≠ l) :
    partialTraceB (pureStateProj (pairBoseVec s what v k l)) =
      (((s l) ^ 2 : ℝ) : ℂ) • kron (pureStateProj (what k)) (pureStateProj (v l)) +
        pureStateProj (fun p : Fin m × Fin n =>
          (s l : ℂ) * what k p.1 * v k p.2 - (s k : ℂ) * what l p.1 * v l p.2) := by
  have hkk : (∑ b : Fin n, v k b * star (v k b)) = 1 := by simpa using horth_v k k
  have hll : (∑ b : Fin n, v l b * star (v l b)) = 1 := by simpa using horth_v l l
  have hkl0 : (∑ b : Fin n, v k b * star (v l b)) = 0 := by simpa [hkl] using horth_v k l
  have hlk0 : (∑ b : Fin n, v l b * star (v k b)) = 0 := by simpa [hkl.symm] using horth_v l k
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTraceB_apply, pureStateProj, Matrix.of_apply, pairBoseVec,
    Matrix.add_apply, Matrix.smul_apply, kron_apply, smul_eq_mul]
  let A₁ : ℂ := (s l : ℂ) * what k a₁ * v l b₁
  let B₁ : ℂ := (s l : ℂ) * what k a₁ * v k b₁ - (s k : ℂ) * what l a₁ * v l b₁
  let A₂ : ℂ := (s l : ℂ) * what k a₂ * v l b₂
  let B₂ : ℂ := (s l : ℂ) * what k a₂ * v k b₂ - (s k : ℂ) * what l a₂ * v l b₂
  have hexp : ∀ j : Fin n,
      ((s l : ℂ) * what k a₁ * (v k b₁ * v l j + v l b₁ * v k j) -
          (s k : ℂ) * what l a₁ * (v l b₁ * v l j)) *
        star ((s l : ℂ) * what k a₂ * (v k b₂ * v l j + v l b₂ * v k j) -
          (s k : ℂ) * what l a₂ * (v l b₂ * v l j)) =
      (A₁ * star A₂) * (v k j * star (v k j)) +
        (A₁ * star B₂) * (v k j * star (v l j)) +
        (B₁ * star A₂) * (v l j * star (v k j)) +
        (B₁ * star B₂) * (v l j * star (v l j)) := fun j => by
    dsimp only [A₁, B₁, A₂, B₂]
    simp only [star_sub, star_add, star_mul]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hkk, hkl0, hlk0, hll,
    mul_one, mul_zero, add_zero]
  dsimp only [A₁, B₁, A₂, B₂]
  simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

/-- For arbitrary local dimensions `m, n` and every normalized pure state vector
`u : Fin m × Fin n → ℂ` (`∑_p ‖u p‖² = 1`), `1 - |u⟩⟨u|` admits an explicit two-copy
Bose-symmetric extension. -/
theorem isTwoBoseExtendible_one_sub_pureStateProj {m n : ℕ}
    {u : Fin m × Fin n → ℂ}
    (hu : (∑ p : Fin m × Fin n, Complex.normSq (u p)) = 1) :
    IsTwoBoseExtendible ((1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) - pureStateProj u) := by
  let Umat : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun b a => u (a, b)
  let HY : Matrix (Fin n) (Fin n) ℂ := Umat * Umatᴴ
  let hHY : HY.IsHermitian := (mul_conjTranspose_posSemidef Umat).1
  let V : Matrix (Fin n) (Fin n) ℂ := (hHY.eigenvectorUnitary : Matrix _ _ ℂ)
  let d : Fin n → ℝ := hHY.eigenvalues
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin n) ℂ := hHY.eigenvectorUnitary.2
  have hV_inv : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV_mem)
  have hV_inv' : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hV_mem)
  have hHY_spec : HY = V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ := by
    simpa [V, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hHY.spectral_theorem
  let Yhat : Matrix (Fin n) (Fin m) ℂ := Vᴴ * Umat
  have hUmat_eq : Umat = V * Yhat := by
    dsimp only [Yhat]; rw [← Matrix.mul_assoc, hV_inv', Matrix.one_mul]
  have horth : Yhat * Yhatᴴ = Matrix.diagonal (fun k => (d k : ℂ)) := by
    calc Yhat * Yhatᴴ = Vᴴ * HY * V := by
          simp only [Yhat, HY, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (Vᴴ * V) * Matrix.diagonal (fun k => (d k : ℂ)) * (Vᴴ * V) := by
          rw [hHY_spec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k => (d k : ℂ)) := by
          rw [hV_inv, Matrix.one_mul, Matrix.mul_one]
  have hd_nn : ∀ k : Fin n, 0 ≤ d k := fun k => by
    have hdiag : (Yhat * Yhatᴴ) k k = (Matrix.diagonal (fun q => (d q : ℂ))) k k := by rw [horth]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at hdiag
    have hre := congrArg Complex.re hdiag
    have hsum : (∑ a : Fin m, Complex.normSq (Yhat k a)) = d k := by
      simpa [Complex.mul_conj] using hre
    rw [← hsum]
    exact Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _
  have hsum_d : (∑ k : Fin n, d k) = 1 := by
    have htr : (Matrix.diagonal (fun k => (d k : ℂ))).trace = HY.trace := by
      calc (Matrix.diagonal (fun k => (d k : ℂ))).trace
          = ((Vᴴ * HY) * V).trace := by rw [← horth]; simp [Yhat, HY, Matrix.mul_assoc]
        _ = (V * (Vᴴ * HY)).trace := Matrix.trace_mul_comm _ _
        _ = ((V * Vᴴ) * HY).trace := by rw [Matrix.mul_assoc]
        _ = HY.trace := by rw [hV_inv', Matrix.one_mul]
    have hre := congrArg Complex.re htr
    have hL : (Matrix.diagonal (fun k => (d k : ℂ))).trace.re = ∑ k : Fin n, d k := by
      simp [Matrix.trace, Matrix.diag]
    have hR : HY.trace.re = ∑ p : Fin m × Fin n, Complex.normSq (u p) := by
      simp only [HY, Umat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Complex.re_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    linarith
  let s : Fin n → ℝ := fun k => Real.sqrt (d k)
  let inv_s : Fin n → ℝ := fun k => if d k = 0 then 0 else (Real.sqrt (d k))⁻¹
  let what : Fin n → Fin m → ℂ := fun k a => (inv_s k : ℂ) * Yhat k a
  let v : Fin n → Fin n → ℂ := fun k b => V b k
  have hs_sq : ∀ k : Fin n, (s k) ^ 2 = d k := fun k => Real.sq_sqrt (hd_nn k)
  have hsw : ∀ k : Fin n, ∀ a : Fin m, (s k : ℂ) * what k a = Yhat k a := fun k a => by
    by_cases hk : d k = 0
    · have hdiag := congrFun (congrFun horth k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, hk,
        Complex.ofReal_zero] at hdiag
      have hre := congrArg Complex.re hdiag
      have hsum0 : (∑ j : Fin m, Complex.normSq (Yhat k j)) = 0 := by
        simpa [Complex.mul_conj] using hre
      have ha0 : Yhat k a = 0 := Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp
          hsum0 a (Finset.mem_univ a))
      simp [s, what, inv_s, hk, ha0]
    · have hpos : 0 < Real.sqrt (d k) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hd_nn k) (Ne.symm hk))
      have hne : (Real.sqrt (d k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      dsimp only [s, what, inv_s]
      simp only [hk, ↓reduceIte]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hu_decomp : ∀ a : Fin m, ∀ b : Fin n,
      u (a, b) = ∑ k : Fin n, (s k : ℂ) * what k a * v k b := fun a b => by
    have h1 := congrFun (congrFun hUmat_eq b) a
    simp only [Umat, Matrix.of_apply, Matrix.mul_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => by rw [hsw k a]; dsimp only [v]; ring
  have horth_v : ∀ p q : Fin n,
      (∑ b : Fin n, v p b * star (v q b)) = if p = q then 1 else 0 := fun p q => by
    have h1 := congrFun (congrFun hV_inv q) p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    trans (if q = p then (1 : ℂ) else 0)
    · rw [← h1]
      refine Finset.sum_congr rfl fun b _ => by dsimp only [v]; rw [mul_comm]
    · by_cases hpq : p = q <;> simp [hpq, eq_comm]
  have hv_norm : ∀ l : Fin n, (∑ b : Fin n, Complex.normSq (v l b)) = 1 := fun l => by
    have h1 := horth_v l l
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.one_re] at hre
    have hc : (∑ b : Fin n, v l b * star (v l b)).re = ∑ b : Fin n, Complex.normSq (v l b) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    linarith
  have hv_compl : (∑ l : Fin n, pureStateProj (v l)) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext b₁ b₂
    have h1 := congrFun (congrFun hV_inv' b₁) b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h1
    simp only [Matrix.sum_apply, pureStateProj, Matrix.of_apply, v]
    exact h1
  let H : Fin n → Matrix (Fin m) (Fin m) ℂ := fun l =>
    (1 : Matrix (Fin m) (Fin m) ℂ) - pureStateProj (what l) -
      (((1 / 2 * d l : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase l, pureStateProj (what k))
  have hH_psd : ∀ l : Fin n, (H l).PosSemidef := fun l => by
    have hH_herm : (H l).IsHermitian := by
      dsimp only [H]
      refine (Matrix.isHermitian_one.sub (pureStateProj_posSemidef (what l)).1).sub ?_
      refine isHermitian_ofReal_smul _ ?_
      change (∑ k ∈ Finset.univ.erase l, pureStateProj (what k))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => (pureStateProj_posSemidef (what k)).1.eq
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH_herm, fun x => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, by simp [isHermitian_dotProduct_mulVec_im_zero hH_herm x]⟩
    let ip : Fin n → ℝ := fun k => Complex.normSq (∑ a : Fin m, star (x a) * what k a)
    have hray_proj : ∀ k : Fin n,
        (star x ⬝ᵥ (pureStateProj (what k)).mulVec x).re = ip k := fun k => by
      let z : ℂ := ∑ a : Fin m, star (x a) * what k a
      have hq : star x ⬝ᵥ (pureStateProj (what k)).mulVec x = (Complex.normSq z : ℂ) := by
        have hz : (Complex.normSq z : ℂ) = z * star z := by
          rw [Complex.star_def, Complex.mul_conj]
        rw [hz]
        have hL : star x ⬝ᵥ (pureStateProj (what k)).mulVec x =
            ∑ a₁ : Fin m, ∑ a₂ : Fin m, star (x a₁) * (what k a₁ * star (what k a₂) * x a₂) := by
          simp only [dotProduct, Matrix.mulVec, pureStateProj, Matrix.of_apply, Pi.star_apply,
            Finset.mul_sum]
        have hR : z * star z =
            ∑ a₁ : Fin m, ∑ a₂ : Fin m, (star (x a₁) * what k a₁) * (star (what k a₂) * x a₂) := by
          dsimp only [z]; rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]; simp only [star_mul, star_star]
        rw [hL, hR]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      rw [hq, Complex.ofReal_re]
    have hray_one : (star x ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℂ).mulVec x).re =
        ∑ a : Fin m, Complex.normSq (x a) := by
      simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have hray_sum : (star x ⬝ᵥ (∑ k ∈ Finset.univ.erase l, pureStateProj (what k)).mulVec x).re =
        ∑ k ∈ Finset.univ.erase l, ip k := by
      have hm : (∑ k ∈ Finset.univ.erase l, pureStateProj (what k)).mulVec x =
          ∑ k ∈ Finset.univ.erase l, (pureStateProj (what k)).mulVec x := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
        rw [Finset.sum_comm]
      rw [hm, dotProduct_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => hray_proj k
    have hray_H : (star x ⬝ᵥ (H l).mulVec x).re =
        (∑ a : Fin m, Complex.normSq (x a)) - ip l -
          (1 / 2 * d l) * (∑ k ∈ Finset.univ.erase l, ip k) := by
      dsimp only [H]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hray_one, hray_proj l, hray_sum]
    rw [hray_H, Complex.zero_re]
    have hdl_le1 : d l ≤ 1 := by
      have : d l ≤ ∑ k : Fin n, d k :=
        Finset.single_le_sum (fun k _ => hd_nn k) (Finset.mem_univ l)
      linarith
    have hhalf_le1 : 1 / 2 * d l ≤ 1 := by linarith
    have hip_nn : 0 ≤ ∑ k ∈ Finset.univ.erase l, ip k :=
      Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    have hcomb : ip l + (1 / 2 * d l) * (∑ k ∈ Finset.univ.erase l, ip k) ≤ ∑ k : Fin n, ip k := by
      have hsplit : (∑ k : Fin n, ip k) = ip l + ∑ k ∈ Finset.univ.erase l, ip k := by
        rw [← Finset.add_sum_erase Finset.univ ip (Finset.mem_univ l)]
      rw [hsplit]; nlinarith
    have hbessel : (∑ k : Fin n, ip k) ≤ ∑ a : Fin m, Complex.normSq (x a) := by
      have hb := (normSq_sum_le_of_orthogonal_rows Yhat d horth x).2
      refine le_trans (le_of_eq ?_) hb
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [ip, what, inv_s]
      by_cases hk : d k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have hpos : 0 ≤ d k := hd_nn k
        have hpull' : (∑ a : Fin m, star (x a) * ((((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) * Yhat k a)) =
            (((Real.sqrt (d k))⁻¹ : ℝ) : ℂ) * ∑ a : Fin m, star (x a) * Yhat k a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hpull', map_mul, Complex.normSq_ofReal]
        have hinv_sq : (Real.sqrt (d k))⁻¹ * (Real.sqrt (d k))⁻¹ = (d k)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hpos]
        rw [hinv_sq]
        congr 1
        have hstar : star (∑ a : Fin m, star (x a) * Yhat k a) =
            ∑ a : Fin m, x a * star (Yhat k a) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [star_mul, star_star, mul_comm]
        rw [← hstar, Complex.star_def, Complex.normSq_conj]
    linarith
  let term1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    ∑ l : Fin n, kron (H l) (pureStateProj (v l))
  let term2 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • ∑ l : Fin n, ∑ k ∈ Finset.univ.erase l,
      partialTraceB (pureStateProj (pairBoseVec s what v k l))
  have ht1 : IsTwoBoseExtendible term1 :=
    isTwoBoseExtendible_finset_sum Finset.univ _ fun l _ =>
      isTwoBoseExtendible_kron_pureStateProj (hH_psd l) (hv_norm l)
  have ht2 : IsTwoBoseExtendible term2 := by
    refine (isTwoBoseExtendible_finset_sum Finset.univ _ fun l _ => ?_).smul_ofReal (by norm_num)
    refine isTwoBoseExtendible_finset_sum (Finset.univ.erase l) _ fun k hk => ?_
    exact ⟨pureStateProj (pairBoseVec s what v k l),
      pureStateProj_posSemidef _,
      pureStateProj_pairBoseVec_isBoseSymmetric s what v k l, rfl⟩
  suffices htot : term1 + term2 =
      (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) - pureStateProj u by
    rw [← htot]; exact ht1.add ht2
  have hterm2_eval : term2 =
      (∑ l : Fin n, (((1 / 2 * d l : ℝ) : ℂ) •
        kron (∑ k ∈ Finset.univ.erase l, pureStateProj (what k)) (pureStateProj (v l)))) +
      ((1 / 2 : ℝ) : ℂ) • ∑ l : Fin n, ∑ k ∈ Finset.univ.erase l,
        pureStateProj (fun p : Fin m × Fin n =>
          (s l : ℂ) * what k p.1 * v k p.2 - (s k : ℂ) * what l p.1 * v l p.2) := by
    dsimp only [term2]
    have hinner : ∀ l : Fin n,
        (∑ k ∈ Finset.univ.erase l, partialTraceB (pureStateProj (pairBoseVec s what v k l))) =
        (((d l : ℝ) : ℂ) • kron (∑ k ∈ Finset.univ.erase l, pureStateProj (what k))
            (pureStateProj (v l))) +
          ∑ k ∈ Finset.univ.erase l,
            pureStateProj (fun p : Fin m × Fin n =>
              (s l : ℂ) * what k p.1 * v k p.2 - (s k : ℂ) * what l p.1 * v l p.2) := fun l => by
      trans ∑ k ∈ Finset.univ.erase l,
        ((((s l) ^ 2 : ℝ) : ℂ) • kron (pureStateProj (what k)) (pureStateProj (v l)) +
          pureStateProj (fun p : Fin m × Fin n =>
            (s l : ℂ) * what k p.1 * v k p.2 - (s k : ℂ) * what l p.1 * v l p.2))
      · refine Finset.sum_congr rfl fun k hk =>
          partialTraceB_pureStateProj_pairBoseVec s what v horth_v (Finset.mem_erase.mp hk).1
      · rw [Finset.sum_add_distrib]; congr 1
        simp_rw [hs_sq l, ← Finset.smul_sum]
        congr 1
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [kron_apply, Matrix.sum_apply, Finset.sum_mul]
    simp_rw [hinner, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
    congr 1; refine Finset.sum_congr rfl fun l _ => by congr 1; push_cast; ring
  rw [hterm2_eval]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hcancel1 : (term1 +
      ∑ l : Fin n, (((1 / 2 * d l : ℝ) : ℂ) •
        kron (∑ k ∈ Finset.univ.erase l, pureStateProj (what k)) (pureStateProj (v l))))
        (a₁, b₁) (a₂, b₂) =
      (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (a₁, b₁) (a₂, b₂) -
        ∑ l : Fin n, pureStateProj (what l) a₁ a₂ * pureStateProj (v l) b₁ b₂ := by
    let E : Fin n → Matrix (Fin m) (Fin m) ℂ :=
      fun l => ∑ k ∈ Finset.univ.erase l, pureStateProj (what k)
    change ((∑ l : Fin n, kron ((1 : Matrix (Fin m) (Fin m) ℂ) - pureStateProj (what l) -
        ((1 / 2 * d l : ℝ) : ℂ) • E l) (pureStateProj (v l))) +
      ∑ l : Fin n, ((1 / 2 * d l : ℝ) : ℂ) • kron (E l) (pureStateProj (v l)))
        (a₁, b₁) (a₂, b₂) = _
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, kron_apply,
      Matrix.sub_apply, smul_eq_mul]
    have hsum_add : (∑ l : Fin n,
        ((1 : Matrix (Fin m) (Fin m) ℂ) a₁ a₂ - pureStateProj (what l) a₁ a₂ -
          ((1 / 2 * d l : ℝ) : ℂ) * E l a₁ a₂) *
          pureStateProj (v l) b₁ b₂) +
        (∑ l : Fin n, ((1 / 2 * d l : ℝ) : ℂ) *
          (E l a₁ a₂ * pureStateProj (v l) b₁ b₂)) =
        (∑ l : Fin n, (1 : Matrix (Fin m) (Fin m) ℂ) a₁ a₂ * pureStateProj (v l) b₁ b₂) -
          ∑ l : Fin n, pureStateProj (what l) a₁ a₂ * pureStateProj (v l) b₁ b₂ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum_add]
    congr 1
    rw [← Finset.mul_sum]
    have hv1 := congrFun (congrFun hv_compl b₁) b₂
    rw [Matrix.sum_apply] at hv1
    rw [hv1]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [Matrix.one_apply, Prod.mk.injEq, ha, hb]
  rw [← add_assoc, Matrix.add_apply, hcancel1]
  -- Now match the Lagrange identity on `(s_l what_k v_k - s_k what_l v_l)`!
  let f : Fin n → Fin m × Fin n → ℂ := fun k p => (s k : ℂ) * what k p.1 * v k p.2
  have hu_f : ∀ p : Fin m × Fin n, u p = ∑ k : Fin n, f k p := fun ⟨a, b⟩ => hu_decomp a b
  have hlag : (((1 / 2 : ℝ) : ℂ) • ∑ l : Fin n, ∑ k ∈ Finset.univ.erase l,
      pureStateProj (fun p : Fin m × Fin n =>
        (s l : ℂ) * what k p.1 * v k p.2 - (s k : ℂ) * what l p.1 * v l p.2)) (a₁, b₁) (a₂, b₂) =
      (∑ l : Fin n, pureStateProj (what l) a₁ a₂ * pureStateProj (v l) b₁ b₂) -
        pureStateProj u (a₁, b₁) (a₂, b₂) := by
    -- Extend `k ∈ univ.erase l` to all `k : Fin n` since `k = l` gives `0`!
    have hfull : (∑ l : Fin n, ∑ k ∈ Finset.univ.erase l,
        pureStateProj (fun p : Fin m × Fin n =>
          (s l : ℂ) * what k p.1 * v k p.2 - (s k : ℂ) * what l p.1 * v l p.2) (a₁, b₁) (a₂, b₂)) =
        ∑ l : Fin n, ∑ k : Fin n,
          pureStateProj (fun p : Fin m × Fin n =>
            (s l : ℂ) * what k p.1 * v k p.2 - (s k : ℂ) * what l p.1 * v l p.2) (a₁, b₁) (a₂, b₂) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
      have h0 : pureStateProj (fun p : Fin m × Fin n =>
          (s l : ℂ) * what l p.1 * v l p.2 - (s l : ℂ) * what l p.1 * v l p.2) (a₁, b₁) (a₂, b₂) = 0 := by
        simp [pureStateProj]
      rw [h0, zero_add]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [hfull]
    have hpt : ∀ l k : Fin n,
        pureStateProj (fun p : Fin m × Fin n =>
          (s l : ℂ) * what k p.1 * v k p.2 - (s k : ℂ) * what l p.1 * v l p.2) (a₁, b₁) (a₂, b₂) =
        (d l : ℂ) * (pureStateProj (what k) a₁ a₂ * pureStateProj (v k) b₁ b₂) +
          (d k : ℂ) * (pureStateProj (what l) a₁ a₂ * pureStateProj (v l) b₁ b₂) -
          f k (a₁, b₁) * star (f l (a₂, b₂)) -
          f l (a₁, b₁) * star (f k (a₂, b₂)) := fun l k => by
      simp only [pureStateProj, Matrix.of_apply, f, star_sub, star_mul, Complex.star_def,
        Complex.conj_ofReal, ← hs_sq l, ← hs_sq k]
      push_cast; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum_d_c : (∑ l : Fin n, (d l : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hsum_d, Complex.ofReal_one]
    have hS1 : (∑ l : Fin n, ∑ k : Fin n,
        (d l : ℂ) * (pureStateProj (what k) a₁ a₂ * pureStateProj (v k) b₁ b₂)) =
        ∑ k : Fin n, pureStateProj (what k) a₁ a₂ * pureStateProj (v k) b₁ b₂ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_d_c, one_mul]
    have hS2 : (∑ l : Fin n, ∑ k : Fin n,
        (d k : ℂ) * (pureStateProj (what l) a₁ a₂ * pureStateProj (v l) b₁ b₂)) =
        ∑ l : Fin n, pureStateProj (what l) a₁ a₂ * pureStateProj (v l) b₁ b₂ := by
      rw [Finset.sum_comm]
      exact hS1
    have hS3 : (∑ l : Fin n, ∑ k : Fin n, f k (a₁, b₁) * star (f l (a₂, b₂))) =
        pureStateProj u (a₁, b₁) (a₂, b₂) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
      simp only [pureStateProj, Matrix.of_apply, hu_f]
    have hS4 : (∑ l : Fin n, ∑ k : Fin n, f l (a₁, b₁) * star (f k (a₂, b₂))) =
        pureStateProj u (a₁, b₁) (a₂, b₂) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
      simp only [pureStateProj, Matrix.of_apply, hu_f]
    rw [hS1, hS2, hS3, hS4]
    push_cast; ring
  rw [hlag, Matrix.sub_apply]; ring

/-- Every global unitary conjugate of `1 - |u⟩⟨u|` (`‖u‖² = 1`) has the form `1 - |U u⟩⟨U u|` with
`‖U u‖² = 1`, hence admits a two-copy Bose-symmetric extension. -/
theorem isTwoBoseExtendible_unitaryConj_one_sub_pureStateProj {m n : ℕ}
    {u : Fin m × Fin n → ℂ}
    (hu : (∑ p : Fin m × Fin n, Complex.normSq (u p)) = 1)
    {U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) :
    IsTwoBoseExtendible
      (unitaryConj U ((1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) - pureStateProj u)) := by
  have hU_inv : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hU_inv' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  let w : Fin m × Fin n → ℂ := U.mulVec u
  have hconj : unitaryConj U ((1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) - pureStateProj u) =
      (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) - pureStateProj w := by
    unfold unitaryConj
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_inv']
    congr 1
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureStateProj, Matrix.of_apply,
      w, Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
  have hw_norm : (∑ p : Fin m × Fin n, Complex.normSq (w p)) = 1 := by
    have hc : (((∑ p : Fin m × Fin n, Complex.normSq (w p)) : ℝ) : ℂ) =
        (((∑ p : Fin m × Fin n, Complex.normSq (u p)) : ℝ) : ℂ) := by
      have hL : (((∑ p : Fin m × Fin n, Complex.normSq (w p)) : ℝ) : ℂ) =
          star w ⬝ᵥ w := by
        rw [Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun p _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have hR : (((∑ p : Fin m × Fin n, Complex.normSq (u p)) : ℝ) : ℂ) =
          star u ⬝ᵥ u := by
        rw [Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun p _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hL, hR]
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_inv,
        Matrix.vecMul_one]
    exact Complex.ofReal_injective (hc.trans (by rw [hu]))
  rw [hconj]
  exact isTwoBoseExtendible_one_sub_pureStateProj hw_norm

/-- **Exact Structural Characterization of Singular Absolutely PPT States**:
for all `m, n ≥ 2`, every singular (`ρ.det = 0`) absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n` has
spectrum `(0, (mn - 1)⁻¹, …, (mn - 1)⁻¹)` and therefore equals
`(m n - 1)⁻¹ • (1 - |u₀⟩⟨u₀|)` for a normalized vector `u₀`. -/
theorem eq_smul_one_sub_pureStateProj_of_isAbsolutelyPPT_of_det_eq_zero
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hρ : IsAbsolutelyPPT ρ) (hdet : ρ.det = 0) :
    ∃ u₀ : Fin m × Fin n → ℂ,
      (∑ p : Fin m × Fin n, Complex.normSq (u₀ p)) = 1 ∧
      ρ = (((((m : ℝ) * (n : ℝ) - 1)⁻¹) : ℝ) : ℂ) •
        ((1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) - pureStateProj u₀) := by
  let hH := hρ.1.1.isHermitian
  let U₀ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  let lam : Fin m × Fin n → ℝ := hH.eigenvalues
  have hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := hH.eigenvectorUnitary.2
  have hU₀_inv : U₀ᴴ * U₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU₀)
  have hU₀_inv' : U₀ * U₀ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU₀)
  have hρ_diag : ρ = unitaryConj U₀ (Matrix.diagonal (fun p => (lam p : ℂ))) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U₀, lam, unitaryConj, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hlam_nn : ∀ p, 0 ≤ lam p := fun p => by
    let up : Fin m × Fin n → ℂ := fun x => U₀ x p
    have hnn := (Complex.le_def.mp (hρ.1.1.dotProduct_mulVec_nonneg up)).1
    have hdiag_eq : U₀ᴴ * ρ * U₀ = Matrix.diagonal (fun r => (lam r : ℂ)) := by
      rw [hρ_diag]; unfold unitaryConj
      calc U₀ᴴ * (U₀ * Matrix.diagonal (fun r => (lam r : ℂ)) * U₀ᴴ) * U₀
          = (U₀ᴴ * U₀) * Matrix.diagonal (fun r => (lam r : ℂ)) * (U₀ᴴ * U₀) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r => (lam r : ℂ)) := by rw [hU₀_inv, Matrix.one_mul, Matrix.mul_one]
    have hpp : (U₀ᴴ * ρ * U₀) p p = (lam p : ℂ) := by rw [hdiag_eq, Matrix.diagonal_apply_eq]
    have hquad : (U₀ᴴ * ρ * U₀) p p = star up ⬝ᵥ ρ.mulVec up := by
      simp only [up, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hquad] at hpp
    have hre := congrArg Complex.re hpp
    simp only [Complex.zero_re, Complex.ofReal_re] at hnn hre
    linarith
  have htr1 : (∑ p : Fin m × Fin n, lam p) = 1 := by
    have htc : ρ.trace = (((∑ p : Fin m × Fin n, lam p) : ℝ) : ℂ) := by
      rw [hρ_diag]; unfold unitaryConj
      rw [Matrix.trace_mul_cycle, hU₀_inv, Matrix.one_mul, Matrix.trace_diagonal]
      push_cast; rfl
    have hre := congrArg Complex.re (htc.symm.trans hρ.1.2)
    rwa [Complex.ofReal_re, Complex.one_re] at hre
  have hdet_prod : (∏ p : Fin m × Fin n, (lam p : ℂ)) = 0 := by
    have hd : ρ.det = ∏ p : Fin m × Fin n, (lam p : ℂ) := by
      rw [hρ_diag]; unfold unitaryConj
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      calc U₀.det * (∏ p : Fin m × Fin n, (lam p : ℂ)) * U₀ᴴ.det
          = (U₀.det * U₀ᴴ.det) * (∏ p : Fin m × Fin n, (lam p : ℂ)) := by ring
        _ = (U₀ * U₀ᴴ).det * (∏ p : Fin m × Fin n, (lam p : ℂ)) := by rw [Matrix.det_mul]
        _ = ∏ p : Fin m × Fin n, (lam p : ℂ) := by rw [hU₀_inv', Matrix.det_one, one_mul]
    rw [← hd, hdet]
  rcases Finset.prod_eq_zero_iff.mp hdet_prod with ⟨p₀, _, hp₀_c⟩
  have hp₀ : lam p₀ = 0 := Complex.ofReal_eq_zero.mp hp₀_c
  have hhild : ∀ {q₁ q₂ p_max p_min : Fin m × Fin n},
      q₁ ≠ q₂ → q₁ ≠ p_max → q₁ ≠ p_min → q₂ ≠ p_max → q₂ ≠ p_min → p_max ≠ p_min →
      lam p_max - lam p_min ≤ 2 * Real.sqrt (lam q₁ * lam q₂) := by
    intro q₁ q₂ p_max p_min h01 h02 h03 h12 h13 h23
    by_cases hmn : m ≤ n
    · exact hildebrand_two_by_two_bound hm hmn hU₀ hlam_nn hρ_diag hρ.2 h01 h02 h03 h12 h13 h23
    · have hnm : n ≤ m := le_of_not_ge hmn
      let U₁ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := swapBipartite U₀
      have hswap_one : swapBipartite (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) = 1 := by
        ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
        by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
          simp [swapBipartite, Matrix.one_apply, Prod.swap, ha, hb]
      have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n × Fin m) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        change U₁ * U₁ᴴ = 1
        dsimp only [U₁]
        rw [swapBipartite_conjTranspose, ← swapBipartite_mul, hU₀_inv', hswap_one]
      have hsw_diag : swapBipartite ρ =
          unitaryConj U₁ (Matrix.diagonal (fun p : Fin n × Fin m => (lam p.swap : ℂ))) := by
        rw [hρ_diag]; unfold unitaryConj; dsimp only [U₁]
        rw [swapBipartite_mul, swapBipartite_mul, swapBipartite_conjTranspose]
        congr 2
        ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
        by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
          simp [swapBipartite, Matrix.diagonal_apply, Prod.swap, ha, hb]
      have hinj : Function.Injective (@Prod.swap (Fin m) (Fin n)) :=
        fun _ _ h => by simpa using congrArg Prod.swap h
      simpa using hildebrand_two_by_two_bound hn hnm hU₁ (fun p => hlam_nn p.swap) hsw_diag
        (isAbsolutelyPPT_swapBipartite hρ).2
        (hinj.ne h01) (hinj.ne h02) (hinj.ne h03) (hinj.ne h12) (hinj.ne h13) (hinj.ne h23)
  have hD4 : 4 ≤ m * n := Nat.mul_le_mul hm hn
  have hlam_const : ∀ {p₁ p₂ : Fin m × Fin n}, p₁ ≠ p₀ → p₂ ≠ p₀ → lam p₁ = lam p₂ := by
    suffices h_le : ∀ {p₁ p₂ : Fin m × Fin n}, p₁ ≠ p₀ → p₂ ≠ p₀ → p₁ ≠ p₂ → lam p₁ ≤ lam p₂ by
      intro p₁ p₂ hp₁ hp₂
      by_cases h12 : p₁ = p₂
      · subst h12; rfl
      · exact le_antisymm (h_le hp₁ hp₂ h12) (h_le hp₂ hp₁ (Ne.symm h12))
    intro p₁ p₂ hp₁ hp₂ h12
    let S : Finset (Fin m × Fin n) := {p₀, p₁, p₂}
    have hS_le : S.card ≤ 3 := by
      have h1 := Finset.card_insert_le p₀ ({p₁, p₂} : Finset _)
      have h2 := Finset.card_insert_le p₁ ({p₂} : Finset _)
      have h3 : ({p₂} : Finset _).card = 1 := Finset.card_singleton p₂
      dsimp only [S]; omega
    have hne_sdiff : (Finset.univ \ S).Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
      have hcard := Finset.card_le_card h_empty
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
      omega
    rcases hne_sdiff with ⟨q₂, hq₂⟩
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hq₂
    have hb := hhild (Ne.symm hq₂.1) hp₁.symm hp₂.symm hq₂.2.1 hq₂.2.2 h12
    rw [hp₀, zero_mul, Real.sqrt_zero, mul_zero] at hb
    linarith
  have hcard_erase : (Finset.univ.erase p₀).card = m * n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase p₀).card) with ⟨p_ref, hp_ref⟩
  have hp_ref_ne : p_ref ≠ p₀ := (Finset.mem_erase.mp hp_ref).1
  let c : ℝ := ((m : ℝ) * (n : ℝ) - 1)⁻¹
  have hc_eq : lam p_ref = c := by
    have hsum_split : (∑ p : Fin m × Fin n, lam p) =
        lam p₀ + ∑ p ∈ Finset.univ.erase p₀, lam p := by
      rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ p₀)]
    have hsum_erase : (∑ p ∈ Finset.univ.erase p₀, lam p) =
        ((m : ℝ) * (n : ℝ) - 1) * lam p_ref := by
      trans ∑ _p ∈ Finset.univ.erase p₀, lam p_ref
      · refine Finset.sum_congr rfl fun p hp => hlam_const (Finset.mem_erase.mp hp).1 hp_ref_ne
      · rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
        congr 1
        have h1 : 1 ≤ m * n := by omega
        rw [Nat.cast_sub h1, Nat.cast_mul]; norm_num
    rw [hsum_split, hp₀, zero_add, hsum_erase] at htr1
    have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) - 1 := by
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    dsimp only [c]
    exact eq_inv_of_mul_eq_one_right htr1
  have hlam_all : ∀ p : Fin m × Fin n, lam p = if p = p₀ then 0 else c := fun p => by
    by_cases hp : p = p₀
    · subst hp; simp [hp₀]
    · simp only [hp, ↓reduceIte]; rw [← hc_eq]; exact hlam_const hp hp_ref_ne
  let u₀ : Fin m × Fin n → ℂ := fun x => U₀ x p₀
  refine ⟨u₀, ?_, ?_⟩
  · have h1 := congrFun (congrFun hU₀_inv p₀) p₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.one_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun x _ => by
      dsimp only [u₀]; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  · have hdiag_eq : Matrix.diagonal (fun p => (lam p : ℂ)) =
        (c : ℂ) • ((1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) -
          pureStateProj (fun p : Fin m × Fin n => if p = p₀ then (1 : ℂ) else 0)) := by
      apply Matrix.ext; intro p q
      by_cases hpq : p = q
      · subst hpq
        by_cases hp : p = p₀ <;> simp [pureStateProj, hlam_all, hp]
      · have he0 : pureStateProj (fun r : Fin m × Fin n => if r = p₀ then (1 : ℂ) else 0) p q = 0 := by
          simp only [pureStateProj, Matrix.of_apply]
          by_cases hp : p = p₀
          · subst hp; have hqp : q ≠ p := Ne.symm hpq; simp [hqp]
          · simp [hp]
        simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq, he0]
    have hconj_e0 : U₀ * pureStateProj (fun p : Fin m × Fin n => if p = p₀ then (1 : ℂ) else 0) *
        U₀ᴴ = pureStateProj u₀ := by
      apply Matrix.ext; intro x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureStateProj, Matrix.of_apply, u₀]
      rw [Finset.sum_eq_single p₀]
      · rw [Finset.sum_eq_single p₀]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hj
        have h0 : (∑ r : Fin m × Fin n,
            U₀ x r * ((if r = p₀ then (1 : ℂ) else 0) * star (if j = p₀ then (1 : ℂ) else 0))) = 0 := by
          simp [hj]
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hρ_diag]; unfold unitaryConj
    rw [hdiag_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hU₀_inv', hconj_e0]

/-- **All-Dimension Boundary (Singular) APPT Absolute Two-Copy Bose-Symmetric Extendibility**:
for all `m, n ≥ 2`, every singular (`ρ.det = 0`) absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n` is
absolutely two-copy Bose-symmetric extendible (`U ρ Uᴴ` admits a two-copy Bose-symmetric extension
for every global unitary `U ∈ U(m × n)`). -/
theorem isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT_of_det_eq_zero
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hρ : IsAbsolutelyPPT ρ) (hdet : ρ.det = 0) :
    IsAbsolutelyTwoBoseExtendible ρ := by
  refine ⟨hρ.1, fun U hU => ?_⟩
  rcases eq_smul_one_sub_pureStateProj_of_isAbsolutelyPPT_of_det_eq_zero hm hn hρ hdet
    with ⟨u₀, hu₀, hρ_eq⟩
  have hc_nn : (0 : ℝ) ≤ ((m : ℝ) * (n : ℝ) - 1)⁻¹ := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact inv_nonneg.mpr (by nlinarith)
  have hconj_smul : unitaryConj U ρ =
      (((((m : ℝ) * (n : ℝ) - 1)⁻¹) : ℝ) : ℂ) •
        unitaryConj U ((1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) - pureStateProj u₀) := by
    rw [hρ_eq]; unfold unitaryConj
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj_smul]
  exact (isTwoBoseExtendible_unitaryConj_one_sub_pureStateProj hu₀ hU).smul_ofReal hc_nn

/-- Corollary at `U = 1`: every singular (`ρ.det = 0`) absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n`
(`m, n ≥ 2`) admits a two-copy Bose-symmetric extension. -/
theorem isTwoBoseExtendible_of_isAbsolutelyPPT_of_det_eq_zero
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hρ : IsAbsolutelyPPT ρ) (hdet : ρ.det = 0) :
    IsTwoBoseExtendible ρ := by
  have h := (isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT_of_det_eq_zero hm hn hρ hdet).2
    1 (Submonoid.one_mem _)
  simpa [unitaryConj] using h

/-! ### Explicit `3 ⊗ 3` Choi–Horodecki PPT Bound-Entangled Non-Extendibility Witness -/

private def choiMaxEntVec : Fin 3 × Fin 3 → ℂ :=
  fun p => if p.1 = p.2 then 1 else 0

private def choiBasisVec (i j : Fin 3) : Fin 3 × Fin 3 → ℂ :=
  fun p => if p = (i, j) then 1 else 0

private def choiPTVec (i : Fin 3) : Fin 3 × Fin 3 → ℂ :=
  fun p => if p = (i, i + 1) then 20 else if p = (i + 1, i) then 1 else 0

/-- Unnormalized integer `3 ⊗ 3` Choi–Horodecki PPT bound-entangled matrix (`Tr = 1263`). -/
noncomputable def choiTauInt : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((20 : ℝ) : ℂ) • pureStateProj choiMaxEntVec +
    ((400 : ℝ) : ℂ) • ∑ i : Fin 3, pureStateProj (choiBasisVec i (i + 1)) +
    ∑ i : Fin 3, pureStateProj (choiBasisVec (i + 1) i)

/-- Normalized rational `3 ⊗ 3` Choi–Horodecki PPT bound-entangled quantum state
`ρ_Choi = (1 / 1263) • choiTauInt`. -/
noncomputable def choiPPTBoundState : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (((1 / 1263 : ℝ) : ℂ)) • choiTauInt

/-- Integer `3 ⊗ 3` dual two-copy Bose-symmetric entanglement witness certifying
`¬ IsTwoBoseExtendible choiPPTBoundState` (`Re Tr(ρ_Choi W_Choi) = -5 / 421 < 0`). -/
noncomputable def choiBoseWitness : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((5 : ℝ) : ℂ) • ∑ i : Fin 3, pureStateProj (choiBasisVec i i) +
    ((15 : ℝ) : ℂ) • ∑ i : Fin 3, pureStateProj (choiBasisVec (i + 1) i) -
    ((2 : ℝ) : ℂ) • pureStateProj choiMaxEntVec

private theorem posSemidef_sum_fin3 (f : Fin 3 → Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hf : ∀ i : Fin 3, (f i).PosSemidef) :
    (∑ i : Fin 3, f i).PosSemidef := by
  rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private theorem trace_pureStateProj_choiBasisVec (i j : Fin 3) :
    (pureStateProj (choiBasisVec i j)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, pureStateProj, Matrix.of_apply, choiBasisVec]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp; simp [hp]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem trace_pureStateProj_choiMaxEntVec :
    (pureStateProj choiMaxEntVec).trace = 3 := by
  simp only [Matrix.trace, Matrix.diag, pureStateProj, Matrix.of_apply, choiMaxEntVec,
    Fintype.sum_prod_type]
  have hrow : ∀ a : Fin 3,
      (∑ b : Fin 3, (if a = b then (1 : ℂ) else 0) * star (if a = b then (1 : ℂ) else 0)) = 1 :=
    fun a => by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hrow]
  norm_num

theorem choiPPTBoundState_isQuantumState : IsQuantumState choiPPTBoundState := by
  refine ⟨?_, ?_⟩
  · unfold choiPPTBoundState choiTauInt
    have hc : (0 : ℂ) ≤ ((1 / 1263 : ℝ) : ℂ) := by rw [Complex.le_def]; norm_num
    have h20 : (0 : ℂ) ≤ ((20 : ℝ) : ℂ) := by rw [Complex.le_def]; norm_num
    have h400 : (0 : ℂ) ≤ ((400 : ℝ) : ℂ) := by rw [Complex.le_def]; norm_num
    refine (((pureStateProj_posSemidef choiMaxEntVec).smul h20).add
      ((posSemidef_sum_fin3 _ fun i => pureStateProj_posSemidef _).smul h400) |>.add
      (posSemidef_sum_fin3 _ fun i => pureStateProj_posSemidef _)).smul hc
  · unfold choiPPTBoundState choiTauInt
    simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum,
      trace_pureStateProj_choiMaxEntVec, trace_pureStateProj_choiBasisVec, smul_eq_mul]
    push_cast; norm_num

private theorem partialTransposeB_choiTauInt :
    partialTransposeB choiTauInt =
      ((20 : ℝ) : ℂ) • ∑ i : Fin 3, pureStateProj (choiBasisVec i i) +
        ∑ i : Fin 3, pureStateProj (choiPTVec i) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases heq : (a₁, b₁) = (a₂, b₂)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    fin_cases a₁ <;> fin_cases b₁ <;>
      simp [partialTransposeB, choiTauInt, choiMaxEntVec, choiBasisVec, choiPTVec,
        pureStateProj, Fin.sum_univ_three, map_ofNat] <;> norm_num
  · by_cases hsw : a₁ = b₂ ∧ b₁ = a₂
    · rcases hsw with ⟨rfl, rfl⟩
      fin_cases a₁ <;> fin_cases b₁ <;>
        simp [partialTransposeB, choiTauInt, choiMaxEntVec, choiBasisVec, choiPTVec,
          pureStateProj, Fin.sum_univ_three, map_ofNat]
    · have hLHS : partialTransposeB choiTauInt (a₁, b₁) (a₂, b₂) = 0 := by
        simp only [partialTransposeB_apply, choiTauInt, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sum_apply, pureStateProj, Matrix.of_apply, smul_eq_mul]
        have h1 : choiMaxEntVec (a₁, b₂) * star (choiMaxEntVec (a₂, b₁)) = 0 := by
          simp only [choiMaxEntVec]
          by_cases h1a : a₁ = b₂ <;> by_cases h1b : a₂ = b₁
          · exact (hsw ⟨h1a, h1b.symm⟩).elim
          · simp [h1a, h1b]
          · simp [h1a, h1b]
          · simp [h1a, h1b]
        have h2 : ∀ i : Fin 3,
            choiBasisVec i (i + 1) (a₁, b₂) * star (choiBasisVec i (i + 1) (a₂, b₁)) = 0 :=
          fun i => by
            simp only [choiBasisVec]
            by_cases ha : (a₁, b₂) = (i, i + 1) <;> by_cases hb : (a₂, b₁) = (i, i + 1)
            · exfalso; apply heq
              rcases Prod.mk.inj ha with ⟨ha₁, hb₂⟩
              rcases Prod.mk.inj hb with ⟨ha₂, hb₁⟩
              exact Prod.ext (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm)
            · simp [ha, hb]
            · simp [ha, hb]
            · simp [ha, hb]
        have h3 : ∀ i : Fin 3,
            choiBasisVec (i + 1) i (a₁, b₂) * star (choiBasisVec (i + 1) i (a₂, b₁)) = 0 :=
          fun i => by
            simp only [choiBasisVec]
            by_cases ha : (a₁, b₂) = (i + 1, i) <;> by_cases hb : (a₂, b₁) = (i + 1, i)
            · exfalso; apply heq
              rcases Prod.mk.inj ha with ⟨ha₁, hb₂⟩
              rcases Prod.mk.inj hb with ⟨ha₂, hb₁⟩
              exact Prod.ext (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm)
            · simp [ha, hb]
            · simp [ha, hb]
            · simp [ha, hb]
        simp only [h1, h2, h3, Finset.sum_const_zero, mul_zero, add_zero]
      have hRHS : (((20 : ℝ) : ℂ) • ∑ i : Fin 3, pureStateProj (choiBasisVec i i) +
          ∑ i : Fin 3, pureStateProj (choiPTVec i)) (a₁, b₁) (a₂, b₂) = 0 := by
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, pureStateProj,
          Matrix.of_apply, smul_eq_mul]
        have h1 : ∀ i : Fin 3,
            choiBasisVec i i (a₁, b₁) * star (choiBasisVec i i (a₂, b₂)) = 0 := fun i => by
          simp only [choiBasisVec]
          by_cases ha : (a₁, b₁) = (i, i) <;> by_cases hb : (a₂, b₂) = (i, i)
          · exact (heq (ha.trans hb.symm)).elim
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
        have h2 : ∀ i : Fin 3,
            choiPTVec i (a₁, b₁) * star (choiPTVec i (a₂, b₂)) = 0 := fun i => by
          simp only [choiPTVec]
          by_cases ha1 : (a₁, b₁) = (i, i + 1)
          · by_cases hb1 : (a₂, b₂) = (i, i + 1)
            · exact (heq (ha1.trans hb1.symm)).elim
            · by_cases hb2 : (a₂, b₂) = (i + 1, i)
              · rcases Prod.mk.inj ha1 with ⟨rfl, rfl⟩
                rcases Prod.mk.inj hb2 with ⟨rfl, rfl⟩
                exact (hsw ⟨rfl, rfl⟩).elim
              · simp [ha1, hb1, hb2]
          · by_cases ha2 : (a₁, b₁) = (i + 1, i)
            · by_cases hb1 : (a₂, b₂) = (i, i + 1)
              · rcases Prod.mk.inj ha2 with ⟨rfl, rfl⟩
                rcases Prod.mk.inj hb1 with ⟨rfl, rfl⟩
                exact (hsw ⟨rfl, rfl⟩).elim
              · by_cases hb2 : (a₂, b₂) = (i + 1, i)
                · exact (heq (ha2.trans hb2.symm)).elim
                · simp [ha2, hb1, hb2]
            · simp [ha1, ha2]
        simp only [h1, h2, Finset.sum_const_zero, mul_zero, add_zero]
      rw [hLHS, hRHS]

theorem choiPPTBoundState_isPPT : IsPPT choiPPTBoundState := by
  unfold IsPPT choiPPTBoundState
  rw [partialTransposeB_smul, partialTransposeB_choiTauInt]
  have hc : (0 : ℂ) ≤ ((1 / 1263 : ℝ) : ℂ) := by rw [Complex.le_def]; norm_num
  have h20 : (0 : ℂ) ≤ ((20 : ℝ) : ℂ) := by rw [Complex.le_def]; norm_num
  exact (((posSemidef_sum_fin3 _ fun i => pureStateProj_posSemidef _).smul h20).add
    (posSemidef_sum_fin3 _ fun i => pureStateProj_posSemidef _)).smul hc

private theorem trace_pureStateProj_mul_pureStateProj {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (pureStateProj u * pureStateProj v).trace =
      (∑ p : ι, u p * star (v p)) * (∑ q : ι, star (u q) * v q) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureStateProj, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private theorem trace_pureStateProj_mul_choiBasisVec (u : Fin 3 × Fin 3 → ℂ) (i j : Fin 3) :
    (pureStateProj u * pureStateProj (choiBasisVec i j)).trace =
      u (i, j) * star (u (i, j)) := by
  rw [trace_pureStateProj_mul_pureStateProj]
  have h1 : (∑ p : Fin 3 × Fin 3, u p * star (choiBasisVec i j p)) = u (i, j) := by
    rw [Finset.sum_eq_single (i, j)]
    · simp [choiBasisVec]
    · intro p _ hp; simp [choiBasisVec, hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : (∑ q : Fin 3 × Fin 3, star (u q) * choiBasisVec i j q) = star (u (i, j)) := by
    rw [Finset.sum_eq_single (i, j)]
    · simp [choiBasisVec]
    · intro q _ hq; simp [choiBasisVec, hq]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2]

theorem trace_choiPPTBoundState_mul_choiBoseWitness :
    (choiPPTBoundState * choiBoseWitness).trace.re = -5 / 421 := by
  have htau : (choiTauInt * choiBoseWitness).trace = (-15 : ℂ) := by
    unfold choiTauInt choiBoseWitness
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_sum, trace_pureStateProj_mul_choiBasisVec, smul_eq_mul]
    have hMM : (pureStateProj choiMaxEntVec * pureStateProj choiMaxEntVec).trace = 9 := by
      rw [trace_pureStateProj_mul_pureStateProj]
      have hs : (∑ p : Fin 3 × Fin 3, choiMaxEntVec p * star (choiMaxEntVec p)) = 3 :=
        trace_pureStateProj_choiMaxEntVec
      have hs' : (∑ q : Fin 3 × Fin 3, star (choiMaxEntVec q) * choiMaxEntVec q) = 3 := by
        rw [← hs]; refine Finset.sum_congr rfl fun q _ => mul_comm _ _
      rw [hs, hs']; norm_num
    have hBM1 : ∀ i : Fin 3,
        (pureStateProj (choiBasisVec i (i + 1)) * pureStateProj choiMaxEntVec).trace = 0 :=
      fun i => by
        rw [Matrix.trace_mul_comm, trace_pureStateProj_mul_choiBasisVec]
        fin_cases i <;> simp [choiMaxEntVec]
    have hBM2 : ∀ i : Fin 3,
        (pureStateProj (choiBasisVec (i + 1) i) * pureStateProj choiMaxEntVec).trace = 0 :=
      fun i => by
        rw [Matrix.trace_mul_comm, trace_pureStateProj_mul_choiBasisVec]
        fin_cases i <;> simp [choiMaxEntVec]
    simp only [hMM, hBM1, hBM2, Fin.sum_univ_three, choiMaxEntVec, choiBasisVec]
    norm_num
  unfold choiPPTBoundState
  rw [Matrix.smul_mul, Matrix.trace_smul, htau, smul_eq_mul]
  push_cast; norm_num

theorem choiBoseWitness_boseSymmetrize_posSemidef :
    (boseSymmetrize choiBoseWitness).PosSemidef := by
  have hW_herm : choiBoseWitness.IsHermitian := by
    unfold choiBoseWitness
    refine ((isHermitian_ofReal_smul 5 (posSemidef_sum_fin3 _ fun _ =>
      pureStateProj_posSemidef _).1).add
      (isHermitian_ofReal_smul 15 (posSemidef_sum_fin3 _ fun _ =>
        pureStateProj_posSemidef _).1)).sub
      (isHermitian_ofReal_smul 2 (pureStateProj_posSemidef _).1)
  let P : Matrix ((Fin 3 × Fin 3) × Fin 3) ((Fin 3 × Fin 3) × Fin 3) ℂ :=
    symmProjB12 (α := Fin 3) (β := Fin 3)
  have hP_herm : P.IsHermitian := symmProjB12_isHermitian (α := Fin 3) (β := Fin 3)
  have hK_herm : (kron choiBoseWitness (1 : Matrix (Fin 3) (Fin 3) ℂ)).IsHermitian :=
    kron_isHermitian hW_herm Matrix.isHermitian_one
  have hBS_herm : (boseSymmetrize choiBoseWitness).IsHermitian := by
    change (P * kron choiBoseWitness 1 * P)ᴴ = P * kron choiBoseWitness 1 * P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm.eq, hK_herm.eq, Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hBS_herm, fun x => ?_⟩
  rw [Complex.le_def]
  refine ⟨?_, by simp [isHermitian_dotProduct_mulVec_im_zero hBS_herm x]⟩
  let y : (Fin 3 × Fin 3) × Fin 3 → ℂ := P.mulVec x
  have hq : star x ⬝ᵥ (boseSymmetrize choiBoseWitness).mulVec x =
      star y ⬝ᵥ (kron choiBoseWitness (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec y := by
    change star x ⬝ᵥ (P * kron choiBoseWitness 1 * P).mulVec x = _
    have h1 : (P * kron choiBoseWitness 1 * P).mulVec x =
        Pᴴ.mulVec ((kron choiBoseWitness 1).mulVec y) := by
      dsimp only [y]
      rw [hP_herm.eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hy_sym : ∀ q : (Fin 3 × Fin 3) × Fin 3, y (swapB12 q) = y q := fun q => by
    have hval : ∀ p : (Fin 3 × Fin 3) × Fin 3,
        y p = ((1 / 2 : ℝ) : ℂ) * (x p + x (swapB12 p)) := fun p => by
      simp only [y, P, symmProjB12, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
      congr 1
      · rw [Finset.sum_eq_single p]
        · simp
        · intro r _ hrp; simp [hrp.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single (swapB12 p)]
        · simp
        · intro r _ hrp; simp [hrp.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hval (swapB12 q), hval q, swapB12_swapB12, add_comm]
  rw [hq, Complex.zero_re]
  have hsum_b : star y ⬝ᵥ (kron choiBoseWitness (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec y =
      ∑ k : Fin 3, star (fun p => y (p, k)) ⬝ᵥ choiBoseWitness.mulVec (fun p => y (p, k)) := by
    let α := Fin 3 × Fin 3
    change (∑ r₁ : α × Fin 3, star (y r₁) *
        ∑ r₂ : α × Fin 3, kron choiBoseWitness (1 : Matrix (Fin 3) (Fin 3) ℂ) r₁ r₂ * y r₂) =
      ∑ b₁ : Fin 3, ∑ a₁ : α, star (y (a₁, b₁)) *
        ∑ a₂ : α, choiBoseWitness a₁ a₂ * y (a₂, b₁)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_eq_single b₁]
    · simp [kron_apply]
    · intro b₂ _ hb₂; simp [kron_apply, hb₂.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hray_pure : ∀ (z u : Fin 3 × Fin 3 → ℂ),
      (star z ⬝ᵥ (pureStateProj u).mulVec z).re =
        Complex.normSq (∑ p : Fin 3 × Fin 3, z p * star (u p)) := fun z u => by
    let w : ℂ := ∑ p : Fin 3 × Fin 3, star (z p) * u p
    have hw : star z ⬝ᵥ (pureStateProj u).mulVec z = (Complex.normSq w : ℂ) := by
      have h1 : (Complex.normSq w : ℂ) = w * star w := by rw [Complex.star_def, Complex.mul_conj]
      rw [h1]
      have hL : star z ⬝ᵥ (pureStateProj u).mulVec z =
          ∑ p₁ : Fin 3 × Fin 3, ∑ p₂ : Fin 3 × Fin 3,
            star (z p₁) * (u p₁ * star (u p₂) * z p₂) := by
        simp only [dotProduct, Matrix.mulVec, pureStateProj, Matrix.of_apply, Pi.star_apply,
          Finset.mul_sum]
      have hR : w * star w =
          ∑ p₁ : Fin 3 × Fin 3, ∑ p₂ : Fin 3 × Fin 3,
            (star (z p₁) * u p₁) * (star (u p₂) * z p₂) := by
        dsimp only [w]; rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]; simp only [star_mul, star_star]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    rw [hw, Complex.ofReal_re]
    have hst : star w = ∑ p : Fin 3 × Fin 3, z p * star (u p) := by
      dsimp only [w]; rw [star_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [star_mul, star_star, mul_comm]
    rw [← hst, Complex.star_def, Complex.normSq_conj]
  have hray_sum3 : ∀ (z : Fin 3 × Fin 3 → ℂ) (g : Fin 3 → Fin 3 × Fin 3 → ℂ),
      (star z ⬝ᵥ (∑ i : Fin 3, pureStateProj (g i)).mulVec z).re =
        ∑ i : Fin 3, Complex.normSq (∑ p : Fin 3 × Fin 3, z p * star (g i p)) := fun z g => by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.add_mulVec,
      dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re,
      hray_pure, hray_pure, hray_pure]
  have hray_k : ∀ k : Fin 3,
      (star (fun p => y (p, k)) ⬝ᵥ choiBoseWitness.mulVec (fun p => y (p, k))).re =
        5 * (∑ i : Fin 3, Complex.normSq (y ((i, i), k))) +
          15 * (∑ i : Fin 3, Complex.normSq (y ((i + 1, i), k))) -
          2 * Complex.normSq (∑ i : Fin 3, y ((i, i), k)) := fun k => by
    let zk : Fin 3 × Fin 3 → ℂ := fun p => y (p, k)
    change (star zk ⬝ᵥ choiBoseWitness.mulVec zk).re = _
    unfold choiBoseWitness
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, zero_mul,
      sub_zero, sub_zero, sub_zero, hray_sum3, hray_sum3, hray_pure]
    have hb1 : ∀ i : Fin 3, (∑ p : Fin 3 × Fin 3, zk p * star (choiBasisVec i i p)) =
        y ((i, i), k) := fun i => by
      rw [Finset.sum_eq_single (i, i)]
      · simp [zk, choiBasisVec]
      · intro p _ hp; simp [choiBasisVec, hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hb2 : ∀ i : Fin 3, (∑ p : Fin 3 × Fin 3, zk p * star (choiBasisVec (i + 1) i p)) =
        y ((i + 1, i), k) := fun i => by
      rw [Finset.sum_eq_single (i + 1, i)]
      · simp [zk, choiBasisVec]
      · intro p _ hp; simp [choiBasisVec, hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hm : (∑ p : Fin 3 × Fin 3, zk p * star (choiMaxEntVec p)) =
        ∑ i : Fin 3, y ((i, i), k) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [zk, choiMaxEntVec]
      · intro j _ hj; simp [choiMaxEntVec, hj.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hb1, hb2, hm]
  rw [hsum_b, Complex.re_sum]
  simp_rw [hray_k]
  have h15_lb : (∑ k : Fin 3, Complex.normSq (y ((k + 1, k + 1), k))) ≤
      ∑ k : Fin 3, ∑ i : Fin 3, Complex.normSq (y ((i + 1, i), k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsym_i : Complex.normSq (y ((i + 1, i + 1), i)) =
        Complex.normSq (y ((i + 1, i), i + 1)) := by
      have hs := hy_sym ((i + 1, i), i + 1)
      simpa [swapB12] using congrArg Complex.normSq hs
    rw [hsym_i]
    exact Finset.single_le_sum (f := fun k => Complex.normSq (y ((i + 1, i), k)))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ (i + 1))
  have hrot1 : ∀ k : Fin 3,
      (∑ i : Fin 3, Complex.normSq (y ((i, i), k))) =
        Complex.normSq (y ((k, k), k)) + Complex.normSq (y ((k + 1, k + 1), k)) +
          Complex.normSq (y ((k + 2, k + 2), k)) := fun k => by
    fin_cases k <;> simp only [Fin.sum_univ_three] <;> norm_num <;> ring
  have hrot2 : ∀ k : Fin 3,
      (∑ i : Fin 3, y ((i, i), k)) =
        y ((k, k), k) + y ((k + 1, k + 1), k) + y ((k + 2, k + 2), k) := fun k => by
    fin_cases k <;> simp only [Fin.sum_univ_three] <;> norm_num <;> ring
  have hsos : ∀ a b c : ℂ,
      0 ≤ 5 * Complex.normSq a + 20 * Complex.normSq b + 5 * Complex.normSq c -
        2 * Complex.normSq (a + b + c) := fun a b c => by
    have hid : 5 * Complex.normSq a + 20 * Complex.normSq b + 5 * Complex.normSq c -
        2 * Complex.normSq (a + b + c) =
        (5 / 2 : ℝ) * ((a.re - c.re) ^ 2 + (a.im - c.im) ^ 2) +
          (1 / 2 : ℝ) * ((a.re + c.re - 4 * b.re) ^ 2 + (a.im + c.im - 4 * b.im) ^ 2) +
          10 * (b.re ^ 2 + b.im ^ 2) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
      ring
    rw [hid]; positivity
  have hsum_sos : 0 ≤ ∑ k : Fin 3,
      (5 * (∑ i : Fin 3, Complex.normSq (y ((i, i), k))) +
        15 * Complex.normSq (y ((k + 1, k + 1), k)) -
        2 * Complex.normSq (∑ i : Fin 3, y ((i, i), k))) := by
    refine Finset.sum_nonneg fun k _ => ?_
    rw [hrot1 k, hrot2 k]
    have h := hsos (y ((k, k), k)) (y ((k + 1, k + 1), k)) (y ((k + 2, k + 2), k))
    linarith
  have hsum_split1 : (∑ k : Fin 3,
      (5 * (∑ i : Fin 3, Complex.normSq (y ((i, i), k))) +
        15 * (∑ i : Fin 3, Complex.normSq (y ((i + 1, i), k))) -
        2 * Complex.normSq (∑ i : Fin 3, y ((i, i), k)))) =
      (∑ k : Fin 3, (5 * (∑ i : Fin 3, Complex.normSq (y ((i, i), k))) -
        2 * Complex.normSq (∑ i : Fin 3, y ((i, i), k)))) +
        15 * (∑ k : Fin 3, ∑ i : Fin 3, Complex.normSq (y ((i + 1, i), k))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsum_split2 : (∑ k : Fin 3,
      (5 * (∑ i : Fin 3, Complex.normSq (y ((i, i), k))) +
        15 * Complex.normSq (y ((k + 1, k + 1), k)) -
        2 * Complex.normSq (∑ i : Fin 3, y ((i, i), k)))) =
      (∑ k : Fin 3, (5 * (∑ i : Fin 3, Complex.normSq (y ((i, i), k))) -
        2 * Complex.normSq (∑ i : Fin 3, y ((i, i), k)))) +
        15 * (∑ k : Fin 3, Complex.normSq (y ((k + 1, k + 1), k))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

theorem not_isTwoBoseExtendible_choiPPTBoundState :
    ¬ IsTwoBoseExtendible choiPPTBoundState := by
  intro h
  have hnn := trace_mul_re_nonneg_of_isTwoBoseExtendible h
    choiBoseWitness_boseSymmetrize_posSemidef
  rw [trace_choiPPTBoundState_mul_choiBoseWitness] at hnn
  norm_num at hnn

/-- **Strict Separation Beyond PPT (`3 ⊗ 3`)**: there exists an explicit normalized `3 ⊗ 3`
quantum state (`choiPPTBoundState`) that is PPT (`IsPPT ρ`) yet fails two-copy Bose-symmetric
extendibility (`¬ IsTwoBoseExtendible ρ`). -/
theorem exists_isPPT_not_isTwoBoseExtendible :
    ∃ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      IsQuantumState ρ ∧ IsPPT ρ ∧ ¬ IsTwoBoseExtendible ρ :=
  ⟨choiPPTBoundState, choiPPTBoundState_isQuantumState, choiPPTBoundState_isPPT,
    not_isTwoBoseExtendible_choiPPTBoundState⟩

end TruthMines.AbsolutePPTSeparability
