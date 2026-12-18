import TruthMines.AbsolutePPTSeparability.SymmetricExtensionDefs

/-!
# Explicit Two-Copy Bose-Symmetric Extension of Complementary Pure-State Projectors

Constructs an explicit sum-of-squares two-copy Bose-symmetric extension (`IsTwoBoseExtendible`) for
every complementary rank-`(mn - 1)` projection `1 - |u⟩⟨u|` (`∑_p ‖u p‖² = 1`) and its global
unitary conjugates (`isTwoBoseExtendible_one_sub_pureStateProj`,
`isTwoBoseExtendible_unitaryConj_one_sub_pureStateProj`), supplying the `n = 2, α = -1` endpoint for
the all-dimension APPT Werner theorem in `SymmetricExtensionAPPT.lean` without formalizing the
Gurvits–Barnum separable ball.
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

end TruthMines.AbsolutePPTSeparability
