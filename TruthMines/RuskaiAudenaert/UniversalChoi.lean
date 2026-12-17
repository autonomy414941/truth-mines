import TruthMines.RuskaiAudenaert.OrthBasis
import TruthMines.RuskaiAudenaert.Splits
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Universal Choi channel with prescribed first-k-row/column star orthogonality

Given `1 ≤ m`, `1 ≤ r`, `k ≤ r`, and `2 * k * r - k * k + 1 ≤ m * m`, we construct
a normalized positive semidefinite Choi matrix `P : Choi m (m * r)` of exact rank `r`
together with a full-row-rank factor `V : Matrix (Fin r) (Fin m × Fin (m * r)) ℂ`
such that `P = Vᴴ * V` and every Hermitian `Q : Mat (Fin r)` with
`marginal (Vᴴ * Q * V) = 1` satisfies `Q u v = (1 : Mat (Fin r)) u v` whenever
`u.1 < k ∨ v.1 < k`.
-/

noncomputable section

namespace TruthMines.RuskaiAudenaert

open Matrix
open scoped MatrixOrder ComplexOrder

private theorem posDef_of_hermitian_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Mat ι} (hH : A.IsHermitian)
    (hpos : ∀ v : ι → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (A *ᵥ v)).re) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => ?_
  have hre : 0 < (star v ⬝ᵥ (A *ᵥ v)).re := hpos v hv
  have him : 0 = (star v ⬝ᵥ (A *ᵥ v)).im := by
    have hstar : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
      calc star (star v ⬝ᵥ (A *ᵥ v))
          = (star (A *ᵥ v)) ⬝ᵥ v := by rw [star_dotProduct, star_star, dotProduct_comm]
        _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
        _ = (star v ᵥ* A) ⬝ᵥ v := by rw [hH.eq]
        _ = star v ⬝ᵥ (A *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
    have hconj : -(star v ⬝ᵥ (A *ᵥ v)).im = (star v ⬝ᵥ (A *ᵥ v)).im := by
      have := congrArg Complex.im hstar
      simpa [Complex.star_def] using this
    linarith
  rw [Complex.pos_iff]
  exact ⟨hre, him⟩

theorem posDef_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Mat ι} (hA : A.PosDef) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact (ne_of_gt (hA.dotProduct_mulVec_pos hv)) (by rw [hAv, dotProduct_zero])

/-- Given `1 ≤ m`, `1 ≤ r`, `k ≤ r`, `2*k*r - k*k + 1 ≤ m*m`, there exists a
strictly positive definite `J : Choi m r` normalized to `marginal J = 1`
witnessing star orthogonality. -/
private theorem exists_normalized_posDef_choi {m r k : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hk : k ≤ r) (hdim : 2 * k * r - k * k + 1 ≤ m * m) :
    ∃ (J_norm : Choi m r),
      J_norm.PosDef ∧
      marginal J_norm = 1 ∧
      ∀ D : Mat (Fin r), D.IsHermitian →
        (∀ a b : Fin m, ∑ α : Fin r, ∑ β : Fin r, D α β * J_norm (a, α) (b, β) = 0) →
        ∀ x : StarIdx r k, (starMat hk x * D).trace = 0 := by
  have hcard : Fintype.card (StarIdx r k) ≤ Fintype.card (TracelessIdx m) := by
    rw [card_starIdx hk, card_tracelessIdx hm]
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  let Δ : Choi m r := Matrix.of fun p q =>
    ∑ x : StarIdx r k, tracelessMat (ι x) p.1 q.1 * starMat hk x q.2 p.2
  have hΔH : Δ.IsHermitian := by
    ext ⟨a, α⟩ ⟨b, β⟩
    simp only [Δ, conjTranspose_apply, of_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : star (tracelessMat (ι x) b a) = tracelessMat (ι x) a b :=
      congrFun (congrFun (tracelessMat_isHermitian (ι x)).eq a) b
    have h2 : star (starMat hk x α β) = starMat hk x β α :=
      congrFun (congrFun (starMat_isHermitian hk x).eq β) α
    rw [h1, h2, mul_comm]
  let B : ℝ := ∑ p : Fin m × Fin r, ∑ q : Fin m × Fin r, ‖Δ p q‖
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => norm_nonneg _
  let ε : ℝ := 1 / (2 * (1 + B))
  have hε_pos : 0 < ε := by positivity
  let J : Choi m r := 1 + (ε : ℂ) • Δ
  have hJH : J.IsHermitian := by
    ext p q
    simp only [J, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hΔH.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hJ_posDef : J.PosDef := by
    refine posDef_of_hermitian_re_pos hJH fun v hv => ?_
    let N : ℝ := ∑ p : Fin m × Fin r, ‖v p‖ ^ 2
    have hN_pos : 0 < N := by
      have hex : ∃ p, v p ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      obtain ⟨p₀, hp₀⟩ := hex
      have hterm : 0 < ‖v p₀‖ ^ 2 := by positivity
      have hle : ‖v p₀‖ ^ 2 ≤ N :=
        Finset.single_le_sum (fun p _ => sq_nonneg ‖v p‖) (Finset.mem_univ p₀)
      linarith
    have h1 : (star v ⬝ᵥ ((1 : Choi m r) *ᵥ v)).re = N := by
      simp only [Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply,
        Complex.star_def, N]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : |(star v ⬝ᵥ (Δ *ᵥ v)).re| ≤ B * N := by
      have hle1 : |(star v ⬝ᵥ (Δ *ᵥ v)).re| ≤ ‖star v ⬝ᵥ (Δ *ᵥ v)‖ :=
        Complex.abs_re_le_norm _
      have hle2 : ‖star v ⬝ᵥ (Δ *ᵥ v)‖ ≤
          ∑ p : Fin m × Fin r, ∑ q : Fin m × Fin r, ‖Δ p q‖ * (‖v p‖ * ‖v q‖) := by
        simp only [dotProduct, mulVec, Pi.star_apply]
        calc ‖∑ p, star (v p) * ∑ q, Δ p q * v q‖
            ≤ ∑ p, ‖star (v p) * ∑ q, Δ p q * v q‖ := norm_sum_le _ _
          _ = ∑ p, ‖v p‖ * ‖∑ q, Δ p q * v q‖ := by
              refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
          _ ≤ ∑ p, ‖v p‖ * ∑ q, ‖Δ p q * v q‖ :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
          _ = ∑ p, ∑ q, ‖Δ p q‖ * (‖v p‖ * ‖v q‖) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by rw [norm_mul]; ring
      have hle3 : ∑ p : Fin m × Fin r, ∑ q : Fin m × Fin r, ‖Δ p q‖ * (‖v p‖ * ‖v q‖) ≤ B * N := by
        have hpq : ∀ p q : Fin m × Fin r, ‖v p‖ * ‖v q‖ ≤ N := by
          intro p q
          have hp : ‖v p‖ ^ 2 ≤ N :=
            Finset.single_le_sum (fun s _ => sq_nonneg ‖v s‖) (Finset.mem_univ p)
          have hq : ‖v q‖ ^ 2 ≤ N :=
            Finset.single_le_sum (fun s _ => sq_nonneg ‖v s‖) (Finset.mem_univ q)
          nlinarith [sq_nonneg (‖v p‖ - ‖v q‖)]
        calc ∑ p, ∑ q, ‖Δ p q‖ * (‖v p‖ * ‖v q‖)
            ≤ ∑ p, ∑ q, ‖Δ p q‖ * N :=
              Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
                mul_le_mul_of_nonneg_left (hpq p q) (norm_nonneg _)
          _ = B * N := by
              simp only [B, Finset.sum_mul]
      exact hle1.trans (hle2.trans hle3)
    have hsplit : (star v ⬝ᵥ (J *ᵥ v)).re = N + ε * (star v ⬝ᵥ (Δ *ᵥ v)).re := by
      simp only [J, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, h1]
    rw [hsplit]
    have hεB : ε * B ≤ 1 / 2 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hbound : -(ε * (B * N)) ≤ ε * (star v ⬝ᵥ (Δ *ᵥ v)).re := by
      have := (abs_le.mp h2).1
      nlinarith
    nlinarith
  -- Marginal T = marginal J is PosDef
  let T : Mat (Fin m) := marginal J
  have hTH : T.IsHermitian := marginal_hermitian hJH
  have hT_posDef : T.PosDef := by
    refine posDef_of_hermitian_re_pos hTH fun u hu => ?_
    let α₀ : Fin r := ⟨0, hr⟩
    have hsum : star u ⬝ᵥ (T *ᵥ u) =
        ∑ α : Fin r, star (fun p : Fin m × Fin r => if p.2 = α then u p.1 else 0) ⬝ᵥ
          (J *ᵥ fun p : Fin m × Fin r => if p.2 = α then u p.1 else 0) := by
      simp only [T, marginal, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, mulVec, of_apply,
        Pi.star_apply]
      calc ∑ a : Fin m, star (u a) * ∑ b : Fin m, (∑ α : Fin r, J (a, α) (b, α)) * u b
          = ∑ a : Fin m, ∑ α : Fin r, ∑ b : Fin m, star (u a) * (J (a, α) (b, α) * u b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
        _ = ∑ α : Fin r, ∑ a : Fin m, ∑ b : Fin m, star (u a) * (J (a, α) (b, α) * u b) :=
            Finset.sum_comm
        _ = ∑ α : Fin r, ∑ p : Fin m × Fin r,
              star (if p.2 = α then u p.1 else 0) *
                ∑ q : Fin m × Fin r, J p q * (if q.2 = α then u q.1 else 0) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single α]
            · simp only [ite_true]
              rw [← Finset.mul_sum]
              congr 1
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single α]
              · simp
              · intro β _ hβ; simp [hβ]
              · intro hmem; exact (hmem (Finset.mem_univ α)).elim
            · intro β _ hβ; simp [hβ]
            · intro hmem; exact (hmem (Finset.mem_univ α)).elim
    rw [hsum, Complex.re_sum]
    have hnonneg : ∀ α : Fin r,
        0 ≤ (star (fun p : Fin m × Fin r => if p.2 = α then u p.1 else 0) ⬝ᵥ
          (J *ᵥ fun p : Fin m × Fin r => if p.2 = α then u p.1 else 0)).re := by
      intro α
      exact (Complex.nonneg_iff.mp (hJ_posDef.posSemidef.dotProduct_mulVec_nonneg _)).1
    have hv₀_ne : (fun p : Fin m × Fin r => if p.2 = α₀ then u p.1 else 0) ≠ 0 := by
      intro h0
      apply hu
      ext a
      have := congrFun h0 (a, α₀)
      simpa using this
    have hpos₀ : 0 < (star (fun p : Fin m × Fin r => if p.2 = α₀ then u p.1 else 0) ⬝ᵥ
        (J *ᵥ fun p : Fin m × Fin r => if p.2 = α₀ then u p.1 else 0)).re :=
      (Complex.pos_iff.mp (hJ_posDef.dotProduct_mulVec_pos hv₀_ne)).1
    have hle := Finset.single_le_sum (fun α _ => hnonneg α) (Finset.mem_univ α₀)
    linarith
  -- S = CFC.sqrt T, M = S⁻¹
  let S : Mat (Fin m) := CFC.sqrt T
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)
  have hSS : S * S = T := CFC.sqrt_mul_sqrt_self T (Matrix.nonneg_iff_posSemidef.mpr hT_posDef.posSemidef)
  have hSH : S.IsHermitian := hS_psd.isHermitian
  have hS_posDef : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSH fun u hu => ?_
    have hge := hS_psd.dotProduct_mulVec_nonneg u
    have hne : star u ⬝ᵥ (S *ᵥ u) ≠ 0 := by
      intro h0
      have hSu : S *ᵥ u = 0 := hS_psd.dotProduct_mulVec_zero_iff.mp h0
      have hTu : T *ᵥ u = 0 := by rw [← hSS, ← Matrix.mulVec_mulVec, hSu, Matrix.mulVec_zero]
      have hT0 : star u ⬝ᵥ (T *ᵥ u) = 0 := by rw [hTu, dotProduct_zero]
      exact (ne_of_gt (hT_posDef.dotProduct_mulVec_pos hu)) hT0
    exact lt_of_le_of_ne hge hne.symm
  have hS_unit : IsUnit S.det := posDef_isUnit_det hS_posDef
  let M : Mat (Fin m) := S⁻¹
  have hMS : M * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hSM : S * M = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hMH : M.IsHermitian := by
    have h : Sᴴ * Mᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hMS, Matrix.conjTranspose_one]
    rw [hSH.eq] at h
    have h1 : M * (S * Mᴴ) = M * 1 := congrArg (M * ·) h
    rw [← Matrix.mul_assoc, hMS, one_mul, mul_one] at h1
    exact h1
  let M1 : Choi m r := Matrix.of fun p q => if p.2 = q.2 then M p.1 q.1 else 0
  have hM1H : M1.IsHermitian := by
    ext ⟨a, α⟩ ⟨b, β⟩
    simp only [M1, conjTranspose_apply, of_apply]
    by_cases hαβ : α = β
    · subst hαβ
      simp only [ite_true]
      exact congrFun (congrFun hMH.eq a) b
    · simp [hαβ, Ne.symm hαβ]
  let J_norm : Choi m r := M1 * J * M1
  have hJ_norm_apply : ∀ a b α β, J_norm (a, α) (b, β) =
      ∑ a' : Fin m, ∑ b' : Fin m, M a a' * J (a', α) (b', β) * M b' b := by
    intro a b α β
    simp only [J_norm, mul_apply, M1, of_apply]
    have hleft : ∀ p : Fin m × Fin r,
        (∑ q : Fin m × Fin r, (if α = q.2 then M a q.1 else 0) * J q p) =
        ∑ a' : Fin m, M a a' * J (a', α) p := by
      intro p
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single α]
      · simp
      · intro γ _ hγ; simp [Ne.symm hγ]
      · intro hmem; exact (hmem (Finset.mem_univ α)).elim
    simp_rw [hleft]
    rw [Fintype.sum_prod_type]
    have hright : ∀ b' : Fin m,
        (∑ γ : Fin r, (∑ a' : Fin m, M a a' * J (a', α) (b', γ)) * (if γ = β then M b' b else 0)) =
        ∑ a' : Fin m, M a a' * J (a', α) (b', β) * M b' b := by
      intro b'
      rw [Finset.sum_eq_single β]
      · simp only [ite_true, Finset.sum_mul]
      · intro γ _ hγ; simp [hγ]
      · intro hmem; exact (hmem (Finset.mem_univ β)).elim
    simp_rw [hright]
    exact Finset.sum_comm
  have hJ_norm_posDef : J_norm.PosDef := by
    have hH : J_norm.IsHermitian := by
      simp only [J_norm, Matrix.IsHermitian, Matrix.conjTranspose_mul, hM1H.eq, hJH.eq,
        Matrix.mul_assoc]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => ?_
    have hM1_inj : M1 *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      ext ⟨a, α⟩
      have hS0 : ∑ b : Fin m, S a b * (M1 *ᵥ v) (b, α) = 0 := by
        simp [h0]
      have hcalc : ∑ b : Fin m, S a b * (M1 *ᵥ v) (b, α) = v (a, α) := by
        have hM1v : ∀ b : Fin m, (M1 *ᵥ v) (b, α) = ∑ c : Fin m, M b c * v (c, α) := by
          intro b
          simp only [mulVec, dotProduct, M1, of_apply]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hβ; simp [Ne.symm hβ]
          · intro hmem; exact (hmem (Finset.mem_univ α)).elim
        simp_rw [hM1v, Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ c : Fin m, (∑ b : Fin m, S a b * (M b c * v (c, α))) =
            (S * M) a c * v (c, α) := by
          intro c; simp only [mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [this, hSM, Matrix.one_apply]
        simp
      rw [hcalc] at hS0
      exact hS0
    have heq : star v ⬝ᵥ (J_norm *ᵥ v) = star (M1 *ᵥ v) ⬝ᵥ (J *ᵥ (M1 *ᵥ v)) := by
      calc star v ⬝ᵥ (J_norm *ᵥ v)
          = star v ⬝ᵥ (M1 *ᵥ (J *ᵥ (M1 *ᵥ v))) := by simp [J_norm, ← Matrix.mulVec_mulVec]
        _ = (star v ᵥ* M1) ⬝ᵥ (J *ᵥ (M1 *ᵥ v)) := by rw [Matrix.dotProduct_mulVec]
        _ = (star v ᵥ* M1ᴴ) ⬝ᵥ (J *ᵥ (M1 *ᵥ v)) := by rw [hM1H.eq]
        _ = star (M1 *ᵥ v) ⬝ᵥ (J *ᵥ (M1 *ᵥ v)) := by rw [← Matrix.star_mulVec]
    rw [heq]
    exact hJ_posDef.dotProduct_mulVec_pos hM1_inj
  have hJ_norm_marg : marginal J_norm = 1 := by
    ext a b
    simp only [marginal, LinearMap.coe_mk, AddHom.coe_mk, of_apply]
    simp_rw [hJ_norm_apply]
    have hcalc : (∑ α : Fin r, ∑ a' : Fin m, ∑ b' : Fin m, M a a' * J (a', α) (b', α) * M b' b) =
        (M * T * M) a b := by
      simp only [mul_apply, T, marginal, LinearMap.coe_mk, AddHom.coe_mk, of_apply]
      calc ∑ α : Fin r, ∑ a' : Fin m, ∑ b' : Fin m, M a a' * J (a', α) (b', α) * M b' b
          = ∑ a' : Fin m, ∑ α : Fin r, ∑ b' : Fin m, M a a' * J (a', α) (b', α) * M b' b :=
            Finset.sum_comm
        _ = ∑ a' : Fin m, ∑ b' : Fin m, ∑ α : Fin r, M a a' * J (a', α) (b', α) * M b' b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b' : Fin m, ∑ a' : Fin m, ∑ α : Fin r, M a a' * J (a', α) (b', α) * M b' b :=
            Finset.sum_comm
        _ = ∑ b' : Fin m, (∑ a' : Fin m, M a a' * ∑ α : Fin r, J (a', α) (b', α)) * M b' b := by
            refine Finset.sum_congr rfl fun b' _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [hcalc]
    have hMTM : M * T * M = 1 := by
      calc M * T * M = M * (S * S) * M := by rw [hSS]
        _ = (M * S) * (S * M) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hMS, hSM, one_mul]
    rw [hMTM]
  refine ⟨J_norm, hJ_norm_posDef, hJ_norm_marg, ?_⟩
  intro D _ hD0 x
  let H : Mat (Fin m) := S * tracelessMat (ι x) * S
  have hsum0 : ∑ a : Fin m, ∑ b : Fin m,
      H a b * (∑ α : Fin r, ∑ β : Fin r, D α β * J_norm (b, α) (a, β)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [hD0 b a, mul_zero]
  have hMHM : M * H * M = tracelessMat (ι x) := by
    simp only [H]
    calc M * (S * tracelessMat (ι x) * S) * M
        = (M * S) * tracelessMat (ι x) * (S * M) := by simp [Matrix.mul_assoc]
      _ = tracelessMat (ι x) := by rw [hMS, hSM, one_mul, mul_one]
  have hrewrite :
      (∑ a : Fin m, ∑ b : Fin m,
        H a b * (∑ α : Fin r, ∑ β : Fin r, D α β * J_norm (b, α) (a, β))) =
      ∑ a' : Fin m, ∑ b' : Fin m, ∑ α : Fin r, ∑ β : Fin r,
        tracelessMat (ι x) b' a' * D α β * J (a', α) (b', β) := by
    have hinner : ∀ a' b' : Fin m,
        (∑ a : Fin m, ∑ b : Fin m, M b' a * H a b * M b a') = tracelessMat (ι x) b' a' := by
      intro a' b'
      rw [← hMHM]
      simp only [mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    let F : (Fin m × Fin m) → (Fin m × Fin m × Fin r × Fin r) → ℂ := fun p q =>
      (M q.2.1 p.1 * H p.1 p.2 * M p.2 q.1) * (D q.2.2.1 q.2.2.2 * J (q.1, q.2.2.1) (q.2.1, q.2.2.2))
    have hLHS :
        (∑ a : Fin m, ∑ b : Fin m,
          H a b * (∑ α : Fin r, ∑ β : Fin r, D α β * J_norm (b, α) (a, β))) =
        ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m × Fin r × Fin r, F p q := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp_rw [hJ_norm_apply, Finset.mul_sum]
      simp only [Fintype.sum_prod_type, F]
      -- Swap (α, β) and (a', b')
      calc ∑ α : Fin r, ∑ β : Fin r, ∑ a' : Fin m, ∑ b' : Fin m,
            H a b * (D α β * (M b a' * J (a', α) (b', β) * M b' a))
          = ∑ α : Fin r, ∑ a' : Fin m, ∑ β : Fin r, ∑ b' : Fin m,
            H a b * (D α β * (M b a' * J (a', α) (b', β) * M b' a)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a' : Fin m, ∑ α : Fin r, ∑ β : Fin r, ∑ b' : Fin m,
            H a b * (D α β * (M b a' * J (a', α) (b', β) * M b' a)) := Finset.sum_comm
        _ = ∑ a' : Fin m, ∑ α : Fin r, ∑ b' : Fin m, ∑ β : Fin r,
            H a b * (D α β * (M b a' * J (a', α) (b', β) * M b' a)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a' : Fin m, ∑ b' : Fin m, ∑ α : Fin r, ∑ β : Fin r,
            H a b * (D α β * (M b a' * J (a', α) (b', β) * M b' a)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a' : Fin m, ∑ b' : Fin m, ∑ α : Fin r, ∑ β : Fin r,
            (M b' a * H a b * M b a') * (D α β * J (a', α) (b', β)) := by
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
              Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hLHS, Finset.sum_comm]
    simp only [Fintype.sum_prod_type, F]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hfact : (∑ a : Fin m, ∑ b : Fin m,
        (M b' a * H a b * M b a') * (D α β * J (a', α) (b', β))) =
        (∑ a : Fin m, ∑ b : Fin m, M b' a * H a b * M b a') * (D α β * J (a', α) (b', β)) := by
      simp_rw [Finset.sum_mul]
    rw [hfact, hinner a' b']
    ring
  rw [hrewrite] at hsum0
  -- Expand J = 1 + ε • Δ
  have hexpand :
      (∑ a' : Fin m, ∑ b' : Fin m, ∑ α : Fin r, ∑ β : Fin r,
        tracelessMat (ι x) b' a' * D α β * J (a', α) (b', β)) =
      (tracelessMat (ι x)).trace * D.trace +
        (ε : ℂ) * ∑ y : StarIdx r k,
          (tracelessMat (ι x) * tracelessMat (ι y)).trace * (starMat hk y * D).trace := by
    have hJ_ent : ∀ a' b' α β, J (a', α) (b', β) =
        (if a' = b' ∧ α = β then (1 : ℂ) else 0) +
        (ε : ℂ) * ∑ y : StarIdx r k, tracelessMat (ι y) a' b' * starMat hk y β α := by
      intro a' b' α β
      simp only [J, Δ, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Prod.ext_iff]
    simp_rw [hJ_ent, mul_add, Finset.sum_add_distrib]
    congr 1
    · have htr : (tracelessMat (ι x)).trace * D.trace =
          ∑ a' : Fin m, ∑ α : Fin r, tracelessMat (ι x) a' a' * D α α := by
        simp only [trace, diag_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [htr]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single a']
      · refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβ; simp [Ne.symm hβ]
        · intro hmem; exact (hmem (Finset.mem_univ α)).elim
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by simp [Ne.symm hb']
      · intro hmem; exact (hmem (Finset.mem_univ a')).elim
    · trans (ε : ℂ) * ∑ a' : Fin m, ∑ b' : Fin m, ∑ α : Fin r, ∑ β : Fin r,
          tracelessMat (ι x) b' a' * D α β *
            ∑ y : StarIdx r k, tracelessMat (ι y) a' b' * starMat hk y β α
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      refine congrArg ((ε : ℂ) * ·) ?_
      let G : (Fin m × Fin m × Fin r × Fin r) → StarIdx r k → ℂ := fun q y =>
        tracelessMat (ι x) q.2.1 q.1 * D q.2.2.1 q.2.2.2 *
          (tracelessMat (ι y) q.1 q.2.1 * starMat hk y q.2.2.2 q.2.2.1)
      have hLHS' :
          (∑ a' : Fin m, ∑ b' : Fin m, ∑ α : Fin r, ∑ β : Fin r,
            tracelessMat (ι x) b' a' * D α β *
              ∑ y : StarIdx r k, tracelessMat (ι y) a' b' * starMat hk y β α) =
          ∑ q : Fin m × Fin m × Fin r × Fin r, ∑ y : StarIdx r k, G q y := by
        simp only [Fintype.sum_prod_type, G]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.mul_sum ..
      have hRHS' :
          (∑ y : StarIdx r k,
            (tracelessMat (ι x) * tracelessMat (ι y)).trace * (starMat hk y * D).trace) =
          ∑ y : StarIdx r k, ∑ q : Fin m × Fin m × Fin r × Fin r, G q y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Fintype.sum_prod_type, G]
        have h1 : (tracelessMat (ι x) * tracelessMat (ι y)).trace =
            ∑ a' : Fin m, ∑ b' : Fin m, tracelessMat (ι x) b' a' * tracelessMat (ι y) a' b' := by
          simp only [trace, diag_apply, mul_apply]
          exact Finset.sum_comm
        have h2 : (starMat hk y * D).trace =
            ∑ α : Fin r, ∑ β : Fin r, D α β * starMat hk y β α := by
          simp only [trace, diag_apply, mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
        rw [h1, h2]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [hLHS', hRHS', Finset.sum_comm]
  rw [hexpand, tracelessMat_trace, zero_mul, zero_add] at hsum0
  rw [Finset.sum_eq_single x] at hsum0
  · have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
    have hnorm : (tracelessMat (ι x) * tracelessMat (ι x)).trace ≠ 0 :=
      tracelessMat_norm_ne_zero (ι x)
    have hmul : ((ε : ℂ) * (tracelessMat (ι x) * tracelessMat (ι x)).trace) *
        (starMat hk x * D).trace = 0 := by linear_combination hsum0
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hεc hnorm)
  · intro y _ hyx
    rw [tracelessMat_orth (fun h => hyx (ι.injective h.symm)), zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ x)).elim

private lemma rank_conjTranspose_mul_of_posDef {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix (Fin r) ι ℂ) (hVVH : (V * Vᴴ).PosDef) : (Vᴴ * V).rank = r := by
  have hle1 : (Vᴴ * V).rank ≤ r := by
    unfold Matrix.rank
    have hrange : LinearMap.range (Vᴴ * V).mulVecLin ≤ LinearMap.range Vᴴ.mulVecLin := by
      rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range V.mulVecLin Vᴴ.mulVecLin
    calc Module.finrank ℂ (LinearMap.range (Vᴴ * V).mulVecLin)
        ≤ Module.finrank ℂ (LinearMap.range Vᴴ.mulVecLin) := Submodule.finrank_mono hrange
      _ ≤ Module.finrank ℂ (Fin r → ℂ) := LinearMap.finrank_range_le Vᴴ.mulVecLin
      _ = r := by rw [Module.finrank_pi, Fintype.card_fin]
  have hle2 : r ≤ (Vᴴ * V).rank := by
    unfold Matrix.rank
    have hunit : IsUnit (V * Vᴴ).det := posDef_isUnit_det hVVH
    let inv := (V * Vᴴ)⁻¹
    have hsurj : Function.Surjective (V.mulVecLin.comp (Vᴴ * V).mulVecLin) := by
      intro w
      refine ⟨Vᴴ *ᵥ (inv *ᵥ (inv *ᵥ w)), ?_⟩
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h1 : V * (Vᴴ * V) * Vᴴ * inv * inv = 1 := by
        have hassoc : V * (Vᴴ * V) * Vᴴ = (V * Vᴴ) * (V * Vᴴ) := by simp [Matrix.mul_assoc]
        have hinv : (V * Vᴴ) * inv = 1 := Matrix.mul_nonsing_inv (V * Vᴴ) hunit
        rw [hassoc, Matrix.mul_assoc (V * Vᴴ) (V * Vᴴ) inv,
          Matrix.mul_assoc (V * Vᴴ) ((V * Vᴴ) * inv) inv, hinv, one_mul, hinv]
      rw [h1, Matrix.one_mulVec]
    have htop : LinearMap.range (V.mulVecLin.comp (Vᴴ * V).mulVecLin) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    have hfin : Module.finrank ℂ (LinearMap.range (V.mulVecLin.comp (Vᴴ * V).mulVecLin)) = r := by
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    have hle : Module.finrank ℂ (LinearMap.range (V.mulVecLin.comp (Vᴴ * V).mulVecLin)) ≤
        Module.finrank ℂ (LinearMap.range (Vᴴ * V).mulVecLin) := by
      rw [LinearMap.range_comp]
      exact Submodule.finrank_map_le V.mulVecLin (LinearMap.range (Vᴴ * V).mulVecLin)
    omega
  exact le_antisymm hle1 hle2

/-- Universal Choi channel construction: for `1 ≤ m`, `1 ≤ r`, `k ≤ r`, and
`2*k*r - k*k + 1 ≤ m*m`, there exists `V : Matrix (Fin r) (Fin m × Fin (m * r)) ℂ`
such that `P = Vᴴ * V : Choi m (m * r)` is a normalized Choi matrix of rank `r`,
`V * Vᴴ` is positive definite, and any Hermitian `Q : Mat (Fin r)` with
`marginal (Vᴴ * Q * V) = 1` agrees with `1` on the first `k` rows and columns. -/
theorem exists_star_rigid_choi {m r k : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hk : k ≤ r) (hdim : 2 * k * r - k * k + 1 ≤ m * m) :
    ∃ V : Matrix (Fin r) (Fin m × Fin (m * r)) ℂ,
      (V * Vᴴ).PosDef ∧
      marginal (Vᴴ * V) = 1 ∧
      (Vᴴ * V).rank = r ∧
      ∀ Q : Mat (Fin r), Q.IsHermitian → marginal (Vᴴ * Q * V) = 1 →
        ∀ u v : Fin r, u.1 < k ∨ v.1 < k → Q u v = (1 : Mat (Fin r)) u v := by
  obtain ⟨J_norm, hJ_posDef, hJ_marg, hJ_orth⟩ :=
    exists_normalized_posDef_choi hm hr hk hdim
  let R : Choi m r := CFC.sqrt J_norm
  have hRR : R * R = J_norm :=
    CFC.sqrt_mul_sqrt_self J_norm (Matrix.nonneg_iff_posSemidef.mpr hJ_posDef.posSemidef)
  have hRH : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J_norm)).isHermitian
  let e : Fin m × Fin r ≃ Fin (m * r) := finProdFinEquiv
  let V : Matrix (Fin r) (Fin m × Fin (m * r)) ℂ :=
    Matrix.of fun α p => R (e.symm p.2) (p.1, α)
  -- Marginal of Vᴴ * Q * V
  have hmarg_Q : ∀ Q : Mat (Fin r), ∀ a b : Fin m,
      marginal (Vᴴ * Q * V) a b = ∑ α : Fin r, ∑ β : Fin r, Q α β * J_norm (a, α) (b, β) := by
    intro Q a b
    simp only [marginal, LinearMap.coe_mk, AddHom.coe_mk, of_apply, mul_apply, conjTranspose_apply, V]
    have hsum : (∑ j : Fin (m * r), ∑ β : Fin r,
        (∑ α : Fin r, star (R (e.symm j) (a, α)) * Q α β) * R (e.symm j) (b, β)) =
        ∑ α : Fin r, ∑ β : Fin r, Q α β * ∑ p : Fin m × Fin r, R (a, α) p * R p (b, β) := by
      have h1 : ∀ j : Fin (m * r),
          (∑ β : Fin r, (∑ α : Fin r, star (R (e.symm j) (a, α)) * Q α β) * R (e.symm j) (b, β)) =
          ∑ α : Fin r, ∑ β : Fin r, Q α β * (R (a, α) (e.symm j) * R (e.symm j) (b, β)) := by
        intro j
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hconj : star (R (e.symm j) (a, α)) = R (a, α) (e.symm j) :=
          congrFun (congrFun hRH.eq (a, α)) (e.symm j)
        rw [hconj]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hsum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    congr 1
    rw [← hRR, mul_apply]
  -- marginal (Vᴴ * V) = 1
  have hmarg_P : marginal (Vᴴ * V) = 1 := by
    have h1 : Vᴴ * V = Vᴴ * (1 : Mat (Fin r)) * V := by simp
    rw [h1]
    ext a b
    rw [hmarg_Q]
    have hdiag : (∑ α : Fin r, ∑ β : Fin r, (1 : Mat (Fin r)) α β * J_norm (a, α) (b, β)) =
        marginal J_norm a b := by
      simp only [marginal, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.one_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβ; simp [Ne.symm hβ]
      · intro hmem; exact (hmem (Finset.mem_univ α)).elim
    rw [hdiag, hJ_marg]
  -- V * Vᴴ is PosDef
  have hVVH_posDef : (V * Vᴴ).PosDef := by
    have hsemidef : (V * Vᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Vᴴ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsemidef.isHermitian fun w hw => ?_
    have hge := hsemidef.dotProduct_mulVec_nonneg w
    have hne : star w ⬝ᵥ ((V * Vᴴ) *ᵥ w) ≠ 0 := by
      intro h0
      have hVw : Vᴴ *ᵥ w = 0 := by
        have h1 : star (Vᴴ *ᵥ w) ⬝ᵥ (Vᴴ *ᵥ w) = 0 := by
          have : star (Vᴴ *ᵥ w) ⬝ᵥ (Vᴴ *ᵥ w) = star w ⬝ᵥ ((V * Vᴴ) *ᵥ w) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
              ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          rw [this, h0]
        ext p
        have hsum0 : ∑ q, ‖(Vᴴ *ᵥ w) q‖ ^ 2 = 0 := by
          have hre := congrArg Complex.re h1
          simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
            Complex.zero_re] at hre
          convert hre using 1
          refine Finset.sum_congr rfl fun q _ => ?_
          have hnorm (z : ℂ) : ‖z‖ ^ 2 = ((starRingEnd ℂ) z * z).re := by
            rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact hnorm _
        have hle : ‖(Vᴴ *ᵥ w) p‖ ^ 2 ≤ ∑ q, ‖(Vᴴ *ᵥ w) q‖ ^ 2 :=
          Finset.single_le_sum (fun q _ => sq_nonneg ‖(Vᴴ *ᵥ w) q‖) (Finset.mem_univ p)
        have hsq : ‖(Vᴴ *ᵥ w) p‖ ^ 2 = 0 := le_antisymm (hle.trans hsum0.le) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      -- From Vᴴ *ᵥ w = 0, deduce R *ᵥ (e_0 ⊗ star w) = 0
      let a₀ : Fin m := ⟨0, hm⟩
      let u : Fin m × Fin r → ℂ := fun p => if p.1 = a₀ then star (w p.2) else 0
      have hRu : R *ᵥ u = 0 := by
        ext p
        have hentry := congrFun hVw (a₀, e p)
        simp only [mulVec, dotProduct, conjTranspose_apply, V, of_apply, Equiv.symm_apply_apply,
          Pi.zero_apply] at hentry
        have hstar0 : star (∑ α : Fin r, star (R p (a₀, α)) * w α) = 0 := by
          rw [hentry, star_zero]
        simp only [star_sum, star_mul', star_star] at hstar0
        simp only [mulVec, dotProduct, u, Pi.zero_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
        · simp only [ite_true]
          convert hstar0 using 1
        · intro a _ ha; exact Finset.sum_eq_zero fun α _ => by simp [ha]
        · intro hmem; exact (hmem (Finset.mem_univ a₀)).elim
      have hJu : J_norm *ᵥ u = 0 := by rw [← hRR, ← Matrix.mulVec_mulVec, hRu, Matrix.mulVec_zero]
      have hu_ne : u ≠ 0 := by
        intro hu0
        apply hw
        ext α
        have := congrFun hu0 (a₀, α)
        simp only [u, ite_true, Pi.zero_apply] at this
        exact star_eq_zero.mp this
      exact (ne_of_gt (hJ_posDef.dotProduct_mulVec_pos hu_ne)) (by rw [hJu, dotProduct_zero])
    exact lt_of_le_of_ne hge hne.symm
  -- rank (Vᴴ * V) = r
  have hrank_P : (Vᴴ * V).rank = r := rank_conjTranspose_mul_of_posDef V hVVH_posDef
  refine ⟨V, hVVH_posDef, hmarg_P, hrank_P, ?_⟩
  intro Q hQH hQmarg u v huv
  let D : Mat (Fin r) := Q - 1
  have hDH : D.IsHermitian := hQH.sub isHermitian_one
  have hDmarg : marginal (Vᴴ * D * V) = 0 := by
    have h : Vᴴ * D * V = Vᴴ * Q * V - Vᴴ * V := by
      simp [D, Matrix.mul_sub, Matrix.sub_mul]
    rw [h, map_sub, hQmarg, hmarg_P, sub_self]
  have hD0 : ∀ a b : Fin m, ∑ α : Fin r, ∑ β : Fin r, D α β * J_norm (a, α) (b, β) = 0 := by
    intro a b
    rw [← hmarg_Q D a b, hDmarg]
    rfl
  have horth : ∀ x : StarIdx r k, (starMat hk x * D).trace = 0 := hJ_orth D hDH hD0
  have hzero : D u v = 0 := eq_zero_on_star_of_trace_zero hk hDH horth huv
  exact sub_eq_zero.mp hzero

end TruthMines.RuskaiAudenaert
