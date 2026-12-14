import TruthMines.QuquartPPTSchmidtNumber.Basic

/-!
# Unitary Gram Extension, Local-Projection Schmidt-Number Bounds, and Block Schur Reduction

Proves the mixed-state local-projection (peel-off) bound of Chen, Yang, and Tang (2017, Lemma 15(i))
and Krebs and Gachechiladze (2026, Theorem 2) in full generality over `ℂ`, together with Lee's
product-kernel off-diagonal annihilation lemma and `2 ⊗ n` two-block PPT Schur reduction
(`arXiv:2612.11228v2`, Lemmas 2–3 and Section IV).

## Main definitions
* `HasOperatorRankAtMost d Q`: finite-rank decomposition `Q i j = ∑ a : Fin d, u a i * star (v a j)`.
* `offDiagBlock ρ u v`: local block operator `R_{uv} = (⟨u| ⊗ I) ρ (|v⟩ ⊗ I) : Matrix n n ℂ`.

## Main theorems
* `exists_unitary_of_sum_pureProj_eq`: complex pseudo-reflection induction establishing unitary
  freedom of pure-state decompositions (`∑ j, |y_j⟩⟨y_j| = ∑ j, |c_j⟩⟨c_j| → ∃ U unitary, c = U y`).
* `inSchmidtCone_of_localProjectionA` & `inSchmidtCone_of_localProjectionB`: if `1 - P` has rank at
  most `d` and `(P ⊗ I) ρ (P ⊗ I)ᴴ ∈ InSchmidtCone k` for `ρ ≥ 0`, then `ρ ∈ InSchmidtCone (k + d)`.
* `partialTransposeB_mulVec_conj_product_zero` & `offDiagBlock_common_kernel_of_product_kernel`:
  any product vector `u ⊗ w ∈ ker ρ` of a PPT state forces `u ⊗ star w ∈ ker ρ^{T_B}` and
  `R_{uv} w = R_{vu} w = 0` for every `v` with `star u ⬝ᵥ v = 0`.
* `twoByN_ppt_schur_reduction`: for any `Fin 2 × n` PPT operator `H` whose off-diagonal block
  `R_{0,1}` satisfies `R_{0,1} w = R_{1,0} w = 0`, subtracting at most two explicit rank-one
  product operators yields a PPT operator annihilating both `|0⟩ ⊗ w` and `|1⟩ ⊗ w`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Complex pseudo-reflections and unitary freedom of pure-state decompositions -/

private theorem complex_pseudoReflection_unitary_and_map {N : ℕ}
    {u v : Fin N → ℂ} (hnorm : star u ⬝ᵥ u = star v ⬝ᵥ v) (hne : u ≠ v) :
    let d := u - v
    let β := star d ⬝ᵥ u
    let V : Matrix (Fin N) (Fin N) ℂ := 1 - β⁻¹ • pureProj d
    V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ V.mulVec u = v ∧
      ∀ w : Fin N → ℂ, star u ⬝ᵥ w = star v ⬝ᵥ w → V.mulVec w = w := by
  intro d β V
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_norm_ne : star d ⬝ᵥ d ≠ 0 := by
    intro hzero
    have hsum : (∑ k : Fin N, Complex.normSq (d k)) = 0 := by
      have h1 : star d ⬝ᵥ d = ∑ k : Fin N, ((Complex.normSq (d k) : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hzero] at h1
      exact_mod_cast h1.symm
    apply hd_ne
    ext k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (d j)).mp
      hsum k (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.mp hk
  have hβ_add : β + star β = star d ⬝ᵥ d := by
    have hconj : star β = star u ⬝ᵥ d := by
      dsimp [β]
      simp [dotProduct, mul_comm]
    rw [hconj]
    dsimp [β, d]
    simp only [star_sub, sub_dotProduct, dotProduct_sub]
    rw [hnorm]
    ring
  have hβ_ne : β ≠ 0 := by
    intro h0
    apply hd_norm_ne
    rw [← hβ_add, h0, star_zero, add_zero]
  have hp_herm : (pureProj d)ᴴ = pureProj d := (pureProj_isHermitian d).eq
  have hp_sq : pureProj d * pureProj d = (β + star β) • pureProj d := by
    rw [hβ_add]
    ext i j
    simp only [Matrix.mul_apply, pureProj_apply, Matrix.smul_apply, dotProduct, Pi.star_apply,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hVVh : V * Vᴴ = 1 := by
    have hcoef : β⁻¹ + (star β)⁻¹ - β⁻¹ * ((star β)⁻¹ * (β + star β)) = 0 := by
      have hβs : star β ≠ 0 := star_ne_zero.mpr hβ_ne
      field_simp [hβ_ne, hβs]
      ring
    have hexp : V * Vᴴ =
        1 - (β⁻¹ + (star β)⁻¹ - β⁻¹ * ((star β)⁻¹ * (β + star β))) • pureProj d := by
      dsimp [V]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hp_herm]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp_sq, star_inv₀, Complex.star_def]
      module
    rw [hexp, hcoef, zero_smul, sub_zero]
  have hVhV : Vᴴ * V = 1 := by
    have hcoef : (star β)⁻¹ + β⁻¹ - (star β)⁻¹ * (β⁻¹ * (β + star β)) = 0 := by
      have hβs : star β ≠ 0 := star_ne_zero.mpr hβ_ne
      field_simp [hβ_ne, hβs]
      ring
    have hexp : Vᴴ * V =
        1 - ((star β)⁻¹ + β⁻¹ - (star β)⁻¹ * (β⁻¹ * (β + star β))) • pureProj d := by
      dsimp [V]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hp_herm]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp_sq, star_inv₀, Complex.star_def]
      module
    rw [hexp, hcoef, zero_smul, sub_zero]
  have hVu : V.mulVec u = v := by
    dsimp [V]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pureProj_mulVec]
    change u - β⁻¹ • (β • d) = v
    rw [smul_smul, inv_mul_cancel₀ hβ_ne, one_smul]
    dsimp [d]
    abel
  refine ⟨hVVh, hVhV, hVu, fun w hw => ?_⟩
  have hdw : star d ⬝ᵥ w = 0 := by
    dsimp [d]
    rw [star_sub, sub_dotProduct, hw, sub_self]
  dsimp [V]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pureProj_mulVec, hdw,
    zero_smul, smul_zero, sub_zero]

private theorem exists_unitary_row_match_fin :
    ∀ (m N : ℕ) (y c : Fin m → Fin N → ℂ),
      (∀ a b : Fin m, star (y a) ⬝ᵥ y b = star (c a) ⬝ᵥ c b) →
      ∃ V : Matrix (Fin N) (Fin N) ℂ,
        V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ∀ a : Fin m, V.mulVec (y a) = c a
  | 0, N, _, _, _ =>
      ⟨1, by simp, by simp, fun a => Fin.elim0 a⟩
  | m + 1, N, y, c, hgram => by
      obtain ⟨V₀, hV₀R, hV₀L, hV₀map⟩ :=
        exists_unitary_row_match_fin m N (fun i => y i.castSucc) (fun i => c i.castSucc)
          (fun a b => hgram a.castSucc b.castSucc)
      let u : Fin N → ℂ := V₀.mulVec (y (Fin.last m))
      let v : Fin N → ℂ := c (Fin.last m)
      have hV₀_iso : ∀ x z : Fin N → ℂ,
          star (V₀.mulVec x) ⬝ᵥ (V₀.mulVec z) = star x ⬝ᵥ z := by
        intro x z
        have hadj : star (V₀.mulVec x) ⬝ᵥ (V₀.mulVec z) =
            star x ⬝ᵥ (V₀ᴴ.mulVec (V₀.mulVec z)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
            Matrix.conjTranspose_apply]
          calc
            (∑ i : Fin N, (∑ j : Fin N, star (V₀ i j) * star (x j)) * (V₀.mulVec z i))
                = ∑ i : Fin N, ∑ j : Fin N, star (x j) * (star (V₀ i j) * (V₀.mulVec z i)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin N, star (x j) * ∑ i : Fin N, star (V₀ i j) * (V₀.mulVec z i) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        rw [hadj, Matrix.mulVec_mulVec, hV₀L, Matrix.one_mulVec]
      by_cases huv : u = v
      · refine ⟨V₀, hV₀R, hV₀L, fun a => ?_⟩
        refine Fin.lastCases ?_ (fun i => hV₀map i) a
        exact huv
      · have hnorm : star u ⬝ᵥ u = star v ⬝ᵥ v := by
          dsimp [u, v]
          rw [hV₀_iso]
          exact hgram (Fin.last m) (Fin.last m)
        obtain ⟨hWR, hWL, hWu, hWfix⟩ := complex_pseudoReflection_unitary_and_map hnorm huv
        set d := u - v
        set β := star d ⬝ᵥ u
        let W : Matrix (Fin N) (Fin N) ℂ := 1 - β⁻¹ • pureProj d
        refine ⟨W * V₀, ?_, ?_, fun a => ?_⟩
        · calc
            (W * V₀) * (W * V₀)ᴴ = W * (V₀ * V₀ᴴ) * Wᴴ := by
              rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
            _ = W * Wᴴ := by rw [hV₀R, Matrix.mul_one]
            _ = 1 := hWR
        · calc
            (W * V₀)ᴴ * (W * V₀) = V₀ᴴ * (Wᴴ * W) * V₀ := by
              rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
            _ = V₀ᴴ * V₀ := by rw [hWL, Matrix.mul_one]
            _ = 1 := hV₀L
        · refine Fin.lastCases ?_ (fun i => ?_) a
          · rw [← Matrix.mulVec_mulVec]
            exact hWu
          · rw [← Matrix.mulVec_mulVec, hV₀map i]
            refine hWfix (c i.castSucc) ?_
            calc
              star u ⬝ᵥ c i.castSucc
                  = star (V₀.mulVec (y (Fin.last m))) ⬝ᵥ (V₀.mulVec (y i.castSucc)) := by
                      rw [hV₀map i]
              _ = star (y (Fin.last m)) ⬝ᵥ y i.castSucc := hV₀_iso _ _
              _ = star v ⬝ᵥ c i.castSucc := hgram (Fin.last m) i.castSucc

/-- **Unitary Freedom of Pure-State Decompositions**: if two `N`-term ensembles `y, c : Fin N → α → ℂ`
generate the same positive semidefinite operator `∑ j, |y_j⟩⟨y_j| = ∑ j, |c_j⟩⟨c_j|`, then there
exists an `N × N` unitary matrix `U` (`U * Uᴴ = 1` and `Uᴴ * U = 1`) transforming `y` into `c`:
`c r = ∑ j, U r j • y j`. -/
theorem exists_unitary_of_sum_pureProj_eq {α : Type*} [Fintype α] {N : ℕ}
    (y c : Fin N → α → ℂ)
    (heq : ∑ j : Fin N, pureProj (y j) = ∑ j : Fin N, pureProj (c j)) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ r : Fin N, c r = ∑ j : Fin N, U r j • y j := by
  classical
  let e := Fintype.equivFin α
  let rowY : Fin (Fintype.card α) → Fin N → ℂ := fun a j => star (y j (e.symm a))
  let rowC : Fin (Fintype.card α) → Fin N → ℂ := fun a j => star (c j (e.symm a))
  have hgram : ∀ a b : Fin (Fintype.card α), star (rowY a) ⬝ᵥ rowY b = star (rowC a) ⬝ᵥ rowC b := by
    intro a b
    have hab := congrFun (congrFun heq (e.symm a)) (e.symm b)
    simpa [Matrix.sum_apply, pureProj_apply, dotProduct, rowY, rowC] using hab
  obtain ⟨V, hVR, hVL, hVmap⟩ :=
    exists_unitary_row_match_fin (Fintype.card α) N rowY rowC hgram
  let U : Matrix (Fin N) (Fin N) ℂ := Vᴴᵀ
  refine ⟨U, ?_, ?_, fun r => ?_⟩
  · have h1 : U * Uᴴ = (V * Vᴴ)ᵀ := by
      ext i j
      simp [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [h1, hVR, Matrix.transpose_one]
  · have h2 : Uᴴ * U = (Vᴴ * V)ᵀ := by
      ext i j
      simp [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [h2, hVL, Matrix.transpose_one]
  · ext p
    have hp := congrFun (hVmap (e p)) r
    have hconj := congrArg star hp
    simpa [rowY, rowC, Matrix.mulVec, dotProduct, U, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hconj.symm

theorem sum_pureProj_unitary_mix {α : Type*} {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ) (hUL : Uᴴ * U = 1) (x : Fin N → α → ℂ) :
    (∑ r : Fin N, pureProj (∑ j : Fin N, U r j • x j)) = ∑ j : Fin N, pureProj (x j) := by
  ext p q
  simp only [Matrix.sum_apply, pureProj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    star_sum, star_mul']
  calc
    (∑ r : Fin N, (∑ j : Fin N, U r j * x j p) * ∑ k : Fin N, star (U r k) * star (x k q))
        = ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (star (U r k) * U r j) * (x j p * star (x k q)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j : Fin N, ∑ k : Fin N,
          (∑ r : Fin N, (Uᴴ k r * U r j)) * (x j p * star (x k q)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by simp [Matrix.conjTranspose_apply]
    _ = ∑ j : Fin N, x j p * star (x j q) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hjk : ∀ k : Fin N, ∑ r : Fin N, Uᴴ k r * U r j = (Uᴴ * U) k j :=
            fun _ => rfl
          simp_rw [hjk, hUL, Matrix.one_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact absurd (Finset.mem_univ j) h

/-! ### Finite-rank residuals and the Chen–Yang–Tang / Krebs–Gachechiladze local-projection bound -/

/-- A local operator `Q : Matrix m m ℂ` has operator rank at most `d` if it admits a `d`-term
outer-product decomposition `Q i j = ∑ a : Fin d, u a i * star (v a j)`. -/
def HasOperatorRankAtMost {m : Type*} (d : ℕ) (Q : Matrix m m ℂ) : Prop :=
  ∃ (u v : Fin d → m → ℂ), ∀ i j : m, Q i j = ∑ a : Fin d, u a i * star (v a j)

theorem hasOperatorRankAtMost_pureProj {m : Type*} (u : m → ℂ) :
    HasOperatorRankAtMost 1 (pureProj u) :=
  ⟨fun _ => u, fun _ => u, fun i j => by simp [pureProj]⟩

theorem hasSchmidtRankAtMost_kroneckerMap_left_of_operatorRank {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {d : ℕ}
    {Q : Matrix m m ℂ} (hQ : HasOperatorRankAtMost d Q) (ψ : m × n → ℂ) :
    HasSchmidtRankAtMost d ((kroneckerMap Q (1 : Matrix n n ℂ)).mulVec ψ) := by
  rcases hQ with ⟨u, v, hQeq⟩
  refine ⟨u, fun a j => ∑ i : m, star (v a i) * ψ (i, j), ?_⟩
  ext ⟨i₀, j₀⟩
  simp only [Matrix.mulVec, dotProduct, kroneckerMap, Matrix.one_apply, Finset.sum_apply,
    vecTensor_apply]
  rw [Fintype.sum_prod_type]
  have hcollapse :
      (∑ i : m, ∑ j : n, Q i₀ i * (if j₀ = j then (1 : ℂ) else 0) * ψ (i, j)) =
      ∑ i : m, Q i₀ i * ψ (i, j₀) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [hcollapse]
  calc
    (∑ i : m, Q i₀ i * ψ (i, j₀))
        = ∑ i : m, (∑ a : Fin d, u a i₀ * star (v a i)) * ψ (i, j₀) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hQeq i₀ i]
    _ = ∑ i : m, ∑ a : Fin d, u a i₀ * (star (v a i) * ψ (i, j₀)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin d, u a i₀ * ∑ i : m, star (v a i) * ψ (i, j₀) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

/-- **Mixed-State Local-Projection Bound on Subsystem `A`** (Chen–Yang–Tang 2017, Lemma 15(i);
Krebs–Gachechiladze 2026, Theorem 2): if `ρ ≥ 0`, `1 - P` has operator rank at most `d`, and the
locally filtered operator `(P ⊗ I) ρ (P ⊗ I)ᴴ` lies in `InSchmidtCone k`, then
`ρ ∈ InSchmidtCone (k + d)`. -/
theorem inSchmidtCone_of_localProjectionA {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k d : ℕ}
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef)
    {P : Matrix m m ℂ} (hQP : HasOperatorRankAtMost d (1 - P))
    (hproj : InSchmidtCone k (localCongruence P (1 : Matrix n n ℂ) ρ)) :
    InSchmidtCone (k + d) ρ := by
  obtain ⟨t₁, x, hx⟩ := (posSemidef_iff_exists_sum_pureProj ρ).mp hρ
  rcases hproj with ⟨t₂, c, hcSR, hcEq⟩
  let N := t₁ + t₂
  let xPad : Fin N → m × n → ℂ := Fin.append x (fun _ => 0)
  let cPad : Fin N → m × n → ℂ := Fin.append (fun _ : Fin t₁ => 0) c
  let yPad : Fin N → m × n → ℂ := fun j => (kroneckerMap P (1 : Matrix n n ℂ)).mulVec (xPad j)
  have hxPad_sum : ∑ j : Fin N, pureProj (xPad j) = ρ := by
    dsimp [N, xPad]
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, hx]
  have hcPad_SR : ∀ j : Fin N, HasSchmidtRankAtMost k (cPad j) := by
    intro j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
    · simpa [cPad, Fin.append_left] using hasSchmidtRankAtMost_zero (m := m) (n := n) k
    · simpa [cPad, Fin.append_right] using hcSR i₂
  have hyc_eq : ∑ j : Fin N, pureProj (yPad j) = ∑ j : Fin N, pureProj (cPad j) := by
    have hL : ∑ j : Fin N, pureProj (yPad j) = localCongruence P (1 : Matrix n n ℂ) ρ := by
      rw [hx]
      unfold localCongruence
      rw [← hx, ← hxPad_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ =>
        (mul_pureProj_mul_conjTranspose (kroneckerMap P (1 : Matrix n n ℂ)) (xPad j)).symm
    have hR : ∑ j : Fin N, pureProj (cPad j) = localCongruence P (1 : Matrix n n ℂ) ρ := by
      dsimp [N, cPad]
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hcEq]
    rw [hL, hR]
  obtain ⟨U, _, hUL, hUmap⟩ := exists_unitary_of_sum_pureProj_eq yPad cPad hyc_eq
  let xMix : Fin N → m × n → ℂ := fun r => ∑ j : Fin N, U r j • xPad j
  refine ⟨N, xMix, fun r => ?_, ?_⟩
  · have hP_part : (kroneckerMap P (1 : Matrix n n ℂ)).mulVec (xMix r) = cPad r := by
      dsimp [xMix]
      rw [Matrix.mulVec_sum]
      calc
        (∑ j : Fin N, (kroneckerMap P (1 : Matrix n n ℂ)).mulVec (U r j • xPad j))
            = ∑ j : Fin N, U r j • yPad j := by
              refine Finset.sum_congr rfl fun j _ => Matrix.mulVec_smul _ _ _
        _ = cPad r := (hUmap r).symm
    have hsplit : xMix r =
        cPad r + (kroneckerMap (1 - P) (1 : Matrix n n ℂ)).mulVec (xMix r) := by
      rw [← hP_part]
      ext p
      have hK : kroneckerMap P (1 : Matrix n n ℂ) +
          kroneckerMap (1 - P) (1 : Matrix n n ℂ) = 1 := by
        calc
          kroneckerMap P (1 : Matrix n n ℂ) + kroneckerMap (1 - P) (1 : Matrix n n ℂ)
              = kroneckerMap (P + (1 - P)) (1 : Matrix n n ℂ) := by
                  ext a b
                  simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap]
                  ring
          _ = kroneckerMap 1 1 := by simp
          _ = 1 := kroneckerMap_one
      have hv := congrFun (congrArg (fun M => M.mulVec (xMix r)) hK) p
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
      exact hv.symm
    rw [hsplit]
    exact hasSchmidtRankAtMost_add (hcPad_SR r)
      (hasSchmidtRankAtMost_kroneckerMap_left_of_operatorRank hQP (xMix r))
  · dsimp [xMix]
    rw [sum_pureProj_unitary_mix U hUL xPad, hxPad_sum]

/-- Bipartite subsystem swap operator permuting `m × n ↔ n × m`. -/
def swapBipartite {m n : Type*}
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun p q => ρ (p.2, p.1) (q.2, q.1)

@[simp]
theorem swapBipartite_swapBipartite {m n : Type*}
    (ρ : Matrix (m × n) (m × n) ℂ) :
    swapBipartite (swapBipartite ρ) = ρ := by
  ext p q; rfl

theorem swapBipartite_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) :
    (swapBipartite ρ).PosSemidef := by
  obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj ρ).mp hρ
  have h : swapBipartite (∑ i : Fin t, pureProj (ψ i)) =
      ∑ i : Fin t, pureProj (fun p : n × m => ψ i (p.2, p.1)) := by
    ext p q; simp [swapBipartite, Matrix.sum_apply, pureProj]
  rw [h]
  exact posSemidef_sum_pureProj Finset.univ _

theorem inSchmidtCone_swapBipartite {m n : Type*} {k : ℕ}
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : InSchmidtCone k ρ) :
    InSchmidtCone k (swapBipartite ρ) := by
  rcases hρ with ⟨t, ψ, hSR, rfl⟩
  refine ⟨t, fun i p => ψ i (p.2, p.1), fun i => ?_, ?_⟩
  · rcases hSR i with ⟨u, v, hψi⟩
    refine ⟨v, u, ?_⟩
    ext ⟨b, a⟩
    have := congrFun hψi (a, b)
    simpa [Finset.sum_apply, vecTensor_apply, mul_comm] using this
  · ext p q
    simp [swapBipartite, Matrix.sum_apply, pureProj]

theorem inSchmidtCone_swapBipartite_iff {m n : Type*} {k : ℕ}
    (ρ : Matrix (m × n) (m × n) ℂ) :
    InSchmidtCone k (swapBipartite ρ) ↔ InSchmidtCone k ρ :=
  ⟨fun h => by simpa [swapBipartite] using inSchmidtCone_swapBipartite h,
    inSchmidtCone_swapBipartite⟩

/-- **Mixed-State Local-Projection Bound on Subsystem `B`**: if `ρ ≥ 0`, `1 - Q` has operator rank
at most `d` on subsystem `B`, and `(I ⊗ Q) ρ (I ⊗ Q)ᴴ ∈ InSchmidtCone k`, then
`ρ ∈ InSchmidtCone (k + d)`. -/
theorem inSchmidtCone_of_localProjectionB {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k d : ℕ}
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef)
    {Q : Matrix n n ℂ} (hQQ : HasOperatorRankAtMost d (1 - Q))
    (hproj : InSchmidtCone k (localCongruence (1 : Matrix m m ℂ) Q ρ)) :
    InSchmidtCone (k + d) ρ := by
  rw [← inSchmidtCone_swapBipartite_iff]
  refine inSchmidtCone_of_localProjectionA (swapBipartite_posSemidef hρ) hQQ ?_
  have hswap : localCongruence Q (1 : Matrix m m ℂ) (swapBipartite ρ) =
      swapBipartite (localCongruence (1 : Matrix m m ℂ) Q ρ) := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [localCongruence, swapBipartite, Matrix.mul_apply, Matrix.conjTranspose_apply,
      kroneckerMap, Matrix.one_apply]
    let σ : n × m ≃ m × n := Equiv.prodComm n m
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun ⟨a₂, b₂⟩ _ => ?_
    dsimp [σ]
    congr 1
    · rw [← σ.sum_comp]
      refine Finset.sum_congr rfl fun ⟨a₁, b₁⟩ _ => by
        dsimp [σ]
        by_cases h1 : i₁ = b₁ <;> simp [h1, mul_comm]
    · by_cases h2 : i₂ = b₂ <;> simp [h2, mul_comm]
  rw [hswap, inSchmidtCone_swapBipartite_iff]
  exact hproj

/-! ### Product-kernel conjugation and Lee's `2 ⊗ n` two-block PPT Schur reduction -/

/-- Local block `R_{uv} = (⟨u| ⊗ I) ρ (|v⟩ ⊗ I) : Matrix n n ℂ` associated to `u, v : m → ℂ`. -/
def offDiagBlock {m n : Type*} [Fintype m]
    (ρ : Matrix (m × n) (m × n) ℂ) (u v : m → ℂ) : Matrix n n ℂ :=
  fun j₁ j₂ => ∑ i₁ : m, ∑ i₂ : m, star (u i₁) * v i₂ * ρ (i₁, j₁) (i₂, j₂)

theorem offDiagBlock_conjTranspose {m n : Type*} [Fintype m]
    {ρ : Matrix (m × n) (m × n) ℂ} (hHerm : ρ.IsHermitian) (u v : m → ℂ) :
    (offDiagBlock ρ u v)ᴴ = offDiagBlock ρ v u := by
  ext j₁ j₂
  simp only [offDiagBlock, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
  have hij : star (ρ (i₂, j₂) (i₁, j₁)) = ρ (i₁, j₁) (i₂, j₂) :=
    congrFun (congrFun hHerm (i₁, j₁)) (i₂, j₂)
  rw [hij]
  ring

/-- If a PPT operator `ρ` annihilates a product vector `u ⊗ w`, then `ρ^{T_B}` annihilates
`u ⊗ star w` (and `ρ^{T_A}` annihilates `star u ⊗ w`). -/
theorem partialTransposeB_mulVec_conj_product_zero {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hPPT : IsPPT ρ) (u : m → ℂ) (w : n → ℂ)
    (hker : ρ.mulVec (vecTensor u w) = 0) :
    (partialTransposeB ρ).mulVec (vecTensor u (star w)) = 0 := by
  rw [← posSemidef_dotProduct_mulVec_eq_zero_iff hPPT.2]
  have hquad :
      star (vecTensor u (star w)) ⬝ᵥ (partialTransposeB ρ).mulVec (vecTensor u (star w)) =
        star (vecTensor u w) ⬝ᵥ ρ.mulVec (vecTensor u w) := by
    simp only [dotProduct, Matrix.mulVec, partialTransposeB, vecTensor, Pi.star_apply, star_mul',
      star_star]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    calc
      (∑ j₁ : n, (star (u i₁) * w j₁) *
          ∑ q : m × n, ρ (i₁, q.2) (q.1, j₁) * (u q.1 * star (w q.2)))
          = ∑ j₁ : n, ∑ i₂ : m, ∑ j₂ : n,
              (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
      _ = ∑ j₂ : n, ∑ i₂ : m, ∑ j₁ : n,
            (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) := by
            calc
              (∑ j₁ : n, ∑ i₂ : m, ∑ j₂ : n,
                  (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)))
                  = ∑ j₁ : n, ∑ j₂ : n, ∑ i₂ : m,
                      (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) := by
                    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
              _ = ∑ j₂ : n, ∑ j₁ : n, ∑ i₂ : m,
                    (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) :=
                    Finset.sum_comm
              _ = ∑ j₂ : n, ∑ i₂ : m, ∑ j₁ : n,
                    (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) := by
                    refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_comm
      _ = ∑ j₂ : n, (star (u i₁) * star (w j₂)) *
            ∑ q : m × n, ρ (i₁, j₂) q * (u q.1 * w q.2) := by
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₂ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
  rw [hquad, hker, dotProduct_zero]

/-- **Product-Kernel Common-Annihilation Lemma** (Lee `arXiv:2612.11228v2`, Section IV, Case 2):
if `u ⊗ w ∈ ker ρ` for a PPT state `ρ`, then for every `v : m → ℂ` (even without `v ⊥ u`), both
off-diagonal blocks `R_{vu}` and `R_{uv}` annihilate `w` (`(offDiagBlock ρ v u).mulVec w = 0` and
`(offDiagBlock ρ u v).mulVec w = 0`). -/
theorem offDiagBlock_common_kernel_of_product_kernel {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hPPT : IsPPT ρ) (u v : m → ℂ) (w : n → ℂ)
    (hker : ρ.mulVec (vecTensor u w) = 0) :
    (offDiagBlock ρ v u).mulVec w = 0 ∧ (offDiagBlock ρ u v).mulVec w = 0 := by
  constructor
  · ext j₁
    have h1 : ((offDiagBlock ρ v u).mulVec w) j₁ =
        ∑ i₁ : m, star (v i₁) * (ρ.mulVec (vecTensor u w)) (i₁, j₁) := by
      simp only [Matrix.mulVec, dotProduct, offDiagBlock, vecTensor]
      calc
        (∑ j₂ : n, (∑ i₁ : m, ∑ i₂ : m, star (v i₁) * u i₂ * ρ (i₁, j₁) (i₂, j₂)) * w j₂)
            = ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m, star (v i₁) * (ρ (i₁, j₁) (i₂, j₂) * (u i₂ * w j₂)) := by
              refine Finset.sum_congr rfl fun j₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₂ _ => by ring
        _ = ∑ i₁ : m, star (v i₁) * ∑ q : m × n, ρ (i₁, j₁) q * (u q.1 * w q.2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun j₂ _ => (Finset.mul_sum _ _ _).symm
    rw [h1, hker]
    simp
  · have hkerA : (partialTransposeA ρ).mulVec (vecTensor (star u) w) = 0 := by
      have hB := partialTransposeB_mulVec_conj_product_zero hPPT u w hker
      ext ⟨i₁, j₁⟩
      have hconj := congrArg star (congrFun hB (i₁, j₁))
      simp only [Pi.zero_apply, star_zero, Matrix.mulVec, dotProduct, partialTransposeB,
        vecTensor, star_sum, star_mul'] at hconj
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, partialTransposeA, vecTensor,
        Pi.star_apply]
      rw [← hconj]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hHerm : star (ρ (i₁, q.2) (q.1, j₁)) = ρ (q.1, j₁) (i₁, q.2) :=
        congrFun (congrFun hPPT.1.1 (q.1, j₁)) (i₁, q.2)
      have hww : star (star w q.2) = w q.2 := star_star (w q.2)
      rw [hHerm, hww]
    ext j₁
    have h2 : ((offDiagBlock ρ u v).mulVec w) j₁ =
        ∑ i₂ : m, v i₂ * ((partialTransposeA ρ).mulVec (vecTensor (star u) w)) (i₂, j₁) := by
      simp only [Matrix.mulVec, dotProduct, offDiagBlock, partialTransposeA, vecTensor,
        Pi.star_apply]
      calc
        (∑ j₂ : n, (∑ i₁ : m, ∑ i₂ : m, star (u i₁) * v i₂ * ρ (i₁, j₁) (i₂, j₂)) * w j₂)
            = ∑ j₂ : n, ∑ i₂ : m, ∑ i₁ : m, v i₂ * (ρ (i₁, j₁) (i₂, j₂) * (star (u i₁) * w j₂)) := by
              refine Finset.sum_congr rfl fun j₂ _ => ?_
              rw [Finset.sum_mul, Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => by ring
        _ = ∑ i₂ : m, v i₂ * ∑ q : m × n, ρ (q.1, j₁) (i₂, q.2) * (star (u q.1) * w q.2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun j₂ _ => (Finset.mul_sum _ _ _).symm
    rw [h2, hkerA]
    simp

/-- Rank-one Schur subtraction term along vector `e` (`0` if `⟨e, M e⟩ = 0`, and
`⟨e, M e⟩⁻¹ |M e⟩⟨M e|` otherwise). -/
noncomputable def schurTerm {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (e : α → ℂ) : Matrix α α ℂ :=
  if star e ⬝ᵥ M.mulVec e = 0 then 0
  else (star e ⬝ᵥ M.mulVec e)⁻¹ • pureProj (M.mulVec e)

theorem schurTerm_eq_of_mulVec_eq {α : Type*} [Fintype α]
    {M₁ M₂ : Matrix α α ℂ} {e : α → ℂ} (h : M₁.mulVec e = M₂.mulVec e) :
    schurTerm M₁ e = schurTerm M₂ e := by
  unfold schurTerm
  rw [h]

theorem posSemidef_sub_schurTerm {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (e : α → ℂ) :
    (M - schurTerm M e).PosSemidef ∧ (M - schurTerm M e).mulVec e = 0 := by
  unfold schurTerm
  by_cases he : star e ⬝ᵥ M.mulVec e = 0
  · simp only [he, ↓reduceIte, sub_zero]
    exact ⟨hM, (posSemidef_dotProduct_mulVec_eq_zero_iff hM e).mp he⟩
  · simp only [he, ↓reduceIte]
    exact ⟨posSemidef_sub_schur_rankOne hM e he, sub_schur_rankOne_mulVec_self hM.1 e he⟩

/-- **Lee's `2 ⊗ n` Two-Block PPT Schur Reduction** (`arXiv:2612.11228v2`, Lemma 3):
let `H` be a `Fin 2 × n` PPT operator whose off-diagonal block `R_{0,1}` and its adjoint `R_{1,0}`
both annihilate `w : n → ℂ`. Then subtracting the two separable rank-at-most-one product operators
`schurTerm H (|0⟩ ⊗ w)` and `schurTerm H (|1⟩ ⊗ w)` yields a PPT operator `K` annihilating both
`|0⟩ ⊗ w` and `|1⟩ ⊗ w` (hence supported on `ℂ² ⊗ wᗮ`, reducing `2 ⊗ 4` separability directly to
`2 ⊗ 3` PPT separability). -/
theorem twoByN_ppt_schur_reduction {n : Type*} [Fintype n]
    {H : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hH : IsPPT H) (w : n → ℂ)
    (h01 : (offDiagBlock H (Pi.single 0 1) (Pi.single 1 1)).mulVec w = 0)
    (h10 : (offDiagBlock H (Pi.single 1 1) (Pi.single 0 1)).mulVec w = 0) :
    let e₀ := vecTensor (Pi.single (0 : Fin 2) (1 : ℂ)) w
    let e₁ := vecTensor (Pi.single (1 : Fin 2) (1 : ℂ)) w
    let D := schurTerm H e₀ + schurTerm H e₁
    IsSeparable D ∧ IsPPT (H - D) ∧ (H - D).mulVec e₀ = 0 ∧ (H - D).mulVec e₁ = 0 := by
  classical
  intro e₀ e₁ D
  let d₀ : n → ℂ := fun j => (H.mulVec e₀) (0, j)
  let d₁ : n → ℂ := fun j => (H.mulVec e₁) (1, j)
  have hHe₀ : H.mulVec e₀ = vecTensor (Pi.single 0 1) d₀ := by
    ext ⟨b, j⟩
    fin_cases b
    · change (H.mulVec e₀) (0, j) = vecTensor (Pi.single 0 1) d₀ (0, j)
      simp [vecTensor, d₀]
    · change (H.mulVec e₀) (1, j) = vecTensor (Pi.single 0 1) d₀ (1, j)
      have hrow : (H.mulVec e₀) (1, j) =
          ((offDiagBlock H (Pi.single 1 1) (Pi.single 0 1)).mulVec w) j := by
        simp only [Matrix.mulVec, dotProduct, offDiagBlock, e₀, vecTensor]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 2)]
        · refine Finset.sum_congr rfl fun j₂ _ => ?_
          dsimp only
          congr 1
          · rw [Finset.sum_eq_single (1 : Fin 2)]
            · rw [Finset.sum_eq_single (0 : Fin 2)]
              · simp
              · intro a _ ha; simp [Pi.single_eq_of_ne ha]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp
        · intro a _ ha
          refine Finset.sum_eq_zero fun j₂ _ => ?_
          simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrow, h10]
      simp [vecTensor]
  have hHe₁ : H.mulVec e₁ = vecTensor (Pi.single 1 1) d₁ := by
    ext ⟨b, j⟩
    fin_cases b
    · change (H.mulVec e₁) (0, j) = vecTensor (Pi.single 1 1) d₁ (0, j)
      have hrow : (H.mulVec e₁) (0, j) =
          ((offDiagBlock H (Pi.single 0 1) (Pi.single 1 1)).mulVec w) j := by
        simp only [Matrix.mulVec, dotProduct, offDiagBlock, e₁, vecTensor]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Fin 2)]
        · refine Finset.sum_congr rfl fun j₂ _ => ?_
          dsimp only
          congr 1
          · rw [Finset.sum_eq_single (0 : Fin 2)]
            · rw [Finset.sum_eq_single (1 : Fin 2)]
              · simp
              · intro a _ ha; simp [Pi.single_eq_of_ne ha]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp
        · intro a _ ha
          refine Finset.sum_eq_zero fun j₂ _ => ?_
          simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrow, h01]
      simp [vecTensor]
    · change (H.mulVec e₁) (1, j) = vecTensor (Pi.single 1 1) d₁ (1, j)
      simp [vecTensor, d₁]
  have hPA : (partialTransposeA H).PosSemidef := ((isPPT_iff_partialTransposeA H).mp hH).2
  have hPAe₀ : (partialTransposeA H).mulVec e₀ = H.mulVec e₀ := by
    ext ⟨b, j⟩
    fin_cases b
    · change ((partialTransposeA H).mulVec e₀) (0, j) = (H.mulVec e₀) (0, j)
      simp only [Matrix.mulVec, dotProduct, partialTransposeA, e₀, vecTensor]
      refine Finset.sum_congr rfl fun ⟨a, y⟩ _ => by fin_cases a <;> simp
    · change ((partialTransposeA H).mulVec e₀) (1, j) = (H.mulVec e₀) (1, j)
      rw [hHe₀]
      have hRHS : vecTensor (Pi.single (0 : Fin 2) (1 : ℂ)) d₀ (1, j) = 0 := by
        simp [vecTensor]
      rw [hRHS]
      simp only [Matrix.mulVec, dotProduct, partialTransposeA, e₀, vecTensor]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 2)]
      · dsimp only
        simp only [Pi.single_eq_same]
        have hrow : (∑ j₂ : n, H (0, j) (1, j₂) * (1 * w j₂)) =
            ((offDiagBlock H (Pi.single 0 1) (Pi.single 1 1)).mulVec w) j := by
          simp only [Matrix.mulVec, dotProduct, offDiagBlock]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.sum_eq_single (0 : Fin 2)]
          · rw [Finset.sum_eq_single (1 : Fin 2)]
            · simp
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; simp [Pi.single_eq_of_ne ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrow, h01, Pi.zero_apply]
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne ha]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hPAe₁ : (partialTransposeA H).mulVec e₁ = H.mulVec e₁ := by
    ext ⟨b, j⟩
    fin_cases b
    · change ((partialTransposeA H).mulVec e₁) (0, j) = (H.mulVec e₁) (0, j)
      rw [hHe₁]
      have hRHS : vecTensor (Pi.single (1 : Fin 2) (1 : ℂ)) d₁ (0, j) = 0 := by
        simp [vecTensor]
      rw [hRHS]
      simp only [Matrix.mulVec, dotProduct, partialTransposeA, e₁, vecTensor]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Fin 2)]
      · dsimp only
        simp only [Pi.single_eq_same]
        have hrow : (∑ j₂ : n, H (1, j) (0, j₂) * (1 * w j₂)) =
            ((offDiagBlock H (Pi.single 1 1) (Pi.single 0 1)).mulVec w) j := by
          simp only [Matrix.mulVec, dotProduct, offDiagBlock]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.sum_eq_single (1 : Fin 2)]
          · rw [Finset.sum_eq_single (0 : Fin 2)]
            · simp
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; simp [Pi.single_eq_of_ne ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrow, h10, Pi.zero_apply]
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · change ((partialTransposeA H).mulVec e₁) (1, j) = (H.mulVec e₁) (1, j)
      simp only [Matrix.mulVec, dotProduct, partialTransposeA, e₁, vecTensor]
      refine Finset.sum_congr rfl fun ⟨a, y⟩ _ => by fin_cases a <;> simp
  -- Orthogonality between `H e₀` and `e₁`:
  have horth : star (H.mulVec e₀) ⬝ᵥ e₁ = 0 := by
    rw [hHe₀, star_vecTensor_dotProduct_vecTensor]
    have h01_orth : star (Pi.single (0 : Fin 2) (1 : ℂ)) ⬝ᵥ Pi.single (1 : Fin 2) (1 : ℂ) = 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [h01_orth, zero_mul]
  have hS0_e1 : (schurTerm H e₀).mulVec e₁ = 0 := by
    unfold schurTerm
    by_cases h : star e₀ ⬝ᵥ H.mulVec e₀ = 0
    · simp [h]
    · simp [h, Matrix.smul_mulVec, pureProj_mulVec, horth]
  have horth' : star (H.mulVec e₁) ⬝ᵥ e₀ = 0 := by
    rw [hHe₁, star_vecTensor_dotProduct_vecTensor]
    have h10_orth : star (Pi.single (1 : Fin 2) (1 : ℂ)) ⬝ᵥ Pi.single (0 : Fin 2) (1 : ℂ) = 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [h10_orth, zero_mul]
  have hS1_e0 : (schurTerm H e₁).mulVec e₀ = 0 := by
    unfold schurTerm
    by_cases h : star e₁ ⬝ᵥ H.mulVec e₁ = 0
    · simp [h]
    · simp [h, Matrix.smul_mulVec, pureProj_mulVec, horth']
  -- Separability of `schurTerm H e₀` and `schurTerm H e₁`:
  have hSep0 : IsSeparable (schurTerm H e₀) := by
    unfold IsSeparable schurTerm
    by_cases h : star e₀ ⬝ᵥ H.mulVec e₀ = 0
    · simp [h]; exact inSchmidtCone_zero 1
    · simp only [h, ↓reduceIte]
      have ha_nn : 0 ≤ star e₀ ⬝ᵥ H.mulVec e₀ := hH.1.dotProduct_mulVec_nonneg e₀
      have ha_im : (star e₀ ⬝ᵥ H.mulVec e₀).im = 0 := (Complex.nonneg_iff.mp ha_nn).2.symm
      have ha_re : 0 ≤ (star e₀ ⬝ᵥ H.mulVec e₀).re := (Complex.nonneg_iff.mp ha_nn).1
      have ha_eq : (star e₀ ⬝ᵥ H.mulVec e₀)⁻¹ =
          ((((star e₀ ⬝ᵥ H.mulVec e₀).re)⁻¹ : ℝ) : ℂ) := by
        have h1 : star e₀ ⬝ᵥ H.mulVec e₀ = ((star e₀ ⬝ᵥ H.mulVec e₀).re : ℂ) :=
          Complex.ext rfl (by simpa using ha_im)
        rw [h1]; norm_cast
      rw [ha_eq]
      have hpure : InSchmidtCone 1 (pureProj (H.mulVec e₀)) := by
        rw [hHe₀]
        exact inSchmidtCone_pureProj (hasSchmidtRankAtMost_vecTensor _ _)
      exact inSchmidtCone_smul_of_nonneg (inv_nonneg.mpr ha_re) hpure
  have hSep1 : IsSeparable (schurTerm H e₁) := by
    unfold IsSeparable schurTerm
    by_cases h : star e₁ ⬝ᵥ H.mulVec e₁ = 0
    · simp [h]; exact inSchmidtCone_zero 1
    · simp only [h, ↓reduceIte]
      have ha_nn : 0 ≤ star e₁ ⬝ᵥ H.mulVec e₁ := hH.1.dotProduct_mulVec_nonneg e₁
      have ha_im : (star e₁ ⬝ᵥ H.mulVec e₁).im = 0 := (Complex.nonneg_iff.mp ha_nn).2.symm
      have ha_re : 0 ≤ (star e₁ ⬝ᵥ H.mulVec e₁).re := (Complex.nonneg_iff.mp ha_nn).1
      have ha_eq : (star e₁ ⬝ᵥ H.mulVec e₁)⁻¹ =
          ((((star e₁ ⬝ᵥ H.mulVec e₁).re)⁻¹ : ℝ) : ℂ) := by
        have h1 : star e₁ ⬝ᵥ H.mulVec e₁ = ((star e₁ ⬝ᵥ H.mulVec e₁).re : ℂ) :=
          Complex.ext rfl (by simpa using ha_im)
        rw [h1]; norm_cast
      rw [ha_eq]
      have hpure : InSchmidtCone 1 (pureProj (H.mulVec e₁)) := by
        rw [hHe₁]
        exact inSchmidtCone_pureProj (hasSchmidtRankAtMost_vecTensor _ _)
      exact inSchmidtCone_smul_of_nonneg (inv_nonneg.mpr ha_re) hpure
  -- Sequential Schur subtraction on `H` and `partialTransposeA H`:
  have hH1 := posSemidef_sub_schurTerm hH.1 e₀
  have hH1_e1 : (H - schurTerm H e₀).mulVec e₁ = H.mulVec e₁ := by
    rw [Matrix.sub_mulVec, hS0_e1, sub_zero]
  have hS1_eq : schurTerm (H - schurTerm H e₀) e₁ = schurTerm H e₁ :=
    schurTerm_eq_of_mulVec_eq hH1_e1
  have hH2 := posSemidef_sub_schurTerm hH1.1 e₁
  rw [hS1_eq, sub_sub] at hH2
  have hPTAS0_self : partialTransposeA (schurTerm H e₀) = schurTerm H e₀ := by
    unfold schurTerm
    split_ifs with h
    · ext p q; rfl
    · rw [hHe₀]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [partialTransposeA, Matrix.smul_apply, pureProj_apply, vecTensor_apply]
      fin_cases a₁ <;> fin_cases a₂ <;> simp
  have hPTAS1_self : partialTransposeA (schurTerm H e₁) = schurTerm H e₁ := by
    unfold schurTerm
    split_ifs with h
    · ext p q; rfl
    · rw [hHe₁]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [partialTransposeA, Matrix.smul_apply, pureProj_apply, vecTensor_apply]
      fin_cases a₁ <;> fin_cases a₂ <;> simp
  have hPTA_S0 : partialTransposeA (schurTerm H e₀) = schurTerm (partialTransposeA H) e₀ := by
    rw [hPTAS0_self]
    exact (schurTerm_eq_of_mulVec_eq hPAe₀).symm
  have hPTA_S1 : partialTransposeA (schurTerm H e₁) = schurTerm (partialTransposeA H) e₁ := by
    rw [hPTAS1_self]
    exact (schurTerm_eq_of_mulVec_eq hPAe₁).symm
  have hPA1 := posSemidef_sub_schurTerm hPA e₀
  have hPA1_e1 : (partialTransposeA H - schurTerm (partialTransposeA H) e₀).mulVec e₁ =
      (partialTransposeA H).mulVec e₁ := by
    rw [Matrix.sub_mulVec, ← hPTA_S0, hPTAS0_self, hS0_e1, sub_zero]
  have hPAS1_eq :
      schurTerm (partialTransposeA H - schurTerm (partialTransposeA H) e₀) e₁ =
        schurTerm (partialTransposeA H) e₁ :=
    schurTerm_eq_of_mulVec_eq hPA1_e1
  have hPA2 := posSemidef_sub_schurTerm hPA1.1 e₁
  rw [hPAS1_eq, sub_sub, ← hPTA_S0, ← hPTA_S1] at hPA2
  have hPTAD : partialTransposeA (H - D) =
      partialTransposeA H - (partialTransposeA (schurTerm H e₀) + partialTransposeA (schurTerm H e₁)) := by
    ext p q; simp [partialTransposeA, D, sub_add_eq_sub_sub]
  refine ⟨inSchmidtCone_add hSep0 hSep1, ?_, ?_, hH2.2⟩
  · rw [isPPT_iff_partialTransposeA]
    refine ⟨hH2.1, ?_⟩
    rw [hPTAD]
    exact hPA2.1
  · dsimp [D]
    rw [← sub_sub, Matrix.sub_mulVec, hH1.2, hS1_e0, sub_zero]

end TruthMines.QuquartPPTSchmidtNumber
