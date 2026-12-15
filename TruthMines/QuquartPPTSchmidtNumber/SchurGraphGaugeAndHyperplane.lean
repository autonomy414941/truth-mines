import TruthMines.QuquartPPTSchmidtNumber.KrylovLowRankAndSchurGraph

/-!
# Coupling-Hyperplane `SR ≤ 2` Dilation, Gauge Invariance, and Orthogonal-Eigenspace Couplings

Establishes `5`-D coupling-hyperplane `HasSchmidtRankAtMost 2` dilation, scalar-shift gauge
invariance, and unconditional Woronowicz–Gram `InSchmidtCone 2` settlement of
common-orthogonal-eigenspace couplings across all `3 ⊗ 3` PPT states.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Homogeneous `5`-D hyperplane Schur-graph `HasSchmidtRankAtMost 2` & Question 3.9 bridge -/

private theorem exists_twoFrame_compl_of_ne_zero {u : Fin 3 → ℂ} (hu : u ≠ 0) :
    ∃ (V : Matrix (Fin 3) (Fin 2) ℂ) (q : Fin 3 → ℂ) (c : ℝ),
      0 < c ∧
      Vᴴ * V = 1 ∧
      V * Vᴴ + pureProj q = 1 ∧
      q = (c : ℂ) • u ∧
      ∀ y : Fin 3 → ℂ, star u ⬝ᵥ y = 0 → V.mulVec (Vᴴ.mulVec y) = y := by
  obtain ⟨U_B, nu, hnu_pos, hUB_R, hUB_L, hUB_last, _⟩ :=
    exists_unitary_mulVec_single_last (d := 2) hu
  let E₂₃ : Matrix (Fin 3) (Fin 2) ℂ := embedMatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)
  let V : Matrix (Fin 3) (Fin 2) ℂ := U_B * E₂₃
  let q : Fin 3 → ℂ := U_B.mulVec (Pi.single (Fin.last 2) (1 : ℂ))
  have hV_iso : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul]
    calc
      (E₂₃ᴴ * U_Bᴴ) * (U_B * E₂₃) = E₂₃ᴴ * (U_Bᴴ * U_B) * E₂₃ := by simp only [Matrix.mul_assoc]
      _ = E₂₃ᴴ * E₂₃ := by rw [hUB_L, Matrix.mul_one]
      _ = 1 := conjTranspose_embedMatrix_mul_self Fin.castSuccEmb
  have hE_compl : E₂₃ * E₂₃ᴴ + Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) = 1 := by
    ext a b
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [E₂₃, embedMatrix, Fin.last]
  have hVV_compl : V * Vᴴ + pureProj q = 1 := by
    have hq_proj : U_B * Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) * U_Bᴴ = pureProj q := by
      have hsingle : Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) =
          pureProj (Pi.single (Fin.last 2) (1 : ℂ)) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pureProj_apply, Fin.last]
      rw [hsingle, mul_pureProj_mul_conjTranspose]
    dsimp [V]
    rw [Matrix.conjTranspose_mul, ← hq_proj]
    calc
      U_B * E₂₃ * (E₂₃ᴴ * U_Bᴴ) + U_B * Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) * U_Bᴴ
          = U_B * (E₂₃ * E₂₃ᴴ + Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ)) * U_Bᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hE_compl, Matrix.mul_one, hUB_R]
  refine ⟨V, q, nu⁻¹, inv_pos.mpr hnu_pos, hV_iso, hVV_compl, hUB_last, fun y hy => ?_⟩
  have hqy : star q ⬝ᵥ y = 0 := by
    change star (U_B.mulVec (Pi.single (Fin.last 2) (1 : ℂ))) ⬝ᵥ y = 0
    rw [hUB_last, star_smul, smul_dotProduct, hy, smul_zero]
  have hpy : (pureProj q).mulVec y = 0 := by
    rw [pureProj_mulVec, hqy, zero_smul]
  have hsum_y := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M.mulVec y) hVV_compl
  rw [Matrix.add_mulVec, Matrix.one_mulVec, hpy, add_zero, ← Matrix.mulVec_mulVec] at hsum_y
  exact hsum_y

/-- **Homogeneous Hyperplane Schur-Graph Schmidt-Rank-`≤ 2` Lemma**:
for any `D : Fin d → M_3(ℂ)`, nonzero normal `u ∈ ℂ³ \ {0}`, and `ψ : Fin d × Fin 3 → ℂ`, if every
Alice slice `ψ_i` is orthogonal to `u` (`ψ ∈ ℂ^d ⊗ uᗮ`) and `u` is orthogonal to the coupling
output `∑ i, (D i)ᴴ.mulVec ψ_i`, then `(schurGraphMatrix D).mulVec ψ` lies in `ℂ^{d+1} ⊗ uᗮ` and
therefore has Schmidt rank at most `2`. -/
theorem hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_of_orthog_hyperplane {d : ℕ}
    (D : Fin d → Matrix (Fin 3) (Fin 3) ℂ)
    {u : Fin 3 → ℂ} (hu : u ≠ 0)
    (ψ : Fin d × Fin 3 → ℂ)
    (hslice : ∀ i : Fin d, star u ⬝ᵥ (fun b => ψ (i, b)) = 0)
    (hcoupl : star u ⬝ᵥ (∑ i : Fin d, (D i)ᴴ.mulVec (fun b => ψ (i, b))) = 0) :
    HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec ψ) := by
  obtain ⟨V, _, _, _, _, _, _, hV_proj⟩ := exists_twoFrame_compl_of_ne_zero hu
  let φ : Fin (d + 1) × Fin 3 → ℂ := (schurGraphMatrix D).mulVec ψ
  have hφ_orth : ∀ p : Fin (d + 1), star u ⬝ᵥ (fun c => φ (p, c)) = 0 := by
    intro p
    refine Fin.lastCases ?_ (fun i => ?_) p
    · have hlast : (fun c : Fin 3 => φ (Fin.last d, c)) =
          -(∑ i : Fin d, (D i)ᴴ.mulVec (fun b => ψ (i, b))) := by
        ext c
        simp only [φ, schurGraphMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fin.lastCases_last, Fintype.sum_prod_type, Pi.neg_apply, Finset.sum_apply,
          neg_mul, Finset.sum_neg_distrib]
      rw [hlast, dotProduct_neg, hcoupl, neg_zero]
    · have hcast : (fun c : Fin 3 => φ (i.castSucc, c)) = fun b => ψ (i, b) := by
        ext c
        simp only [φ, schurGraphMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fin.lastCases_castSucc, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h; exact absurd (Finset.mem_univ c) h
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hcast]
      exact hslice i
  let I_A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := 1
  let ξ : Fin (d + 1) × Fin 2 → ℂ := (kroneckerMap I_A Vᴴ).mulVec φ
  have hKV_ξ : (kroneckerMap I_A V).mulVec ξ = φ := by
    have hmul : (kroneckerMap I_A V).mulVec ξ = (kroneckerMap I_A (V * Vᴴ)).mulVec φ := by
      dsimp [ξ]
      rw [Matrix.mulVec_mulVec, kroneckerMap_mul, Matrix.one_mul]
    rw [hmul]
    ext ⟨p, c⟩
    have hrow : ((kroneckerMap I_A (V * Vᴴ)).mulVec φ) (p, c) =
        ((V * Vᴴ).mulVec (fun b => φ (p, b))) c := by
      simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, I_A, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hp'; simp [hp'.symm]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hrow, ← Matrix.mulVec_mulVec, hV_proj (fun b => φ (p, b)) (hφ_orth p)]
  change HasSchmidtRankAtMost 2 φ
  rw [← hKV_ξ]
  exact hasSchmidtRankAtMost_kroneckerMap_mulVec I_A V (hasSchmidtRankAtMost_two_right_fin2 ξ)

/-- **Homogeneous Hyperplane Cone Decomposition Theorem for `schurGraphDilate`**:
if `ρ = ∑ r : Fin t, pureProj (ψ r)` where every summand `ψ r` belongs to `(ℂ^d ⊗ (u r)ᗮ) ∩ (Z (u r))ᗮ`
for some nonzero `u r ∈ ℂ³ \ {0}`, then `schurGraphDilate D ρ` lies in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_schurGraphDilate_of_hyperplane_sum {d t : ℕ}
    (D : Fin d → Matrix (Fin 3) (Fin 3) ℂ)
    {ρ : Matrix (Fin d × Fin 3) (Fin d × Fin 3) ℂ}
    (ψ : Fin t → Fin d × Fin 3 → ℂ)
    (u : Fin t → Fin 3 → ℂ)
    (hu : ∀ r : Fin t, u r ≠ 0)
    (hslice : ∀ (r : Fin t) (i : Fin d), star (u r) ⬝ᵥ (fun b => ψ r (i, b)) = 0)
    (hcoupl : ∀ r : Fin t,
      star (u r) ⬝ᵥ (∑ i : Fin d, (D i)ᴴ.mulVec (fun b => ψ r (i, b))) = 0)
    (hsum : ∑ r : Fin t, pureProj (ψ r) = ρ) :
    InSchmidtCone 2 (schurGraphDilate D ρ) := by
  let G := schurGraphMatrix D
  have hGsum : ∑ r : Fin t, pureProj (G.mulVec (ψ r)) = schurGraphDilate D ρ := by
    unfold schurGraphDilate
    rw [← hsum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => (mul_pureProj_mul_conjTranspose G (ψ r)).symm
  exact ⟨t, fun r => G.mulVec (ψ r),
    fun r => hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_of_orthog_hyperplane D (hu r) (ψ r)
      (hslice r) (hcoupl r),
    hGsum.symm⟩


/-! ### Section 2: Full local `GL_{d+1}(ℂ) × GL_n(ℂ)` gauge equivalence group of `schurGraphDilate` -/

/-- **Scalar-Shift Local Alice Shear Identity for `schurGraphDilate`**:
shifting each coupling block `D_i ↦ D_i + α_i • 1` acts on `schurGraphDilate D ρ` by an explicit
local Alice lower-triangular shear matrix `S_A(α) ⊗ I_n`. -/
theorem schurGraphDilate_add_scalar_eq_localCongruence {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) (α : Fin d → ℂ)
    (ρ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    let S_A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      Matrix.of fun p₁ p₂ =>
        Fin.lastCases
          (Fin.lastCases (1 : ℂ) (fun j => -star (α j)) p₂)
          (fun i => Fin.lastCases (0 : ℂ) (fun j => if i = j then (1 : ℂ) else 0) p₂) p₁
    schurGraphDilate (fun i => D i + α i • (1 : Matrix n n ℂ)) ρ =
      localCongruence S_A (1 : Matrix n n ℂ) (schurGraphDilate D ρ) := by
  intro S_A
  have hGS : schurGraphMatrix (fun i => D i + α i • (1 : Matrix n n ℂ)) =
      kroneckerMap S_A (1 : Matrix n n ℂ) * schurGraphMatrix D := by
    ext ⟨p₁, c₁⟩ ⟨q₁, c₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) p₁
    · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        kroneckerMap_apply, S_A, Matrix.one_apply, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, neg_add_rev]
      have htop : (∑ j : Fin d, ∑ c : n,
          -star (α j) * (if c₁ = c then (1 : ℂ) else 0) *
            (if j = q₁ ∧ c = c₂ then (1 : ℂ) else 0)) =
          -(star (α q₁) * (if c₁ = c₂ then (1 : ℂ) else 0)) := by
        rw [Finset.sum_eq_single q₁]
        · rw [Finset.sum_eq_single c₁]
          · by_cases hcc : c₁ = c₂ <;> simp [hcc]
          · intro c _ hc; simp [hc.symm]
          · intro h; exact absurd (Finset.mem_univ c₁) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun c _ => by simp [hj]
        · intro h; exact absurd (Finset.mem_univ q₁) h
      have hbot : (∑ c : n, (1 : ℂ) * (if c₁ = c then (1 : ℂ) else 0) * -(D q₁)ᴴ c c₂) =
          -(D q₁)ᴴ c₁ c₂ := by
        rw [Finset.sum_eq_single c₁]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      rw [htop, hbot]
    · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        kroneckerMap_apply, S_A, Matrix.one_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single c₁]
        · by_cases hiq : i = q₁ <;> by_cases hcc : c₁ = c₂ <;> simp [hiq, hcc]
        · intro c _ hc; simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun c _ => ?_
        have hij : ¬ (i = j) := Ne.symm hj
        simp [hij]
      · intro h; exact absurd (Finset.mem_univ i) h
  unfold schurGraphDilate localCongruence
  rw [hGS, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **Scalar-Shift Gauge Invariance of `InSchmidtCone k` on `schurGraphDilate`**:
for every scalar tuple `α : Fin d → ℂ`, shifting `D_i ↦ D_i + α_i • 1` preserves `InSchmidtCone k`
on `schurGraphDilate` in both directions. -/
theorem inSchmidtCone_schurGraphDilate_add_scalar_iff {d k : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) (α : Fin d → ℂ)
    (ρ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    InSchmidtCone k (schurGraphDilate (fun i => D i + α i • (1 : Matrix n n ℂ)) ρ) ↔
      InSchmidtCone k (schurGraphDilate D ρ) := by
  constructor
  · intro h
    have hrev : D = fun i => (D i + α i • (1 : Matrix n n ℂ)) + (-α i) • (1 : Matrix n n ℂ) := by
      ext i a b
      simp [Matrix.add_apply, Matrix.smul_apply]
    rw [hrev, schurGraphDilate_add_scalar_eq_localCongruence]
    exact inSchmidtCone_localCongruence _ _ h
  · intro h
    rw [schurGraphDilate_add_scalar_eq_localCongruence]
    exact inSchmidtCone_localCongruence _ _ h

/-! ### Section 3: Complete unconditional Woronowicz–Gram settlement of all scalar-plus-rank-one-functional couplings `D'_i = α_i • 1 + ζ_i w_0ᴴ` across all `3 ⊗ 3` entangled PPT states -/

private theorem exists_orthog_fin2 (ξ : Fin 2 → ℂ) :
    ∃ η : Fin 2 → ℂ, η ≠ 0 ∧ star η ⬝ᵥ ξ = 0 := by
  by_cases h0 : ξ 0 = 0 ∧ ξ 1 = 0
  · refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
    simp [dotProduct, Fin.sum_univ_two, h0.1, h0.2]
  · refine ⟨![-star (ξ 1), star (ξ 0)], ?_, ?_⟩
    · intro h
      apply h0
      have h1 : -star (ξ 1) = 0 := congrFun h 0
      have h2 : star (ξ 0) = 0 := congrFun h 1
      exact ⟨star_eq_zero.mp h2, star_eq_zero.mp (neg_eq_zero.mp h1)⟩
    · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_neg, star_star]
      ring

/-- **Unconditional Woronowicz–Gram Settlement of Orthogonal-Plane Eigenspace Couplings on `3 ⊗ 3`**:
for *every* `3 ⊗ 3` `IsPPT` operator `ρ` (including all entangled UPB and edge PPT states of any
birank) and *every* coupling family `D' : Fin 3 → M_3(ℂ)` acting as scalars `α_i` on a `2`-plane
`w_0ᗮ ⊂ ℂ³` (`w_0 ≠ 0`, i.e., `D'_i = α_i I_3 + ζ_i w_0ᴴ`), `schurGraphDilate D' ρ` lies
unconditionally in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_schurGraphDilate_of_orthog_eigenspace
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    {w₀ : Fin 3 → ℂ} (hw₀ : w₀ ≠ 0)
    (α : Fin 3 → ℂ)
    (heig : ∀ (i : Fin 3) (u : Fin 3 → ℂ), star w₀ ⬝ᵥ u = 0 → (D' i).mulVec u = α i • u)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hPPT : IsPPT ρ) :
    InSchmidtCone 2 (schurGraphDilate D' ρ) := by
  let D₀ : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i => D' i + (-α i) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hD₀_ker : ∀ (i : Fin 3) (u : Fin 3 → ℂ), star w₀ ⬝ᵥ u = 0 → (D₀ i).mulVec u = 0 := by
    intro i u hu
    dsimp [D₀]
    rw [Matrix.add_mulVec, heig i u hu, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul,
      add_neg_cancel]
  suffices h0 : InSchmidtCone 2 (schurGraphDilate D₀ ρ) by
    exact (inSchmidtCone_schurGraphDilate_add_scalar_iff D' (fun i => -α i) ρ).mp h0
  obtain ⟨V, q, c, hc_pos, hV_iso, hVV_compl, hq_eq, _⟩ := exists_twoFrame_compl_of_ne_zero hw₀
  let I₃ : Matrix (Fin 3) (Fin 3) ℂ := 1
  let P_B : Matrix (Fin 3) (Fin 3) ℂ := V * Vᴴ
  -- Compress `ρ` onto `ℂ³ ⊗ range(V) ≅ Fin 3 × Fin 2` and apply unconditional `3 ⊗ 2` Woronowicz!
  let ρ₃₂ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ := localCongruence I₃ Vᴴ ρ
  have hρ₃₂_PPT : IsPPT ρ₃₂ := isPPT_localCongruence I₃ Vᴴ hPPT
  have hρ₃₂_sep : IsSeparable ρ₃₂ := isSeparable_of_isPPT_threeByTwo hρ₃₂_PPT
  rcases hρ₃₂_sep with ⟨t₂, φ₂, hφ₂_SR1, hφ₂_sum⟩
  choose uA wB hφ₂_eq using fun r => (hasSchmidtRankAtMost_one_iff (φ₂ r)).mp (hφ₂_SR1 r)
  let cVec : Fin t₂ → Fin 3 × Fin 3 → ℂ := fun r => vecTensor (uA r) (V.mulVec (wB r))
  have hcVec_sum : ∑ r : Fin t₂, pureProj (cVec r) = localCongruence I₃ P_B ρ := by
    have hproj_eq : localCongruence I₃ P_B ρ = localCongruence I₃ V ρ₃₂ := by
      dsimp [ρ₃₂, P_B, localCongruence]
      have hK1 : kroneckerMap I₃ V * kroneckerMap I₃ Vᴴ = kroneckerMap I₃ (V * Vᴴ) := by
        rw [kroneckerMap_mul, Matrix.mul_one]
      have hK2 : (kroneckerMap I₃ Vᴴ)ᴴ * (kroneckerMap I₃ V)ᴴ = (kroneckerMap I₃ (V * Vᴴ))ᴴ := by
        rw [← Matrix.conjTranspose_mul, hK1]
      calc
        kroneckerMap I₃ (V * Vᴴ) * ρ * (kroneckerMap I₃ (V * Vᴴ))ᴴ
            = (kroneckerMap I₃ V * kroneckerMap I₃ Vᴴ) * ρ *
                ((kroneckerMap I₃ Vᴴ)ᴴ * (kroneckerMap I₃ V)ᴴ) := by rw [hK1, hK2]
        _ = kroneckerMap I₃ V * (kroneckerMap I₃ Vᴴ * ρ * (kroneckerMap I₃ Vᴴ)ᴴ) *
              (kroneckerMap I₃ V)ᴴ := by simp only [Matrix.mul_assoc]
    rw [hproj_eq]
    dsimp [localCongruence]
    rw [hφ₂_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine (Finset.sum_congr rfl fun r _ => ?_).symm
    rw [mul_pureProj_mul_conjTranspose, hφ₂_eq r, kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec]
  -- Lift back to `ρ = ∑ j : Fin N, pureProj (xMix j)` via unitary Gram freedom!
  obtain ⟨t₁, x₁, hx₁_sum⟩ := (posSemidef_iff_exists_sum_pureProj ρ).mp hPPT.1
  let N := t₁ + t₂
  let xPad : Fin N → Fin 3 × Fin 3 → ℂ := Fin.append x₁ (fun _ => 0)
  let cPad : Fin N → Fin 3 × Fin 3 → ℂ := Fin.append (fun _ : Fin t₁ => 0) cVec
  let uAPad : Fin N → Fin 3 → ℂ := Fin.append (fun _ : Fin t₁ => 0) uA
  let wBPad : Fin N → Fin 2 → ℂ := Fin.append (fun _ : Fin t₁ => 0) wB
  have hcPad_eq : ∀ j : Fin N, cPad j = vecTensor (uAPad j) (V.mulVec (wBPad j)) := by
    intro j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
    · ext ⟨a, b⟩
      simp [cPad, uAPad, Fin.append_left, vecTensor_apply]
    · simp [cPad, uAPad, wBPad, cVec, Fin.append_right]
  let yPad : Fin N → Fin 3 × Fin 3 → ℂ := fun j => (kroneckerMap I₃ P_B).mulVec (xPad j)
  have hxPad_sum : ∑ j : Fin N, pureProj (xPad j) = ρ := by
    dsimp [N, xPad]
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, hx₁_sum]
  have hyc_eq : ∑ j : Fin N, pureProj (yPad j) = ∑ j : Fin N, pureProj (cPad j) := by
    have hL : ∑ j : Fin N, pureProj (yPad j) = localCongruence I₃ P_B ρ := by
      unfold localCongruence
      rw [← hxPad_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ =>
        (mul_pureProj_mul_conjTranspose (kroneckerMap I₃ P_B) (xPad j)).symm
    have hR : ∑ j : Fin N, pureProj (cPad j) = localCongruence I₃ P_B ρ := by
      dsimp [N, cPad]
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hcVec_sum]
    rw [hL, hR]
  obtain ⟨U, _, hUL, hUmap⟩ := exists_unitary_of_sum_pureProj_eq yPad cPad hyc_eq
  let xMix : Fin N → Fin 3 × Fin 3 → ℂ := fun r => ∑ j : Fin N, U r j • xPad j
  have hxMix_sum : ∑ r : Fin N, pureProj (xMix r) = ρ := by
    dsimp [xMix]
    rw [sum_pureProj_unitary_mix U hUL xPad, hxPad_sum]
  have hxMix_split : ∀ r : Fin N,
      xMix r = vecTensor (uAPad r) (V.mulVec (wBPad r)) +
        (kroneckerMap I₃ (pureProj q)).mulVec (xMix r) := by
    intro r
    have hP_part : (kroneckerMap I₃ P_B).mulVec (xMix r) = cPad r := by
      dsimp [xMix]
      rw [Matrix.mulVec_sum]
      calc
        (∑ j : Fin N, (kroneckerMap I₃ P_B).mulVec (U r j • xPad j))
            = ∑ j : Fin N, U r j • yPad j :=
              Finset.sum_congr rfl fun j _ => Matrix.mulVec_smul _ _ _
        _ = cPad r := (hUmap r).symm
    rw [← hcPad_eq r, ← hP_part]
    have hK : kroneckerMap I₃ P_B + kroneckerMap I₃ (pureProj q) = 1 := by
      calc
        kroneckerMap I₃ P_B + kroneckerMap I₃ (pureProj q)
            = kroneckerMap I₃ (P_B + pureProj q) := by
              ext a b; simp only [Matrix.add_apply, kroneckerMap_apply]; ring
        _ = kroneckerMap 1 1 := by rw [hVV_compl]
        _ = 1 := kroneckerMap_one
    have hv := congrArg (fun M => M.mulVec (xMix r)) hK
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
    exact hv.symm
  -- Choose `η r ∈ ℂ² \ {0}` orthogonal to `wBPad r`, and `uVec r := V.mulVec (η r) ∈ w₀ᗮ \ {0}`!
  choose η hη_ne hη_orth using fun r : Fin N => exists_orthog_fin2 (wBPad r)
  let uVec : Fin N → Fin 3 → ℂ := fun r => V.mulVec (η r)
  have hVh_q : Vᴴ.mulVec q = 0 := by
    have hqq : star q ⬝ᵥ q = 1 := by
      have htr : (pureProj q).trace = 1 := by
        have ht := congrArg Matrix.trace hVV_compl
        rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin] at ht
        have htrVV : (V * Vᴴ).trace = 2 := by
          rw [Matrix.trace_mul_comm, hV_iso, Matrix.trace_one, Fintype.card_fin]
          norm_num
        linear_combination ht - htrVV
      simpa [Matrix.trace, pureProj_apply, dotProduct, mul_comm] using htr
    have h1 : Vᴴ.mulVec ((V * Vᴴ + pureProj q).mulVec q) = Vᴴ.mulVec ((1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec q) := by
      rw [hVV_compl]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hV_iso, Matrix.one_mulVec, pureProj_mulVec, hqq, one_smul] at h1
    ext idx
    have hi := congrFun h1 idx
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have huVec_ne : ∀ r : Fin N, uVec r ≠ 0 := by
    intro r h0
    apply hη_ne r
    have h1 := congrArg Vᴴ.mulVec h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hV_iso, Matrix.one_mulVec] at h1
    exact h1
  have huVec_w₀ : ∀ r : Fin N, star w₀ ⬝ᵥ uVec r = 0 := by
    intro r
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    have hqu : star q ⬝ᵥ uVec r = 0 := by
      have hadj : star q ⬝ᵥ V.mulVec (η r) = star (Vᴴ.mulVec q) ⬝ᵥ η r := by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      dsimp [uVec]
      rw [hadj, hVh_q, star_zero, zero_dotProduct]
    rw [hq_eq, star_smul, smul_dotProduct, smul_eq_mul] at hqu
    exact star_ne_zero.mpr hc_ne |> (mul_eq_zero.mp hqu).resolve_left
  refine inSchmidtCone_two_schurGraphDilate_of_hyperplane_sum D₀ xMix uVec huVec_ne ?_ ?_ hxMix_sum
  · intro r i
    have hslice_eq : (fun b : Fin 3 => xMix r (i, b)) =
        uAPad r i • V.mulVec (wBPad r) +
          (star q ⬝ᵥ fun b => xMix r (i, b)) • q := by
      ext b
      have hsp := congrFun (hxMix_split r) (i, b)
      rw [Pi.add_apply] at hsp
      have h2 : ((kroneckerMap I₃ (pureProj q)).mulVec (xMix r)) (i, b) =
          ((star q ⬝ᵥ fun b' => xMix r (i, b')) • q) b := by
        simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, I₃, Matrix.one_apply,
          Fintype.sum_prod_type, pureProj_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, Pi.star_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => by ring
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun b' _ => by simp [hi'.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsp, h2]
      simp [vecTensor_apply, Pi.add_apply, Pi.smul_apply]
    rw [hslice_eq, dotProduct_add, dotProduct_smul, dotProduct_smul]
    have hadj_V : ∀ y : Fin 3 → ℂ,
        star (V.mulVec (η r)) ⬝ᵥ y = star (η r) ⬝ᵥ Vᴴ.mulVec y := by
      intro y
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hdot1 : star (uVec r) ⬝ᵥ V.mulVec (wBPad r) = 0 := by
      dsimp [uVec]
      rw [hadj_V, Matrix.mulVec_mulVec, hV_iso, Matrix.one_mulVec, hη_orth r]
    have hdot2 : star (uVec r) ⬝ᵥ q = 0 := by
      dsimp [uVec]
      rw [hadj_V, hVh_q, dotProduct_zero]
    rw [hdot1, hdot2, smul_zero, smul_zero, add_zero]
  · intro r
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hadj : star (uVec r) ⬝ᵥ (D₀ i)ᴴ.mulVec (fun b => xMix r (i, b)) =
        star ((D₀ i).mulVec (uVec r)) ⬝ᵥ (fun b => xMix r (i, b)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hadj, hD₀_ker i (uVec r) (huVec_w₀ r), star_zero, zero_dotProduct]

end TruthMines.QuquartPPTSchmidtNumber
