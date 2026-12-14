import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality
import TruthMines.QuquartPPTSchmidtNumber.ConeSeparation
import TruthMines.QuquartPPTSchmidtNumber.LocalProjection
import TruthMines.QuquartPPTSchmidtNumber.DirectAndMapReductions
import TruthMines.QuquartPPTSchmidtNumber.ChoiPeelOff
import TruthMines.QuquartPPTSchmidtNumber.RankBoundedPeelOff
import TruthMines.QuquartPPTSchmidtNumber.SchurAndCompressionObstructions

/-!
# Co-CP Peel-Off Decomposability, Elimination of the Constant-Rank-`3` Bundle for `E35`, and Multi-Component `(1, 1)`-Compression Obstructions

Advances both the **dual `C_Φ = P + Q^{T_A}` decomposition route** and the **primal multi-component
reducible matrix-net / compression classification route** for **Open Quantum Problems E35**
(`https://openquantumproblems.com/p/E35`, `M_PPT(4, 4)`) and **Yang–Leung–Tang Question 3.9**
(`arXiv:1603.03534`, `M_PPT(3, 4)`):

## Main results
1. **Exact Co-CP Peel-Off Decomposability Equivalence for Canonical Schur Lifts**
   (`coCPPeeledMap`, `choi_peelOff_completelyPositive`,
   `isDecomposableMap_trivialLift_add_choiRankLift_iff`,
   `isDecomposableMap_trivialLift_add_choiIdentityLift_iff`):
   characterizes `IsDecomposableMap (trivialLift Fin.castSuccEmb κ + choiRankLift A D)` (`A ≥ 0`,
   `D_i A⁺ A = D_i`) if and only if there exist positive semidefinite splittings `A₁ + A₂ = A` and
   range-compatible boundary splittings `D₁ i + (F i)ᴴ = D i` (`D₁ i A₁⁺ A₁ = D₁ i`,
   `F i A₂⁺ A₂ = F i`) such that the reduced `d × d` co-CP peeled map `coCPPeeledMap` with Choi
   blocks `C_κ(i, j) + D_i A⁺ D_jᴴ - (D₁ i) A₁⁺ (D₁ j)ᴴ - (F j) A₂⁺ (F i)ᴴ` is decomposable on
   `M_d(ℂ) →ₗ[ℂ] M_n(ℂ)`.
2. **Bipartite Choi-Swap Duality and Complete Elimination of the Constant-Rank-`3` Projective-Bundle
   Branch for `E35` (`4 ⊗ 4`)**
   (`swapChoiMap`, `rankThreeLift_kappa_vanishes_on_last`,
   `isCompletelyPositive_fin3_of_apply_pureProj_mulVec_star_eq_zero`,
   `not_exists_constant_rankThree_schurLift_fin4_of_not_qutritQuquartSN3`,
   `isDecomposableMap_of_isTwoPositive_fin4_all_pure_rankAtMost_three_of_not_qutritQuquartSN3`):
   proves via degree-`6` and degree-`4` determinant polynomial identities on `Φ(pureProj (u, t))`,
   bipartite Choi-swap rank peeling at `|e₃⟩⟨e₃|`, and `Λ²(ℂ³)` cross-product complete positivity
   that if `¬ QutritQuquartPPTSchmidtNumberThree` holds, **every `2`-positive linear map
   `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` whose pure-state outputs all have operator rank at most `3` is
   decomposable**—eliminating the entire `A = rankThreeProj4` branch of `E35`.
3. **Multi-Component `(1, 1)`-Compression Unions, Pairwise Compression Sums, and Bipartite Grid
   Cover / Matching Theorems**
   (`isSeparable_of_isPPT_one_one_compression`,
   `inSchmidtCone_of_isPPT_multi_one_one_compression_union`,
   `inSchmidtCone_two_of_isPPT_two_one_one_compression_sum`,
   `inSchmidtCone_of_isPPT_bipartite_grid_cover`,
   `isSeparable_of_isPPT_grid_matching`,
   `inSchmidtCone_of_isPPT_grid_cover_with_isolated_matching`):
   proves separability of PPT states on single `(1, 1)`-compression spaces, `InSchmidtCone 2` for
   PPT states on the sum of any two `(1, 1)`-compression components (and general multi-component
   unions bounded by left/right normal spans `(k₁, k₂)`), and `InSchmidtCone (max k₁ k₂)` for
   bipartite `(k₁, k₂)`-covered coordinate grids together with arbitrary isolated matching edges.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Exact co-CP peel-off decomposability equivalence for canonical Schur lifts -/

/-- Any trivial domain lift `trivialLift ι ψ` of a completely positive map `ψ` is completely
positive. -/
theorem isCompletelyPositive_trivialLift {m' m n : Type*}
    [Fintype m'] [Fintype m] [Fintype n] [DecidableEq m'] [DecidableEq m] [DecidableEq n]
    (ι : m' ↪ m) {ψ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n n ℂ} (hψ : IsCompletelyPositive ψ) :
    IsCompletelyPositive (trivialLift ι ψ) := by
  intro k
  exact isKPositive_congruenceMap ((embedMatrix ι)ᴴ) (hψ k)

/-- Peeling a completely positive map `Ψ : M_{d+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` at `Fin.last d` expresses `Ψ`
as `trivialLift Fin.castSuccEmb ψ₀ + choiRankLift A D` with `A = Ψ(E_{last, last}) ≥ 0`,
`D i = Ψ(E_{i.castSucc, last})` satisfying `D i * A⁺ * A = D i`, and `IsCompletelyPositive ψ₀`. -/
theorem choi_peelOff_completelyPositive_last {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : IsCompletelyPositive Ψ) :
    let A : Matrix n n ℂ := Ψ (Matrix.single (Fin.last d) (Fin.last d) 1)
    let D : Fin d → Matrix n n ℂ := fun i => Ψ (Matrix.single i.castSucc (Fin.last d) 1)
    let ψ₀ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ :=
      congruenceMap (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))
        (Ψ - choiPeelMap Ψ (Fin.last d))
    A.PosSemidef ∧
      (∀ i : Fin d, D i * psdPseudoInv A * A = D i) ∧
      IsCompletelyPositive ψ₀ ∧
      Ψ = trivialLift Fin.castSuccEmb ψ₀ + choiRankLift A D := by
  intro A D ψ₀
  have hΨ2 : IsKPositive 2 Ψ := hΨ 2
  have hcover : ∀ u : Fin (d + 1), u ≠ Fin.last d →
      u ∈ Set.range (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) := by
    intro u hu
    refine ⟨u.castPred hu, ?_⟩
    simp [Fin.castSucc_castPred]
  have hA_psd : A.PosSemidef := by
    have hChoi := (isCompletelyPositive_iff_choiMatrix_posSemidef Ψ).mp hΨ
    refine posSemidef_of_dotProduct_mulVec_nonneg fun w => ?_
    let ξ : Fin (d + 1) × n → ℂ := fun p => if p.1 = Fin.last d then w p.2 else 0
    have hnn := hChoi.dotProduct_mulVec_nonneg ξ
    have hEq : star ξ ⬝ᵥ (choiMatrix Ψ).mulVec ξ = star w ⬝ᵥ A.mulVec w := by
      change (∑ p : Fin (d + 1) × n, star (ξ p) * ∑ q : Fin (d + 1) × n, choiMatrix Ψ p q * ξ q) =
        ∑ b₁ : n, star (w b₁) * ∑ b₂ : n, A b₁ b₂ * w b₂
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last d)]
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        dsimp only [ξ]
        rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last d)]
        · refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
          rfl
        · intro u₂ _ hu₂
          refine Finset.sum_eq_zero fun b₂ _ => ?_
          rw [ite_eq_right_iff.mpr fun h => absurd h hu₂, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u₁ _ hu₁
        refine Finset.sum_eq_zero fun b₁ _ => ?_
        dsimp only [ξ]
        rw [ite_eq_right_iff.mpr fun h => absurd h hu₁, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hEq] at hnn
  obtain ⟨hDrange, hPeelEq⟩ := choiPeelMap_last_eq_choiRankLift_of_isTwoPositive hΨ2
  have hCP_ψ₀ : IsCompletelyPositive ψ₀ := by
    intro r
    cases r with
    | zero =>
        intro X _
        refine posSemidef_of_dotProduct_mulVec_nonneg fun x => ?_
        have hx : x = 0 := funext fun p => Fin.elim0 p.1
        subst hx
        simp
    | succ r' =>
        cases r' with
        | zero =>
            exact (choi_peelOff_kPositive (le_refl 1) (hΨ 2) (Fin.last d)
              Fin.castSuccEmb hcover).2.2.1
        | succ r'' =>
            have hr : 1 ≤ r'' + 2 := by omega
            exact (choi_peelOff_kPositive hr (hΨ (r'' + 3)) (Fin.last d)
              Fin.castSuccEmb hcover).2.2.1
  have hDecomp := (choi_peelOff_kPositive (le_refl 1) hΨ2 (Fin.last d)
    Fin.castSuccEmb hcover).2.2.2
  refine ⟨hA_psd, hDrange, hCP_ψ₀, ?_⟩
  calc
    Ψ = choiPeelMap Ψ (Fin.last d) + trivialLift Fin.castSuccEmb ψ₀ := hDecomp
    _ = choiRankLift A D + trivialLift Fin.castSuccEmb ψ₀ := by rw [hPeelEq]
    _ = trivialLift Fin.castSuccEmb ψ₀ + choiRankLift A D :=
          add_comm (choiRankLift A D) (trivialLift Fin.castSuccEmb ψ₀)

/-- Reduced `d × d` **co-CP peeled linear map** `M_d(ℂ) →ₗ[ℂ] M_n(ℂ)` obtained after splitting a
canonical Schur boundary lift `choiRankLift A D` into a completely positive boundary part
`choiRankLift A₁ D₁` and a co-completely positive boundary part
`(choiRankLift A₂ F) ∘ T` (`A₁ + A₂ = A`, `D₁ i + (F i)ᴴ = D i`): its `(i, j)` Choi block is
`C_κ(i, j) + D_i A⁺ D_jᴴ - (D₁ i) A₁⁺ (D₁ j)ᴴ - (F j) A₂⁺ (F i)ᴴ` (with the transposed index order
`(j, i)` in the final co-CP subtraction term). -/
noncomputable def coCPPeeledMap {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (A : Matrix n n ℂ) (D : Fin d → Matrix n n ℂ)
    (A₁ A₂ : Matrix n n ℂ) (D₁ F : Fin d → Matrix n n ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ :=
  mapOfChoi (Matrix.of fun q₁ q₂ : Fin d × n =>
    choiMatrix κ q₁ q₂ +
      (D q₁.1 * psdPseudoInv A * (D q₂.1)ᴴ -
        D₁ q₁.1 * psdPseudoInv A₁ * (D₁ q₂.1)ᴴ -
        F q₂.1 * psdPseudoInv A₂ * (F q₁.1)ᴴ) q₁.2 q₂.2)

private theorem choiMatrix_trivialLift_castSucc_apply {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (u₁ u₂ : Fin (d + 1)) (b₁ b₂ : n) :
    choiMatrix (trivialLift Fin.castSuccEmb ψ) (u₁, b₁) (u₂, b₂) =
      Fin.lastCases 0
        (fun i => Fin.lastCases 0 (fun j => choiMatrix ψ (i, b₁) (j, b₂)) u₂) u₁ := by
  rw [choiMatrix_apply, trivialLift, congruenceMap_apply, Matrix.conjTranspose_conjTranspose]
  have hsingle : ∀ (v₁ v₂ : Fin (d + 1)) (a₁ a₂ : Fin d),
      ((embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))ᴴ *
        Matrix.single v₁ v₂ (1 : ℂ) *
        embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))) a₁ a₂ =
      (if a₁.castSucc = v₁ then (1 : ℂ) else 0) *
        (if a₂.castSucc = v₂ then (1 : ℂ) else 0) := by
    intro v₁ v₂ a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedMatrix, Matrix.single_apply]
    rw [Finset.sum_eq_single v₂]
    · rw [Finset.sum_eq_single v₁]
      · simp only [Fin.castSuccEmb_apply]
        by_cases h1 : a₁.castSucc = v₁ <;> by_cases h2 : a₂.castSucc = v₂ <;> simp [h1, h2]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ v₁) h
    · intro y _ hy
      have h0 : (∑ x : Fin (d + 1),
          star (if (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) a₁ = x then (1 : ℂ) else 0) *
            if v₁ = x ∧ v₂ = y then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hy.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ v₂) h
  refine Fin.lastCases ?_ (fun i => ?_) u₁
  · simp only [Fin.lastCases_last]
    have h0 : (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))ᴴ *
        Matrix.single (Fin.last d) u₂ (1 : ℂ) *
        embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) = 0 := by
      ext a₁ a₂; rw [hsingle]; simp [Fin.castSucc_ne_last a₁]
    rw [h0, map_zero, Matrix.zero_apply]
  · refine Fin.lastCases ?_ (fun j => ?_) u₂
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      have h0 : (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))ᴴ *
          Matrix.single i.castSucc (Fin.last d) (1 : ℂ) *
          embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) = 0 := by
        ext a₁ a₂; rw [hsingle]; simp [Fin.castSucc_ne_last a₂]
      rw [h0, map_zero, Matrix.zero_apply]
    · simp only [Fin.lastCases_castSucc]
      have h1 : (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))ᴴ *
          Matrix.single i.castSucc j.castSucc (1 : ℂ) *
          embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) =
          Matrix.single i j (1 : ℂ) := by
        ext a₁ a₂
        rw [hsingle, Matrix.single_apply]
        by_cases h1 : a₁ = i <;> by_cases h2 : a₂ = j
        · subst h1; subst h2; simp
        · subst h1
          have hne : a₂.castSucc ≠ j.castSucc := fun h => h2 (Fin.castSucc_inj.mp h)
          simp [Ne.symm h2, hne]
        · have hne : a₁.castSucc ≠ i.castSucc := fun h => h1 (Fin.castSucc_inj.mp h)
          simp [Ne.symm h1, hne]
        · have hne : a₁.castSucc ≠ i.castSucc := fun h => h1 (Fin.castSucc_inj.mp h)
          simp [Ne.symm h1, hne]
      rw [h1, choiMatrix_apply]

/-- **Exact Co-CP Peel-Off Decomposability Equivalence for Canonical Schur Lifts**:
for any linear map `κ : M_d(ℂ) →ₗ[ℂ] M_n(ℂ)`, corner block `A : M_n(ℂ)`, and coupling blocks
`D : Fin d → M_n(ℂ)`, the lifted map
`trivialLift Fin.castSuccEmb κ + choiRankLift A D : M_{d+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` is decomposable
(`C_Φ = P + Q^{T_A}`) if and only if there exist positive semidefinite blocks `A₁, A₂ : M_n(ℂ)` with
`A₁ + A₂ = A` and boundary blocks `D₁, F : Fin d → M_n(ℂ)` satisfying `D₁ i * A₁⁺ * A₁ = D₁ i`,
`F i * A₂⁺ * A₂ = F i`, and `D₁ i + (F i)ᴴ = D i` such that the reduced `d × d` co-CP peeled map
`coCPPeeledMap κ A D A₁ A₂ D₁ F` is decomposable on `M_d(ℂ) →ₗ[ℂ] M_n(ℂ)`. -/
theorem isDecomposableMap_trivialLift_add_choiRankLift_iff {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (A : Matrix n n ℂ) (D : Fin d → Matrix n n ℂ) :
    IsDecomposableMap (trivialLift Fin.castSuccEmb κ + choiRankLift A D) ↔
      ∃ (A₁ A₂ : Matrix n n ℂ) (D₁ F : Fin d → Matrix n n ℂ),
        A₁.PosSemidef ∧ A₂.PosSemidef ∧ A₁ + A₂ = A ∧
        (∀ i : Fin d, D₁ i * psdPseudoInv A₁ * A₁ = D₁ i) ∧
        (∀ i : Fin d, F i * psdPseudoInv A₂ * A₂ = F i) ∧
        (∀ i : Fin d, D₁ i + (F i)ᴴ = D i) ∧
        IsDecomposableMap (coCPPeeledMap κ A D A₁ A₂ D₁ F) := by
  constructor
  · rintro ⟨Ψ₁, Ψ₂, hCP₁, hCP₂, hEq⟩
    obtain ⟨hA₁, hD₁_range, hCP_ψ₁, hΨ₁_eq⟩ := choi_peelOff_completelyPositive_last hCP₁
    obtain ⟨hA₂, hF_range, hCP_ψ₂, hΨ₂_eq⟩ := choi_peelOff_completelyPositive_last hCP₂
    let A₁ : Matrix n n ℂ := Ψ₁ (Matrix.single (Fin.last d) (Fin.last d) 1)
    let D₁ : Fin d → Matrix n n ℂ := fun i => Ψ₁ (Matrix.single i.castSucc (Fin.last d) 1)
    let ψ₁ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ :=
      congruenceMap (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))
        (Ψ₁ - choiPeelMap Ψ₁ (Fin.last d))
    let A₂ : Matrix n n ℂ := Ψ₂ (Matrix.single (Fin.last d) (Fin.last d) 1)
    let F : Fin d → Matrix n n ℂ := fun i => Ψ₂ (Matrix.single i.castSucc (Fin.last d) 1)
    let ψ₂ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ :=
      congruenceMap (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))
        (Ψ₂ - choiPeelMap Ψ₂ (Fin.last d))
    have hChoiEq : choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift A D) =
        choiMatrix Ψ₁ + partialTransposeA (choiMatrix Ψ₂) := by
      rw [hEq, choiMatrix_add, choiMatrix_comp_transpose]
    have hA_sum : A₁ + A₂ = A := by
      ext b₁ b₂
      have h := congrFun (congrFun hChoiEq (Fin.last d, b₁)) (Fin.last d, b₂)
      rw [choiMatrix_add, Matrix.add_apply, choiMatrix_trivialLift_castSucc_apply,
        choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply] at h
      simp only [Fin.lastCases_last, zero_add] at h
      exact h.symm
    have hDF_sum : ∀ i : Fin d, D₁ i + (F i)ᴴ = D i := by
      intro i
      have hF_st : (F i)ᴴ = Ψ₂ (Matrix.single (Fin.last d) i.castSucc 1) :=
        apply_single_conjTranspose_of_isKPositive (le_refl 1) (hCP₂ 1) i.castSucc (Fin.last d)
      ext b₁ b₂
      have h := congrFun (congrFun hChoiEq (i.castSucc, b₁)) (Fin.last d, b₂)
      rw [choiMatrix_add, Matrix.add_apply, choiMatrix_trivialLift_castSucc_apply,
        choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply] at h
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_add] at h
      change D₁ i b₁ b₂ + (F i)ᴴ b₁ b₂ = D i b₁ b₂
      rw [hF_st]
      exact h.symm
    refine ⟨A₁, A₂, D₁, F, hA₁, hA₂, hA_sum, hD₁_range, hF_range, hDF_sum, ?_⟩
    refine ⟨ψ₁, ψ₂, hCP_ψ₁, hCP_ψ₂, ?_⟩
    apply_fun choiMatrix using fun M₁ M₂ h => by
      rw [← mapOfChoi_choiMatrix M₁, ← mapOfChoi_choiMatrix M₂, h]
    ext ⟨i, b₁⟩ ⟨j, b₂⟩
    have h := congrFun (congrFun hChoiEq (i.castSucc, b₁)) (j.castSucc, b₂)
    rw [hΨ₁_eq, hΨ₂_eq] at h
    rw [choiMatrix_add, Matrix.add_apply, choiMatrix_trivialLift_castSucc_apply,
      choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply,
      Matrix.add_apply, choiMatrix_add, Matrix.add_apply,
      choiMatrix_trivialLift_castSucc_apply, choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply,
      partialTransposeA, choiMatrix_add, Matrix.add_apply,
      choiMatrix_trivialLift_castSucc_apply, choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply] at h
    simp only [Fin.lastCases_castSucc] at h
    rw [coCPPeeledMap, choiMatrix_mapOfChoi, Matrix.of_apply,
      choiMatrix_add, choiMatrix_comp_transpose, Matrix.add_apply, partialTransposeA,
      Matrix.sub_apply, Matrix.sub_apply]
    change choiMatrix κ (i, b₁) (j, b₂) +
        ((D i * psdPseudoInv A * (D j)ᴴ) b₁ b₂ -
          (D₁ i * psdPseudoInv A₁ * (D₁ j)ᴴ) b₁ b₂ -
          (F j * psdPseudoInv A₂ * (F i)ᴴ) b₁ b₂) =
      choiMatrix ψ₁ (i, b₁) (j, b₂) + choiMatrix ψ₂ (j, b₁) (i, b₂)
    dsimp only [A₁, D₁, ψ₁, A₂, F, ψ₂]
    linear_combination h
  · rintro ⟨A₁, A₂, D₁, F, hA₁, hA₂, hA_sum, hD₁_range, hF_range, hDF_sum,
      ⟨ψ₁, ψ₂, hCP_ψ₁, hCP_ψ₂, hPeeledEq⟩⟩
    let Ψ₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ :=
      trivialLift Fin.castSuccEmb ψ₁ + choiRankLift A₁ D₁
    let Ψ₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ :=
      trivialLift Fin.castSuccEmb ψ₂ + choiRankLift A₂ F
    have hCP₁ : IsCompletelyPositive Ψ₁ := by
      have h1 := (isCompletelyPositive_iff_choiMatrix_posSemidef (trivialLift Fin.castSuccEmb ψ₁)).mp
        (isCompletelyPositive_trivialLift Fin.castSuccEmb hCP_ψ₁)
      have h2 := (isCompletelyPositive_iff_choiMatrix_posSemidef (choiRankLift A₁ D₁)).mp
        (isCompletelyPositive_choiRankLift hA₁ hD₁_range)
      exact (isCompletelyPositive_iff_choiMatrix_posSemidef Ψ₁).mpr (by
        dsimp [Ψ₁]; rw [choiMatrix_add]; exact h1.add h2)
    have hCP₂ : IsCompletelyPositive Ψ₂ := by
      have h1 := (isCompletelyPositive_iff_choiMatrix_posSemidef (trivialLift Fin.castSuccEmb ψ₂)).mp
        (isCompletelyPositive_trivialLift Fin.castSuccEmb hCP_ψ₂)
      have h2 := (isCompletelyPositive_iff_choiMatrix_posSemidef (choiRankLift A₂ F)).mp
        (isCompletelyPositive_choiRankLift hA₂ hF_range)
      exact (isCompletelyPositive_iff_choiMatrix_posSemidef Ψ₂).mpr (by
        dsimp [Ψ₂]; rw [choiMatrix_add]; exact h1.add h2)
    refine ⟨Ψ₁, Ψ₂, hCP₁, hCP₂, ?_⟩
    apply_fun choiMatrix using fun M₁ M₂ h => by
      rw [← mapOfChoi_choiMatrix M₁, ← mapOfChoi_choiMatrix M₂, h]
    ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
    have hLHS : choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift A D) (u₁, b₁) (u₂, b₂) =
        choiMatrix (trivialLift Fin.castSuccEmb κ) (u₁, b₁) (u₂, b₂) +
          choiMatrix (choiRankLift A D) (u₁, b₁) (u₂, b₂) := by
      rw [choiMatrix_add]; rfl
    have hRHS : choiMatrix (Ψ₁ + Ψ₂.comp (transposeLinearMap (Fin (d + 1)))) (u₁, b₁) (u₂, b₂) =
        choiMatrix (trivialLift Fin.castSuccEmb ψ₁) (u₁, b₁) (u₂, b₂) +
          choiMatrix (choiRankLift A₁ D₁) (u₁, b₁) (u₂, b₂) +
          (choiMatrix (trivialLift Fin.castSuccEmb ψ₂) (u₂, b₁) (u₁, b₂) +
            choiMatrix (choiRankLift A₂ F) (u₂, b₁) (u₁, b₂)) := by
      rw [choiMatrix_add, choiMatrix_comp_transpose]
      dsimp only [Ψ₁, Ψ₂, partialTransposeA]
      rw [choiMatrix_add, choiMatrix_add]
      rfl
    rw [hLHS, hRHS,
      choiMatrix_trivialLift_castSucc_apply, choiMatrix_trivialLift_castSucc_apply,
      choiMatrix_trivialLift_castSucc_apply,
      choiRankLift, choiRankLift, choiRankLift,
      choiMatrix_mapOfChoi, choiMatrix_mapOfChoi, choiMatrix_mapOfChoi,
      Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun i => ?_) u₁
    · refine Fin.lastCases ?_ (fun j => ?_) u₂
      · simp only [Fin.lastCases_last, zero_add]
        exact (congrFun (congrFun hA_sum b₁) b₂).symm
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_add]
        have hconj : (D₁ j)ᴴ + F j = (D j)ᴴ := by
          have h1 := congr_arg Matrix.conjTranspose (hDF_sum j)
          rwa [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose] at h1
        exact (congrFun (congrFun hconj b₁) b₂).symm
    · refine Fin.lastCases ?_ (fun j => ?_) u₂
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_add]
        exact (congrFun (congrFun (hDF_sum i) b₁) b₂).symm
      · simp only [Fin.lastCases_castSucc]
        have hInt := congrFun (congrFun (congr_arg choiMatrix hPeeledEq) (i, b₁)) (j, b₂)
        rw [coCPPeeledMap, choiMatrix_mapOfChoi, Matrix.of_apply,
          choiMatrix_add, choiMatrix_comp_transpose] at hInt
        change choiMatrix κ (i, b₁) (j, b₂) +
            ((D i * psdPseudoInv A * (D j)ᴴ) b₁ b₂ -
              (D₁ i * psdPseudoInv A₁ * (D₁ j)ᴴ) b₁ b₂ -
              (F j * psdPseudoInv A₂ * (F i)ᴴ) b₁ b₂) =
          choiMatrix ψ₁ (i, b₁) (j, b₂) + choiMatrix ψ₂ (j, b₁) (i, b₂) at hInt
        linear_combination hInt

/-- **`I_n`-Anchored Co-CP Peel-Off Decomposability Equivalence**:
specialization of `isDecomposableMap_trivialLift_add_choiRankLift_iff` to `A = 1` (`I_n`), where
`psdPseudoInv 1 = 1` and the range condition `D_i * 1 * 1 = D_i` holds automatically for all
off-diagonal coupling blocks `D : Fin d → M_n(ℂ)`. -/
theorem isDecomposableMap_trivialLift_add_choiIdentityLift_iff {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D : Fin d → Matrix n n ℂ) :
    IsDecomposableMap (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D) ↔
      ∃ (A₁ A₂ : Matrix n n ℂ) (D₁ F : Fin d → Matrix n n ℂ),
        A₁.PosSemidef ∧ A₂.PosSemidef ∧ A₁ + A₂ = 1 ∧
        (∀ i : Fin d, D₁ i * psdPseudoInv A₁ * A₁ = D₁ i) ∧
        (∀ i : Fin d, F i * psdPseudoInv A₂ * A₂ = F i) ∧
        (∀ i : Fin d, D₁ i + (F i)ᴴ = D i) ∧
        IsDecomposableMap (coCPPeeledMap κ 1 D A₁ A₂ D₁ F) :=
  isDecomposableMap_trivialLift_add_choiRankLift_iff κ 1 D

/-! ### Section 2: Bipartite Choi-swap duality and elimination of the constant-rank-`3` bundle -/

/-- Bipartite tensor-swap matrix `swapBipartiteMatrix C` mapping `(m × n) × (m × n)` to
`(n × m) × (n × m)` by swapping the two tensor factors. -/
def swapBipartiteMatrix {m n : Type*}
    (C : Matrix (m × n) (m × n) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun p q => C (p.2, p.1) (q.2, q.1)

/-- Dual linear map `swapChoiMap Φ : M_n(ℂ) →ₗ[ℂ] M_m(ℂ)` whose Choi matrix is the bipartite tensor
swap of `choiMatrix Φ`, satisfying `swapChoiMap Φ (E_{b₁, b₂}) i₁ i₂ = Φ (E_{i₁, i₂}) b₁ b₂`. -/
def swapChoiMap {m n : Type*} [Fintype n] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
  mapOfChoi (swapBipartiteMatrix (choiMatrix Φ))

theorem choiMatrix_swapChoiMap {m n : Type*} [Fintype n] [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (swapChoiMap Φ) = swapBipartiteMatrix (choiMatrix Φ) :=
  choiMatrix_mapOfChoi _

theorem swapChoiMap_swapChoiMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    swapChoiMap (swapChoiMap Φ) = Φ := by
  apply_fun choiMatrix using fun M₁ M₂ h => by
    rw [← mapOfChoi_choiMatrix M₁, ← mapOfChoi_choiMatrix M₂, h]
  rw [choiMatrix_swapChoiMap, choiMatrix_swapChoiMap]
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  rfl

private theorem posSemidef_swapBipartiteMatrix {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix (m × n) (m × n) ℂ} (hP : P.PosSemidef) :
    (swapBipartiteMatrix P).PosSemidef := by
  let e : n × m ≃ m × n := Equiv.prodComm n m
  refine posSemidef_of_dotProduct_mulVec_nonneg fun x => ?_
  let y : m × n → ℂ := fun p => x (p.2, p.1)
  have hnn := hP.dotProduct_mulVec_nonneg y
  have hEq : star x ⬝ᵥ (swapBipartiteMatrix P).mulVec x = star y ⬝ᵥ P.mulVec y := by
    change (∑ p : n × m, star (x p) * ∑ q : n × m, P (p.2, p.1) (q.2, q.1) * x q) =
      ∑ p' : m × n, star (y p') * ∑ q' : m × n, P p' q' * y q'
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨b₁, i₁⟩ _ => ?_
    dsimp only [e, Equiv.prodComm_apply, y]
    congr 1
    rw [← e.sum_comp]
    rfl
  rwa [hEq]

private theorem isKPositive_swapChoiMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {k : ℕ}
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsKPositive k Φ) :
    IsKPositive k (swapChoiMap Φ) := by
  rw [isKPositive_iff_choiMatrix_dotProduct_nonneg] at hΦ ⊢
  intro η ⟨U, W, hUW⟩
  rw [choiMatrix_swapChoiMap]
  let ξ : m × n → ℂ := fun p => η (p.2, p.1)
  have hSR : HasSchmidtRankAtMost k ξ := by
    refine ⟨W, U, ?_⟩
    ext ⟨a, b⟩
    have h := congrFun hUW (b, a)
    dsimp only [ξ]
    rw [h]
    simp only [Finset.sum_apply, vecTensor_apply, mul_comm]
  have hnn := hΦ ξ hSR
  let e : n × m ≃ m × n := Equiv.prodComm n m
  have hEq : star η ⬝ᵥ (swapBipartiteMatrix (choiMatrix Φ)).mulVec η =
      star ξ ⬝ᵥ (choiMatrix Φ).mulVec ξ := by
    change (∑ p : n × m, star (η p) * ∑ q : n × m, choiMatrix Φ (p.2, p.1) (q.2, q.1) * η q) =
      ∑ p' : m × n, star (ξ p') * ∑ q' : m × n, choiMatrix Φ p' q' * ξ q'
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨b₁, a₁⟩ _ => ?_
    dsimp only [e, Equiv.prodComm_apply, ξ]
    congr 1
    rw [← e.sum_comp]
    rfl
  rwa [hEq]

theorem isKPositive_swapChoiMap_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (k : ℕ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsKPositive k (swapChoiMap Φ) ↔ IsKPositive k Φ := by
  refine ⟨fun h => ?_, isKPositive_swapChoiMap⟩
  have h2 := isKPositive_swapChoiMap h
  rwa [swapChoiMap_swapChoiMap] at h2

private theorem isDecomposableMap_swapChoiMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsDecomposableMap Φ) :
    IsDecomposableMap (swapChoiMap Φ) := by
  rcases hΦ with ⟨Ψ₁, Ψ₂, hCP₁, hCP₂, hEq⟩
  let P' : Matrix (n × m) (n × m) ℂ := swapBipartiteMatrix (choiMatrix Ψ₁)
  let Q' : Matrix (n × m) (n × m) ℂ := (swapBipartiteMatrix (choiMatrix Ψ₂))ᵀ
  have hP'_psd : P'.PosSemidef :=
    posSemidef_swapBipartiteMatrix ((isCompletelyPositive_iff_choiMatrix_posSemidef Ψ₁).mp hCP₁)
  have hQ'_psd : Q'.PosSemidef :=
    posSemidef_transpose (posSemidef_swapBipartiteMatrix
      ((isCompletelyPositive_iff_choiMatrix_posSemidef Ψ₂).mp hCP₂))
  refine ⟨mapOfChoi P', mapOfChoi Q',
    (isCompletelyPositive_iff_choiMatrix_posSemidef _).mpr (by rw [choiMatrix_mapOfChoi]; exact hP'_psd),
    (isCompletelyPositive_iff_choiMatrix_posSemidef _).mpr (by rw [choiMatrix_mapOfChoi]; exact hQ'_psd),
    ?_⟩
  apply_fun choiMatrix using fun M₁ M₂ h => by
    rw [← mapOfChoi_choiMatrix M₁, ← mapOfChoi_choiMatrix M₂, h]
  rw [choiMatrix_swapChoiMap, hEq, choiMatrix_add, choiMatrix_comp_transpose,
    choiMatrix_add, choiMatrix_comp_transpose, choiMatrix_mapOfChoi, choiMatrix_mapOfChoi]
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  dsimp [swapBipartiteMatrix, P', Q', partialTransposeA, Matrix.transpose_apply]

theorem isDecomposableMap_swapChoiMap_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsDecomposableMap (swapChoiMap Φ) ↔ IsDecomposableMap Φ := by
  refine ⟨fun h => ?_, isDecomposableMap_swapChoiMap⟩
  have h2 := isDecomposableMap_swapChoiMap h
  rwa [swapChoiMap_swapChoiMap] at h2

/-- Every `4 × 4` complex matrix `M` of operator rank at most `3` has determinant `0`. -/
theorem det_eq_zero_of_hasOperatorRankAtMost_three
    {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : HasOperatorRankAtMost 3 M) :
    M.det = 0 := by
  rcases hM with ⟨x, y, hxy⟩
  let X₄ : Matrix (Fin 4) (Fin 4) ℂ := fun i k => Fin.lastCases 0 (fun s => x s i) k
  let Y₄ : Matrix (Fin 4) (Fin 4) ℂ := fun k j => Fin.lastCases 0 (fun s => star (y s j)) k
  have hf0 : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
  have hf1 : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
  have hf2 : (2 : Fin 4) = (2 : Fin 3).castSucc := rfl
  have hf3 : (3 : Fin 4) = Fin.last 3 := rfl
  have hmul : M = X₄ * Y₄ := by
    ext i j
    rw [hxy i j, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    dsimp only [X₄, Y₄]
    rw [hf0, hf1, hf2, hf3]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]
  have hX0 : X₄.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last 3) fun _ => rfl
  rw [hmul, Matrix.det_mul, hX0, zero_mul]

private theorem det_fin4_eq (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 -
        (M 1 3 * M 2 2 * M 3 1 + M 1 2 * M 2 1 * M 3 3 + M 1 1 * M 2 3 * M 3 2)) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 -
        (M 1 3 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 3 + M 1 0 * M 2 3 * M 3 2)) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 -
        (M 1 3 * M 2 1 * M 3 0 + M 1 1 * M 2 0 * M 3 3 + M 1 0 * M 2 3 * M 3 1)) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 -
        (M 1 2 * M 2 1 * M 3 0 + M 1 1 * M 2 0 * M 3 2 + M 1 0 * M 2 2 * M 3 1)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hp0 : (-1 : ℂ) ^ ((0 : Fin 4) : ℕ) = 1 := by change (-1 : ℂ) ^ (0 : ℕ) = 1; norm_num
  have hp1 : (-1 : ℂ) ^ ((1 : Fin 4) : ℕ) = -1 := by change (-1 : ℂ) ^ (1 : ℕ) = -1; norm_num
  have hp2 : (-1 : ℂ) ^ ((2 : Fin 4) : ℕ) = 1 := by change (-1 : ℂ) ^ (2 : ℕ) = 1; norm_num
  have hp3 : (-1 : ℂ) ^ ((3 : Fin 4) : ℕ) = -1 := by change (-1 : ℂ) ^ (3 : ℕ) = -1; norm_num
  rw [hp0, hp1, hp2, hp3,
    Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  have hs : ∀ (k : Fin 4) (i j : Fin 3),
      M.submatrix Fin.succ k.succAbove i j = M i.succ (k.succAbove j) := fun _ _ _ => rfl
  simp only [hs]
  have ha00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have ha01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have ha02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have ha10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have ha11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have ha12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have ha20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have ha21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have ha22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have ha30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have ha31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have ha32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hi0 : (0 : Fin 3).succ = 1 := rfl
  have hi1 : (1 : Fin 3).succ = 2 := rfl
  have hi2 : (2 : Fin 3).succ = 3 := rfl
  rw [ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, ha30, ha31, ha32, hi0, hi1, hi2]
  ring

private def HasPolyDeg : ℕ → ℂ → (ℂ → ℂ) → Prop
  | 0, c, f => ∀ t : ℂ, f t = c
  | d + 1, c, f => ∃ (g : ℂ → ℂ) (c' : ℂ), HasPolyDeg d c' g ∧ ∀ t : ℂ, f t = c * t ^ (d + 1) + g t

private theorem hasPolyDeg_const (c : ℂ) : HasPolyDeg 0 c (fun _ => c) := fun _ => rfl

private theorem hasPolyDeg_linear (a b : ℂ) : HasPolyDeg 1 a (fun t => t * a + b) :=
  ⟨fun _ => b, b, hasPolyDeg_const b, fun t => by ring⟩

private theorem hasPolyDeg_quad (a b c : ℂ) : HasPolyDeg 2 a (fun t => a * t ^ 2 + t * b + c) :=
  ⟨fun t => t * b + c, b, hasPolyDeg_linear b c, fun t => by ring⟩

private theorem hasPolyDeg_raise : ∀ {d : ℕ} {a : ℂ} {f : ℂ → ℂ},
    HasPolyDeg d a f → HasPolyDeg (d + 1) 0 f := fun {d} {a} {f} hf =>
  ⟨f, a, hf, fun t => by ring⟩

private theorem hasPolyDeg_add : ∀ {d : ℕ} {a b : ℂ} {f g : ℂ → ℂ},
    HasPolyDeg d a f → HasPolyDeg d b g → HasPolyDeg d (a + b) (fun t => f t + g t)
  | 0, a, b, f, g, hf, hg => fun t => by dsimp only; rw [hf t, hg t]
  | d + 1, a, b, f, g, ⟨f', a', hf', hfeq⟩, ⟨g', b', hg', hgeq⟩ =>
      ⟨fun t => f' t + g' t, a' + b', hasPolyDeg_add hf' hg', fun t => by
        dsimp only; rw [hfeq t, hgeq t]; ring⟩

private theorem hasPolyDeg_sub : ∀ {d : ℕ} {a b : ℂ} {f g : ℂ → ℂ},
    HasPolyDeg d a f → HasPolyDeg d b g → HasPolyDeg d (a - b) (fun t => f t - g t)
  | 0, a, b, f, g, hf, hg => fun t => by dsimp only; rw [hf t, hg t]
  | d + 1, a, b, f, g, ⟨f', a', hf', hfeq⟩, ⟨g', b', hg', hgeq⟩ =>
      ⟨fun t => f' t - g' t, a' - b', hasPolyDeg_sub hf' hg', fun t => by
        dsimp only; rw [hfeq t, hgeq t]; ring⟩

private theorem hasPolyDeg_mul_const {d : ℕ} : ∀ {a c : ℂ} {f : ℂ → ℂ},
    HasPolyDeg d a f → HasPolyDeg d (c * a) (fun t => c * f t) := by
  induction d with
  | zero =>
      intro a c f hf t
      dsimp only; rw [hf t]
  | succ d ih =>
      rintro a c f ⟨f', a', hf', hfeq⟩
      refine ⟨fun t => c * f' t, c * a', ih hf', fun t => ?_⟩
      dsimp only; rw [hfeq t]; ring

private theorem hasPolyDeg_mul_t {d : ℕ} : ∀ {a : ℂ} {f : ℂ → ℂ},
    HasPolyDeg d a f → HasPolyDeg (d + 1) a (fun t => t * f t) := by
  induction d with
  | zero =>
      intro a f hf
      refine ⟨fun _ => 0, 0, hasPolyDeg_const 0, fun t => ?_⟩
      dsimp only; rw [hf t]; ring
  | succ d ih =>
      rintro a f ⟨f', a', hf', hfeq⟩
      refine ⟨fun t => t * f' t, a', ih hf', fun t => ?_⟩
      dsimp only; rw [hfeq t]; ring

private theorem hasPolyDeg_pow_mul : ∀ (k : ℕ) {d : ℕ} {b : ℂ} {g : ℂ → ℂ},
    HasPolyDeg d b g → HasPolyDeg (k + d) b (fun t => t ^ k * g t)
  | 0, _, _, g, hg => by
      rw [Nat.zero_add]
      have hEq : g = (fun t : ℂ => t ^ (0 : ℕ) * g t) := funext fun t => by ring
      rwa [← hEq]
  | k + 1, d, b, g, hg => by
      rw [Nat.succ_add]
      have ht := hasPolyDeg_mul_t (hasPolyDeg_pow_mul k hg)
      have hEq : (fun t : ℂ => t * (t ^ k * g t)) = (fun t : ℂ => t ^ (k + 1) * g t) :=
        funext fun t => by ring
      rwa [hEq] at ht

private theorem hasPolyDeg_mul : ∀ {d₁ d₂ : ℕ} {a b : ℂ} {f g : ℂ → ℂ},
    HasPolyDeg d₁ a f → HasPolyDeg d₂ b g → HasPolyDeg (d₁ + d₂) (a * b) (fun t => f t * g t) := by
  intro d₁
  induction d₁ with
  | zero =>
      intro d₂ a b f g hf hg
      rw [Nat.zero_add]
      have h1 := hasPolyDeg_mul_const (c := a) hg
      have hEq : (fun t : ℂ => a * g t) = (fun t : ℂ => f t * g t) :=
        funext fun t => by rw [hf t]
      rwa [hEq] at h1
  | succ d₁ ih =>
      rintro d₂ a b f g ⟨f', a', hf', hfeq⟩ hg
      rw [Nat.succ_add]
      have hpow := hasPolyDeg_mul_const (c := a) (hasPolyDeg_pow_mul (d₁ + 1) hg)
      rw [Nat.succ_add] at hpow
      have hlead : HasPolyDeg (d₁ + d₂ + 1) (a * b) (fun t => (a * t ^ (d₁ + 1)) * g t) := by
        have hEq : (fun t : ℂ => a * (t ^ (d₁ + 1) * g t)) =
            (fun t : ℂ => (a * t ^ (d₁ + 1)) * g t) := funext fun t => by ring
        rwa [hEq] at hpow
      have hrest : HasPolyDeg (d₁ + d₂ + 1) 0 (fun t => f' t * g t) :=
        hasPolyDeg_raise (ih hf' hg)
      have hsum := hasPolyDeg_add hlead hrest
      rw [add_zero] at hsum
      have hEq : (fun t : ℂ => (a * t ^ (d₁ + 1)) * g t + f' t * g t) =
          (fun t : ℂ => f t * g t) :=
        funext fun t => by rw [hfeq t]; ring
      rwa [hEq] at hsum

private theorem hasPolyDeg6_eq_zero {c₆ : ℂ} {f : ℂ → ℂ}
    (hf : HasPolyDeg 6 c₆ f) (h0 : ∀ t : ℂ, t ≠ 0 → star t = t → f t = 0) :
    c₆ = 0 := by
  rcases hf with ⟨f₅, c₅, ⟨f₄, c₄, ⟨f₃, c₃, ⟨f₂, c₂, ⟨f₁, c₁, ⟨f₀, c₀, hf₀, he₁⟩, he₂⟩, he₃⟩, he₄⟩, he₅⟩, he₆⟩
  have hpoly : ∀ t : ℂ, f t = c₆ * t ^ 6 + c₅ * t ^ 5 + c₄ * t ^ 4 + c₃ * t ^ 3 +
      c₂ * t ^ 2 + c₁ * t + c₀ := fun t => by
    rw [he₆ t, he₅ t, he₄ t, he₃ t, he₂ t, he₁ t, hf₀ t]; ring
  have h1 := (hpoly 1).symm.trans (h0 1 (by norm_num) (by simp))
  have hm1 := (hpoly (-1)).symm.trans (h0 (-1) (by norm_num) (by simp))
  have h2 := (hpoly 2).symm.trans (h0 2 (by norm_num) (by simp))
  have hm2 := (hpoly (-2)).symm.trans (h0 (-2) (by norm_num) (by simp))
  have h3 := (hpoly 3).symm.trans (h0 3 (by norm_num) (by simp))
  have hm3 := (hpoly (-3)).symm.trans (h0 (-3) (by norm_num) (by simp))
  have h4 := (hpoly 4).symm.trans (h0 4 (by norm_num) (by simp))
  have hm4 := (hpoly (-4)).symm.trans (h0 (-4) (by norm_num) (by simp))
  linear_combination
    (-1 / 720 : ℂ) * h1 + (-1 / 720 : ℂ) * hm1 +
    (1 / 360 : ℂ) * h2 + (1 / 360 : ℂ) * hm2 +
    (-1 / 560 : ℂ) * h3 + (-1 / 560 : ℂ) * hm3 +
    (1 / 2520 : ℂ) * h4 + (1 / 2520 : ℂ) * hm4

private theorem deg6_det_leading_eq_zero
    (M1 M0 : Matrix (Fin 3) (Fin 3) ℂ) (r r' m0 m0' : Fin 3 → ℂ) (k33 : ℂ)
    (hdet : ∀ t : ℂ, t ≠ 0 → star t = t →
      (Matrix.of (fun a b : Fin 4 =>
        Fin.lastCases (motive := fun _ => ℂ)
          (Fin.lastCases (motive := fun _ => ℂ) (k33 + (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2))
            (fun j => t * r' j + m0' j) b)
          (fun i => Fin.lastCases (motive := fun _ => ℂ) (t * r i + m0 i)
            (fun j => (if i = j then t ^ 2 else 0) + t * M1 i j + M0 i j) b)
          a)).det = 0) :
    k33 = 0 := by
  let Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t =>
    Matrix.of (fun a b : Fin 4 =>
      Fin.lastCases (motive := fun _ => ℂ)
        (Fin.lastCases (motive := fun _ => ℂ) (k33 + (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2))
          (fun j => t * r' j + m0' j) b)
        (fun i => Fin.lastCases (motive := fun _ => ℂ) (t * r i + m0 i)
          (fun j => (if i = j then t ^ 2 else 0) + t * M1 i j + M0 i j) b)
        a)
  have hd_diag : ∀ i : Fin 3, HasPolyDeg 2 1 (fun t => Y t i.castSucc i.castSucc) := fun i => by
    have hEq : (fun t => Y t i.castSucc i.castSucc) =
        (fun t => 1 * t ^ 2 + t * M1 i i + M0 i i) := funext fun t => by
      dsimp only [Y]; simp only [Matrix.of_apply, Fin.lastCases_castSucc, ↓reduceIte]; ring
    rw [hEq]; exact hasPolyDeg_quad 1 (M1 i i) (M0 i i)
  have hd_off : ∀ i j : Fin 3, i ≠ j → HasPolyDeg 1 (M1 i j) (fun t => Y t i.castSucc j.castSucc) :=
    fun i j hij => by
      have hEq : (fun t => Y t i.castSucc j.castSucc) = (fun t => t * M1 i j + M0 i j) :=
        funext fun t => by
          dsimp only [Y]; simp only [Matrix.of_apply, Fin.lastCases_castSucc, hij, ↓reduceIte, zero_add]
      rw [hEq]; exact hasPolyDeg_linear (M1 i j) (M0 i j)
  have hf3 : (3 : Fin 4) = Fin.last 3 := rfl
  have hd_col3 : ∀ i : Fin 3, HasPolyDeg 1 (r i) (fun t => Y t i.castSucc 3) :=
    fun i => by
      have hEq : (fun t => Y t i.castSucc 3) = (fun t => t * r i + m0 i) :=
        funext fun _ => by simp only [Y, Matrix.of_apply, hf3, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [hEq]; exact hasPolyDeg_linear (r i) (m0 i)
  have hd_row3 : ∀ j : Fin 3, HasPolyDeg 1 (r' j) (fun t => Y t 3 j.castSucc) :=
    fun j => by
      have hEq : (fun t => Y t 3 j.castSucc) = (fun t => t * r' j + m0' j) :=
        funext fun _ => by simp only [Y, Matrix.of_apply, hf3, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [hEq]; exact hasPolyDeg_linear (r' j) (m0' j)
  have hd_33 : HasPolyDeg 0 (k33 + (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2))
      (fun t => Y t 3 3) := by
    have hEq : (fun t => Y t 3 3) =
        fun _ => k33 + (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2) :=
      funext fun _ => by simp only [Y, Matrix.of_apply, hf3, Fin.lastCases_last]
    rw [hEq]; exact hasPolyDeg_const _
  have hd00 := hd_diag 0; have hd11 := hd_diag 1; have hd22 := hd_diag 2
  have hd01 := hd_off 0 1 (by decide); have hd02 := hd_off 0 2 (by decide)
  have hd10 := hd_off 1 0 (by decide); have hd12 := hd_off 1 2 (by decide)
  have hd20 := hd_off 2 0 (by decide); have hd21 := hd_off 2 1 (by decide)
  have hd03 := hd_col3 0; have hd13 := hd_col3 1; have hd23 := hd_col3 2
  have hd30 := hd_row3 0; have hd31 := hd_row3 1; have hd32 := hd_row3 2
  have hm0 : HasPolyDeg 4 (1 * 1 * (k33 + (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2)) + 0 + 0 -
      (r 1 * 1 * r' 1 + 0 + 1 * r 2 * r' 2))
      (fun t =>
        Y t 1 1 * Y t 2 2 * Y t 3 3 + Y t 1 2 * Y t 2 3 * Y t 3 1 + Y t 1 3 * Y t 2 1 * Y t 3 2 -
        (Y t 1 3 * Y t 2 2 * Y t 3 1 + Y t 1 2 * Y t 2 1 * Y t 3 3 + Y t 1 1 * Y t 2 3 * Y t 3 2)) :=
    hasPolyDeg_sub
      (hasPolyDeg_add
        (hasPolyDeg_add (hasPolyDeg_mul (hasPolyDeg_mul hd11 hd22) hd_33)
          (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd12 hd23) hd31)))
        (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd13 hd21) hd32)))
      (hasPolyDeg_add
        (hasPolyDeg_add (hasPolyDeg_mul (hasPolyDeg_mul hd13 hd22) hd31)
          (hasPolyDeg_raise (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd12 hd21) hd_33))))
        (hasPolyDeg_mul (hasPolyDeg_mul hd11 hd23) hd32))
  have hm1_in : HasPolyDeg 4 (0 + 0 + 0 - (r 1 * 1 * r' 0 + 0 + 0))
      (fun t =>
        Y t 1 0 * Y t 2 2 * Y t 3 3 + Y t 1 2 * Y t 2 3 * Y t 3 0 + Y t 1 3 * Y t 2 0 * Y t 3 2 -
        (Y t 1 3 * Y t 2 2 * Y t 3 0 + Y t 1 2 * Y t 2 0 * Y t 3 3 + Y t 1 0 * Y t 2 3 * Y t 3 2)) :=
    hasPolyDeg_sub
      (hasPolyDeg_add
        (hasPolyDeg_add (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd10 hd22) hd_33))
          (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd12 hd23) hd30)))
        (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd13 hd20) hd32)))
      (hasPolyDeg_add
        (hasPolyDeg_add (hasPolyDeg_mul (hasPolyDeg_mul hd13 hd22) hd30)
          (hasPolyDeg_raise (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd12 hd20) hd_33))))
        (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd10 hd23) hd32)))
  have hm1 : HasPolyDeg 6 0
      (fun t => Y t 0 1 *
        (Y t 1 0 * Y t 2 2 * Y t 3 3 + Y t 1 2 * Y t 2 3 * Y t 3 0 + Y t 1 3 * Y t 2 0 * Y t 3 2 -
        (Y t 1 3 * Y t 2 2 * Y t 3 0 + Y t 1 2 * Y t 2 0 * Y t 3 3 + Y t 1 0 * Y t 2 3 * Y t 3 2))) :=
    hasPolyDeg_raise (hasPolyDeg_mul hd01 hm1_in)
  have hm2_in : HasPolyDeg 4 (0 + 1 * r 2 * r' 0 + 0 - (0 + 0 + 0))
      (fun t =>
        Y t 1 0 * Y t 2 1 * Y t 3 3 + Y t 1 1 * Y t 2 3 * Y t 3 0 + Y t 1 3 * Y t 2 0 * Y t 3 1 -
        (Y t 1 3 * Y t 2 1 * Y t 3 0 + Y t 1 1 * Y t 2 0 * Y t 3 3 + Y t 1 0 * Y t 2 3 * Y t 3 1)) :=
    hasPolyDeg_sub
      (hasPolyDeg_add
        (hasPolyDeg_add (hasPolyDeg_raise (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd10 hd21) hd_33)))
          (hasPolyDeg_mul (hasPolyDeg_mul hd11 hd23) hd30))
        (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd13 hd20) hd31)))
      (hasPolyDeg_add
        (hasPolyDeg_add (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd13 hd21) hd30))
          (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd11 hd20) hd_33)))
        (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd10 hd23) hd31)))
  have hm2 : HasPolyDeg 6 0
      (fun t => Y t 0 2 *
        (Y t 1 0 * Y t 2 1 * Y t 3 3 + Y t 1 1 * Y t 2 3 * Y t 3 0 + Y t 1 3 * Y t 2 0 * Y t 3 1 -
        (Y t 1 3 * Y t 2 1 * Y t 3 0 + Y t 1 1 * Y t 2 0 * Y t 3 3 + Y t 1 0 * Y t 2 3 * Y t 3 1))) :=
    hasPolyDeg_raise (hasPolyDeg_mul hd02 hm2_in)
  have hm3_in : HasPolyDeg 5 (0 + 1 * 1 * r' 0 + 0 - (0 + 0 + 0))
      (fun t =>
        Y t 1 0 * Y t 2 1 * Y t 3 2 + Y t 1 1 * Y t 2 2 * Y t 3 0 + Y t 1 2 * Y t 2 0 * Y t 3 1 -
        (Y t 1 2 * Y t 2 1 * Y t 3 0 + Y t 1 1 * Y t 2 0 * Y t 3 2 + Y t 1 0 * Y t 2 2 * Y t 3 1)) :=
    hasPolyDeg_sub
      (hasPolyDeg_add
        (hasPolyDeg_add (hasPolyDeg_raise (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd10 hd21) hd32)))
          (hasPolyDeg_mul (hasPolyDeg_mul hd11 hd22) hd30))
        (hasPolyDeg_raise (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd12 hd20) hd31))))
      (hasPolyDeg_add
        (hasPolyDeg_add (hasPolyDeg_raise (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd12 hd21) hd30)))
          (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd11 hd20) hd32)))
        (hasPolyDeg_raise (hasPolyDeg_mul (hasPolyDeg_mul hd10 hd22) hd31)))
  have hm3 : HasPolyDeg 6 (r 0 * (0 + 1 * 1 * r' 0 + 0 - (0 + 0 + 0)))
      (fun t => Y t 0 3 *
        (Y t 1 0 * Y t 2 1 * Y t 3 2 + Y t 1 1 * Y t 2 2 * Y t 3 0 + Y t 1 2 * Y t 2 0 * Y t 3 1 -
        (Y t 1 2 * Y t 2 1 * Y t 3 0 + Y t 1 1 * Y t 2 0 * Y t 3 2 + Y t 1 0 * Y t 2 2 * Y t 3 1))) :=
    hasPolyDeg_mul hd03 hm3_in
  have hFull := hasPolyDeg_sub (hasPolyDeg_add (hasPolyDeg_sub (hasPolyDeg_mul hd00 hm0) hm1) hm2) hm3
  have hLeadEq : 1 * (1 * 1 * (k33 + (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2)) + 0 + 0 -
      (r 1 * 1 * r' 1 + 0 + 1 * r 2 * r' 2)) - 0 + 0 - r 0 * (0 + 1 * 1 * r' 0 + 0 - (0 + 0 + 0)) = k33 := by
    ring
  have hFull' : HasPolyDeg 6 k33 (fun t : ℂ =>
      Y t 0 0 * (Y t 1 1 * Y t 2 2 * Y t 3 3 + Y t 1 2 * Y t 2 3 * Y t 3 1 + Y t 1 3 * Y t 2 1 * Y t 3 2 -
        (Y t 1 3 * Y t 2 2 * Y t 3 1 + Y t 1 2 * Y t 2 1 * Y t 3 3 + Y t 1 1 * Y t 2 3 * Y t 3 2)) -
      Y t 0 1 * (Y t 1 0 * Y t 2 2 * Y t 3 3 + Y t 1 2 * Y t 2 3 * Y t 3 0 + Y t 1 3 * Y t 2 0 * Y t 3 2 -
        (Y t 1 3 * Y t 2 2 * Y t 3 0 + Y t 1 2 * Y t 2 0 * Y t 3 3 + Y t 1 0 * Y t 2 3 * Y t 3 2)) +
      Y t 0 2 * (Y t 1 0 * Y t 2 1 * Y t 3 3 + Y t 1 1 * Y t 2 3 * Y t 3 0 + Y t 1 3 * Y t 2 0 * Y t 3 1 -
        (Y t 1 3 * Y t 2 1 * Y t 3 0 + Y t 1 1 * Y t 2 0 * Y t 3 3 + Y t 1 0 * Y t 2 3 * Y t 3 1)) -
      Y t 0 3 * (Y t 1 0 * Y t 2 1 * Y t 3 2 + Y t 1 1 * Y t 2 2 * Y t 3 0 + Y t 1 2 * Y t 2 0 * Y t 3 1 -
        (Y t 1 2 * Y t 2 1 * Y t 3 0 + Y t 1 1 * Y t 2 0 * Y t 3 2 + Y t 1 0 * Y t 2 2 * Y t 3 1))) := by
    rw [hLeadEq] at hFull
    exact hFull
  have hFunEq : (fun t : ℂ =>
      Y t 0 0 * (Y t 1 1 * Y t 2 2 * Y t 3 3 + Y t 1 2 * Y t 2 3 * Y t 3 1 + Y t 1 3 * Y t 2 1 * Y t 3 2 -
        (Y t 1 3 * Y t 2 2 * Y t 3 1 + Y t 1 2 * Y t 2 1 * Y t 3 3 + Y t 1 1 * Y t 2 3 * Y t 3 2)) -
      Y t 0 1 * (Y t 1 0 * Y t 2 2 * Y t 3 3 + Y t 1 2 * Y t 2 3 * Y t 3 0 + Y t 1 3 * Y t 2 0 * Y t 3 2 -
        (Y t 1 3 * Y t 2 2 * Y t 3 0 + Y t 1 2 * Y t 2 0 * Y t 3 3 + Y t 1 0 * Y t 2 3 * Y t 3 2)) +
      Y t 0 2 * (Y t 1 0 * Y t 2 1 * Y t 3 3 + Y t 1 1 * Y t 2 3 * Y t 3 0 + Y t 1 3 * Y t 2 0 * Y t 3 1 -
        (Y t 1 3 * Y t 2 1 * Y t 3 0 + Y t 1 1 * Y t 2 0 * Y t 3 3 + Y t 1 0 * Y t 2 3 * Y t 3 1)) -
      Y t 0 3 * (Y t 1 0 * Y t 2 1 * Y t 3 2 + Y t 1 1 * Y t 2 2 * Y t 3 0 + Y t 1 2 * Y t 2 0 * Y t 3 1 -
        (Y t 1 2 * Y t 2 1 * Y t 3 0 + Y t 1 1 * Y t 2 0 * Y t 3 2 + Y t 1 0 * Y t 2 2 * Y t 3 1))) =
      fun t : ℂ => (Y t).det :=
    funext fun t => (det_fin4_eq (Y t)).symm
  rw [hFunEq] at hFull'
  exact hasPolyDeg6_eq_zero hFull' hdet

private theorem deg4_det_leading_eq_zero
    (K B B' : Matrix (Fin 3) (Fin 3) ℂ) (r r' : Fin 3 → ℂ)
    (hdet : ∀ t : ℂ, t ≠ 0 → star t = t →
      (Matrix.of (fun a b : Fin 4 =>
        Fin.lastCases (motive := fun _ => ℂ)
          (Fin.lastCases (motive := fun _ => ℂ) (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2)
            (fun j => t * r' j + (r' 0 * B' 0 j + r' 1 * B' 1 j + r' 2 * B' 2 j)) b)
          (fun i => Fin.lastCases (motive := fun _ => ℂ)
            (t * r i + (B i 0 * r 0 + B i 1 * r 1 + B i 2 * r 2))
            (fun j => (if i = j then t ^ 2 else 0) + t * (B i j + B' i j) +
              (K i j + (B i 0 * B' 0 j + B i 1 * B' 1 j + B i 2 * B' 2 j))) b)
          a)).det = 0) :
    r' 0 * (K 0 0 * r 0 + K 0 1 * r 1 + K 0 2 * r 2) +
      r' 1 * (K 1 0 * r 0 + K 1 1 * r 1 + K 1 2 * r 2) +
      r' 2 * (K 2 0 * r 0 + K 2 1 * r 1 + K 2 2 * r 2) = 0 := by
  let w : Fin 3 → ℂ := fun i => -(B' i 0 * r 0 + B' i 1 * r 1 + B' i 2 * r 2)
  let w' : Fin 3 → ℂ := fun j => -(r' 0 * B 0 j + r' 1 * B 1 j + r' 2 * B 2 j)
  let M1 : Matrix (Fin 3) (Fin 3) ℂ := fun i j => B i j + B' i j
  let M0 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    K i j + (B i 0 * B' 0 j + B i 1 * B' 1 j + B i 2 * B' 2 j)
  let n0 : Fin 3 → ℂ := fun i => -(M0 i 0 * r 0 + M0 i 1 * r 1 + M0 i 2 * r 2)
  let n0' : Fin 3 → ℂ := fun j => -(r' 0 * M0 0 j + r' 1 * M0 1 j + r' 2 * M0 2 j)
  let k4 : ℂ :=
    r' 0 * (K 0 0 * r 0 + K 0 1 * r 1 + K 0 2 * r 2) +
      r' 1 * (K 1 0 * r 0 + K 1 1 * r 1 + K 1 2 * r 2) +
      r' 2 * (K 2 0 * r 0 + K 2 1 * r 1 + K 2 2 * r 2)
  refine deg6_det_leading_eq_zero M1 M0 w w' n0 n0' k4 fun t ht hst => ?_
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun a b =>
    Fin.lastCases (motive := fun _ => ℂ)
      (Fin.lastCases (motive := fun _ => ℂ) t (fun j => -r' j) b)
      (fun i => Fin.lastCases (motive := fun _ => ℂ) 0 (fun j => if i = j then 1 else 0) b) a
  let Q : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun a b =>
    Fin.lastCases (motive := fun _ => ℂ)
      (Fin.lastCases (motive := fun _ => ℂ) t (fun _ => 0) b)
      (fun i => Fin.lastCases (motive := fun _ => ℂ) (-r i) (fun j => if i = j then 1 else 0) b) a
  let Y : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun a b =>
    Fin.lastCases (motive := fun _ => ℂ)
      (Fin.lastCases (motive := fun _ => ℂ) (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2)
        (fun j => t * r' j + (r' 0 * B' 0 j + r' 1 * B' 1 j + r' 2 * B' 2 j)) b)
      (fun i => Fin.lastCases (motive := fun _ => ℂ)
        (t * r i + (B i 0 * r 0 + B i 1 * r 1 + B i 2 * r 2))
        (fun j => (if i = j then t ^ 2 else 0) + t * (B i j + B' i j) +
          (K i j + (B i 0 * B' 0 j + B i 1 * B' 1 j + B i 2 * B' 2 j))) b) a
  have hPYQ :
      Matrix.of (fun a b : Fin 4 =>
        Fin.lastCases (motive := fun _ => ℂ)
          (Fin.lastCases (motive := fun _ => ℂ) (k4 + (w 0 * w' 0 + w 1 * w' 1 + w 2 * w' 2))
            (fun j => t * w' j + n0' j) b)
          (fun i => Fin.lastCases (motive := fun _ => ℂ) (t * w i + n0 i)
            (fun j => (if i = j then t ^ 2 else 0) + t * M1 i j + M0 i j) b)
          a) = P * Y * Q := by
    ext a b
    have hmul_expand : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (x y : Fin 4),
        (A * B) x y = A x (0 : Fin 3).castSucc * B (0 : Fin 3).castSucc y +
          A x (1 : Fin 3).castSucc * B (1 : Fin 3).castSucc y +
          A x (2 : Fin 3).castSucc * B (2 : Fin 3).castSucc y +
          A x (Fin.last 3) * B (Fin.last 3) y := by
      intro A B x y
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_three]
    rw [hmul_expand (P * Y) Q a b,
      hmul_expand P Y a (0 : Fin 3).castSucc,
      hmul_expand P Y a (1 : Fin 3).castSucc,
      hmul_expand P Y a (2 : Fin 3).castSucc,
      hmul_expand P Y a (Fin.last 3)]
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
    · simp only [Matrix.of_apply, P, Q, Y, w, w', M1, M0, n0, n0', k4,
        Fin.lastCases_castSucc, Fin.lastCases_last, ↓reduceIte, Fin.reduceEq]
      ring
    · fin_cases j <;>
        · simp only [Matrix.of_apply, P, Q, Y, w, w', M1, M0, n0, n0', k4,
            Fin.lastCases_castSucc, Fin.lastCases_last, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq]
          ring
    · fin_cases i <;>
        · simp only [Matrix.of_apply, P, Q, Y, w, w', M1, M0, n0, n0', k4,
            Fin.lastCases_castSucc, Fin.lastCases_last, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq]
          ring
    · fin_cases i <;> fin_cases j <;>
        · simp only [Matrix.of_apply, P, Q, Y, w, w', M1, M0, n0, n0', k4,
            Fin.lastCases_castSucc, Fin.lastCases_last, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq]
          ring
  rw [hPYQ, Matrix.det_mul, Matrix.det_mul, hdet t ht hst, mul_zero, zero_mul]

private theorem fourth_roots_scalar_id (u₁ u₂ u₃ y₁ y₂ y₃ c : ℂ) :
    (u₁ + y₁) * (u₂ + y₂) * (u₃ + y₃) * c -
      (-u₁ + y₁) * (-u₂ + y₂) * (-u₃ + y₃) * c -
      Complex.I * ((Complex.I * u₁ + y₁) * (-Complex.I * u₂ + y₂) * (-Complex.I * u₃ + y₃) * c) +
      Complex.I * ((-Complex.I * u₁ + y₁) * (Complex.I * u₂ + y₂) * (Complex.I * u₃ + y₃) * c) =
    4 * (u₁ * (y₂ * y₃ * c)) := by
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]
    norm_num
  ring_nf
  rw [hI4, Complex.I_sq]
  ring

/-- **`Λ²(ℂ³)` Cross-Product Complete-Positivity Theorem**:
every `1`-positive linear map `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` satisfying
`∀ w : Fin 3 → ℂ, (κ' (pureProj w)).mulVec (star w) = 0` has an antisymmetric Choi matrix
supported on `Λ²(ℂ³)` and is **completely positive** (`IsCompletelyPositive κ'`). -/
theorem isCompletelyPositive_fin3_of_apply_pureProj_mulVec_star_eq_zero
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (hκ' : IsKPositive 1 κ')
    (hann : ∀ w : Fin 3 → ℂ, (κ' (pureProj w)).mulVec (star w) = 0) :
    IsCompletelyPositive κ' := by
  let C : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := choiMatrix κ'
  have hCHerm : C.IsHermitian := isHermitian_choiMatrix_of_isKPositive (le_refl 1) hκ'
  have hF0 : ∀ (a : Fin 3) (w : Fin 3 → ℂ),
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3,
        w i * star (w j) * star (w b) * C (i, a) (j, b) = 0 := by
    intro a w
    have h0 : ((κ' (pureProj w)).mulVec (star w)) a = 0 := by rw [hann w]; rfl
    rw [← h0]
    change (∑ i : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3,
        w i * star (w j) * star (w b) * C (i, a) (j, b)) =
      ∑ b : Fin 3, κ' (pureProj w) a b * star (w b)
    simp only [apply_eq_sum_choiMatrix, pureProj_apply, C, Fin.sum_univ_three]
    ring
  have hAntiR : ∀ i a j b : Fin 3, C (i, a) (j, b) + C (i, a) (b, j) = 0 := by
    intro i a j b
    let u : Fin 3 → ℂ := Pi.single i 1
    let v₁ : Fin 3 → ℂ := Pi.single j 1
    let v₂ : Fin 3 → ℂ := Pi.single b 1
    have hG : ∀ y : Fin 3 → ℂ,
        ∑ j' : Fin 3, ∑ b' : Fin 3, star (y j') * star (y b') * C (i, a) (j', b') = 0 := by
      intro y
      have h1 := hF0 a (u + y)
      have h2 := hF0 a (-u + y)
      have h3 := hF0 a (Complex.I • u + y)
      have h4 := hF0 a ((-Complex.I) • u + y)
      have hcomb :
          (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ b' : Fin 3,
            (u + y) i' * star ((u + y) j') * star ((u + y) b') * C (i', a) (j', b')) -
          (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ b' : Fin 3,
            (-u + y) i' * star ((-u + y) j') * star ((-u + y) b') * C (i', a) (j', b')) -
          Complex.I * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ b' : Fin 3,
            (Complex.I • u + y) i' * star ((Complex.I • u + y) j') *
              star ((Complex.I • u + y) b') * C (i', a) (j', b')) +
          Complex.I * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ b' : Fin 3,
            ((-Complex.I) • u + y) i' * star (((-Complex.I) • u + y) j') *
              star (((-Complex.I) • u + y) b') * C (i', a) (j', b')) = 0 := by
        rw [h1, h2, h3, h4]; ring
      have hsimp :
          (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ b' : Fin 3,
            (u + y) i' * star ((u + y) j') * star ((u + y) b') * C (i', a) (j', b')) -
          (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ b' : Fin 3,
            (-u + y) i' * star ((-u + y) j') * star ((-u + y) b') * C (i', a) (j', b')) -
          Complex.I * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ b' : Fin 3,
            (Complex.I • u + y) i' * star ((Complex.I • u + y) j') *
              star ((Complex.I • u + y) b') * C (i', a) (j', b')) +
          Complex.I * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ b' : Fin 3,
            ((-Complex.I) • u + y) i' * star (((-Complex.I) • u + y) j') *
              star (((-Complex.I) • u + y) b') * C (i', a) (j', b')) =
          4 * ∑ i' : Fin 3, u i' * ∑ j' : Fin 3, ∑ b' : Fin 3,
            star (y j') * star (y b') * C (i', a) (j', b') := by
        have hpt : ∀ i' j' b' : Fin 3,
            (u + y) i' * star ((u + y) j') * star ((u + y) b') * C (i', a) (j', b') -
            (-u + y) i' * star ((-u + y) j') * star ((-u + y) b') * C (i', a) (j', b') -
            Complex.I * ((Complex.I • u + y) i' * star ((Complex.I • u + y) j') *
              star ((Complex.I • u + y) b') * C (i', a) (j', b')) +
            Complex.I * (((-Complex.I) • u + y) i' * star (((-Complex.I) • u + y) j') *
              star (((-Complex.I) • u + y) b') * C (i', a) (j', b')) =
            4 * (u i' * (star (y j') * star (y b') * C (i', a) (j', b'))) := by
          intro i' j' b'
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
            star_add, star_neg, star_mul']
          have hI : star Complex.I = -Complex.I := Complex.conj_I
          rw [hI]
          simpa only [neg_neg] using
            fourth_roots_scalar_id (u i') (star (u j')) (star (u b'))
              (y i') (star (y j')) (star (y b')) (C (i', a) (j', b'))
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i' _ =>
          Finset.sum_congr rfl fun j' _ =>
            Finset.sum_congr rfl fun b' _ => hpt i' j' b'
      rw [hsimp] at hcomb
      have hu_sum :
          (∑ i' : Fin 3, u i' * ∑ j' : Fin 3, ∑ b' : Fin 3,
            star (y j') * star (y b') * C (i', a) (j', b')) =
          ∑ j' : Fin 3, ∑ b' : Fin 3, star (y j') * star (y b') * C (i, a) (j', b') := by
        rw [Finset.sum_eq_single i]
        · simp [u]
        · intro i' _ hi'; simp [u, hi']
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hu_sum] at hcomb
      linear_combination (1 / 4 : ℂ) * hcomb
    have hdiff :
        (∑ j' : Fin 3, ∑ b' : Fin 3,
          star ((v₁ + v₂) j') * star ((v₁ + v₂) b') * C (i, a) (j', b')) -
        (∑ j' : Fin 3, ∑ b' : Fin 3,
          star ((v₁ - v₂) j') * star ((v₁ - v₂) b') * C (i, a) (j', b')) = 0 := by
      rw [hG (v₁ + v₂), hG (v₁ - v₂), sub_self]
    have hdiff_eq :
        (∑ j' : Fin 3, ∑ b' : Fin 3,
          star ((v₁ + v₂) j') * star ((v₁ + v₂) b') * C (i, a) (j', b')) -
        (∑ j' : Fin 3, ∑ b' : Fin 3,
          star ((v₁ - v₂) j') * star ((v₁ - v₂) b') * C (i, a) (j', b')) =
        2 * (C (i, a) (j, b) + C (i, a) (b, j)) := by
      have h1 :
          (∑ j' : Fin 3, ∑ b' : Fin 3,
            star ((v₁ + v₂) j') * star ((v₁ + v₂) b') * C (i, a) (j', b')) -
          (∑ j' : Fin 3, ∑ b' : Fin 3,
            star ((v₁ - v₂) j') * star ((v₁ - v₂) b') * C (i, a) (j', b')) =
          2 * ∑ j' : Fin 3, star (v₁ j') * ∑ b' : Fin 3, star (v₂ b') * C (i, a) (j', b') +
          2 * ∑ j' : Fin 3, star (v₂ j') * ∑ b' : Fin 3, star (v₁ b') * C (i, a) (j', b') := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j' _ =>
          Finset.sum_congr rfl fun b' _ => ?_
        simp only [Pi.add_apply, Pi.sub_apply, star_add, star_sub]
        ring
      rw [h1]
      have hv12 : (∑ j' : Fin 3, star (v₁ j') * ∑ b' : Fin 3, star (v₂ b') * C (i, a) (j', b')) =
          C (i, a) (j, b) := by
        rw [Finset.sum_eq_single j]
        · simp only [v₁, Pi.single_eq_same, star_one, one_mul]
          rw [Finset.sum_eq_single b]
          · simp [v₂]
          · intro b' _ hb'; simp [v₂, hb']
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro j' _ hj'; simp [v₁, hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      have hv21 : (∑ j' : Fin 3, star (v₂ j') * ∑ b' : Fin 3, star (v₁ b') * C (i, a) (j', b')) =
          C (i, a) (b, j) := by
        rw [Finset.sum_eq_single b]
        · simp only [v₂, Pi.single_eq_same, star_one, one_mul]
          rw [Finset.sum_eq_single j]
          · simp [v₁]
          · intro j' _ hj'; simp [v₁, hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro b' _ hb'; simp [v₂, hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hv12, hv21]; ring
    rw [hdiff_eq] at hdiff
    linear_combination (1 / 2 : ℂ) * hdiff
  have hAntiR_eq : ∀ p : Fin 3 × Fin 3, ∀ j b : Fin 3, C p (b, j) = -C p (j, b) := by
    intro ⟨i, a⟩ j b
    linear_combination hAntiR i a j b
  have hAntiR_diag : ∀ p : Fin 3 × Fin 3, ∀ j : Fin 3, C p (j, j) = 0 := by
    intro ⟨i, a⟩ j
    have h := hAntiR i a j j
    linear_combination (1 / 2 : ℂ) * h
  have hAntiL_eq : ∀ i a : Fin 3, ∀ q : Fin 3 × Fin 3, C (a, i) q = -C (i, a) q := by
    intro i a q
    have h1 : C (a, i) q = star (C q (a, i)) := by
      have h := congr_arg star (congrFun (congrFun hCHerm q) (a, i))
      simpa only [Matrix.conjTranspose_apply, star_star] using h
    have h2 : C (i, a) q = star (C q (i, a)) := by
      have h := congr_arg star (congrFun (congrFun hCHerm q) (i, a))
      simpa only [Matrix.conjTranspose_apply, star_star] using h
    rw [h1, h2, hAntiR_eq q i a, star_neg]
  have hAntiL_diag : ∀ i : Fin 3, ∀ q : Fin 3 × Fin 3, C (i, i) q = 0 := by
    intro i q
    have h := hAntiL_eq i i q
    linear_combination (1 / 2 : ℂ) * h
  have hmulVec_eq : ∀ (ξ η : Fin 3 × Fin 3 → ℂ),
      ξ (1, 2) - ξ (2, 1) = η (1, 2) - η (2, 1) →
      ξ (2, 0) - ξ (0, 2) = η (2, 0) - η (0, 2) →
      ξ (0, 1) - ξ (1, 0) = η (0, 1) - η (1, 0) →
      star ξ ⬝ᵥ C.mulVec ξ = star η ⬝ᵥ C.mulVec η := by
    intro ξ η hd0 hd1 hd2
    have hmv : ∀ p : Fin 3 × Fin 3, (C.mulVec ξ) p = (C.mulVec η) p := by
      intro p
      change (∑ q : Fin 3 × Fin 3, C p q * ξ q) = ∑ q : Fin 3 × Fin 3, C p q * η q
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, hAntiR_diag p 0, hAntiR_diag p 1, hAntiR_diag p 2,
        hAntiR_eq p 0 1, hAntiR_eq p 0 2, hAntiR_eq p 1 2]
      linear_combination
        C p (1, 2) * hd0 - C p (0, 2) * hd1 + C p (0, 1) * hd2
    have hmv_fun : C.mulVec ξ = C.mulVec η := funext hmv
    rw [hmv_fun]
    let z : Fin 3 × Fin 3 → ℂ := C.mulVec η
    have hz_diag : ∀ i : Fin 3, z (i, i) = 0 := by
      intro i
      dsimp [z]
      change (∑ q : Fin 3 × Fin 3, C (i, i) q * η q) = 0
      exact Finset.sum_eq_zero fun q _ => by rw [hAntiL_diag i q, zero_mul]
    have hz_anti : ∀ i a : Fin 3, z (a, i) = -z (i, a) := by
      intro i a
      dsimp [z]
      change (∑ q : Fin 3 × Fin 3, C (a, i) q * η q) = -∑ q : Fin 3 × Fin 3, C (i, a) q * η q
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => by rw [hAntiL_eq i a q]; ring
    change (∑ p : Fin 3 × Fin 3, star (ξ p) * z p) = ∑ p : Fin 3 × Fin 3, star (η p) * z p
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hz_diag 0, hz_diag 1, hz_diag 2,
      hz_anti 0 1, hz_anti 0 2, hz_anti 1 2]
    have hsd0 : star (ξ (1, 2)) - star (ξ (2, 1)) = star (η (1, 2)) - star (η (2, 1)) := by
      simpa only [star_sub] using congr_arg star hd0
    have hsd1 : star (ξ (2, 0)) - star (ξ (0, 2)) = star (η (2, 0)) - star (η (0, 2)) := by
      simpa only [star_sub] using congr_arg star hd1
    have hsd2 : star (ξ (0, 1)) - star (ξ (1, 0)) = star (η (0, 1)) - star (η (1, 0)) := by
      simpa only [star_sub] using congr_arg star hd2
    linear_combination
      z (1, 2) * hsd0 - z (0, 2) * hsd1 + z (0, 1) * hsd2
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef]
  refine posSemidef_of_dotProduct_mulVec_nonneg fun ξ => ?_
  let d0 : ℂ := ξ (1, 2) - ξ (2, 1)
  let d1 : ℂ := ξ (2, 0) - ξ (0, 2)
  let d2 : ℂ := ξ (0, 1) - ξ (1, 0)
  have hex_xy : ∃ x y : Fin 3 → ℂ,
      x 1 * y 2 - x 2 * y 1 = d0 ∧
      x 2 * y 0 - x 0 * y 2 = d1 ∧
      x 0 * y 1 - x 1 * y 0 = d2 := by
    by_cases hd0 : d0 ≠ 0
    · refine ⟨![-d1, d0, 0], ![-d2 / d0, 0, 1], ?_, ?_, ?_⟩
      · simp
      · simp
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hd0]
        ring
    · push Not at hd0
      by_cases hd1 : d1 ≠ 0
      · refine ⟨![0, -d2, d1], ![1, 0, 0], ?_, ?_, ?_⟩ <;> simp [hd0]
      · push Not at hd1
        refine ⟨![1, 0, 0], ![0, d2, 0], ?_, ?_, ?_⟩ <;> simp [hd0, hd1]
  rcases hex_xy with ⟨x, y, hx0, hx1, hx2⟩
  let η : Fin 3 × Fin 3 → ℂ := vecTensor x y
  have hEq : star ξ ⬝ᵥ C.mulVec ξ = star η ⬝ᵥ C.mulVec η :=
    hmulVec_eq ξ η (by simp [η, d0, hx0])
      (by simp [η, d1, hx1]) (by simp [η, d2, hx2])
  rw [hEq]
  have hSR1 : HasSchmidtRankAtMost 1 η :=
    ⟨fun _ => x, fun _ => y, by ext p; simp [η]⟩
  exact choiMatrix_dotProduct_nonneg_of_isKPositive hκ' hSR1

private theorem apply_pureProj_posSemidef_of_isOnePositive {m n : Type*}
    [Fintype m] [Fintype n]
    {ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hψ : IsKPositive 1 ψ) (u : m → ℂ) :
    (ψ (pureProj u)).PosSemidef := by
  have h := hψ (fun p q => pureProj u p.2 q.2) (by
    let η : Fin 1 × m → ℂ := fun p => u p.2
    have hEq : (fun p q : Fin 1 × m => pureProj u p.2 q.2) = pureProj η := rfl
    rw [hEq]
    exact pureProj_posSemidef η)
  refine posSemidef_of_dotProduct_mulVec_nonneg fun w => ?_
  let ξ : Fin 1 × n → ℂ := fun q => w q.2
  have hnn := h.dotProduct_mulVec_nonneg ξ
  have hEq : star ξ ⬝ᵥ (amplifiedMap 1 ψ (fun p q => pureProj u p.2 q.2)).mulVec ξ =
      star w ⬝ᵥ (ψ (pureProj u)).mulVec w := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_one, ξ]
    rfl
  rwa [hEq] at hnn

private theorem matrix_single_eq_pureProj_polarization {m : Type*} [DecidableEq m] (i j : m) :
    Matrix.single i j (1 : ℂ) =
      ((1 / 4 : ℂ) • (pureProj (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ)) -
        pureProj (Pi.single i (1 : ℂ) - Pi.single j (1 : ℂ)) +
        Complex.I • pureProj (Pi.single i (1 : ℂ) + Complex.I • Pi.single j (1 : ℂ)) -
        Complex.I • pureProj (Pi.single i (1 : ℂ) - Complex.I • Pi.single j (1 : ℂ)))) := by
  have hscalar : ∀ x₁ y₁ x₂ y₂ : ℂ,
      (1 / 4 : ℂ) * ((x₁ + y₁) * (x₂ + y₂) - (x₁ - y₁) * (x₂ - y₂) +
        Complex.I * ((x₁ + Complex.I * y₁) * (x₂ + (-Complex.I) * y₂)) -
        Complex.I * ((x₁ - Complex.I * y₁) * (x₂ - (-Complex.I) * y₂))) =
      x₁ * y₂ := fun x₁ y₁ x₂ y₂ => by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  ext a b
  simp only [Matrix.single_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    pureProj_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    star_add, star_sub, star_mul', apply_ite star, star_one, star_zero, hI]
  rw [hscalar]
  by_cases hi : a = i
  · subst hi
    by_cases hj : b = j
    · subst hj; simp
    · have hjb : j ≠ b := Ne.symm hj; simp [hj, hjb]
  · have hia : i ≠ a := Ne.symm hi
    simp [hi, hia]

/-- **Structural Reduction of Any Uniform Constant-Rank-`3` Projective-Bundle Lift**:
for any `1`-positive linear map `κ : M_d(ℂ) →ₗ[ℂ] M_4(ℂ)` and coupling blocks
`D : Fin d → M_4(ℂ)` satisfying `∀ i, D i * rankThreeProj4 = D i`, if
`Φ = trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D` maps every nonzero pure state
`pureProj v` (`v ∈ ℂ^{d+1} \ {0}`) to operator rank at most `3`, then:
1. `κ(X)` vanishes identically on row `3` and column `3` and factors through the `1`-positive map
   `κ₃ = codomainCongruenceMap E₃₄ᴴ κ : M_d(ℂ) →ₗ[ℂ] M_3(ℂ)` (`κ = codomainCongruenceMap E₃₄ κ₃`),
   with `IsDecomposableMap κ ↔ IsDecomposableMap κ₃`;
2. `κ₃` satisfies the exact quadratic annihilation law
   `∀ u : Fin d → ℂ, (κ₃ (pureProj u)).mulVec (star (Rᵀ.mulVec u)) = 0` where
   `R i a = D i (Fin.last 3) a.castSucc`; and
3. Evaluating the dual bipartite Choi-swap map `swapChoiMap Φ : M_4(ℂ) →ₗ[ℂ] M_{d+1}(ℂ)` on
   `pureProj (Pi.single (Fin.last 3) 1)` yields `(E_d * R) * (E_d * R)ᴴ`. -/
theorem rankThreeLift_kappa_factors_and_annihilates {d : ℕ}
    {κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hκ : IsKPositive 1 κ)
    {D : Fin d → Matrix (Fin 4) (Fin 4) ℂ}
    (hDP : ∀ i : Fin d, D i * rankThreeProj4 = D i)
    (hrank3 : ∀ v : Fin (d + 1) → ℂ, v ≠ 0 →
      HasOperatorRankAtMost 3
        ((trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D) (pureProj v))) :
    let E₃₄ : Matrix (Fin 4) (Fin 3) ℂ := embedMatrix (Fin.castSuccEmb : Fin 3 ↪ Fin 4)
    let E_d : Matrix (Fin (d + 1)) (Fin d) ℂ := embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))
    let κ₃ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      codomainCongruenceMap E₃₄ᴴ κ
    let R : Matrix (Fin d) (Fin 3) ℂ := fun i a => D i (Fin.last 3) a.castSucc
    let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
    κ = codomainCongruenceMap E₃₄ κ₃ ∧
      IsKPositive 1 κ₃ ∧
      (IsDecomposableMap κ ↔ IsDecomposableMap κ₃) ∧
      (∀ u : Fin d → ℂ, (κ₃ (pureProj u)).mulVec (star (Rᵀ.mulVec u)) = 0) ∧
      swapChoiMap Φ (pureProj (Pi.single (Fin.last 3) (1 : ℂ))) =
        (E_d * R) * (E_d * R)ᴴ := by
  intro E₃₄ E_d κ₃ R Φ
  have hP3H : rankThreeProj4.IsHermitian := canonicalProj_isHermitian 4 3
  have hP3I : rankThreeProj4 * rankThreeProj4 = rankThreeProj4 := canonicalProj_mul_self 4 3
  have hPin : psdPseudoInv rankThreeProj4 = rankThreeProj4 :=
    psdPseudoInv_eq_self_of_isHermitian_idempotent hP3H hP3I
  have hP3_apply : ∀ a b : Fin 4,
      rankThreeProj4 a b =
        Fin.lastCases 0 (fun i => Fin.lastCases 0 (fun j => if i = j then (1 : ℂ) else 0) b) a := by
    intro a b
    fin_cases a <;> fin_cases b <;> rfl
  have hD_last_col : ∀ (i : Fin d) (a : Fin 4), D i a (Fin.last 3) = 0 := by
    intro i a
    have h := congrFun (congrFun (hDP i) a) (Fin.last 3)
    rw [← h, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc0 : rankThreeProj4 c (Fin.last 3) = 0 := by fin_cases c <;> rfl
    rw [hc0, mul_zero]
  have hEval_ut : ∀ (u : Fin d → ℂ) (t : ℂ), star t = t →
      let B : Matrix (Fin 4) (Fin 4) ℂ := ∑ i : Fin d, u i • D i
      Φ (pureProj (Fin.lastCases t u)) =
        κ (pureProj u) + t ^ 2 • rankThreeProj4 + t • (B + Bᴴ) + B * Bᴴ := by
    intro u t hst B
    let v : Fin (d + 1) → ℂ := Fin.lastCases t u
    have htriv : trivialLift Fin.castSuccEmb κ (pureProj v) = κ (pureProj u) := by
      change κ ((E_d)ᴴ * pureProj v * (E_d)ᴴᴴ) = κ (pureProj u)
      rw [mul_pureProj_mul_conjTranspose]
      have hvec : (E_d)ᴴ.mulVec v = u := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, E_d, embedMatrix,
          Fin.castSuccEmb_apply]
        rw [Finset.sum_eq_single i.castSucc]
        · simp [v]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hvec]
    have hlift : choiRankLift rankThreeProj4 D (pureProj v) =
        t ^ 2 • rankThreeProj4 + t • (B + Bᴴ) + B * Bᴴ := by
      ext a b
      rw [apply_eq_sum_choiMatrix, choiRankLift, choiMatrix_mapOfChoi,
        Fin.sum_univ_castSucc]
      simp only [Fin.sum_univ_castSucc, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last, pureProj_apply, v, hst, hPin, hDP, Finset.sum_add_distrib]
      have hBBh : (B * Bᴴ) a b =
          ∑ i : Fin d, ∑ j : Fin d, u i * star (u j) * (D i * (D j)ᴴ) a b := by
        dsimp only [B]
        rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
        simp only [Matrix.sum_apply, Matrix.mul_sum, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      have hBa : B a b = ∑ i : Fin d, u i * D i a b := by
        simp [B, Matrix.sum_apply]
      have hBha : Bᴴ a b = ∑ j : Fin d, star (u j) * (D j)ᴴ a b := by
        dsimp only [B]
        rw [Matrix.conjTranspose_sum]
        simp [Matrix.sum_apply, Matrix.conjTranspose_smul]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hBBh, hBa, hBha]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have hs1 : (∑ x : Fin d, u x * t * D x a b) =
          ∑ x : Fin d, t * (u x * D x a b) :=
        Finset.sum_congr rfl fun x _ => by ring
      have hs2 : (∑ x : Fin d, t * star (u x) * (D x)ᴴ a b) =
          ∑ x : Fin d, t * (star (u x) * (D x)ᴴ a b) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [hs1, hs2]
      ring
    change trivialLift Fin.castSuccEmb κ (pureProj v) +
        choiRankLift rankThreeProj4 D (pureProj v) = _
    rw [htriv, hlift]
    abel
  have hk33 : ∀ u : Fin d → ℂ, κ (pureProj u) (Fin.last 3) (Fin.last 3) = 0 := by
    intro u
    let B : Matrix (Fin 4) (Fin 4) ℂ := ∑ i : Fin d, u i • D i
    have hB_last_col : ∀ a : Fin 4, B a (Fin.last 3) = 0 := fun a => by
      simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hD_last_col, mul_zero,
        Finset.sum_const_zero]
    have hBh_last_row : ∀ b : Fin 4, Bᴴ (Fin.last 3) b = 0 := fun b => by
      rw [Matrix.conjTranspose_apply, hB_last_col, star_zero]
    have hBBh_exp : ∀ a b : Fin 4,
        (B * Bᴴ) a b =
          B a (0 : Fin 3).castSucc * Bᴴ (0 : Fin 3).castSucc b +
            B a (1 : Fin 3).castSucc * Bᴴ (1 : Fin 3).castSucc b +
            B a (2 : Fin 3).castSucc * Bᴴ (2 : Fin 3).castSucc b := fun a b => by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_three, hB_last_col a,
        zero_mul, add_zero]
    let B₀ : Matrix (Fin 3) (Fin 3) ℂ := fun i j => B i.castSucc j.castSucc
    let B₀' : Matrix (Fin 3) (Fin 3) ℂ := fun i j => Bᴴ i.castSucc j.castSucc
    let r : Fin 3 → ℂ := fun i => Bᴴ i.castSucc (Fin.last 3)
    let r' : Fin 3 → ℂ := fun j => B (Fin.last 3) j.castSucc
    let M1 : Matrix (Fin 3) (Fin 3) ℂ := fun i j => B₀ i j + B₀' i j
    let M0 : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
      κ (pureProj u) i.castSucc j.castSucc +
        (B₀ i 0 * B₀' 0 j + B₀ i 1 * B₀' 1 j + B₀ i 2 * B₀' 2 j)
    let m0 : Fin 3 → ℂ := fun i =>
      κ (pureProj u) i.castSucc (Fin.last 3) + (B₀ i 0 * r 0 + B₀ i 1 * r 1 + B₀ i 2 * r 2)
    let m0' : Fin 3 → ℂ := fun j =>
      κ (pureProj u) (Fin.last 3) j.castSucc + (r' 0 * B₀' 0 j + r' 1 * B₀' 1 j + r' 2 * B₀' 2 j)
    refine deg6_det_leading_eq_zero M1 M0 r r' m0 m0'
      (κ (pureProj u) (Fin.last 3) (Fin.last 3)) fun t ht hst => ?_
    have hEv : Φ (pureProj (Fin.lastCases t u)) =
        κ (pureProj u) + t ^ 2 • rankThreeProj4 + t • (B + Bᴴ) + B * Bᴴ := hEval_ut u t hst
    have hMatEq :
        Matrix.of (fun a b : Fin 4 =>
          Fin.lastCases (motive := fun _ => ℂ)
            (Fin.lastCases (motive := fun _ => ℂ)
              (κ (pureProj u) (Fin.last 3) (Fin.last 3) + (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2))
              (fun j => t * r' j + m0' j) b)
            (fun i => Fin.lastCases (motive := fun _ => ℂ) (t * r i + m0 i)
              (fun j => (if i = j then t ^ 2 else 0) + t * M1 i j + M0 i j) b)
            a) = Φ (pureProj (Fin.lastCases t u)) := by
      ext a b
      rw [hEv]
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hP3_apply, hBBh_exp]
      refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
      · simp only [Fin.lastCases_last, hB_last_col, hBh_last_row, r, r']; ring
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hBh_last_row, r', m0', B₀']; ring
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hB_last_col, r, m0, B₀]; ring
      · simp only [Fin.lastCases_castSucc, M1, M0, B₀, B₀']; split_ifs <;> ring
    rw [hMatEq]
    refine det_eq_zero_of_hasOperatorRankAtMost_three (hrank3 _ ?_)
    intro hv0
    have h1 : (Fin.lastCases t u : Fin (d + 1) → ℂ) (Fin.last d) = 0 := congrFun hv0 (Fin.last d)
    simp only [Fin.lastCases_last] at h1
    exact ht h1
  have hκ_pure_col : ∀ (u : Fin d → ℂ) (a : Fin 4), κ (pureProj u) a (Fin.last 3) = 0 := by
    intro u a
    have hpsd := apply_pureProj_posSemidef_of_isOnePositive hκ u
    let e₃ : Fin 4 → ℂ := Pi.single (Fin.last 3) (1 : ℂ)
    have hdot : star e₃ ⬝ᵥ (κ (pureProj u)).mulVec e₃ = 0 := by
      change ∑ x : Fin 4, star (e₃ x) * ∑ y : Fin 4, κ (pureProj u) x y * e₃ y = 0
      rw [Finset.sum_eq_single (Fin.last 3)]
      · simp only [e₃, Pi.single_eq_same, star_one, one_mul]
        rw [Finset.sum_eq_single (Fin.last 3)]
        · rw [Pi.single_eq_same, mul_one, hk33 u]
        · intro y _ hy; rw [Pi.single_eq_of_ne hy, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp only [e₃, Pi.single_eq_of_ne hx, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmv := (posSemidef_dotProduct_mulVec_eq_zero_iff hpsd e₃).mp hdot
    have ha := congrFun hmv a
    rw [Pi.zero_apply] at ha
    rw [← ha]
    change κ (pureProj u) a (Fin.last 3) = ∑ y : Fin 4, κ (pureProj u) a y * e₃ y
    rw [Finset.sum_eq_single (Fin.last 3)]
    · simp only [e₃, Pi.single_eq_same, mul_one]
    · intro y _ hy; simp only [e₃, Pi.single_eq_of_ne hy, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hκ_pure_row : ∀ (u : Fin d → ℂ) (b : Fin 4), κ (pureProj u) (Fin.last 3) b = 0 := by
    intro u b
    have hpsd := apply_pureProj_posSemidef_of_isOnePositive hκ u
    have hH := congrFun (congrFun hpsd.1.eq (Fin.last 3)) b
    rw [Matrix.conjTranspose_apply, hκ_pure_col u b, star_zero] at hH
    exact hH.symm
  have hκ_single_col : ∀ (i j : Fin d) (a : Fin 4),
      κ (Matrix.single i j 1) a (Fin.last 3) = 0 := by
    intro i j a
    rw [matrix_single_eq_pureProj_polarization i j, map_smul, map_sub, map_add, map_sub,
      map_smul, map_smul]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, hκ_pure_col, smul_zero,
      add_zero, sub_zero]
  have hκ_single_row : ∀ (i j : Fin d) (b : Fin 4),
      κ (Matrix.single i j 1) (Fin.last 3) b = 0 := by
    intro i j b
    rw [matrix_single_eq_pureProj_polarization i j, map_smul, map_sub, map_add, map_sub,
      map_smul, map_smul]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, hκ_pure_row, smul_zero,
      add_zero, sub_zero]
  have hX_decomp : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      X = ∑ i : Fin d, ∑ j : Fin d, X i j • Matrix.single i j (1 : ℂ) := by
    intro X; ext i₀ j₀
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hκ_col : ∀ (X : Matrix (Fin d) (Fin d) ℂ) (a : Fin 4), κ X a (Fin.last 3) = 0 := by
    intro X a
    rw [hX_decomp X, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, hκ_single_col,
      smul_zero, Finset.sum_const_zero]
  have hκ_row : ∀ (X : Matrix (Fin d) (Fin d) ℂ) (b : Fin 4), κ X (Fin.last 3) b = 0 := by
    intro X b
    rw [hX_decomp X, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, hκ_single_row,
      smul_zero, Finset.sum_const_zero]
  have hE₃₄_mul : E₃₄ * E₃₄ᴴ = rankThreeProj4 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [E₃₄, embedMatrix, rankThreeProj4, canonicalProj, Matrix.mul_apply, Fin.sum_univ_three]
  have hκ₃_apply : ∀ (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin 3),
      κ₃ X i j = κ X i.castSucc j.castSucc := by
    intro X i j
    dsimp [κ₃, codomainCongruenceMap]
    rw [Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E₃₄, embedMatrix,
      Fin.castSuccEmb_apply]
    rw [Finset.sum_eq_single j.castSucc]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i.castSucc]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hκ_eq : κ = codomainCongruenceMap E₃₄ κ₃ := by
    ext X a b
    dsimp [κ₃, codomainCongruenceMap]
    rw [Matrix.conjTranspose_conjTranspose]
    have hmid : E₃₄ * (E₃₄ᴴ * κ X * E₃₄) * E₃₄ᴴ = rankThreeProj4 * κ X * rankThreeProj4 := by
      calc
        E₃₄ * (E₃₄ᴴ * κ X * E₃₄) * E₃₄ᴴ = (E₃₄ * E₃₄ᴴ) * κ X * (E₃₄ * E₃₄ᴴ) := by
          simp only [Matrix.mul_assoc]
        _ = rankThreeProj4 * κ X * rankThreeProj4 := by rw [hE₃₄_mul]
    rw [hmid]
    have hrow3 : ∀ y : Fin 4, κ X 3 y = 0 := hκ_row X
    have hcol3 : ∀ x : Fin 4, κ X x 3 = 0 := hκ_col X
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, rankThreeProj4, canonicalProj, hrow3, hcol3]
  have hκ₃_1 : IsKPositive 1 κ₃ := isKPositive_codomainCongruenceMap E₃₄ᴴ hκ
  have hκ_dec : IsDecomposableMap κ ↔ IsDecomposableMap κ₃ :=
    ⟨isDecomposableMap_codomainCongruenceMap E₃₄ᴴ,
     fun h => hκ_eq ▸ isDecomposableMap_codomainCongruenceMap E₃₄ h⟩
  have hann : ∀ u : Fin d → ℂ, (κ₃ (pureProj u)).mulVec (star (Rᵀ.mulVec u)) = 0 := by
    intro u
    let B : Matrix (Fin 4) (Fin 4) ℂ := ∑ i : Fin d, u i • D i
    have hB_last_col : ∀ a : Fin 4, B a (Fin.last 3) = 0 := fun a => by
      simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hD_last_col, mul_zero,
        Finset.sum_const_zero]
    have hBh_last_row : ∀ b : Fin 4, Bᴴ (Fin.last 3) b = 0 := fun b => by
      rw [Matrix.conjTranspose_apply, hB_last_col, star_zero]
    have hBBh_exp : ∀ a b : Fin 4,
        (B * Bᴴ) a b =
          B a (0 : Fin 3).castSucc * Bᴴ (0 : Fin 3).castSucc b +
            B a (1 : Fin 3).castSucc * Bᴴ (1 : Fin 3).castSucc b +
            B a (2 : Fin 3).castSucc * Bᴴ (2 : Fin 3).castSucc b := fun a b => by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_three, hB_last_col a,
        zero_mul, add_zero]
    let K : Matrix (Fin 3) (Fin 3) ℂ := κ₃ (pureProj u)
    let B₀ : Matrix (Fin 3) (Fin 3) ℂ := fun i j => B i.castSucc j.castSucc
    let B₀' : Matrix (Fin 3) (Fin 3) ℂ := fun i j => Bᴴ i.castSucc j.castSucc
    let r : Fin 3 → ℂ := fun i => Bᴴ i.castSucc (Fin.last 3)
    let r' : Fin 3 → ℂ := fun j => B (Fin.last 3) j.castSucc
    have hdeg4 := deg4_det_leading_eq_zero K B₀ B₀' r r' fun t ht hst => by
      have hEv : Φ (pureProj (Fin.lastCases t u)) =
          κ (pureProj u) + t ^ 2 • rankThreeProj4 + t • (B + Bᴴ) + B * Bᴴ := hEval_ut u t hst
      have hMatEq :
          Matrix.of (fun a b : Fin 4 =>
            Fin.lastCases (motive := fun _ => ℂ)
              (Fin.lastCases (motive := fun _ => ℂ) (r 0 * r' 0 + r 1 * r' 1 + r 2 * r' 2)
                (fun j => t * r' j + (r' 0 * B₀' 0 j + r' 1 * B₀' 1 j + r' 2 * B₀' 2 j)) b)
              (fun i => Fin.lastCases (motive := fun _ => ℂ)
                (t * r i + (B₀ i 0 * r 0 + B₀ i 1 * r 1 + B₀ i 2 * r 2))
                (fun j => (if i = j then t ^ 2 else 0) + t * (B₀ i j + B₀' i j) +
                  (K i j + (B₀ i 0 * B₀' 0 j + B₀ i 1 * B₀' 1 j + B₀ i 2 * B₀' 2 j))) b)
              a) = Φ (pureProj (Fin.lastCases t u)) := by
        ext a b
        rw [hEv]
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          hP3_apply, hBBh_exp]
        refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
        · simp only [Fin.lastCases_last, hB_last_col, hBh_last_row, hk33 u, r, r']; ring
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hBh_last_row,
            hκ_pure_row u j.castSucc, r', B₀']; ring
        · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hB_last_col,
            hκ_pure_col u i.castSucc, r, B₀]; ring
        · simp only [Fin.lastCases_castSucc, K, hκ₃_apply (pureProj u), B₀, B₀']
          split_ifs <;> ring
      rw [hMatEq]
      refine det_eq_zero_of_hasOperatorRankAtMost_three (hrank3 _ ?_)
      intro hv0
      have h1 : (Fin.lastCases t u : Fin (d + 1) → ℂ) (Fin.last d) = 0 := congrFun hv0 (Fin.last d)
      simp only [Fin.lastCases_last] at h1
      exact ht h1
    have hr_eq : r = star (Rᵀ.mulVec u) := by
      ext a
      simp only [r, Matrix.conjTranspose_apply, B, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Pi.star_apply, Matrix.mulVec, dotProduct]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.transpose_apply]
      dsimp [R]
      ring
    have hr'_eq : ∀ a : Fin 3, r' a = star (r a) := fun a => by
      dsimp [r, r']
      exact (star_star _).symm
    have hdot0 : star r ⬝ᵥ K.mulVec r = 0 := by
      change (∑ a : Fin 3, star (r a) * ∑ b : Fin 3, K a b * r b) = 0
      simp only [Fin.sum_univ_three, ← hr'_eq]
      exact hdeg4
    have hKpsd := apply_pureProj_posSemidef_of_isOnePositive hκ₃_1 u
    rw [← hr_eq]
    exact (posSemidef_dotProduct_mulVec_eq_zero_iff hKpsd r).mp hdot0
  have hswap : swapChoiMap Φ (pureProj (Pi.single (Fin.last 3) (1 : ℂ))) =
      (E_d * R) * (E_d * R)ᴴ := by
    have hpure_e₃ : pureProj (Pi.single (Fin.last 3) (1 : ℂ)) =
        Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pureProj]
    rw [hpure_e₃]
    ext x₁ x₂
    have hLHS : swapChoiMap Φ (Matrix.single (Fin.last 3) (Fin.last 3) 1) x₁ x₂ =
        choiMatrix Φ (x₁, Fin.last 3) (x₂, Fin.last 3) := by
      rw [← choiMatrix_apply (swapChoiMap Φ) (Fin.last 3, x₁) (Fin.last 3, x₂),
        choiMatrix_swapChoiMap]
      rfl
    rw [hLHS]
    dsimp only [Φ]
    rw [choiMatrix_add, Matrix.add_apply, choiMatrix_trivialLift_castSucc_apply,
      choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply]
    have hRHS : ((E_d * R) * (E_d * R)ᴴ) x₁ x₂ =
        Fin.lastCases 0 (fun i => Fin.lastCases 0
          (fun j => ∑ a : Fin 3, R i a * star (R j a)) x₂) x₁ := by
      have hassoc : (E_d * R) * (E_d * R)ᴴ = E_d * (R * Rᴴ) * E_dᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hassoc]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E_d, embedMatrix,
        Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ (fun i => ?_) x₁ <;> refine Fin.lastCases ?_ (fun j => ?_) x₂
      · simp [Fin.castSucc_ne_last]
      · simp [Fin.castSucc_ne_last]
      · simp [Fin.castSucc_ne_last]
      · simp only [Fin.lastCases_castSucc]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk
            have hne : k.castSucc ≠ i.castSucc := fun h => hk (Fin.castSucc_inj.mp h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          have hne : k.castSucc ≠ j.castSucc := fun h => hk (Fin.castSucc_inj.mp h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hRHS]
    refine Fin.lastCases ?_ (fun i => ?_) x₁ <;> refine Fin.lastCases ?_ (fun j => ?_) x₂
    · simp only [Fin.lastCases_last, zero_add]
      rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.conjTranspose_apply,
        hD_last_col, star_zero, zero_add]
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hD_last_col, zero_add]
    · simp only [Fin.lastCases_castSucc, choiMatrix_apply, hκ_row _ (Fin.last 3),
        zero_add, hPin, hDP]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [Matrix.conjTranspose_apply, hD_last_col, star_zero, mul_zero, add_zero, R]
  exact ⟨hκ_eq, hκ₃_1, hκ_dec, hann, hswap⟩

/-- **Elimination of the Constant-Rank-`3` Projective-Bundle Branch for `E35` (`4 ⊗ 4`)**:
assuming every `2`-positive linear map `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable (equivalently
`¬ QutritQuquartPPTSchmidtNumberThree`), **no** indecomposable `1`-positive map
`κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` and coupling blocks `D : Fin 3 → M_4(ℂ)` with
`∀ i, D i * rankThreeProj4 = D i` can form a `2`-positive indecomposable map
`Φ = trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D` whose pure-state outputs all
have operator rank at most `3`. -/
theorem not_exists_constant_rankThree_schurLift_fin4_of_qutritQuquartDecomposable
    (h34 : ∀ Ψ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Ψ → IsDecomposableMap Ψ) :
    ¬ ∃ (κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (D : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
          (∀ i : Fin 3, D i * rankThreeProj4 = D i) ∧
          let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
          IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
            ∀ v : Fin 4 → ℂ, v ≠ 0 → HasOperatorRankAtMost 3 (Φ (pureProj v)) := by
  rintro ⟨κ, D, hκ1, hκ_nd, hDP, hΦ2, hΦ_nd, hrank3⟩
  let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
  obtain ⟨_, hκ₃_1, hκ_dec, hann, hswap⟩ :=
    rankThreeLift_kappa_factors_and_annihilates hκ1 hDP hrank3
  let E₃₄ : Matrix (Fin 4) (Fin 3) ℂ := embedMatrix (Fin.castSuccEmb : Fin 3 ↪ Fin 4)
  let κ₃ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    codomainCongruenceMap E₃₄ᴴ κ
  let R : Matrix (Fin 3) (Fin 3) ℂ := fun i a => D i (Fin.last 3) a.castSucc
  let e₃ : Fin 4 → ℂ := Pi.single (Fin.last 3) (1 : ℂ)
  have he₃_ne : e₃ ≠ 0 := fun h => by
    have h1 : e₃ (Fin.last 3) = 0 := congrFun h (Fin.last 3)
    simp [e₃] at h1
  by_cases hswap_le2 : HasOperatorRankAtMost 2 (swapChoiMap Φ (pureProj e₃))
  · have hswap2 : IsKPositive 2 (swapChoiMap Φ) := (isKPositive_swapChoiMap_iff 2 Φ).mpr hΦ2
    obtain ⟨U, Ψ_CP, η, _, _, hΨ_CP, hη2, hswap_eq, _⟩ :=
      unitary_peelOff_fin_succ (d := 3) (le_refl 2) hswap2 he₃_ne hswap_le2
    have hswap_dec : IsDecomposableMap (swapChoiMap Φ) := by
      rw [hswap_eq]
      exact isDecomposableMap_add (isDecomposableMap_of_isCompletelyPositive hΨ_CP)
        (isDecomposableMap_congruenceMap Uᴴ
          ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb η).mpr (h34 η hη2)))
    exact hΦ_nd ((isDecomposableMap_swapChoiMap_iff Φ).mp hswap_dec)
  · have hRRh_not2 : ¬ HasOperatorRankAtMost 2 (R * Rᴴ) := by
      intro hle2
      apply hswap_le2
      have hEq : swapChoiMap Φ (pureProj e₃) = E₃₄ * (R * Rᴴ) * E₃₄ᴴ := by
        calc
          swapChoiMap Φ (pureProj e₃) = (E₃₄ * R) * (E₃₄ * R)ᴴ := hswap
          _ = E₃₄ * (R * Rᴴ) * E₃₄ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hEq]
      exact hasOperatorRankAtMost_conj E₃₄ hle2
    have hSR_psd : (R * Rᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose R
    obtain ⟨G, G_inv, _, _, hG_eq⟩ := exists_invertible_conj_eq_canonicalProj hSR_psd
    let rPos := (Finset.univ.filter (fun b : Fin 3 => hSR_psd.1.eigenvalues b ≠ 0)).card
    have hr_gt2 : ¬ rPos ≤ 2 := fun hle =>
      hRRh_not2 (hasOperatorRankAtMost_of_posSemidef_card_pos_eigenvalues_le hSR_psd hle)
    have hr_le3 : rPos ≤ 3 := by
      simpa [Fintype.card_fin] using
        (Finset.card_le_univ (Finset.univ.filter (fun b : Fin 3 => hSR_psd.1.eigenvalues b ≠ 0)))
    have hr3 : rPos = 3 := by omega
    have hG_one : G * (R * Rᴴ) * Gᴴ = 1 := by
      change G * (R * Rᴴ) * Gᴴ = canonicalProj 3 rPos at hG_eq
      rw [hr3, canonicalProj_self_eq_one] at hG_eq
      exact hG_eq
    have hRdet_ne : R.det ≠ 0 := by
      intro h0
      have hdet1 : (G * (R * Rᴴ) * Gᴴ).det = (1 : Matrix (Fin 3) (Fin 3) ℂ).det :=
        congr_arg Matrix.det hG_one
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, h0, zero_mul, mul_zero, zero_mul,
        Matrix.det_one] at hdet1
      exact zero_ne_one hdet1
    let M : Matrix (Fin 3) (Fin 3) ℂ := Rᵀ
    have hM_unit : IsUnit M.det := by
      rw [isUnit_iff_ne_zero]
      dsimp [M]
      rwa [Matrix.det_transpose]
    let Minv : Matrix (Fin 3) (Fin 3) ℂ := M⁻¹
    have hMR : M * Minv = 1 := Matrix.mul_nonsing_inv M hM_unit
    have hML : Minv * M = 1 := Matrix.nonsing_inv_mul M hM_unit
    let κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      congruenceMap Minv κ₃
    have hκ'_1 : IsKPositive 1 κ' := isKPositive_congruenceMap Minv hκ₃_1
    have hκ'_ann : ∀ w : Fin 3 → ℂ, (κ' (pureProj w)).mulVec (star w) = 0 := by
      intro w
      let u : Fin 3 → ℂ := Minv.mulVec w
      have hp : κ' (pureProj w) = κ₃ (pureProj u) := by
        change κ₃ (Minv * pureProj w * Minvᴴ) = κ₃ (pureProj u)
        rw [mul_pureProj_mul_conjTranspose]
      have hMu : Rᵀ.mulVec u = w := by
        change M.mulVec (Minv.mulVec w) = w
        rw [Matrix.mulVec_mulVec, hMR, Matrix.one_mulVec]
      rw [hp, ← hMu]
      exact hann u
    have hκ'_CP : IsCompletelyPositive κ' :=
      isCompletelyPositive_fin3_of_apply_pureProj_mulVec_star_eq_zero hκ'_1 hκ'_ann
    have hκ₃_dec : IsDecomposableMap κ₃ :=
      (isDecomposableMap_congruenceMap_iff_of_mul_eq_one hML κ₃).mp
        (isDecomposableMap_of_isCompletelyPositive hκ'_CP)
    exact hκ_nd (hκ_dec.mpr hκ₃_dec)

/-- **Every Uniformly Rank-`≤ 3` Two-Positive Map `M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` Is Decomposable**
(modulo `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)`):
if every `2`-positive linear map `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable, then every `2`-positive
linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` satisfying `∀ v : Fin 4 → ℂ, HasOperatorRankAtMost 3 (Φ (pureProj v))`
is **decomposable**. -/
theorem isDecomposableMap_of_isTwoPositive_fin4_all_pure_rankAtMost_three
    (h34 : ∀ Ψ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Ψ → IsDecomposableMap Ψ)
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΦ : IsKPositive 2 Φ)
    (hrank3 : ∀ v : Fin 4 → ℂ, HasOperatorRankAtMost 3 (Φ (pureProj v))) :
    IsDecomposableMap Φ := by
  classical
  by_contra hnotDec
  by_cases hex_le2 : ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ HasOperatorRankAtMost 2 (Φ (pureProj v))
  · rcases hex_le2 with ⟨v, hv, hle2⟩
    obtain ⟨U, Ψ_CP, η, _, _, hΨ_CP, hη2, hΦ_eq, _⟩ :=
      unitary_peelOff_fin_succ (d := 3) (le_refl 2) hΦ hv hle2
    apply hnotDec
    rw [hΦ_eq]
    exact isDecomposableMap_add (isDecomposableMap_of_isCompletelyPositive hΨ_CP)
      (isDecomposableMap_congruenceMap Uᴴ
        ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb η).mpr (h34 η hη2)))
  · push Not at hex_le2
    let e₃ : Fin 4 → ℂ := Pi.single (Fin.last 3) (1 : ℂ)
    have he₃_ne : e₃ ≠ 0 := fun h => by
      have h1 : e₃ (Fin.last 3) = 0 := congrFun h (Fin.last 3)
      simp [e₃] at h1
    have hpure_e₃ : pureProj e₃ = Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pureProj, e₃]
    have hΦ1 : IsKPositive 1 Φ := isKPositive_anti (by decide : 1 ≤ 2) hΦ
    obtain ⟨G, G_inv, _, hGL, hGcases⟩ :=
      exists_invertible_conj_fin4_one_or_rankThreeProj4
        (apply_pureProj_posSemidef_of_isOnePositive hΦ1 e₃) (hex_le2 e₃ he₃_ne)
    have hGP3 : G * Φ (pureProj e₃) * Gᴴ = rankThreeProj4 := by
      rcases hGcases with ⟨hnot3, _⟩ | ⟨_, hP3⟩
      · exact absurd (hrank3 e₃) hnot3
      · exact hP3
    let Φ' : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
      codomainCongruenceMap G Φ
    have hΦ'2 : IsKPositive 2 Φ' := isKPositive_codomainCongruenceMap G hΦ
    have hΦ'_nd : ¬ IsDecomposableMap Φ' := by
      rw [isDecomposableMap_codomainCongruenceMap_iff_of_mul_eq_one hGL]
      exact hnotDec
    have hΦ'_last : Φ' (Matrix.single (Fin.last 3) (Fin.last 3) 1) = rankThreeProj4 := by
      change G * Φ (Matrix.single (Fin.last 3) (Fin.last 3) 1) * Gᴴ = rankThreeProj4
      rwa [← hpure_e₃]
    have hΦ'_rank3 : ∀ v : Fin 4 → ℂ, v ≠ 0 → HasOperatorRankAtMost 3 (Φ' (pureProj v)) := by
      intro v _
      change HasOperatorRankAtMost 3 (G * Φ (pureProj v) * Gᴴ)
      exact hasOperatorRankAtMost_conj G (hrank3 v)
    have hcover : ∀ i : Fin 4, i ≠ Fin.last 3 →
        i ∈ Set.range (Fin.castSuccEmb : Fin 3 ↪ Fin 4) := by
      intro i hi
      refine ⟨i.castPred hi, ?_⟩
      simp [Fin.castSucc_castPred]
    obtain ⟨hCP, _, hκ1, hEq⟩ :=
      choi_peelOff_kPositive (le_refl 1) hΦ'2 (Fin.last 3) Fin.castSuccEmb hcover
    let κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
      congruenceMap (embedMatrix (Fin.castSuccEmb : Fin 3 ↪ Fin 4))
        (Φ' - choiPeelMap Φ' (Fin.last 3))
    let D : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ :=
      fun i => Φ' (Matrix.single i.castSucc (Fin.last 3) 1)
    obtain ⟨hDrange, hPeelEq⟩ := choiPeelMap_last_eq_choiRankLift_of_isTwoPositive hΦ'2
    have hP3_sq : rankThreeProj4 * rankThreeProj4 = rankThreeProj4 := canonicalProj_mul_self 4 3
    have hPinP3 : psdPseudoInv rankThreeProj4 = rankThreeProj4 :=
      psdPseudoInv_eq_self_of_isHermitian_idempotent (canonicalProj_isHermitian 4 3) hP3_sq
    have hDP3 : ∀ i : Fin 3, D i * rankThreeProj4 = D i := by
      intro i
      have hi := hDrange i
      change D i * psdPseudoInv (Φ' (Matrix.single (Fin.last 3) (Fin.last 3) 1)) *
        Φ' (Matrix.single (Fin.last 3) (Fin.last 3) 1) = D i at hi
      rw [hΦ'_last, hPinP3, Matrix.mul_assoc, hP3_sq] at hi
      exact hi
    have hΦ'_sum : trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D = Φ' := by
      calc
        trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
            = choiRankLift rankThreeProj4 D + trivialLift Fin.castSuccEmb κ := add_comm _ _
        _ = choiPeelMap Φ' (Fin.last 3) + trivialLift Fin.castSuccEmb κ := by
              rw [← hΦ'_last]; rw [← hPeelEq]
        _ = Φ' := hEq.symm
    have hκ_nd : ¬ IsDecomposableMap κ := fun hκDec =>
      hΦ'_nd (by
        rw [hEq]
        exact isDecomposableMap_add (isDecomposableMap_of_isCompletelyPositive hCP)
          ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb κ).mpr hκDec))
    apply not_exists_constant_rankThree_schurLift_fin4_of_qutritQuquartDecomposable h34
    refine ⟨κ, D, hκ1, hκ_nd, hDP3, ?_⟩
    dsimp only
    rw [hΦ'_sum]
    exact ⟨hΦ'2, hΦ'_nd, hΦ'_rank3⟩

/-- **Woronowicz-Conditional Elimination of the Constant-Rank-`3` Branch for Question 3.9 (`3 ⊗ 4`)**:
under Woronowicz's `M_2(ℂ) → M_3(ℂ)` decomposability theorem, the `rankThreeProj4` constant-rank-`3`
branch of `qutritQuquartSN3_iff_exists_canonical_schurLift` is impossible. -/
theorem not_exists_constant_rankThree_schurLift_fin3_of_woronowicz
    (hWor : ∀ ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      IsKPositive 1 ψ → IsDecomposableMap ψ) :
    ¬ ∃ (κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
          (∀ i : Fin 2, D i * rankThreeProj4 = D i) ∧
          let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
          ∀ v : Fin 3 → ℂ, v ≠ 0 → HasOperatorRankAtMost 3 (Φ (pureProj v)) := by
  rintro ⟨κ, D, hκ1, hκ_nd, hDP, hrank3⟩
  obtain ⟨_, hκ₃_1, hκ_dec, _, _⟩ :=
    rankThreeLift_kappa_factors_and_annihilates hκ1 hDP hrank3
  exact hκ_nd (hκ_dec.mpr (hWor _ hκ₃_1))

/-! ### Section 3: Multi-component `(1, 1)`-compression unions and non-hook bipartite grid / matching theorems -/

/-- **Separability of `IsPPT` Operators on Any Oblique `(1, 1)`-Compression Space**:
every bipartite `IsPPT` operator `ρ` supported on an arbitrary `GL_m(ℂ) × GL_n(ℂ)` rank-`(1, 1)`
compression space (`localCongruence ((1 - P) * A) ((1 - Q) * B) ρ = 0` with `HasOperatorRankAtMost 1 P`
and `HasOperatorRankAtMost 1 Q`) is **separable** (`IsSeparable ρ`, i.e., `InSchmidtCone 1 ρ`). -/
theorem isSeparable_of_isPPT_one_one_compression {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A A_inv : Matrix m m ℂ} (hA : A_inv * A = 1)
    {B B_inv : Matrix n n ℂ} (hB : B_inv * B = 1)
    {P : Matrix m m ℂ} (hPHerm : P.IsHermitian) (hPIdem : P * P = P)
    (hPRank : HasOperatorRankAtMost 1 P)
    {Q : Matrix n n ℂ} (hQHerm : Q.IsHermitian) (hQIdem : Q * Q = Q)
    (hQRank : HasOperatorRankAtMost 1 Q)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ)
    (hcorner : localCongruence ((1 - P) * A) ((1 - Q) * B) ρ = 0) :
    IsSeparable ρ := by
  simpa [IsSeparable] using
    inSchmidtCone_of_isPPT_general_hook_compression_union hA hB hPHerm hPIdem hPRank
      hQHerm hQIdem hQRank hρ hcorner

/-- Orthogonal rank-at-most-one projection `⟨u, u⟩⁻¹ |u⟩⟨u|` onto `span{u}` (or `0` when `u = 0`). -/
noncomputable def rankOneOrthProj {d : Type*} [Fintype d] (u : d → ℂ) : Matrix d d ℂ :=
  if star u ⬝ᵥ u = 0 then 0 else (star u ⬝ᵥ u)⁻¹ • pureProj u

theorem rankOneOrthProj_isHermitian {d : Type*} [Fintype d] (u : d → ℂ) :
    (rankOneOrthProj u).IsHermitian := by
  unfold rankOneOrthProj
  split_ifs with h0
  · exact Matrix.isHermitian_zero
  · ext i j
    have hnorm_conj : star (star u ⬝ᵥ u) = star u ⬝ᵥ u := by
      simp [dotProduct, mul_comm]
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, pureProj_apply, smul_eq_mul,
      star_mul', star_inv₀, star_star, hnorm_conj]
    ring

theorem rankOneOrthProj_mul_self {d : Type*} [Fintype d] (u : d → ℂ) :
    rankOneOrthProj u * rankOneOrthProj u = rankOneOrthProj u := by
  unfold rankOneOrthProj
  split_ifs with h0
  · simp
  · ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, pureProj_apply, smul_eq_mul]
    have hsq : (∑ k : d, (star u ⬝ᵥ u)⁻¹ * (u i * star (u k)) *
        ((star u ⬝ᵥ u)⁻¹ * (u k * star (u j)))) =
        ((star u ⬝ᵥ u)⁻¹ * ((star u ⬝ᵥ u)⁻¹ * (star u ⬝ᵥ u))) * (u i * star (u j)) := by
      unfold dotProduct
      simp only [Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsq, inv_mul_cancel₀ h0, mul_one]

theorem hasOperatorRankAtMost_rankOneOrthProj {d : Type*} [Fintype d] (u : d → ℂ) :
    HasOperatorRankAtMost 1 (rankOneOrthProj u) := by
  unfold rankOneOrthProj
  split_ifs with h0
  · exact ⟨fun _ => 0, fun _ => 0, fun i j => by simp⟩
  · refine ⟨fun _ i => (star u ⬝ᵥ u)⁻¹ * u i, fun _ => u, fun i j => ?_⟩
    simp [Matrix.smul_apply, pureProj_apply, mul_assoc]

theorem rankOneOrthProj_mulVec_self {d : Type*} [Fintype d] (u : d → ℂ) :
    (rankOneOrthProj u).mulVec u = u := by
  unfold rankOneOrthProj
  split_ifs with h0
  · have hsum : (∑ a : d, Complex.normSq (u a)) = 0 := by
      have h1 : star u ⬝ᵥ u = ∑ a : d, ((Complex.normSq (u a) : ℝ) : ℂ) := by
        simp [dotProduct, mul_comm, Complex.mul_conj]
      rw [h0] at h1
      exact_mod_cast h1.symm
    have hu0 : u = 0 := funext fun a =>
      Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp hsum a
          (Finset.mem_univ a))
    rw [hu0, Matrix.zero_mulVec]
  · rw [Matrix.smul_mulVec, pureProj_mulVec, smul_smul, inv_mul_cancel₀ h0, one_smul]

private theorem mul_pureProj_eq_zero_of_mulVec_eq_zero {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (w : α → ℂ) (hw : M.mulVec w = 0) :
    M * pureProj w = 0 := by
  ext i j
  change (∑ k : α, M i k * (w k * star (w j))) = 0
  have h1 : (∑ k : α, M i k * (w k * star (w j))) =
      (∑ k : α, M i k * w k) * star (w j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  have h2 : (∑ k : α, M i k * w k) = 0 := congrFun hw i
  rw [h2, zero_mul]

/-- Inductive Gram–Schmidt orthogonal projection onto `span{u 0, …, u (k - 1)}`. -/
noncomputable def orthProjSpan {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {k : ℕ}, (Fin k → d → ℂ) → Matrix d d ℂ
  | 0, _ => 0
  | _ + 1, u =>
      let P := orthProjSpan (fun i => u i.castSucc)
      P + rankOneOrthProj ((1 - P).mulVec (u (Fin.last _)))

theorem orthProjSpan_spec {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {k : ℕ} (u : Fin k → d → ℂ),
      (orthProjSpan u).IsHermitian ∧
      orthProjSpan u * orthProjSpan u = orthProjSpan u ∧
      HasOperatorRankAtMost k (orthProjSpan u) ∧
      ∀ s : Fin k, (orthProjSpan u).mulVec (u s) = u s
  | 0, u => by
      unfold orthProjSpan
      exact ⟨Matrix.isHermitian_zero, by simp,
        ⟨Fin.elim0, Fin.elim0, fun _ _ => by simp⟩, fun s => Fin.elim0 s⟩
  | k + 1, u => by
      let P := orthProjSpan (fun i : Fin k => u i.castSucc)
      obtain ⟨hPH, hPI, hPR, hPfix⟩ := orthProjSpan_spec (fun i : Fin k => u i.castSucc)
      let w : d → ℂ := (1 - P).mulVec (u (Fin.last k))
      let R : Matrix d d ℂ := rankOneOrthProj w
      have hPw : P.mulVec w = 0 := by
        dsimp [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPI, sub_self, Matrix.zero_mulVec]
      have hPR_zero : P * R = 0 := by
        unfold R rankOneOrthProj
        split_ifs with h0
        · simp
        · rw [Matrix.mul_smul, mul_pureProj_eq_zero_of_mulVec_eq_zero P w hPw, smul_zero]
      have hRP_zero : R * P = 0 := by
        have h1 : (P * R)ᴴ = 0 := by rw [hPR_zero, Matrix.conjTranspose_zero]
        rwa [Matrix.conjTranspose_mul, (rankOneOrthProj_isHermitian w).eq, hPH.eq] at h1
      have hHerm : (P + R).IsHermitian := hPH.add (rankOneOrthProj_isHermitian w)
      have hIdem : (P + R) * (P + R) = P + R := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPI, hPR_zero, hRP_zero,
          rankOneOrthProj_mul_self w, add_zero, zero_add]
      have hRank : HasOperatorRankAtMost (k + 1) (P + R) := by
        rcases hPR with ⟨x, y, hxy⟩
        rcases hasOperatorRankAtMost_rankOneOrthProj w with ⟨x', y', hx'y'⟩
        refine ⟨Fin.lastCases (x' 0) x, Fin.lastCases (y' 0) y, fun i j => ?_⟩
        dsimp [P, R]
        rw [hxy i j, hx'y' i j, Fin.sum_univ_one, Fin.sum_univ_castSucc]
        simp [Fin.lastCases_castSucc, Fin.lastCases_last]
      have hFix : ∀ s : Fin (k + 1), (P + R).mulVec (u s) = u s := by
        refine Fin.lastCases ?_ (fun i => ?_)
        · rw [Matrix.add_mulVec]
          have hRw : R.mulVec (u (Fin.last k)) = w := by
            have hu_split : u (Fin.last k) = P.mulVec (u (Fin.last k)) + w := by
              dsimp [w]
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]
              abel
            conv_lhs => rw [hu_split]
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hRP_zero, Matrix.zero_mulVec, zero_add]
            exact rankOneOrthProj_mulVec_self w
          rw [hRw]
          dsimp [w]
          rw [Matrix.sub_mulVec, Matrix.one_mulVec]
          abel
        · rw [Matrix.add_mulVec, hPfix i]
          have hRu : R.mulVec (u i.castSucc) = 0 := by
            rw [← hPfix i]
            dsimp [P] at hRP_zero ⊢
            rw [Matrix.mulVec_mulVec, hRP_zero, Matrix.zero_mulVec]
          rw [hRu, add_zero]
      exact ⟨hHerm, hIdem, hRank, hFix⟩

/-- **Pairwise `(1, 1)`-Compression Sum Theorem (`InSchmidtCone 2`)**:
for any two pairs of local normal vectors `(u₀, v₀)` and `(u₁, v₁)` in `ℂᵐ × ℂⁿ`, every `IsPPT`
operator `ρ = ∑ a, pureProj (ψ a)` whose range vectors `ψ a = φ₀ a + φ₁ a` lie in the sum of the
two `(1, 1)`-compression spaces `S_{(u₀, v₀)} + S_{(u₁, v₁)}` (meaning `(1 - P_{u_s}) ⊗ (1 - Q_{v_s})`
annihilates `φ_s a` for `s ∈ {0, 1}`) lies unconditionally in **`InSchmidtCone 2`**. -/
theorem inSchmidtCone_two_of_isPPT_two_one_one_compression_sum {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (u₀ u₁ : m → ℂ) (v₀ v₁ : n → ℂ)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ)
    {t : ℕ} {φ₀ φ₁ : Fin t → m × n → ℂ}
    (hρ_eq : ρ = ∑ a : Fin t, pureProj (φ₀ a + φ₁ a))
    (hφ₀ : ∀ a : Fin t,
      (kroneckerMap (1 - rankOneOrthProj u₀) (1 - rankOneOrthProj v₀)).mulVec (φ₀ a) = 0)
    (hφ₁ : ∀ a : Fin t,
      (kroneckerMap (1 - rankOneOrthProj u₁) (1 - rankOneOrthProj v₁)).mulVec (φ₁ a) = 0) :
    InSchmidtCone 2 ρ := by
  let P : Matrix m m ℂ := orthProjSpan ![u₀, u₁]
  let Q : Matrix n n ℂ := orthProjSpan ![v₀, v₁]
  obtain ⟨hPH, hPI, hPR, hPfix⟩ := orthProjSpan_spec ![u₀, u₁]
  obtain ⟨hQH, hQI, hQR, hQfix⟩ := orthProjSpan_spec ![v₀, v₁]
  have hkill_u : ∀ (u : m → ℂ), P.mulVec u = u → (1 - P) * rankOneOrthProj u = 0 := by
    intro u hPu
    unfold rankOneOrthProj
    split_ifs with h0
    · simp
    · have hw : (1 - P).mulVec u = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPu, sub_self]
      rw [Matrix.mul_smul, mul_pureProj_eq_zero_of_mulVec_eq_zero (1 - P) u hw, smul_zero]
  have hkill_v : ∀ (v : n → ℂ), Q.mulVec v = v → (1 - Q) * rankOneOrthProj v = 0 := by
    intro v hQv
    unfold rankOneOrthProj
    split_ifs with h0
    · simp
    · have hw : (1 - Q).mulVec v = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hQv, sub_self]
      rw [Matrix.mul_smul, mul_pureProj_eq_zero_of_mulVec_eq_zero (1 - Q) v hw, smul_zero]
  have hann_comp : ∀ (u : m → ℂ) (v : n → ℂ) (φ : m × n → ℂ),
      P.mulVec u = u → Q.mulVec v = v →
      (kroneckerMap (1 - rankOneOrthProj u) (1 - rankOneOrthProj v)).mulVec φ = 0 →
      (kroneckerMap (1 - P) (1 - Q)).mulVec φ = 0 := by
    intro u v φ hPu hQv hφ
    have h1P : 1 - P = (1 - P) * (1 - rankOneOrthProj u) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hkill_u u hPu, sub_zero]
    have h1Q : 1 - Q = (1 - Q) * (1 - rankOneOrthProj v) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hkill_v v hQv, sub_zero]
    have hK : kroneckerMap (1 - P) (1 - Q) =
        kroneckerMap (1 - P) (1 - Q) *
          kroneckerMap (1 - rankOneOrthProj u) (1 - rankOneOrthProj v) := by
      rw [kroneckerMap_mul, ← h1P, ← h1Q]
    rw [hK, ← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_zero]
  have hcorner : localCongruence (1 - P) (1 - Q) ρ = 0 := by
    rw [hρ_eq]
    unfold localCongruence
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [mul_pureProj_mul_conjTranspose, Matrix.mulVec_add,
      hann_comp u₀ v₀ (φ₀ a) (hPfix 0) (hQfix 0) (hφ₀ a),
      hann_comp u₁ v₁ (φ₁ a) (hPfix 1) (hQfix 1) (hφ₁ a),
      add_zero, pureProj_zero]
  simpa using
    (inSchmidtCone_of_isPPT_hook_compression_union hPH hPI hPR hQH hQI hQR hρ hcorner).2

private theorem posSemidef_eq_zero_of_diag_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (hdiag : ∀ a : α, M a a = 0) :
    M = 0 := by
  ext a b
  let e : α → ℂ := Pi.single b (1 : ℂ)
  have hdot : star e ⬝ᵥ M.mulVec e = 0 := by
    change ∑ x : α, star (e x) * ∑ y : α, M x y * e y = 0
    rw [Finset.sum_eq_single b]
    · simp only [e, Pi.single_eq_same, star_one, one_mul]
      rw [Finset.sum_eq_single b]
      · simp [hdiag b]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [e, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmv := (posSemidef_dotProduct_mulVec_eq_zero_iff hM e).mp hdot
  have ha := congrFun hmv a
  rw [Pi.zero_apply] at ha
  rw [Matrix.zero_apply, ← ha]
  change M a b = ∑ y : α, M a y * e y
  rw [Finset.sum_eq_single b]
  · simp [e]
  · intro y _ hy; simp [e, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem hasOperatorRankAtMost_diagonal_finset {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (S : Finset α) (hSk : S.card ≤ k) :
    HasOperatorRankAtMost k (Matrix.diagonal (fun x : α => if x ∈ S then (1 : ℂ) else 0)) := by
  let eS : Fin S.card ≃ {x : α // x ∈ S} :=
    (Equiv.cast (congr_arg Fin (Fintype.card_coe S).symm)).trans
      (Fintype.equivFin {x : α // x ∈ S}).symm
  let u : Fin k → α → ℂ := fun s x =>
    if hlt : s.1 < S.card then (if (eS ⟨s.1, hlt⟩).1 = x then 1 else 0) else 0
  refine ⟨u, u, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq]
    by_cases hx : x ∈ S
    · let s₀ : Fin S.card := eS.symm ⟨x, hx⟩
      let s₁ : Fin k := ⟨s₀.1, lt_of_lt_of_le s₀.2 hSk⟩
      rw [ite_eq_left_iff.mpr fun h => absurd hx h, Finset.sum_eq_single s₁]
      · have hlt : s₁.1 < S.card := s₀.2
        have heq : (eS ⟨s₁.1, hlt⟩).1 = x :=
          congr_arg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)
        simp [u, hlt, heq]
      · intro s _ hs
        dsimp [u]
        split_ifs with hlt heq
        · exfalso; apply hs
          have hsub : (⟨s.1, hlt⟩ : Fin S.card) = s₀ := by
            apply eS.injective
            apply Subtype.ext
            rw [heq]
            exact (congr_arg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)).symm
          have hval : s.1 = s₀.1 := congr_arg (fun z : Fin S.card => z.1) hsub
          exact Fin.ext hval
        · simp
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h => absurd h hx]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      dsimp [u]
      split_ifs with hlt heq
      · exfalso; rw [← heq] at hx; exact hx (eS ⟨s.1, hlt⟩).2
      · simp
      · simp
  · simp only [Matrix.diagonal_apply_ne _ hxy]
    refine (Finset.sum_eq_zero fun s _ => ?_).symm
    dsimp [u]
    by_cases hlt : s.1 < S.card
    · by_cases hx : (eS ⟨s.1, hlt⟩).1 = x
      · simp [hlt, hx, hxy]
      · simp [hlt, hx]
    · simp [hlt]

/-- **Bipartite `(k₁, k₂)` Vertex-Cover Grid Theorem**:
every `IsPPT` operator `ρ` on `ℂᵐ ⊗ ℂⁿ` whose coordinate support is covered by at most `k₁` rows
`R : Finset m` (`R.card ≤ k₁`) and at most `k₂` columns `C : Finset n` (`C.card ≤ k₂`)
(`∀ i ∉ R, ∀ j ∉ C, ρ (i, j) (i, j) = 0`) lies unconditionally in `InSchmidtCone (max k₁ k₂)`. -/
theorem inSchmidtCone_of_isPPT_bipartite_grid_cover {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k₁ k₂ : ℕ}
    {R : Finset m} (hR : R.card ≤ k₁)
    {C : Finset n} (hC : C.card ≤ k₂)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ)
    (hsupp : ∀ i : m, i ∉ R → ∀ j : n, j ∉ C → ρ (i, j) (i, j) = 0) :
    InSchmidtCone (max k₁ k₂) ρ := by
  classical
  let P : Matrix m m ℂ := Matrix.diagonal (fun i => if i ∈ R then (1 : ℂ) else 0)
  let Q : Matrix n n ℂ := Matrix.diagonal (fun j => if j ∈ C then (1 : ℂ) else 0)
  have hPH : P.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : i ∈ R <;> simp [P, h]
    · simp [P, hij, Ne.symm hij]
  have hPI : P * P = P := by
    dsimp [P]; rw [Matrix.diagonal_mul_diagonal]
    refine congr_arg Matrix.diagonal (funext fun i => ?_)
    by_cases h : i ∈ R <;> simp [h]
  have hQH : Q.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : i ∈ C <;> simp [Q, h]
    · simp [Q, hij, Ne.symm hij]
  have hQI : Q * Q = Q := by
    dsimp [Q]; rw [Matrix.diagonal_mul_diagonal]
    refine congr_arg Matrix.diagonal (funext fun j => ?_)
    by_cases h : j ∈ C <;> simp [h]
  have hPR : HasOperatorRankAtMost k₁ P := hasOperatorRankAtMost_diagonal_finset R hR
  have hQR : HasOperatorRankAtMost k₂ Q := hasOperatorRankAtMost_diagonal_finset C hC
  have hcorner : localCongruence (1 - P) (1 - Q) ρ = 0 := by
    refine posSemidef_eq_zero_of_diag_eq_zero (localCongruence_posSemidef _ _ hρ.1) ?_
    rintro ⟨i, j⟩
    have hK_diag : ∀ p q : m × n,
        kroneckerMap (1 - P) (1 - Q) p q =
          if p = q then (if p.1 ∉ R ∧ p.2 ∉ C then (1 : ℂ) else 0) else 0 := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi; subst hj
        by_cases hr : i₁ ∈ R <;> by_cases hc : j₁ ∈ C <;>
          simp [kroneckerMap, P, Q, hr, hc]
      · subst hi; simp [kroneckerMap, Q, hj]
      · simp [kroneckerMap, P, hi]
      · simp [kroneckerMap, P, hi]
    unfold localCongruence
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK_diag]
    rw [Finset.sum_eq_single (i, j)]
    · rw [Finset.sum_eq_single (i, j)]
      · by_cases hrc : i ∉ R ∧ j ∉ C
        · simp [hrc, hsupp i hrc.1 j hrc.2]
        · simp [hrc]
      · intro p _ hp; simp [hp.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q _ hq; simp [hq.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (inSchmidtCone_of_isPPT_hook_compression_union hPH hPI hPR hQH hQI hQR hρ hcorner).2

private theorem posSemidef_zero_row_col_of_diag_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) {p : α} (hp0 : M p p = 0) (q : α) :
    M q p = 0 ∧ M p q = 0 := by
  let e : α → ℂ := Pi.single p (1 : ℂ)
  have hdot : star e ⬝ᵥ M.mulVec e = 0 := by
    change ∑ x : α, star (e x) * ∑ y : α, M x y * e y = 0
    rw [Finset.sum_eq_single p]
    · simp only [e, Pi.single_eq_same, star_one, one_mul]
      rw [Finset.sum_eq_single p]
      · simp [hp0]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [e, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmv := (posSemidef_dotProduct_mulVec_eq_zero_iff hM e).mp hdot
  have hqp : M q p = 0 := by
    have h1 := congrFun hmv q
    rw [Pi.zero_apply] at h1
    rw [← h1]
    change M q p = ∑ y : α, M q y * e y
    rw [Finset.sum_eq_single p]
    · simp [e]
    · intro y _ hy; simp [e, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpq : M p q = 0 := by
    have hH := congrFun (congrFun hM.1.eq p) q
    rw [Matrix.conjTranspose_apply, hqp, star_zero] at hH
    exact hH.symm
  exact ⟨hqp, hpq⟩

/-- **Partial-Permutation / Matching Grid Separability Theorem**:
every `IsPPT` operator `ρ` on `ℂᵐ ⊗ ℂⁿ` supported on a partial-permutation (matching) grid
`E : Set (m × n)` (at most one cell per row and at most one cell per column) is diagonal in the
product basis and **separable** (`IsSeparable ρ`). -/
theorem isSeparable_of_isPPT_grid_matching {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (E : Set (m × n))
    (hmatch : ∀ p ∈ E, ∀ q ∈ E, (p.1 = q.1 ∨ p.2 = q.2) → p = q)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ)
    (hsupp : ∀ p : m × n, p ∉ E → ρ p p = 0) :
    (∀ p q : m × n, p ≠ q → ρ p q = 0) ∧ IsSeparable ρ := by
  have hoff : ∀ p q : m × n, p ≠ q → ρ p q = 0 := by
    intro p q hpq
    by_cases hp : p ∈ E
    · by_cases hq : q ∈ E
      · have hnot_in : (p.1, q.2) ∉ E := by
          intro hmem
          have h1 := hmatch p hp (p.1, q.2) hmem (Or.inl rfl)
          have h2 := hmatch q hq (p.1, q.2) hmem (Or.inr rfl)
          exact hpq (h1.trans h2.symm)
        have hPT_diag : (partialTransposeB ρ) (p.1, q.2) (p.1, q.2) = 0 :=
          hsupp (p.1, q.2) hnot_in
        have hPT_off := (posSemidef_zero_row_col_of_diag_zero hρ.2 hPT_diag (q.1, p.2)).2
        simpa [partialTransposeB] using hPT_off
      · exact (posSemidef_zero_row_col_of_diag_zero hρ.1 (hsupp q hq) p).1
    · exact (posSemidef_zero_row_col_of_diag_zero hρ.1 (hsupp p hp) q).2
  refine ⟨hoff, ?_⟩
  let eIdx : Fin (Fintype.card (m × n)) ≃ m × n := (Fintype.equivFin (m × n)).symm
  let ψ : Fin (Fintype.card (m × n)) → m × n → ℂ := fun k =>
    let p := eIdx k
    ((Real.sqrt (ρ p p).re : ℝ) : ℂ) • vecTensor (Pi.single p.1 (1 : ℂ)) (Pi.single p.2 (1 : ℂ))
  refine ⟨Fintype.card (m × n), ψ, fun k => ?_, ?_⟩
  · let p := eIdx k
    refine ⟨fun _ => ((Real.sqrt (ρ p p).re : ℝ) : ℂ) • Pi.single p.1 (1 : ℂ),
      fun _ => Pi.single p.2 (1 : ℂ), ?_⟩
    ext ⟨i, j⟩
    simp only [ψ, p, Fin.sum_univ_one, Pi.smul_apply, vecTensor_apply, smul_eq_mul]
    ring
  · ext p q
    by_cases hpq : p = q
    · subst hpq
      have hdiag_nn : 0 ≤ ρ p p := by
        let e : m × n → ℂ := Pi.single p (1 : ℂ)
        have hnn := hρ.1.dotProduct_mulVec_nonneg e
        have hEq : star e ⬝ᵥ ρ.mulVec e = ρ p p := by
          change (∑ x : m × n, star (e x) * ∑ y : m × n, ρ x y * e y) = ρ p p
          rw [Finset.sum_eq_single p]
          · simp only [e, Pi.single_eq_same, star_one, one_mul]
            rw [Finset.sum_eq_single p]
            · simp
            · intro y _ hy; simp [hy]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx; simp [e, hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rwa [hEq] at hnn
      obtain ⟨hre_nn, him0⟩ := Complex.nonneg_iff.mp hdiag_nn
      have hpp_eq : ρ p p = ((ρ p p).re : ℂ) := Complex.ext rfl (by simpa using him0.symm)
      rw [Matrix.sum_apply, Finset.sum_eq_single (eIdx.symm p)]
      · rw [pureProj_apply]
        dsimp [ψ, vecTensor]
        simp only [Equiv.apply_symm_apply, Pi.single_eq_same, mul_one, Complex.conj_ofReal]
        rw [hpp_eq]
        exact_mod_cast (Real.mul_self_sqrt hre_nn).symm
      · intro k _ hk
        have hne : eIdx k ≠ p := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
        rcases p with ⟨i, j⟩
        have hvec0 : ψ k (i, j) = 0 := by
          dsimp [ψ]
          by_cases h1 : (eIdx k).1 = i
          · have h2 : (eIdx k).2 ≠ j := fun h2 => hne (Prod.ext h1 h2)
            simp [Pi.single_apply, Ne.symm h2]
          · simp [Pi.single_apply, Ne.symm h1]
        simp [pureProj_apply, hvec0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hoff p q hpq, Matrix.sum_apply]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      by_cases hkp : eIdx k = p
      · have hkq : eIdx k ≠ q := fun h => hpq (hkp.symm.trans h)
        have hvec0 : ψ k q = 0 := by
          dsimp [ψ]
          by_cases h1 : (eIdx k).1 = q.1
          · have h2 : (eIdx k).2 ≠ q.2 := fun h2 => hkq (Prod.ext h1 h2)
            simp [Pi.single_apply, Ne.symm h2]
          · simp [Pi.single_apply, Ne.symm h1]
        simp [pureProj_apply, hvec0]
      · have hvec0 : ψ k p = 0 := by
          dsimp [ψ]
          by_cases h1 : (eIdx k).1 = p.1
          · have h2 : (eIdx k).2 ≠ p.2 := fun h2 => hkp (Prod.ext h1 h2)
            simp [Pi.single_apply, Ne.symm h2]
          · simp [Pi.single_apply, Ne.symm h1]
        simp [pureProj_apply, hvec0]

/-- **Non-Hook Multi-Component Grid Cover with Isolated `(1, 1)`-Cells Theorem**:
every `IsPPT` operator `ρ` on `ℂᵐ ⊗ ℂⁿ` supported on a coordinate subset `E ⊆ (R × univ) ∪ (univ × C) ∪ M`
consisting of a `(k₁, k₂)` row/column-covered component (`R.card ≤ k₁`, `C.card ≤ k₂`) together with
any number of row-and-column-isolated `(1, 1)`-cells `M ⊆ E`
(`∀ p ∈ M, ∀ q ∈ E, (p.1 = q.1 ∨ p.2 = q.2) → p = q`) decouples along `M` and lies unconditionally
in `InSchmidtCone (max (max k₁ k₂) 1)`. -/
theorem inSchmidtCone_of_isPPT_grid_cover_with_isolated_cells {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k₁ k₂ : ℕ}
    (E M : Set (m × n)) (hME : M ⊆ E)
    {R : Finset m} (hR : R.card ≤ k₁)
    {C : Finset n} (hC : C.card ≤ k₂)
    (hcover : ∀ p ∈ E, p.1 ∈ R ∨ p.2 ∈ C ∨ p ∈ M)
    (hiso : ∀ p ∈ M, ∀ q ∈ E, (p.1 = q.1 ∨ p.2 = q.2) → p = q)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ)
    (hsupp : ∀ p : m × n, p ∉ E → ρ p p = 0) :
    InSchmidtCone (max (max k₁ k₂) 1) ρ := by
  classical
  have hoff_M : ∀ p ∈ M, ∀ q : m × n, p ≠ q → ρ p q = 0 ∧ ρ q p = 0 := by
    intro p hpM q hpq
    by_cases hqE : q ∈ E
    · have hnot_in : (p.1, q.2) ∉ E := by
        intro hmem
        have h1 : p = (p.1, q.2) := hiso p hpM (p.1, q.2) hmem (Or.inl rfl)
        have h2 : p.2 = q.2 := (Prod.ext_iff.mp h1).2
        exact hpq (hiso p hpM q hqE (Or.inr h2))
      have hPT_diag : (partialTransposeB ρ) (p.1, q.2) (p.1, q.2) = 0 :=
        hsupp (p.1, q.2) hnot_in
      have hpq0 : ρ p q = 0 := by
        have h1 := (posSemidef_zero_row_col_of_diag_zero hρ.2 hPT_diag (q.1, p.2)).2
        simpa [partialTransposeB] using h1
      have hqp0 : ρ q p = 0 := by
        have hH := congrFun (congrFun hρ.1.1.eq p) q
        rw [Matrix.conjTranspose_apply, hpq0] at hH
        exact star_eq_zero.mp hH
      exact ⟨hpq0, hqp0⟩
    · have h := posSemidef_zero_row_col_of_diag_zero hρ.1 (hsupp q hqE) p
      exact ⟨h.1, h.2⟩
  have hoff_PT_M : ∀ p ∈ M, ∀ q : m × n, p ≠ q →
      ρ (p.1, q.2) (q.1, p.2) = 0 ∧ ρ (q.1, p.2) (p.1, q.2) = 0 := by
    intro p hpM q hpq
    have hnot_both : ¬ ((p.1, q.2) ∈ E ∧ (q.1, p.2) ∈ E) := by
      rintro ⟨hm1, hm2⟩
      have h1 : p = (p.1, q.2) := hiso p hpM (p.1, q.2) hm1 (Or.inl rfl)
      have h2 : p = (q.1, p.2) := hiso p hpM (q.1, p.2) hm2 (Or.inr rfl)
      have hf : p.1 = q.1 := (Prod.ext_iff.mp h2).1
      have hs : p.2 = q.2 := (Prod.ext_iff.mp h1).2
      exact hpq (Prod.ext hf hs)
    have h1 : ρ (p.1, q.2) (q.1, p.2) = 0 := by
      by_cases hm1 : (p.1, q.2) ∈ E
      · have hm2 : (q.1, p.2) ∉ E := fun h => hnot_both ⟨hm1, h⟩
        exact (posSemidef_zero_row_col_of_diag_zero hρ.1 (hsupp _ hm2) (p.1, q.2)).1
      · exact (posSemidef_zero_row_col_of_diag_zero hρ.1 (hsupp _ hm1) (q.1, p.2)).2
    have h2 : ρ (q.1, p.2) (p.1, q.2) = 0 := by
      have hH := congrFun (congrFun hρ.1.1.eq (p.1, q.2)) (q.1, p.2)
      rw [Matrix.conjTranspose_apply, h1] at hH
      exact star_eq_zero.mp hH
    exact ⟨h1, h2⟩
  let P_M : Matrix (m × n) (m × n) ℂ := Matrix.diagonal (fun p => if p ∈ M then (1 : ℂ) else 0)
  let Q_M : Matrix (m × n) (m × n) ℂ := Matrix.diagonal (fun p => if p ∉ M then (1 : ℂ) else 0)
  let ρ_M : Matrix (m × n) (m × n) ℂ := P_M * ρ * P_Mᴴ
  let ρ_cov : Matrix (m × n) (m × n) ℂ := Q_M * ρ * Q_Mᴴ
  have hdiag_conj : ∀ (S : m × n → Prop) [DecidablePred S]
      (A : Matrix (m × n) (m × n) ℂ) (p q : m × n),
      (Matrix.diagonal (fun x => if S x then (1 : ℂ) else 0) * A *
        (Matrix.diagonal (fun x => if S x then (1 : ℂ) else 0))ᴴ) p q =
      (if S p then (1 : ℂ) else 0) * A p q * (if S q then (1 : ℂ) else 0) := by
    intro S _ A p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · by_cases hSp : S p <;> by_cases hSq : S q <;> simp [hSp, hSq]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy; simp [hy.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcross_eq_imp : ∀ p q : m × n, (p.1, q.2) = (q.1, p.2) → p = q := by
    intro p q h
    exact Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2.symm
  have hsplit : ρ = ρ_cov + ρ_M := by
    ext p q
    rw [Matrix.add_apply]
    dsimp [ρ_cov, ρ_M, Q_M, P_M]
    rw [hdiag_conj, hdiag_conj]
    by_cases hp : p ∈ M <;> by_cases hq : q ∈ M
    · simp [hp, hq]
    · have hne : p ≠ q := fun h => hq (h ▸ hp)
      simp [hp, hq, (hoff_M p hp q hne).1]
    · have hne : q ≠ p := fun h => hp (h ▸ hq)
      simp [hp, hq, (hoff_M q hq p hne).2]
    · simp [hp, hq]
  have hρ_M_ppt : IsPPT ρ_M := by
    refine ⟨hρ.1.mul_mul_conjTranspose_same P_M, ?_⟩
    have hPT_eq : partialTransposeB ρ_M = P_M * partialTransposeB ρ * P_Mᴴ := by
      ext p q
      change ρ_M (p.1, q.2) (q.1, p.2) = (P_M * partialTransposeB ρ * P_Mᴴ) p q
      dsimp [ρ_M, P_M]
      rw [hdiag_conj, hdiag_conj]
      by_cases hpq : p = q
      · subst hpq; rfl
      · have hneq_cross : (p.1, q.2) ≠ (q.1, p.2) := fun h => hpq (hcross_eq_imp p q h)
        have hR0 : (if p ∈ M then (1 : ℂ) else 0) * (partialTransposeB ρ) p q *
            (if q ∈ M then (1 : ℂ) else 0) = 0 := by
          by_cases hp : p ∈ M
          · change (if p ∈ M then (1 : ℂ) else 0) * ρ (p.1, q.2) (q.1, p.2) *
              (if q ∈ M then (1 : ℂ) else 0) = 0
            simp [hp, (hoff_PT_M p hp q hpq).1]
          · simp [hp]
        rw [hR0]
        by_cases h1 : (p.1, q.2) ∈ M
        · simp [h1, (hoff_M (p.1, q.2) h1 (q.1, p.2) hneq_cross).1]
        · simp [h1]
    rw [hPT_eq]
    exact hρ.2.mul_mul_conjTranspose_same P_M
  have hρ_cov_ppt : IsPPT ρ_cov := by
    refine ⟨hρ.1.mul_mul_conjTranspose_same Q_M, ?_⟩
    have hPT_eq : partialTransposeB ρ_cov = Q_M * partialTransposeB ρ * Q_Mᴴ := by
      ext p q
      change ρ_cov (p.1, q.2) (q.1, p.2) = (Q_M * partialTransposeB ρ * Q_Mᴴ) p q
      dsimp [ρ_cov, Q_M]
      rw [hdiag_conj, hdiag_conj]
      by_cases hpq : p = q
      · subst hpq; rfl
      · have hneq_cross : (p.1, q.2) ≠ (q.1, p.2) := fun h => hpq (hcross_eq_imp p q h)
        by_cases hp : p ∈ M
        · simp only [hp, not_true_eq_false, ↓reduceIte, zero_mul]
          by_cases h1M : (p.1, q.2) ∈ M
          · simp [h1M]
          · by_cases h2M : (q.1, p.2) ∈ M
            · simp [h2M]
            · simp [h1M, h2M, (hoff_PT_M p hp q hpq).1]
        · by_cases hq : q ∈ M
          · have hqp : q ≠ p := Ne.symm hpq
            simp only [hq, not_true_eq_false, ↓reduceIte, mul_zero]
            by_cases h1M : (p.1, q.2) ∈ M
            · simp [h1M]
            · by_cases h2M : (q.1, p.2) ∈ M
              · simp [h2M]
              · simp [h1M, h2M, (hoff_PT_M q hq p hqp).2]
          · simp only [hp, hq, not_false_eq_true, ↓reduceIte, one_mul, mul_one]
            change _ = ρ (p.1, q.2) (q.1, p.2)
            by_cases h1M : (p.1, q.2) ∈ M
            · simp [h1M, (hoff_M (p.1, q.2) h1M (q.1, p.2) hneq_cross).1]
            · by_cases h2M : (q.1, p.2) ∈ M
              · simp [h1M, h2M, (hoff_M (q.1, p.2) h2M (p.1, q.2) hneq_cross.symm).2]
              · simp [h1M, h2M]
    rw [hPT_eq]
    exact hρ.2.mul_mul_conjTranspose_same Q_M
  have hS_M : IsSeparable ρ_M :=
    (isSeparable_of_isPPT_grid_matching M
      (fun p hp q hq hor => hiso p hp q (hME hq) hor)
      hρ_M_ppt
      (fun p hp => by dsimp [ρ_M, P_M]; rw [hdiag_conj]; simp [hp])).2
  have hS_cov : InSchmidtCone (max k₁ k₂) ρ_cov :=
    inSchmidtCone_of_isPPT_bipartite_grid_cover hR hC hρ_cov_ppt fun i hiR j hjC => by
      dsimp [ρ_cov, Q_M]
      rw [hdiag_conj]
      by_cases hm : (i, j) ∈ M
      · simp [hm]
      · have hnotE : (i, j) ∉ E := fun hE => by
          rcases hcover (i, j) hE with h1 | h2 | h3
          · exact hiR h1
          · exact hjC h2
          · exact hm h3
        simp [hm, hsupp (i, j) hnotE]
  rw [hsplit]
  exact inSchmidtCone_add
    (inSchmidtCone_mono (Nat.le_max_left (max k₁ k₂) 1) hS_cov)
    (inSchmidtCone_mono (Nat.le_max_right (max k₁ k₂) 1) hS_M)

end TruthMines.QuquartPPTSchmidtNumber
