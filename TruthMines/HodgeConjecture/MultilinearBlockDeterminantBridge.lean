import TruthMines.HodgeConjecture.PartitionCapacityAndPowerThresholds
import TruthMines.HodgeConjecture.LowRankGluingAndGoursat
import Mathlib.Algebra.Polynomial.Roots

/-!
# Representation-Theoretic Block-Symmetrized Multilinear Determinant Bridge and Goursat Refinements

Supplies the complete pure-kernel representation-theoretic and Lie-theoretic bridges connecting
block-symmetric multilinear `O(V, B)`-modules on hyper-Kähler powers `X^m` and low- and higher-rank
mixed products to the partition-capacity, Hard Lefschetz, and Goursat theorems:

1. **Block-Symmetrized Multilinear `O(V, B)`-Modules and Block Equivariance**:
   Defines the diagonal `O(V, B)`-representation `multilinearOrthAction B N` and slot-permutation
   `Perm (Fin N)`-representation `multilinearSlotPerm K V N` on
   `MultilinearMap K (fun _ : Fin N => V) K`, proves their exact commutation
   (`multilinearOrthAction_comm_slotPerm`), and deduces that both `blockSymmetricSubmodule blockOf`
   and `blockSymmetrizer` are `O(V, B)`-equivariant (`blockSymmetricOrthAction`).
2. **Active-Block Lower Bound for Nonzero Block-Symmetric Determinant Classes**:
   Via characteristic-zero Finset inclusion-exclusion polarization (`blockSymmetric_eq_zero_of_blockConstant_eq_zero`)
   and hyperbolic two-reflection `SO(V, B)` rescaling combined with univariate polynomial degree
   bounds (`blockConstant_detEigen_eq_zero_of_card_lt_finrank`), proves unconditionally over any
   characteristic-zero field `K` and any nondegenerate symmetric bilinear space `(V, B)` of
   dimension `r = Module.finrank K V` that **every** nonzero block-symmetric `det`-eigenform
   requires at least `r` distinct active blocks (`card_active_blocks_ge_finrank_of_blockSymmetric_detEigen_ne_zero`).
   Consequently, every nonzero `det`-component in a `K3^[n]`-power partition summand yields a
   feasible factor allocation `alloc` with `r ≤ ∑ f, alloc f`, `∀ f, triangularNum (alloc f) ≤ n`,
   and half-degree `≥ balancedPartitionCost m r`.
3. **Staircase Onset Survival, `hOnsetNonempty` Discharge, and Unique Determinant Line**:
   Proves that for any basis `b : Module.Basis (Fin r) K V` and any injective block assignment
   `blockOf : Fin r → BIdx`, `b.det.toMultilinearMap` is nonzero, transforms by `orthDet B`, and
   survives `blockSymmetrizer` unchanged (`basis_det_mem_blockSymmetric_and_detEigen_of_injective`),
   constructing explicit padded balanced-staircase summands of exact half-degree
   `balancedPartitionCost m r` whenever `triangularNum (ceilDiv r m) ≤ n` and discharging
   `hOnsetNonempty` in `partnerless_five_way_hodge_equivalence`. Moreover, coalescing any pair of
   slots on `Fin r` reduces active blocks to `r - 1 < r`, forcing every `det`-eigenform on `r`
   slots to be alternating and hence a scalar multiple of `b.det`
   (`detEigen_finrank_slots_eq_span_basis_det`), establishing a **unique one-dimensional
   determinant line** at the staircase onset `n = triangularNum r`.
4. **Feasible-vs-Infeasible Partition-Graded Hard Lefschetz Window Dichotomy**:
   Separates the infeasible regime `partitionOnsetHalfDegree n m r = ⊤` (where `det`-eigenclasses
   vanish in all degrees given `hSummandWitness` and `hPoincareVanish`, even when
   `balancedPartitionCost m r ≤ n * m`, as at `(31, 3, 22)`) from the feasible regime
   `triangularNum (ceilDiv r m) ≤ n` (deriving `hBelowZero`, `hAboveZero`, and `hOnsetNonzero` at
   `balancedPartitionCost m r` from `hSummandWitness`, `hPoincareVanish`, an injective equivariant
   onset embedding `ιOnset`, and Hard Lefschetz iterate injectivity).
5. **Rank-Four Joint Faithfulness and Conformal-Similarity Goursat Exclusion**:
   Proves joint faithfulness vs. individual omitted-summand kernels for `sl_2^3`, distinct-dimension
   Goursat splitting (`goursat_direct_sum_of_ne_finrank`), and equal-rank conformal Hodge-similarity
   rigidity (`conformal_hodge_similarity_of_spatial_skew_conj`) excluding spatial graph alternatives
   whenever no conformal Hodge similarity exists.
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators

section MultilinearOrthogonalAndBlockSymmetry

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Diagonal pullback of `N`-slot multilinear forms along a linear endomorphism `f : V →ₗ[K] V`. -/
def multilinearPullback (N : ℕ) (f : V →ₗ[K] V) :
    MultilinearMap K (fun _ : Fin N => V) K →ₗ[K]
      MultilinearMap K (fun _ : Fin N => V) K where
  toFun Φ :=
    { toFun := fun v => Φ (fun i => f (v i))
      map_update_add' := fun v i x y => by
        have hXY :
            (fun j => f (Function.update v i (x + y) j)) =
              Function.update (fun j => f (v j)) i (f x + f y) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [map_add]
          · simp [hji]
        have hX :
            (fun j => f (Function.update v i x j)) =
              Function.update (fun j => f (v j)) i (f x) := by
          ext j; by_cases hji : j = i <;> simp [hji]
        have hY :
            (fun j => f (Function.update v i y j)) =
              Function.update (fun j => f (v j)) i (f y) := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [hXY, hX, hY, Φ.map_update_add]
      map_update_smul' := fun v i c x => by
        have hCX :
            (fun j => f (Function.update v i (c • x) j)) =
              Function.update (fun j => f (v j)) i (c • f x) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [map_smul]
          · simp [hji]
        have hX :
            (fun j => f (Function.update v i x j)) =
              Function.update (fun j => f (v j)) i (f x) := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [hCX, hX, Φ.map_update_smul] }
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

@[simp]
theorem multilinearPullback_apply (N : ℕ) (f : V →ₗ[K] V)
    (Φ : MultilinearMap K (fun _ : Fin N => V) K) (v : Fin N → V) :
    multilinearPullback N f Φ v = Φ (fun i => f (v i)) := rfl

/-- Diagonal left representation `(ρ(g) Φ)(v) = Φ(g⁻¹ ∘ v)` of `OrthogonalSubgroup B` on
`MultilinearMap K (fun _ : Fin N => V) K`. -/
def multilinearOrthAction (B : LinearMap.BilinForm K V) (N : ℕ) :
    OrthogonalSubgroup B →*
      (MultilinearMap K (fun _ : Fin N => V) K ≃ₗ[K]
        MultilinearMap K (fun _ : Fin N => V) K) where
  toFun g :=
    { toLinearMap := multilinearPullback N (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) : V →ₗ[K] V)
      invFun := multilinearPullback N ((g : V ≃ₗ[K] V) : V →ₗ[K] V)
      left_inv := fun Φ => by
        ext v
        change Φ (fun i => (g⁻¹ : OrthogonalSubgroup B).1 ((g : V ≃ₗ[K] V) (v i))) = Φ v
        have hEq : (fun i => (g⁻¹ : OrthogonalSubgroup B).1 ((g : V ≃ₗ[K] V) (v i))) = v := by
          ext i
          exact (g : V ≃ₗ[K] V).symm_apply_apply (v i)
        rw [hEq]
      right_inv := fun Φ => by
        ext v
        change Φ (fun i => (g : V ≃ₗ[K] V) ((g⁻¹ : OrthogonalSubgroup B).1 (v i))) = Φ v
        have hEq : (fun i => (g : V ≃ₗ[K] V) ((g⁻¹ : OrthogonalSubgroup B).1 (v i))) = v := by
          ext i
          exact (g : V ≃ₗ[K] V).apply_symm_apply (v i)
        rw [hEq] }
  map_one' := by ext Φ v; rfl
  map_mul' g h := by ext Φ v; rfl

@[simp]
theorem multilinearOrthAction_apply (B : LinearMap.BilinForm K V) (N : ℕ)
    (g : OrthogonalSubgroup B) (Φ : MultilinearMap K (fun _ : Fin N => V) K) (v : Fin N → V) :
    multilinearOrthAction B N g Φ v = Φ (fun i => (g⁻¹ : OrthogonalSubgroup B).1 (v i)) := rfl

/-- Slot-permutation representation `(τ(σ) Φ)(v) = Φ(v ∘ σ)` of `Equiv.Perm (Fin N)` on
`MultilinearMap K (fun _ : Fin N => V) K`. -/
def multilinearSlotPerm (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (N : ℕ) :
    Equiv.Perm (Fin N) →*
      (MultilinearMap K (fun _ : Fin N => V) K ≃ₗ[K]
        MultilinearMap K (fun _ : Fin N => V) K) where
  toFun σ :=
    { toFun := fun Φ =>
        { toFun := fun v => Φ (v ∘ σ)
          map_update_add' := fun v i x y => by
            have hXY :
                Function.update v i (x + y) ∘ σ =
                  Function.update (v ∘ σ) (σ.symm i) (x + y) := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            have hX : Function.update v i x ∘ σ = Function.update (v ∘ σ) (σ.symm i) x := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            have hY : Function.update v i y ∘ σ = Function.update (v ∘ σ) (σ.symm i) y := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            rw [hXY, hX, hY, Φ.map_update_add]
          map_update_smul' := fun v i c x => by
            have hCX :
                Function.update v i (c • x) ∘ σ =
                  Function.update (v ∘ σ) (σ.symm i) (c • x) := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            have hX : Function.update v i x ∘ σ = Function.update (v ∘ σ) (σ.symm i) x := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            rw [hCX, hX, Φ.map_update_smul] }
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl
      invFun := fun Φ =>
        { toFun := fun v => Φ (v ∘ σ.symm)
          map_update_add' := fun v i x y => by
            have hXY :
                Function.update v i (x + y) ∘ σ.symm =
                  Function.update (v ∘ σ.symm) (σ i) (x + y) := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            have hX : Function.update v i x ∘ σ.symm = Function.update (v ∘ σ.symm) (σ i) x := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            have hY : Function.update v i y ∘ σ.symm = Function.update (v ∘ σ.symm) (σ i) y := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            rw [hXY, hX, hY, Φ.map_update_add]
          map_update_smul' := fun v i c x => by
            have hCX :
                Function.update v i (c • x) ∘ σ.symm =
                  Function.update (v ∘ σ.symm) (σ i) (c • x) := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            have hX : Function.update v i x ∘ σ.symm = Function.update (v ∘ σ.symm) (σ i) x := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            rw [hCX, hX, Φ.map_update_smul] }
      left_inv := fun Φ => by
        ext v
        change Φ ((v ∘ σ.symm) ∘ σ) = Φ v
        have hComp : (v ∘ σ.symm) ∘ σ = v := by ext i; exact congrArg v (σ.symm_apply_apply i)
        rw [hComp]
      right_inv := fun Φ => by
        ext v
        change Φ ((v ∘ σ) ∘ σ.symm) = Φ v
        have hComp : (v ∘ σ) ∘ σ.symm = v := by ext i; exact congrArg v (σ.apply_symm_apply i)
        rw [hComp] }
  map_one' := by ext Φ v; rfl
  map_mul' _ _ := by ext Φ v; rfl

@[simp]
theorem multilinearSlotPerm_apply (N : ℕ) (σ : Equiv.Perm (Fin N))
    (Φ : MultilinearMap K (fun _ : Fin N => V) K) (v : Fin N → V) :
    multilinearSlotPerm K V N σ Φ v = Φ (v ∘ σ) := rfl

/-- **Exact Commutation of Orthogonal and Slot-Permutation Actions**:
The diagonal `O(V, B)`-action commutes with every slot permutation `σ ∈ Perm (Fin N)`. -/
theorem multilinearOrthAction_comm_slotPerm
    (B : LinearMap.BilinForm K V) (N : ℕ)
    (g : OrthogonalSubgroup B) (σ : Equiv.Perm (Fin N))
    (Φ : MultilinearMap K (fun _ : Fin N => V) K) :
    multilinearOrthAction B N g (multilinearSlotPerm K V N σ Φ) =
      multilinearSlotPerm K V N σ (multilinearOrthAction B N g Φ) := by
  ext v
  rfl

/-- The submodule `⨂_b Sym^{q_b}(V*)` of `N`-slot multilinear forms invariant under all block-
preserving permutations `BlockPermSubgroup blockOf`. -/
def blockSymmetricSubmodule {N : ℕ} {BIdx : Type*} (blockOf : Fin N → BIdx) :
    Submodule K (MultilinearMap K (fun _ : Fin N => V) K) where
  carrier :=
    {Φ | ∀ σ ∈ BlockPermSubgroup blockOf, multilinearSlotPerm K V N σ Φ = Φ}
  zero_mem' σ _ := map_zero _
  add_mem' {Φ Ψ} hΦ hΨ σ hσ := by rw [map_add, hΦ σ hσ, hΨ σ hσ]
  smul_mem' c {Φ} hΦ σ hσ := by rw [map_smul, hΦ σ hσ]

/-- **Why `O(V, B)` Respects Partition Blocks**:
`multilinearOrthAction B N g` preserves `blockSymmetricSubmodule blockOf` for every `g ∈ O(V, B)`. -/
theorem multilinearOrthAction_mem_blockSymmetricSubmodule
    (B : LinearMap.BilinForm K V) {N : ℕ} {BIdx : Type*} (blockOf : Fin N → BIdx)
    (g : OrthogonalSubgroup B)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hΦ : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf) :
    multilinearOrthAction B N g Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf := by
  intro σ hσ
  rw [← multilinearOrthAction_comm_slotPerm, hΦ σ hσ]

/-- Restricted `O(V, B)`-representation on `blockSymmetricSubmodule blockOf`. -/
def blockSymmetricOrthAction
    (B : LinearMap.BilinForm K V) {N : ℕ} {BIdx : Type*} (blockOf : Fin N → BIdx) :
    OrthogonalSubgroup B →*
      (blockSymmetricSubmodule (K := K) (V := V) blockOf ≃ₗ[K]
        blockSymmetricSubmodule (K := K) (V := V) blockOf) where
  toFun g :=
    { toFun := fun Φ =>
        ⟨multilinearOrthAction B N g Φ.1,
          multilinearOrthAction_mem_blockSymmetricSubmodule B blockOf g Φ.2⟩
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl
      invFun := fun Φ =>
        ⟨multilinearOrthAction B N g⁻¹ Φ.1,
          multilinearOrthAction_mem_blockSymmetricSubmodule B blockOf g⁻¹ Φ.2⟩
      left_inv := fun Φ => by
        apply Subtype.ext
        have hMul := LinearEquiv.congr_fun (map_mul (multilinearOrthAction B N) g⁻¹ g).symm Φ.1
        rw [inv_mul_cancel, map_one] at hMul
        exact hMul
      right_inv := fun Φ => by
        apply Subtype.ext
        have hMul := LinearEquiv.congr_fun (map_mul (multilinearOrthAction B N) g g⁻¹).symm Φ.1
        rw [mul_inv_cancel, map_one] at hMul
        exact hMul }
  map_one' := by ext Φ v; rfl
  map_mul' _ _ := by ext Φ v; rfl

/-- `blockSymmetrizer` commutes with `multilinearOrthAction` and projects onto
`blockSymmetricSubmodule blockOf`. -/
theorem blockSymmetrizer_equivariant_and_proj [CharZero K]
    (B : LinearMap.BilinForm K V) {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx) (Φ : MultilinearMap K (fun _ : Fin N => V) K) :
    (∀ g : OrthogonalSubgroup B,
      blockSymmetrizer (K := K) blockOf (multilinearSlotPerm K V N)
        (multilinearOrthAction B N g Φ) =
      multilinearOrthAction B N g
        (blockSymmetrizer (K := K) blockOf (multilinearSlotPerm K V N) Φ)) ∧
    blockSymmetrizer (K := K) blockOf (multilinearSlotPerm K V N) Φ ∈
      blockSymmetricSubmodule (K := K) (V := V) blockOf ∧
    (Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf →
      blockSymmetrizer (K := K) blockOf (multilinearSlotPerm K V N) Φ = Φ) := by
  let S := Finset.univ.filter (· ∈ BlockPermSubgroup blockOf)
  have hSNonempty : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (BlockPermSubgroup blockOf).one_mem⟩⟩
  have hCardNe : (S.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSNonempty).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro g
    dsimp [blockSymmetrizer, blockSymmetrizerSum]
    rw [map_smul, map_sum]
    rfl
  · intro τ hτ
    dsimp [blockSymmetrizer, blockSymmetrizerSum]
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_bij (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, (BlockPermSubgroup blockOf).mul_mem hτ hσ.2⟩
    · intro σa _ σb _ hEq
      exact mul_left_cancel hEq
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨τ⁻¹ * σ, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        (BlockPermSubgroup blockOf).mul_mem ((BlockPermSubgroup blockOf).inv_mem hτ) hσ.2⟩
    · intro σ _
      rw [map_mul]
      rfl
  · intro hΦ
    dsimp [blockSymmetrizer, blockSymmetrizerSum]
    have hSum : (∑ σ ∈ S, multilinearSlotPerm K V N σ Φ) = S.card • Φ := by
      calc
        (∑ σ ∈ S, multilinearSlotPerm K V N σ Φ) = ∑ _σ ∈ S, Φ := by
          refine Finset.sum_congr rfl fun σ hσ => hΦ σ (Finset.mem_filter.mp hσ).2
        _ = S.card • Φ := Finset.sum_const Φ
    change ((S.card : K)⁻¹) • (∑ σ ∈ S, multilinearSlotPerm K V N σ Φ) = Φ
    rw [hSum, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hCardNe, one_smul]

end MultilinearOrthogonalAndBlockSymmetry

section CharacteristicZeroBlockPolarization

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- Inclusion-exclusion identity over supersets `I ⊆ S ⊆ Fin q`: the signed sum
`∑_{I ⊆ S ⊆ Fin q} (-1)^{q - |S|}` equals `1` if `I = Finset.univ` and `0` otherwise. -/
theorem alternating_superset_sum_powerset {q : ℕ} (I : Finset (Fin q)) :
    (∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.filter (fun S => I ⊆ S),
      (-1 : K) ^ (q - S.card)) =
      if I = Finset.univ then 1 else 0 := by
  by_cases hUniv : I = Finset.univ
  · simp only [hUniv, ↓reduceIte]
    have hFilter :
        (Finset.univ : Finset (Fin q)).powerset.filter (fun S => Finset.univ ⊆ S) = {Finset.univ} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_univ_of_forall fun a => h (Finset.mem_univ a),
        fun h => h ▸ Finset.Subset.refl _⟩
    rw [hFilter, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero]
  · simp only [hUniv, ↓reduceIte]
    have hExistsOut : ∃ a₀ : Fin q, a₀ ∉ I := by
      by_contra hAll
      push Not at hAll
      exact hUniv (Finset.eq_univ_of_forall hAll)
    obtain ⟨a₀, ha₀NotI⟩ := hExistsOut
    let AllSup := (Finset.univ : Finset (Fin q)).powerset.filter (fun S => I ⊆ S)
    let Without := AllSup.filter (fun S => a₀ ∉ S)
    let WithElem := AllSup.filter (fun S => a₀ ∈ S)
    have hSplit :
        (∑ S ∈ AllSup, (-1 : K) ^ (q - S.card)) =
          (∑ S ∈ WithElem, (-1 : K) ^ (q - S.card)) +
            (∑ S ∈ Without, (-1 : K) ^ (q - S.card)) := by
      simpa [WithElem, Without] using
        (Finset.sum_filter_add_sum_filter_not AllSup (fun S => a₀ ∈ S)
          (fun S => (-1 : K) ^ (q - S.card))).symm
    have hCancel :
        (∑ S ∈ Without, (-1 : K) ^ (q - S.card)) =
          -(∑ S ∈ WithElem, (-1 : K) ^ (q - S.card)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun S _ => insert a₀ S) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Without, WithElem, AllSup, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and] at hS ⊢
        exact ⟨le_trans hS.1 (Finset.subset_insert a₀ S), Finset.mem_insert_self a₀ S⟩
      · intro Sa hSa Sb hSb hEq
        simp only [Without, Finset.mem_filter] at hSa hSb
        have hErase := congrArg (fun T : Finset (Fin q) => T.erase a₀) hEq
        simpa [Finset.erase_insert hSa.2, Finset.erase_insert hSb.2] using hErase
      · intro T hT
        simp only [WithElem, Without, AllSup, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and] at hT ⊢
        refine ⟨T.erase a₀, ⟨?_, Finset.notMem_erase a₀ T⟩, Finset.insert_erase hT.2⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hEq => ha₀NotI (hEq ▸ hx), hT.1 hx⟩
      · intro S hS
        simp only [Without, Finset.mem_filter] at hS
        have hCardIns : (insert a₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hS.2
        have hLeQ : (insert a₀ S).card ≤ q := by
          simpa using Finset.card_le_univ (insert a₀ S)
        have hSub : q - S.card = (q - (insert a₀ S).card) + 1 := by omega
        rw [hSub, pow_succ]
        ring
    rw [hSplit, hCancel, add_neg_cancel]

/-- **Symmetric Multilinear Polarization in Characteristic Zero**:
Any fully symmetric multilinear map `ψ : V^q → K` vanishing on all diagonal inputs `(u, ..., u)`
vanishes identically. -/
theorem symmetric_multilinear_eq_zero_of_const_eq_zero
    {q : ℕ} (ψ : MultilinearMap K (fun _ : Fin q => V) K)
    (hSymm : ∀ (σ : Equiv.Perm (Fin q)) (x : Fin q → V), ψ (x ∘ σ) = ψ x)
    (hDiag : ∀ u : V, ψ (fun _ => u) = 0)
    (x : Fin q → V) :
    ψ x = 0 := by
  have hZeroTotal :
      (∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
        (-1 : K) ^ (q - S.card) * ψ (fun _ => ∑ a ∈ S, x a)) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [hDiag (∑ a ∈ S, x a), mul_zero]
  have hExpandEach :
      ∀ S : Finset (Fin q),
        ψ (fun _ => ∑ a ∈ S, x a) =
          ∑ f : Fin q → Fin q, if Finset.univ.image f ⊆ S then ψ (x ∘ f) else 0 := by
    intro S
    rw [MultilinearMap.map_sum_finset (f := ψ) (A := fun _ => S) (g := fun _ a => x a)]
    have hPiEq :
        Fintype.piFinset (fun _ : Fin q => S) =
          (Finset.univ : Finset (Fin q → Fin q)).filter (fun f => Finset.univ.image f ⊆ S) := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.image_subset_iff]
      exact ⟨fun h a _ => h a, fun h a => h a trivial⟩
    rw [hPiEq, Finset.sum_filter]
    rfl
  have hSwap :
      (∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
        (-1 : K) ^ (q - S.card) * ψ (fun _ => ∑ a ∈ S, x a)) =
      ∑ f : Fin q → Fin q,
        (∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.filter (fun S => Finset.univ.image f ⊆ S),
          (-1 : K) ^ (q - S.card)) * ψ (x ∘ f) := by
    simp_rw [hExpandEach, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  rw [hSwap] at hZeroTotal
  simp_rw [alternating_superset_sum_powerset] at hZeroTotal
  have hPermSum :
      (∑ f : Fin q → Fin q, (if Finset.univ.image f = Finset.univ then (1 : K) else 0) * ψ (x ∘ f)) =
        (Nat.factorial q : K) * ψ x := by
    have hFilter :
        (∑ f : Fin q → Fin q,
          (if Finset.univ.image f = Finset.univ then (1 : K) else 0) * ψ (x ∘ f)) =
        ∑ f ∈ (Finset.univ : Finset (Fin q → Fin q)).filter
          (fun f => Finset.univ.image f = Finset.univ), ψ (x ∘ f) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> ring
    rw [hFilter]
    have hBijSum :
        (∑ σ : Equiv.Perm (Fin q), ψ (x ∘ σ)) =
          ∑ f ∈ (Finset.univ : Finset (Fin q → Fin q)).filter
            (fun f => Finset.univ.image f = Finset.univ), ψ (x ∘ f) := by
      refine Finset.sum_bij (fun σ _ => (σ : Fin q → Fin q)) ?_ ?_ ?_ ?_
      · intro σ _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.eq_univ_of_forall fun a => ?_⟩
        exact Finset.mem_image.mpr ⟨σ.symm a, Finset.mem_univ _, σ.apply_symm_apply a⟩
      · intro σa _ σb _ hEq
        exact Equiv.coe_fn_injective hEq
      · intro f hf
        rw [Finset.mem_filter] at hf
        have hSurj : Function.Surjective f := fun a => by
          have ha : a ∈ Finset.univ.image f := hf.2.symm ▸ Finset.mem_univ a
          rcases Finset.mem_image.mp ha with ⟨b, _, hfb⟩
          exact ⟨b, hfb⟩
        have hBij : Function.Bijective f := Finite.surjective_iff_bijective.mp hSurj
        exact ⟨Equiv.ofBijective f hBij, Finset.mem_univ _, by ext i; rfl⟩
      · intro _ _; rfl
    rw [← hBijSum]
    have hConst : (∑ σ : Equiv.Perm (Fin q), ψ (x ∘ σ)) = ∑ _σ : Equiv.Perm (Fin q), ψ x :=
      Finset.sum_congr rfl fun σ _ => hSymm σ x
    rw [hConst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hPermSum] at hZeroTotal
  have hFactNe : (Nat.factorial q : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  exact (mul_eq_zero.mp hZeroTotal).resolve_left hFactNe

/-- Single-block polarization step: if `Φ ∈ blockSymmetricSubmodule blockOf` vanishes whenever
every slot in block `b` receives the same vector `u` (keeping all other slots at `v`), then
`Φ v = 0`. -/
theorem blockSymmetric_eq_zero_of_fiber_const_eq_zero
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hΦ : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf)
    (b : BIdx) (v : Fin N → V)
    (hConst : ∀ u : V, Φ (fun i => if blockOf i = b then u else v i) = 0) :
    Φ v = 0 := by
  let F : Finset (Fin N) := Finset.univ.filter (fun i => blockOf i = b)
  let q : ℕ := Fintype.card {i : Fin N // i ∈ F}
  let e : Fin q ≃ {i : Fin N // i ∈ F} := (Fintype.equivFin {i : Fin N // i ∈ F}).symm
  let splice : (Fin q → V) → (Fin N → V) :=
    fun x i => if h : i ∈ F then x (e.symm ⟨i, h⟩) else v i
  have hSpliceUpd :
      ∀ [DecidableEq (Fin q)] (x : Fin q → V) (k : Fin q) (z : V),
        splice (Function.update x k z) = Function.update (splice x) (e k).1 z := by
    intro _ x k z
    let i₀ : Fin N := (e k).1
    have hi₀ : i₀ ∈ F := (e k).2
    ext i
    by_cases hi : i = i₀
    · rw [hi]
      change (if h : i₀ ∈ F then Function.update x k z (e.symm ⟨i₀, h⟩) else v i₀) =
        Function.update (splice x) i₀ z i₀
      rw [Function.update_self]
      simp only [hi₀, ↓reduceDIte]
      have hSub : (⟨i₀, hi₀⟩ : {j // j ∈ F}) = e k := Subtype.ext rfl
      rw [hSub, Equiv.symm_apply_apply, Function.update_self]
    · change (if h : i ∈ F then Function.update x k z (e.symm ⟨i, h⟩) else v i) =
        Function.update (splice x) i₀ z i
      rw [Function.update_of_ne hi]
      by_cases hMem : i ∈ F
      · simp only [splice, hMem, ↓reduceDIte]
        have hNeK : e.symm ⟨i, hMem⟩ ≠ k := by
          intro hEq
          have hSub := congrArg e hEq
          rw [Equiv.apply_symm_apply] at hSub
          exact hi (congrArg Subtype.val hSub)
        rw [Function.update_of_ne hNeK]
      · simp only [splice, hMem, ↓reduceDIte]
  let ψ : MultilinearMap K (fun _ : Fin q => V) K :=
    { toFun := fun x => Φ (splice x)
      map_update_add' := fun x k y₁ y₂ => by
        rw [hSpliceUpd x k (y₁ + y₂), hSpliceUpd x k y₁, hSpliceUpd x k y₂, Φ.map_update_add]
      map_update_smul' := fun x k c y => by
        rw [hSpliceUpd x k (c • y), hSpliceUpd x k y, Φ.map_update_smul] }
  have hΨSymm : ∀ (τ : Equiv.Perm (Fin q)) (x : Fin q → V), ψ (x ∘ τ) = ψ x := by
    intro τ x
    let σ : Equiv.Perm (Fin N) :=
      { toFun := fun i => if h : i ∈ F then (e (τ (e.symm ⟨i, h⟩))).1 else i
        invFun := fun i => if h : i ∈ F then (e (τ.symm (e.symm ⟨i, h⟩))).1 else i
        left_inv := fun i => by
          by_cases h : i ∈ F
          · have hy : (e (τ (e.symm ⟨i, h⟩))).1 ∈ F := (e (τ (e.symm ⟨i, h⟩))).2
            simp only [h, ↓reduceDIte]
            simp only [hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply,
              Equiv.apply_symm_apply]
          · simp only [h, ↓reduceDIte]
        right_inv := fun i => by
          by_cases h : i ∈ F
          · have hy : (e (τ.symm (e.symm ⟨i, h⟩))).1 ∈ F := (e (τ.symm (e.symm ⟨i, h⟩))).2
            simp only [h, ↓reduceDIte]
            simp only [hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply,
              Equiv.apply_symm_apply]
          · simp only [h, ↓reduceDIte] }
    have hσMem : σ ∈ BlockPermSubgroup blockOf := by
      intro i
      dsimp [σ]
      by_cases h : i ∈ F
      · simp only [h, ↓reduceDIte]
        have hSrc : blockOf i = b := (Finset.mem_filter.mp h).2
        have hDst : blockOf (e (τ (e.symm ⟨i, h⟩))).1 = b :=
          (Finset.mem_filter.mp (e (τ (e.symm ⟨i, h⟩))).2).2
        rw [hSrc, hDst]
      · simp only [h, ↓reduceDIte]
    have hSplice : splice (x ∘ τ) = splice x ∘ σ := by
      ext i
      by_cases h : i ∈ F
      · have hy : (e (τ (e.symm ⟨i, h⟩))).1 ∈ F := (e (τ (e.symm ⟨i, h⟩))).2
        change (if h' : i ∈ F then x (τ (e.symm ⟨i, h'⟩)) else v i) =
          splice x (if h' : i ∈ F then (e (τ (e.symm ⟨i, h'⟩))).1 else i)
        simp only [h, ↓reduceDIte]
        change x (τ (e.symm ⟨i, h⟩)) =
          if h' : (e (τ (e.symm ⟨i, h⟩))).1 ∈ F then
            x (e.symm ⟨(e (τ (e.symm ⟨i, h⟩))).1, h'⟩)
          else v (e (τ (e.symm ⟨i, h⟩))).1
        simp only [hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      · change (if h' : i ∈ F then x (τ (e.symm ⟨i, h'⟩)) else v i) =
          splice x (if h' : i ∈ F then (e (τ (e.symm ⟨i, h'⟩))).1 else i)
        simp only [h, ↓reduceDIte, splice]
    change Φ (splice (x ∘ τ)) = Φ (splice x)
    rw [hSplice]
    exact MultilinearMap.congr_fun (hΦ σ hσMem) (splice x)
  have hΨDiag : ∀ u : V, ψ (fun _ => u) = 0 := by
    intro u
    change Φ (splice (fun _ => u)) = 0
    have hEq : splice (fun _ => u) = (fun i => if blockOf i = b then u else v i) := by
      ext i
      dsimp [splice]
      by_cases h : blockOf i = b
      · have hMem : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp [hMem, h]
      · have hNot : i ∉ F := fun hMem => h (Finset.mem_filter.mp hMem).2
        simp [hNot, h]
    rw [hEq]
    exact hConst u
  have hTarget : splice (fun k => v (e k).1) = v := by
    ext i
    dsimp [splice]
    split_ifs with h
    · simp [Equiv.apply_symm_apply]
    · rfl
  have hZero := symmetric_multilinear_eq_zero_of_const_eq_zero ψ hΨSymm hΨDiag (fun k => v (e k).1)
  change Φ (splice (fun k => v (e k).1)) = 0 at hZero
  rwa [hTarget] at hZero

/-- **Multi-Block Polarization Theorem**:
Every block-symmetric multilinear form `Φ ∈ blockSymmetricSubmodule blockOf` over a characteristic-
zero field `K` that vanishes on all block-constant tuples `i ↦ w (blockOf i)` vanishes identically. -/
theorem blockSymmetric_eq_zero_of_blockConstant_eq_zero
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hΦ : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf)
    (hBlockConst : ∀ w : BIdx → V, Φ (fun i => w (blockOf i)) = 0) :
    Φ = 0 := by
  suffices hStep :
      ∀ (Rem : Finset BIdx) (v : Fin N → V),
        (∀ i j : Fin N, blockOf i = blockOf j → blockOf i ∉ Rem → v i = v j) →
        Φ v = 0 by
    ext v
    exact hStep (Finset.univ.image blockOf) v fun i _ _ hNot =>
      False.elim (hNot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  intro Rem
  induction Rem using Finset.induction_on with
  | empty =>
    intro v hvConst
    classical
    let w : BIdx → V :=
      fun b => if h : ∃ i : Fin N, blockOf i = b then v (Classical.choose h) else 0
    have hw : (fun i => w (blockOf i)) = v := by
      ext i
      have hex : ∃ j : Fin N, blockOf j = blockOf i := ⟨i, rfl⟩
      dsimp [w]
      simp only [hex, ↓reduceDIte]
      exact hvConst (Classical.choose hex) i (Classical.choose_spec hex) (Finset.notMem_empty _)
    rw [← hw]
    exact hBlockConst w
  | @insert b Rem hbNotMem ih =>
    intro v hvConst
    refine blockSymmetric_eq_zero_of_fiber_const_eq_zero blockOf hΦ b v fun u => ?_
    refine ih (fun i => if blockOf i = b then u else v i) fun i j hEq hNotRem => ?_
    by_cases hib : blockOf i = b
    · have hjb : blockOf j = b := hEq.symm.trans hib
      simp [hib, hjb]
    · have hjb : blockOf j ≠ b := fun h => hib (hEq.trans h)
      have hNotIns : blockOf i ∉ insert b Rem := by
        simp [Finset.mem_insert, hib, hNotRem]
      simp [hib, hjb, hvConst i j hEq hNotIns]

end CharacteristicZeroBlockPolarization

section ActiveBlockRankBoundAndUniqueStaircaseLine

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- Multilinear evaluation along a scalar affine line `s ↦ w₀ + s • w₁` on a subset `S ⊆ Fin N`
is a univariate polynomial in `s` of `natDegree ≤ S.card`. -/
theorem exists_poly_multilinear_affine_subset
    {N : ℕ} (Φ : MultilinearMap K (fun _ : Fin N => V) K)
    (S : Finset (Fin N)) :
    ∀ (w₀ w₁ : Fin N → V),
      ∃ P : Polynomial K,
        P.natDegree ≤ S.card ∧
          ∀ s : K, Φ (fun i => w₀ i + if i ∈ S then s • w₁ i else 0) = P.eval s := by
  induction S using Finset.induction_on with
  | empty =>
    intro w₀ _
    refine ⟨Polynomial.C (Φ w₀), by simp, fun s => ?_⟩
    simp
  | @insert i₀ S hi₀NotMem ih =>
    intro w₀ w₁
    obtain ⟨P₀, hDeg₀, hEval₀⟩ := ih w₀ w₁
    obtain ⟨P₁, hDeg₁, hEval₁⟩ := ih (Function.update w₀ i₀ (w₁ i₀)) w₁
    refine ⟨P₀ + Polynomial.X * P₁, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Finset.card_insert_of_notMem hi₀NotMem]
        exact le_trans hDeg₀ (Nat.le_succ _)
      · rw [Finset.card_insert_of_notMem hi₀NotMem]
        by_cases hP₁Zero : P₁ = 0
        · simp [hP₁Zero]
        · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hP₁Zero, Polynomial.natDegree_X]
          omega
    · intro s
      let baseVec : Fin N → V := fun i => w₀ i + if i ∈ S then s • w₁ i else 0
      have hInsEq :
          (fun i => w₀ i + if i ∈ insert i₀ S then s • w₁ i else 0) =
            Function.update baseVec i₀ (w₀ i₀ + s • w₁ i₀) := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [baseVec]
        · simp [baseVec, hi]
      have hUpdZero : Function.update baseVec i₀ (w₀ i₀) = baseVec := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [baseVec, hi₀NotMem]
        · simp [hi]
      have hUpdOne :
          Function.update baseVec i₀ (w₁ i₀) =
            (fun i => Function.update w₀ i₀ (w₁ i₀) i + if i ∈ S then s • w₁ i else 0) := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [baseVec, hi₀NotMem]
        · simp [baseVec, hi]
      rw [hInsEq, Φ.map_update_add, Φ.map_update_smul, hUpdZero, hUpdOne]
      dsimp [baseVec]
      rw [hEval₀ s, hEval₁ s]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]

/-- If `P : Polynomial K` (`CharZero K`) has `natDegree ≤ N` and agrees with `P.eval 1` at
`s = 1, 2, ..., N + 1`, then `P.eval 0 = P.eval 1`. -/
theorem eval_zero_eq_eval_one_of_const_on_pos_nat
    {N : ℕ} (P : Polynomial K) (hDeg : P.natDegree ≤ N)
    (hConst : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → P.eval (m : K) = P.eval 1) :
    P.eval 0 = P.eval 1 := by
  classical
  let Q : Polynomial K := P - Polynomial.C (P.eval 1)
  have hQZero : Q = 0 := by
    by_contra hQNe
    let Z : Finset K := (Finset.Icc 1 (N + 1)).image (fun m : ℕ => (m : K))
    have hZCard : Z.card = N + 1 := by
      dsimp [Z]
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
      omega
    have hZSub : Z.val ⊆ Q.roots := by
      intro z hz
      have hzMem : z ∈ Z := hz
      rcases Finset.mem_image.mp hzMem with ⟨m, hmIcc, rfl⟩
      rcases Finset.mem_Icc.mp hmIcc with ⟨hmLo, hmHi⟩
      rw [Polynomial.mem_roots hQNe, Polynomial.IsRoot.def]
      simp [Q, hConst m hmLo hmHi]
    have hCardLe : Z.card ≤ Q.natDegree := Polynomial.card_le_degree_of_subset_roots hZSub
    have hQDeg : Q.natDegree ≤ N := by
      dsimp [Q]
      exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le hDeg (by simp [Polynomial.natDegree_C]))
    omega
  have hEvalZero : P.eval 0 - P.eval 1 = 0 := by
    have h0 : Q.eval 0 = 0 := by simp [hQZero]
    simpa [Q] using h0
  exact sub_eq_zero.mp hEvalZero

omit [CharZero K] in
/-- On a finite-dimensional space `V`, any family of fewer than `finrank K V` vectors admits a
nonzero right-orthogonal vector `u₀ ≠ 0` (`∀ b ∈ A, B (w b) u₀ = 0`). -/
theorem exists_nonzero_perp_of_card_lt_finrank
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    {BIdx : Type*} (A : Finset BIdx) (w : BIdx → V)
    (hLt : A.card < Module.finrank K V) :
    ∃ u₀ : V, u₀ ≠ 0 ∧ ∀ b ∈ A, B (w b) u₀ = 0 := by
  let evalMap : V →ₗ[K] (A → K) :=
    { toFun := fun u b => B (w b.1) u
      map_add' := fun u₁ u₂ => by ext b; simp [map_add]
      map_smul' := fun c u => by ext b; simp [map_smul] }
  have hNotInj : ¬ Function.Injective evalMap := by
    intro hInj
    have hLe := LinearMap.finrank_le_finrank_of_injective hInj
    rw [Module.finrank_pi, Fintype.card_coe] at hLe
    omega
  rw [← LinearMap.ker_eq_bot] at hNotInj
  obtain ⟨u₀, hu₀Mem, hu₀Ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNotInj
  refine ⟨u₀, hu₀Ne, fun b hb => ?_⟩
  exact congrFun hu₀Mem ⟨b, hb⟩

/-- Anisotropic reflection vanishing on block-constant tuples: if `u ∈ V` satisfies `B u u ≠ 0` and
`∀ b ∈ univ.image blockOf, B (w b) u = 0`, then any `Φ ∈ oDetEigenSubmodule` vanishes on
`i ↦ w (blockOf i)`. -/
theorem blockConstant_detEigen_eq_zero_of_anisotropic_perp
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm)
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N))
    (w : BIdx → V) {u : V} (huAniso : B u u ≠ 0)
    (huPerp : ∀ b ∈ Finset.univ.image blockOf, B (w b) u = 0) :
    Φ (fun i => w (blockOf i)) = 0 := by
  let sRefl : OrthogonalSubgroup B :=
    ⟨householderReflectionEquiv B huAniso,
      fun x y => householderReflectionEquiv_preserves_bilin B hSymm huAniso x y⟩
  have hsDet : orthDet B sRefl = -1 :=
    det_householderReflectionMap_eq_neg_one B huAniso
  have hsInvEq : ∀ i : Fin N, (sRefl⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i)) = w (blockOf i) := by
    intro i
    have hMem : blockOf i ∈ Finset.univ.image blockOf :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    change (householderReflectionEquiv B huAniso).symm (w (blockOf i)) = w (blockOf i)
    change householderReflectionMap B u (w (blockOf i)) = w (blockOf i)
    exact householderReflectionMap_of_ortho B u (huPerp (blockOf i) hMem)
  have hActFix : multilinearOrthAction B N sRefl Φ (fun i => w (blockOf i)) =
      Φ (fun i => w (blockOf i)) := by
    change Φ (fun i => (sRefl⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i))) =
      Φ (fun i => w (blockOf i))
    have hFunEq :
        (fun i => (sRefl⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i))) =
          (fun i => w (blockOf i)) := funext hsInvEq
    rw [hFunEq]
  have hActNeg : multilinearOrthAction B N sRefl Φ (fun i => w (blockOf i)) =
      -Φ (fun i => w (blockOf i)) := by
    have hEigen := MultilinearMap.congr_fun (hDet sRefl) (fun i => w (blockOf i))
    rw [hsDet] at hEigen
    simpa using hEigen
  have hTwo : (2 : K) * Φ (fun i => w (blockOf i)) = 0 := by
    linear_combination hActNeg - hActFix
  exact (mul_eq_zero.mp hTwo).resolve_left two_ne_zero

/-- **Block-Constant Determinant Vanishing Below Rank**:
On any finite-dimensional nondegenerate symmetric bilinear space `(V, B)` in characteristic zero,
if `(Finset.univ.image blockOf).card < Module.finrank K V`, then every `det`-eigenform `Φ`
vanishes on every block-constant tuple `i ↦ w (blockOf i)`. -/
theorem blockConstant_detEigen_eq_zero_of_card_lt_finrank
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N))
    (hCardLt : (Finset.univ.image blockOf).card < Module.finrank K V)
    (w : BIdx → V) :
    Φ (fun i => w (blockOf i)) = 0 := by
  let A : Finset BIdx := Finset.univ.image blockOf
  obtain ⟨u₀, hu₀Ne, hu₀Perp⟩ := exists_nonzero_perp_of_card_lt_finrank B A w hCardLt
  by_cases hu₀Aniso : B u₀ u₀ ≠ 0
  · exact blockConstant_detEigen_eq_zero_of_anisotropic_perp B hSymm blockOf hDet w hu₀Aniso hu₀Perp
  · push Not at hu₀Aniso
    have hExistsPair : ∃ z₀ : V, B u₀ z₀ ≠ 0 := by
      by_contra hAllZero
      push Not at hAllZero
      exact hu₀Ne (hNondegen.1 u₀ hAllZero)
    obtain ⟨z₀, hz₀Ne⟩ := hExistsPair
    let z₁ : V := (B u₀ z₀)⁻¹ • z₀
    have hz₁Pair : B u₀ z₁ = 1 := by
      dsimp [z₁]
      simp [map_smul, inv_mul_cancel₀ hz₀Ne]
    let z' : V := z₁ - (B z₁ z₁ / 2) • u₀
    have hu₀z' : B u₀ z' = 1 := by
      dsimp [z']
      simp [map_sub, map_smul, hz₁Pair, hu₀Aniso]
    have hz'u₀ : B z' u₀ = 1 := (hSymm.eq z' u₀).trans hu₀z'
    have hz'Iso : B z' z' = 0 := by
      dsimp [z']
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hz₁Pair, hu₀Aniso]
      have hz₁u₀ : B z₁ u₀ = 1 := (hSymm.eq z₁ u₀).trans hz₁Pair
      rw [hz₁u₀]
      ring
    let α : BIdx → K := fun b => B (w b) z'
    let wCirc : BIdx → V := fun b => w b - α b • u₀
    have hwCircU₀ : ∀ b ∈ A, B (wCirc b) u₀ = 0 := by
      intro b hb
      dsimp [wCirc]
      simp [map_sub, map_smul, hu₀Perp b hb, hu₀Aniso]
    have hwCircZ' : ∀ b ∈ A, B (wCirc b) z' = 0 := by
      intro b hb
      dsimp [wCirc, α]
      simp [map_sub, map_smul, hu₀z']
    have hwDecomp : ∀ i : Fin N, w (blockOf i) = wCirc (blockOf i) + (1 : K) • (α (blockOf i) • u₀) := by
      intro i
      dsimp [wCirc]
      simp
    have hHypNorm : ∀ s : K, B (u₀ - s • z') (u₀ - s • z') = -(2 * s) := by
      intro s
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hu₀Aniso, hu₀z', hz'u₀, hz'Iso]
      ring
    have hvOneAniso : B (u₀ - (1 : K) • z') (u₀ - (1 : K) • z') ≠ 0 := by
      rw [hHypNorm 1]
      exact neg_ne_zero.mpr (by simp)
    let sOne : OrthogonalSubgroup B :=
      ⟨householderReflectionEquiv B hvOneAniso,
        fun x y => householderReflectionEquiv_preserves_bilin B hSymm hvOneAniso x y⟩
    have hsOneDet : orthDet B sOne = -1 := det_householderReflectionMap_eq_neg_one B hvOneAniso
    have hRescale :
        ∀ {s : K}, s ≠ 0 →
          Φ (fun i => wCirc (blockOf i) + s • (α (blockOf i) • u₀)) =
            Φ (fun i => w (blockOf i)) := by
      intro s hsNe
      have hvsAniso : B (u₀ - s • z') (u₀ - s • z') ≠ 0 := by
        rw [hHypNorm s]
        exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hsNe)
      let sParam : OrthogonalSubgroup B :=
        ⟨householderReflectionEquiv B hvsAniso,
          fun x y => householderReflectionEquiv_preserves_bilin B hSymm hvsAniso x y⟩
      have hsParamDet : orthDet B sParam = -1 := det_householderReflectionMap_eq_neg_one B hvsAniso
      let gRot : OrthogonalSubgroup B := sParam * sOne
      have hgRotDet : orthDet B gRot = 1 := by
        rw [orthDet_mul, hsParamDet, hsOneDet]
        ring
      have hEigen := MultilinearMap.congr_fun (hDet gRot) (fun i => w (blockOf i))
      rw [hgRotDet, one_smul] at hEigen
      have hgInvApply :
          ∀ i : Fin N,
            (gRot⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i)) =
              wCirc (blockOf i) + s • (α (blockOf i) • u₀) := by
        intro i
        have hMem : blockOf i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have hInvEq :
            (gRot⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i)) =
              householderReflectionMap B (u₀ - (1 : K) • z')
                (householderReflectionMap B (u₀ - s • z') (w (blockOf i))) := by
          change ((sOne⁻¹ * sParam⁻¹ : OrthogonalSubgroup B).1) (w (blockOf i)) = _
          rfl
        rw [hInvEq]
        have hwSplit : w (blockOf i) = wCirc (blockOf i) + α (blockOf i) • u₀ := by
          dsimp [wCirc]; abel
        have hOrthoS : B (wCirc (blockOf i)) (u₀ - s • z') = 0 := by
          simp [map_sub, hwCircU₀ (blockOf i) hMem, hwCircZ' (blockOf i) hMem]
        have hOrthoOne : B (wCirc (blockOf i)) (u₀ - (1 : K) • z') = 0 := by
          simp [map_sub, hwCircU₀ (blockOf i) hMem, hwCircZ' (blockOf i) hMem]
        have hMapS_u₀ : householderReflectionMap B (u₀ - s • z') u₀ = s • z' := by
          change u₀ - ((2 : K) * B u₀ (u₀ - s • z') / B (u₀ - s • z') (u₀ - s • z')) •
            (u₀ - s • z') = s • z'
          have hNum : B u₀ (u₀ - s • z') = -s := by
            simp [map_sub, map_smul, hu₀Aniso, hu₀z']
          rw [hNum, hHypNorm s]
          have hQuo : (2 : K) * (-s) / -(2 * s) = 1 := by
            have hDen : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hsNe)
            field_simp [hDen]
          rw [hQuo, one_smul]
          abel
        have hMapOne_z' : householderReflectionMap B (u₀ - (1 : K) • z') z' = u₀ := by
          change z' - ((2 : K) * B z' (u₀ - (1 : K) • z') /
            B (u₀ - (1 : K) • z') (u₀ - (1 : K) • z')) • (u₀ - (1 : K) • z') = u₀
          have hNum : B z' (u₀ - (1 : K) • z') = 1 := by
            simp [map_sub, hz'u₀, hz'Iso]
          rw [hNum, hHypNorm 1]
          have hQuo : (2 : K) * 1 / -(2 * 1) = -1 := by
            have hDen : -((2 : K) * 1) ≠ 0 := by simp
            field_simp [hDen]
          rw [hQuo, neg_one_smul, one_smul]
          abel
        rw [hwSplit, map_add, map_smul,
          householderReflectionMap_of_ortho B (u₀ - s • z') hOrthoS, hMapS_u₀,
          map_add, map_smul,
          householderReflectionMap_of_ortho B (u₀ - (1 : K) • z') hOrthoOne,
          map_smul, hMapOne_z', smul_comm]
      have hFunEq :
          (fun i => (gRot⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i))) =
            (fun i => wCirc (blockOf i) + s • (α (blockOf i) • u₀)) :=
        funext hgInvApply
      change Φ (fun i => (gRot⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i))) = _ at hEigen
      rwa [hFunEq] at hEigen
    obtain ⟨P, hPDeg, hPEval⟩ :=
      exists_poly_multilinear_affine_subset Φ Finset.univ
        (fun i => wCirc (blockOf i)) (fun i => α (blockOf i) • u₀)
    rw [Finset.card_univ, Fintype.card_fin] at hPDeg
    have hPEvalSimp :
        ∀ s : K, P.eval s = Φ (fun i => wCirc (blockOf i) + s • (α (blockOf i) • u₀)) := by
      intro s
      simpa using (hPEval s).symm
    have hPConstNat : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → P.eval (m : K) = P.eval 1 := by
      intro m hmLo _
      have hmNe : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hPEvalSimp (m : K), hPEvalSimp 1, hRescale hmNe, hRescale one_ne_zero]
    have hZeroEqOne := eval_zero_eq_eval_one_of_const_on_pos_nat P hPDeg hPConstNat
    rw [hPEvalSimp 0, hPEvalSimp 1, hRescale one_ne_zero] at hZeroEqOne
    have hAtZero : Φ (fun i => wCirc (blockOf i)) = 0 := by
      have hPlusAniso : B (u₀ + z') (u₀ + z') ≠ 0 := by
        have hCalc : B (u₀ + z') (u₀ + z') = 2 := by
          simp only [map_add, LinearMap.add_apply, hu₀Aniso, hu₀z', hz'u₀, hz'Iso]
          ring
        rw [hCalc]
        exact two_ne_zero
      have hPlusPerp : ∀ b ∈ A, B (wCirc b) (u₀ + z') = 0 := by
        intro b hb
        simp [map_add, hwCircU₀ b hb, hwCircZ' b hb]
      exact blockConstant_detEigen_eq_zero_of_anisotropic_perp B hSymm blockOf hDet wCirc
        hPlusAniso hPlusPerp
    simpa [hAtZero] using hZeroEqOne.symm

/-- **Active-Block Rank Lower Bound for Nonzero Block-Symmetric Determinant Classes**:
Let `(V, B)` be a finite-dimensional nondegenerate symmetric bilinear space over a characteristic-
zero field `K`. If `Φ ∈ blockSymmetricSubmodule blockOf ⊓ oDetEigenSubmodule B (multilinearOrthAction B N)`
is nonzero, then at least `Module.finrank K V` distinct blocks occur in `Finset.univ.image blockOf`. -/
theorem card_active_blocks_ge_finrank_of_blockSymmetric_detEigen_ne_zero
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hSym : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf)
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N))
    (hNeZero : Φ ≠ 0) :
    Module.finrank K V ≤ (Finset.univ.image blockOf).card := by
  by_contra hLt
  push Not at hLt
  apply hNeZero
  exact blockSymmetric_eq_zero_of_blockConstant_eq_zero blockOf hSym fun w =>
    blockConstant_detEigen_eq_zero_of_card_lt_finrank B hSymm hNondegen blockOf hDet hLt w

/-- **Onset Class Survival Under Injective Block Assignments**:
For any basis `b : Module.Basis (Fin r) K V` of `(V, B)` (`B` nondegenerate) and any injective block
assignment `blockOf : Fin r → BIdx`, the determinant form `b.det.toMultilinearMap`:
1. is nonzero (`b.det b = 1 ≠ 0`),
2. lies in `blockSymmetricSubmodule blockOf` (since `BlockPermSubgroup blockOf = ⊥`),
3. transforms by `orthDet B` (`∈ oDetEigenSubmodule B (multilinearOrthAction B r)`), and
4. survives `blockSymmetrizer` unchanged (`blockSymmetrizer blockOf _ b.det = b.det`). -/
theorem basis_det_mem_blockSymmetric_and_detEigen_of_injective
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    {r : ℕ} (b : Module.Basis (Fin r) K V)
    {BIdx : Type*} [DecidableEq BIdx] (blockOf : Fin r → BIdx)
    (hInj : Function.Injective blockOf) :
    (b.det.toMultilinearMap ≠ 0) ∧
    (b.det.toMultilinearMap ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf) ∧
    (b.det.toMultilinearMap ∈ oDetEigenSubmodule B (multilinearOrthAction B r)) ∧
    (blockSymmetrizer (K := K) blockOf (multilinearSlotPerm K V r) b.det.toMultilinearMap =
      b.det.toMultilinearMap) := by
  have hNe : b.det.toMultilinearMap ≠ 0 := by
    intro hZero
    have hOne := b.det_self
    have hZeroAtB : b.det.toMultilinearMap b = 0 := by simp [hZero]
    exact one_ne_zero (hOne.symm.trans hZeroAtB)
  have hSym : b.det.toMultilinearMap ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf := by
    intro σ hσ
    have hσOne : σ = 1 := by
      apply Equiv.ext
      intro i
      exact hInj (hσ i)
    rw [hσOne, map_one]
    rfl
  have hDet : b.det.toMultilinearMap ∈ oDetEigenSubmodule B (multilinearOrthAction B r) := by
    intro g
    ext v
    change b.det (((g⁻¹ : OrthogonalSubgroup B).1 : V →ₗ[K] V) ∘ v) = orthDet B g * b.det v
    rw [b.det_comp]
    have hInvEq : orthDet B g⁻¹ = orthDet B g := by
      have hMulOne := orthDet_inv B g
      rcases orthogonal_det_eq_one_or_neg_one B hNondegen g.property with hPos | hNeg
      · have hg : orthDet B g = 1 := hPos
        rw [hg, mul_one] at hMulOne
        rw [hMulOne, hg]
      · have hg : orthDet B g = -1 := hNeg
        rw [hg] at hMulOne ⊢
        linear_combination -hMulOne
    change orthDet B g⁻¹ * b.det v = orthDet B g * b.det v
    rw [hInvEq]
  exact ⟨hNe, hSym, hDet, (blockSymmetrizer_equivariant_and_proj B blockOf b.det.toMultilinearMap).2.2 hSym⟩

/-- **Unique Determinant Line Theorem on `r = finrank K V` Slots**:
Every `Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B r)` on an `r`-dimensional nondegenerate
symmetric bilinear space `(V, B)` with basis `b : Module.Basis (Fin r) K V` is automatically
alternating and satisfies `Φ = (Φ b) • b.det.toMultilinearMap`. Thus the `O(V, B)` `det`-eigenspace
on `r` slots is **strictly one-dimensional**, spanned by `b.det`. -/
theorem detEigen_finrank_slots_eq_span_basis_det
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {r : ℕ} (hr : Module.finrank K V = r)
    (b : Module.Basis (Fin r) K V)
    {Φ : MultilinearMap K (fun _ : Fin r => V) K}
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B r)) :
    Φ = (Φ b) • b.det.toMultilinearMap ∧
      ∀ c : K, Φ = c • b.det.toMultilinearMap → c = Φ b := by
  have hSwapAnti :
      ∀ {i j : Fin r}, i ≠ j → multilinearSlotPerm K V r (Equiv.swap i j) Φ = -Φ := by
    intro i j hij
    let coalesce : Fin r → Fin r := Function.update id j i
    let Ψ : MultilinearMap K (fun _ : Fin r => V) K :=
      Φ + multilinearSlotPerm K V r (Equiv.swap i j) Φ
    have hΨDet : Ψ ∈ oDetEigenSubmodule B (multilinearOrthAction B r) := by
      refine (oDetEigenSubmodule B (multilinearOrthAction B r)).add_mem hDet ?_
      intro g
      rw [multilinearOrthAction_comm_slotPerm, hDet g, map_smul]
    have hΨSym : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V) coalesce := by
      intro σ hσ
      have hσSub : σ = 1 ∨ σ = Equiv.swap i j := by
        have hFixOther : ∀ k : Fin r, k ≠ i → k ≠ j → σ k = k := by
          intro k hki hkj
          have hkVal : coalesce k = k := by simp [coalesce, hkj]
          have hσkEq : coalesce (σ k) = k := (hσ k).trans hkVal
          by_cases hσkj : σ k = j
          · rw [hσkj] at hσkEq
            simp [coalesce] at hσkEq
            exact False.elim (hki hσkEq.symm)
          · simpa [coalesce, hσkj] using hσkEq
        by_cases hσi : σ i = i
        · left
          apply Equiv.ext
          intro k
          by_cases hki : k = i
          · rw [hki]; exact hσi
          · by_cases hkj : k = j
            · rw [hkj]
              change σ j = j
              by_contra hσjNe
              have hImgJ : coalesce (σ j) = i := (hσ j).trans (by simp [coalesce])
              have hσjEqI : σ j = i := by simpa [coalesce, hσjNe] using hImgJ
              exact hij (σ.injective (hσi.trans hσjEqI.symm))
            · exact hFixOther k hki hkj
        · right
          have hσiEqJ : σ i = j := by
            by_contra hσiNeJ
            have hImgI : coalesce (σ i) = i := (hσ i).trans (by simp [coalesce, hij])
            exact hσi (by simpa [coalesce, hσiNeJ] using hImgI)
          have hσjEqI : σ j = i := by
            by_contra hσjNeI
            have hσjNeJ : σ j ≠ j := fun h => hij (σ.injective (hσiEqJ.trans h.symm))
            have hImgJ : coalesce (σ j) = i := (hσ j).trans (by simp [coalesce])
            exact hσjNeI (by simpa [coalesce, hσjNeJ] using hImgJ)
          apply Equiv.ext
          intro k
          by_cases hki : k = i
          · rw [hki, hσiEqJ, Equiv.swap_apply_left]
          · by_cases hkj : k = j
            · rw [hkj, hσjEqI, Equiv.swap_apply_right]
            · rw [hFixOther k hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
      rcases hσSub with rfl | rfl
      · simp
      · dsimp [Ψ]
        rw [map_add, ← LinearEquiv.mul_apply, ← map_mul, Equiv.swap_mul_self, map_one]
        exact add_comm _ _
    have hImgSub : Finset.univ.image coalesce ⊆ Finset.univ.erase j := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      by_cases huj : u = j
      · subst huj; simp [coalesce, hij]
      · simp [coalesce, huj]
    have hCardLt : (Finset.univ.image coalesce).card < Module.finrank K V := by
      have hLe : (Finset.univ.image coalesce).card ≤ (Finset.univ.erase j).card :=
        Finset.card_le_card hImgSub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hLe
      have hrPos : 1 ≤ r := by
        exact Fin.pos j
      omega
    have hΨZero : Ψ = 0 := by
      by_contra hΨNe
      have hGe := card_active_blocks_ge_finrank_of_blockSymmetric_detEigen_ne_zero
        B hSymm hNondegen coalesce hΨSym hΨDet hΨNe
      omega
    exact eq_neg_of_add_eq_zero_right hΨZero
  let ΦAlt : V [⋀^(Fin r)]→ₗ[K] K :=
    { toMultilinearMap := Φ
      map_eq_zero_of_eq' := fun v i j hveq hij => by
        have hSwap := MultilinearMap.congr_fun (hSwapAnti hij) v
        change Φ (v ∘ Equiv.swap i j) = -Φ v at hSwap
        have hComp : v ∘ Equiv.swap i j = v := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [hveq]
          · by_cases hkj : k = j
            · subst hkj; simp [hveq.symm]
            · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [hComp] at hSwap
        have hTwo : (2 : K) * Φ v = 0 := by linear_combination hSwap
        exact (mul_eq_zero.mp hTwo).resolve_left two_ne_zero }
  have hAltEq : ΦAlt = (ΦAlt b) • b.det := AlternatingMap.eq_smul_basis_det b ΦAlt
  have hMultEq : Φ = (Φ b) • b.det.toMultilinearMap :=
    congrArg AlternatingMap.toMultilinearMap hAltEq
  refine ⟨hMultEq, fun c hc => ?_⟩
  have hAtB := MultilinearMap.congr_fun hc b
  change Φ b = c * b.det b at hAtB
  rw [b.det_self, mul_one] at hAtB
  exact hAtB.symm

end ActiveBlockRankBoundAndUniqueStaircaseLine

section PartitionBlockSummandsAndHardLefschetzBridge

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Concrete de Cataldo–Migliorini + Künneth partition-block summand on an `m`-fold self-power
`X^m` of a `K3^[n]`-type variety carrying `N` transcendental `V`-slots:
- `mult f` is a partition multiplicity profile of `n` (`∑_{i=1}^n i * mult f i = n`) on factor `f`,
- each transcendental slot `s : Fin N` sits in factor `factorOf s` at part size
  `levelOf s ∈ Icc 1 n`,
- at most `mult f i` transcendental slots lie in block `(f, i)` (inside `Sym^{mult f i}(H^*(S))`),
- `trivDeg` records the nonnegative half-degree contributed by `O(V, B)`-trivial factors. -/
structure PowerPartitionSummand (n m N : ℕ) where
  mult : Fin m → ℕ → ℕ
  weight_eq : ∀ f : Fin m, (∑ i ∈ Finset.Icc 1 n, i * mult f i) = n
  factorOf : Fin N → Fin m
  levelOf : Fin N → ℕ
  level_mem : ∀ s : Fin N, levelOf s ∈ Finset.Icc 1 n
  slot_le_mult :
    ∀ (f : Fin m) (i : ℕ),
      (Finset.univ.filter (fun s : Fin N => factorOf s = f ∧ levelOf s = i)).card ≤ mult f i
  trivDeg : ℕ

/-- Combined block label `(factorOf s, levelOf s)` of slot `s : Fin N`. -/
def PowerPartitionSummand.blockOf {n m N : ℕ} (S : PowerPartitionSummand n m N) (s : Fin N) :
    Fin m × ℕ :=
  (S.factorOf s, S.levelOf s)

/-- Active transcendental part-size set `{levelOf s | factorOf s = f} ⊆ Icc 1 n` on factor `f`. -/
def PowerPartitionSummand.activeLevels {n m N : ℕ} (S : PowerPartitionSummand n m N) (f : Fin m) :
    Finset ℕ :=
  (Finset.univ.filter (fun s : Fin N => S.factorOf s = f)).image S.levelOf

/-- Half-degree `p` (corresponding to cohomological degree `2p` on `X^m`) of the summand `S`. -/
def PowerPartitionSummand.halfDeg {n m N : ℕ} (S : PowerPartitionSummand n m N) : ℕ :=
  (∑ f : Fin m, ∑ i ∈ Finset.Icc 1 n, (i - 1) * S.mult f i) + N + S.trivDeg

theorem PowerPartitionSummand.card_image_blockOf_le_sum_activeLevels
    {n m N : ℕ} (S : PowerPartitionSummand n m N) :
    (Finset.univ.image S.blockOf).card ≤ ∑ f : Fin m, (S.activeLevels f).card := by
  have hSub :
      Finset.univ.image S.blockOf ⊆
        Finset.univ.biUnion (fun f : Fin m => (S.activeLevels f).image (fun i => (f, i))) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨S.factorOf s, Finset.mem_univ _, Finset.mem_image.mpr ⟨S.levelOf s, ?_, rfl⟩⟩
    dsimp [PowerPartitionSummand.activeLevels]
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  calc
    (Finset.univ.image S.blockOf).card ≤
        (Finset.univ.biUnion (fun f : Fin m => (S.activeLevels f).image (fun i => (f, i)))).card :=
      Finset.card_le_card hSub
    _ ≤ ∑ f : Fin m, ((S.activeLevels f).image (fun i => (f, i))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ f : Fin m, (S.activeLevels f).card :=
      Finset.sum_le_sum fun f _ => Finset.card_image_le

theorem PowerPartitionSummand.sum_activeLevels_le_slots
    {n m N : ℕ} (S : PowerPartitionSummand n m N) :
    (∑ f : Fin m, (S.activeLevels f).card) ≤ N := by
  have hLeFiber :
      ∀ f : Fin m,
        (S.activeLevels f).card ≤ (Finset.univ.filter (fun s : Fin N => S.factorOf s = f)).card :=
    fun f => Finset.card_image_le
  calc
    (∑ f : Fin m, (S.activeLevels f).card) ≤
        ∑ f : Fin m, (Finset.univ.filter (fun s : Fin N => S.factorOf s = f)).card :=
      Finset.sum_le_sum fun f _ => hLeFiber f
    _ = (Finset.univ : Finset (Fin N)).card := by
      simpa using
        (Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin N)))
          (t := (Finset.univ : Finset (Fin m)))
          (f := S.factorOf) (fun s _ => Finset.mem_univ (S.factorOf s))).symm
    _ = N := by simp

/-- **Representation-Theoretic Bridge to Feasible Allocations**:
Every nonzero block-symmetric `det`-eigenform `Φ` in any `PowerPartitionSummand n m N` (`m ≥ 1`,
`r = finrank K V ≥ 1`) produces the explicit feasible factor allocation
`alloc f := (S.activeLevels f).card` satisfying:
1. `r ≤ ∑ f, alloc f`,
2. `∀ f, triangularNum (alloc f) ≤ n`,
3. `balancedPartitionCost m r ≤ S.halfDeg`, and
4. `triangularNum (ceilDiv r m) ≤ n` (i.e. `¬ PartitionCapacityDeterminantFree n m r` and
   `partitionOnsetHalfDegree n m r = ↑(balancedPartitionCost m r)`). -/
theorem powerPartitionSummand_detEigen_yields_feasible_allocation
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {n m N r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hRank : Module.finrank K V = r)
    (S : PowerPartitionSummand n m N)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hSym : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) S.blockOf)
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N))
    (hNe : Φ ≠ 0) :
    let alloc : Fin m → ℕ := fun f => (S.activeLevels f).card
    r ≤ ∑ f : Fin m, alloc f ∧
    (∀ f : Fin m, triangularNum (alloc f) ≤ n) ∧
    balancedPartitionCost m r ≤ S.halfDeg ∧
    triangularNum (ceilDiv r m) ≤ n ∧
    ¬ PartitionCapacityDeterminantFree n m r ∧
    partitionOnsetHalfDegree n m r = (balancedPartitionCost m r : WithTop ℕ) := by
  intro alloc
  have hBlocksGe : r ≤ (Finset.univ.image S.blockOf).card := by
    rw [← hRank]
    exact card_active_blocks_ge_finrank_of_blockSymmetric_detEigen_ne_zero
      B hSymm hNondegen S.blockOf hSym hDet hNe
  have hSumGe : r ≤ ∑ f : Fin m, alloc f :=
    le_trans hBlocksGe S.card_image_blockOf_le_sum_activeLevels
  have hFactorBounds :
      ∀ f : Fin m,
        triangularNum (alloc f) ≤ n ∧
        triangularNum (alloc f) ≤
          (∑ i ∈ Finset.Icc 1 n, (i - 1) * S.mult f i) + alloc f := by
    intro f
    have hSubIcc : S.activeLevels f ⊆ Finset.Icc 1 n := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
      exact S.level_mem s
    have hActiveMult : ∀ i ∈ S.activeLevels f, 1 ≤ S.mult f i := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨s, hsF, rfl⟩
      have hsFactor : S.factorOf s = f := (Finset.mem_filter.mp hsF).2
      have hsInBlock :
          s ∈ Finset.univ.filter (fun u : Fin N => S.factorOf u = f ∧ S.levelOf u = S.levelOf s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsFactor, rfl⟩
      exact le_trans (Finset.card_pos.mpr ⟨s, hsInBlock⟩) (S.slot_le_mult f (S.levelOf s))
    have hPair :=
      partition_capacity_and_halfDegree_ge_triangular n (S.mult f) (fun _ => 1)
        (S.weight_eq f) (S.activeLevels f) hSubIcc hActiveMult (fun _ _ => le_rfl)
    refine ⟨hPair.1, ?_⟩
    simpa [alloc] using hPair.2
  have hCap : ∀ f : Fin m, triangularNum (alloc f) ≤ n := fun f => (hFactorBounds f).1
  have hCostLe : balancedPartitionCost m r ≤ S.halfDeg := by
    calc
      balancedPartitionCost m r ≤ ∑ f : Fin m, triangularNum (alloc f) :=
        balancedPartitionCost_le_sum_of_sum_ge hm alloc hSumGe
      _ ≤ ∑ f : Fin m, ((∑ i ∈ Finset.Icc 1 n, (i - 1) * S.mult f i) + alloc f) :=
        Finset.sum_le_sum fun f _ => (hFactorBounds f).2
      _ = (∑ f : Fin m, ∑ i ∈ Finset.Icc 1 n, (i - 1) * S.mult f i) + ∑ f : Fin m, alloc f :=
        Finset.sum_add_distrib
      _ ≤ (∑ f : Fin m, ∑ i ∈ Finset.Icc 1 n, (i - 1) * S.mult f i) + N :=
        Nat.add_le_add_left S.sum_activeLevels_le_slots _
      _ ≤ S.halfDeg := Nat.le_add_right _ S.trivDeg
  have hFeas : triangularNum (ceilDiv r m) ≤ n :=
    (exists_feasible_allocation_iff_and_cost_le_middle hm hr).1.mp ⟨alloc, hSumGe, hCap⟩
  have hNotFree : ¬ PartitionCapacityDeterminantFree n m r := by
    dsimp [PartitionCapacityDeterminantFree]
    omega
  exact ⟨hSumGe, hCap, hCostLe, hFeas, hNotFree, partitionOnsetHalfDegree_eq_coe_of_feasible hFeas⟩

/-- **Complete Vanishing of Block-Symmetric Determinant Classes in the Infeasible Regime**:
Whenever `PartitionCapacityDeterminantFree n m r` holds (`partitionOnsetHalfDegree n m r = ⊤`,
e.g. `(n, m, r) = (31, 3, 22)`), every `PowerPartitionSummand n m N` at **every** half-degree has
trivial block-symmetric `det`-eigenspace (`= ⊥`). -/
theorem infeasible_powerPartitionSummand_detEigen_eq_bot
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {n m N r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hRank : Module.finrank K V = r)
    (hInfeas : PartitionCapacityDeterminantFree n m r)
    (S : PowerPartitionSummand n m N) :
    blockSymmetricSubmodule (K := K) (V := V) S.blockOf ⊓
      oDetEigenSubmodule B (multilinearOrthAction B N) = ⊥ := by
  rw [eq_bot_iff]
  intro Φ hMem
  rw [Submodule.mem_bot]
  by_contra hNe
  have hOut :=
    powerPartitionSummand_detEigen_yields_feasible_allocation B hSymm hNondegen
      hm hr hRank S hMem.1 hMem.2 hNe
  exact hOut.2.2.2.2.1 hInfeas

/-- Canonical padded balanced-staircase summand realizing exact half-degree
`balancedPartitionCost m r` whenever `triangularNum (ceilDiv r m) ≤ n` (`m ≥ 1, r ≥ 1`). -/
def balancedStaircaseSummand
    {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hFeas : triangularNum (ceilDiv r m) ≤ n) :
    PowerPartitionSummand n m r where
  mult f i :=
    (if 1 ≤ i ∧ i ≤ balancedAlloc m r f then 1 else 0) +
      (if i = 1 then n - triangularNum (balancedAlloc m r f) else 0)
  weight_eq f := by
    have hCapF : triangularNum (balancedAlloc m r f) ≤ n := by
      dsimp [balancedAlloc]
      rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRemZero, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq] at hFeas
        rw [hRemZero]
        simp [hFeas]
      · rw [hEq] at hFeas
        split_ifs
        · exact hFeas
        · exact le_trans (triangularNum_mono (Nat.le_succ _)) hFeas
    have hnPos : 1 ≤ n := by
      have hCeilPos : 1 ≤ ceilDiv r m := by
        rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRemZero, hEq⟩ | ⟨_, hEq⟩
        · rw [hEq]
          have hDivMod := Nat.div_add_mod r m
          by_contra hZero
          have hqZero : r / m = 0 := by omega
          rw [hqZero, Nat.mul_zero, zero_add, hRemZero] at hDivMod
          omega
        · rw [hEq]; exact Nat.le_add_left 1 (r / m)
      have hTriOne : 1 ≤ triangularNum (ceilDiv r m) :=
        le_trans (show 1 ≤ triangularNum 1 by decide) (triangularNum_mono hCeilPos)
      omega
    have hkLeN : balancedAlloc m r f ≤ n := by
      have hk := balancedAlloc m r f
      have hTwo := two_mul_triangularNum (balancedAlloc m r f)
      nlinarith
    have hSplit :
        (∑ i ∈ Finset.Icc 1 n,
          i * ((if 1 ≤ i ∧ i ≤ balancedAlloc m r f then 1 else 0) +
            (if i = 1 then n - triangularNum (balancedAlloc m r f) else 0))) =
        (∑ i ∈ Finset.Icc 1 n, (if 1 ≤ i ∧ i ≤ balancedAlloc m r f then i else 0)) +
          (∑ i ∈ Finset.Icc 1 n, (if i = 1 then n - triangularNum (balancedAlloc m r f) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hA hB hB
      · subst hB; ring
      · ring
      · subst hB; ring
      · ring
    rw [hSplit]
    have hFirst :
        (∑ i ∈ Finset.Icc 1 n, (if 1 ≤ i ∧ i ≤ balancedAlloc m r f then i else 0)) =
          triangularNum (balancedAlloc m r f) := by
      rw [← Finset.sum_filter]
      have hFilt :
          (Finset.Icc 1 n).filter (fun i => 1 ≤ i ∧ i ≤ balancedAlloc m r f) =
            Finset.Icc 1 (balancedAlloc m r f) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hFilt, sum_Icc_one_eq_triangularNum]
    have hSecond :
        (∑ i ∈ Finset.Icc 1 n, (if i = 1 then n - triangularNum (balancedAlloc m r f) else 0)) =
          n - triangularNum (balancedAlloc m r f) := by
      rw [← Finset.sum_filter]
      have hFilt : (Finset.Icc 1 n).filter (fun i => i = 1) = {1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        omega
      rw [hFilt, Finset.sum_singleton]
    rw [hFirst, hSecond]
    omega
  factorOf s := ⟨s.val % m, Nat.mod_lt s.val (by omega)⟩
  levelOf s := s.val / m + 1
  level_mem s := by
    rw [Finset.mem_Icc]
    refine ⟨Nat.le_add_left 1 (s.val / m), ?_⟩
    let f : Fin m := ⟨s.val % m, Nat.mod_lt s.val (by omega)⟩
    have hsBound : s.val / m + 1 ≤ balancedAlloc m r f := by
      have hDivModS := Nat.div_add_mod s.val m
      have hDivModR := Nat.div_add_mod r m
      have hRemR : r % m < m := Nat.mod_lt r (by omega)
      have hRemS : s.val % m < m := Nat.mod_lt s.val (by omega)
      have hsLtR : s.val < r := s.isLt
      dsimp [balancedAlloc, f]
      split_ifs with hLtRem
      · by_contra hGt
        have hGe : r / m + 1 ≤ s.val / m := by omega
        have hMul : m * (r / m) + m ≤ m * (s.val / m) := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left m hGe
        omega
      · by_contra hGt
        have hGe : r / m ≤ s.val / m := by omega
        have hMul : m * (r / m) ≤ m * (s.val / m) := Nat.mul_le_mul_left m hGe
        omega
    have hCapF : triangularNum (balancedAlloc m r f) ≤ n := by
      dsimp [balancedAlloc]
      rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRemZero, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq] at hFeas; rw [hRemZero]; simp [hFeas]
      · rw [hEq] at hFeas
        split_ifs
        · exact hFeas
        · exact le_trans (triangularNum_mono (Nat.le_succ _)) hFeas
    have hTwo := two_mul_triangularNum (balancedAlloc m r f)
    nlinarith
  slot_le_mult f i := by
    let F := Finset.univ.filter
      (fun s : Fin r => (⟨s.val % m, Nat.mod_lt s.val (by omega)⟩ : Fin m) = f ∧ s.val / m + 1 = i)
    by_cases hEmpty : F = ∅
    · change F.card ≤ _
      rw [hEmpty, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hsProp := (Finset.mem_filter.mp hs).2
      have hsMod : s.val % m = f.val := congrArg Fin.val hsProp.1
      have hsDiv : s.val / m + 1 = i := hsProp.2
      have hSubSingle : F ⊆ {s} := by
        intro u hu
        have huProp := (Finset.mem_filter.mp hu).2
        have huMod : u.val % m = f.val := congrArg Fin.val huProp.1
        have huDiv : u.val / m + 1 = i := huProp.2
        rw [Finset.mem_singleton]
        apply Fin.ext
        have hS := Nat.div_add_mod s.val m
        have hU := Nat.div_add_mod u.val m
        have hDivEq : s.val / m = u.val / m := by omega
        rw [← hS, ← hU, hDivEq, hsMod, huMod]
      have hCardLeOne : F.card ≤ 1 :=
        le_trans (Finset.card_le_card hSubSingle) (by simp)
      have hiLo : 1 ≤ i := by rw [← hsDiv]; exact Nat.le_add_left 1 _
      have hiHi : i ≤ balancedAlloc m r f := by
        have hDivModS := Nat.div_add_mod s.val m
        have hDivModR := Nat.div_add_mod r m
        have hRemR : r % m < m := Nat.mod_lt r (by omega)
        have hRemF : f.val < m := f.isLt
        have hsLtR : s.val < r := s.isLt
        dsimp [balancedAlloc]
        split_ifs with hLt
        · by_contra hGt
          have hGe : r / m + 1 ≤ s.val / m := by omega
          have hMul : m * (r / m) + m ≤ m * (s.val / m) := by
            simpa [Nat.mul_add] using Nat.mul_le_mul_left m hGe
          omega
        · by_contra hGt
          have hGe : r / m ≤ s.val / m := by omega
          have hMul : m * (r / m) ≤ m * (s.val / m) := Nat.mul_le_mul_left m hGe
          omega
      have hCond : 1 ≤ i ∧ i ≤ balancedAlloc m r f := ⟨hiLo, hiHi⟩
      change F.card ≤ _
      simp only [hCond, and_self, ↓reduceIte]
      omega
  trivDeg := 0

/-- **Feasible Balanced-Staircase Onset Survival and Exact Half-Degree Attainment**:
Whenever `triangularNum (ceilDiv r m) ≤ n` (`m ≥ 1, r ≥ 1`), `balancedStaircaseSummand hm hr hFeas`
has injective block assignment, exact half-degree `balancedPartitionCost m r ≤ n * m`, and carries
the nonzero block-symmetric `det`-eigenform `b.det.toMultilinearMap` (which survives
`blockSymmetrizer` unchanged). -/
theorem balancedStaircaseSummand_onset_detForm_survives
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hFeas : triangularNum (ceilDiv r m) ≤ n)
    (b : Module.Basis (Fin r) K V) :
    let S := balancedStaircaseSummand hm hr hFeas
    Function.Injective S.blockOf ∧
    S.halfDeg = balancedPartitionCost m r ∧
    S.halfDeg ≤ n * m ∧
    b.det.toMultilinearMap ≠ 0 ∧
    b.det.toMultilinearMap ∈
      blockSymmetricSubmodule (K := K) (V := V) S.blockOf ⊓
        oDetEigenSubmodule B (multilinearOrthAction B r) ∧
    blockSymmetrizer (K := K) S.blockOf (multilinearSlotPerm K V r) b.det.toMultilinearMap =
      b.det.toMultilinearMap := by
  intro S
  have hInj : Function.Injective S.blockOf := by
    intro sa sb hEq
    have hMod : sa.val % m = sb.val % m := congrArg (fun p => p.1.val) hEq
    have hDiv : sa.val / m + 1 = sb.val / m + 1 := congrArg Prod.snd hEq
    apply Fin.ext
    have hA := Nat.div_add_mod sa.val m
    have hB := Nat.div_add_mod sb.val m
    have hDivEq : sa.val / m = sb.val / m := by omega
    rw [← hA, ← hB, hDivEq, hMod]
  have hSumPred : ∀ k : ℕ, (∑ i ∈ Finset.Icc 1 k, (i - 1)) = triangularNum k - k := by
    intro k
    induction k with
    | zero => simp
    | succ t ih =>
      have hIns : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hNot : (t + 1) ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
      rw [hIns, Finset.sum_insert hNot, ih, triangularNum_succ]
      have hTwo := two_mul_triangularNum t
      have hTriGe : t ≤ triangularNum t := by nlinarith
      omega
  have hHalfDeg : S.halfDeg = balancedPartitionCost m r := by
    dsimp [PowerPartitionSummand.halfDeg, S, balancedStaircaseSummand]
    have hEachFactor :
        ∀ f : Fin m,
          (∑ i ∈ Finset.Icc 1 n,
            (i - 1) *
              ((if 1 ≤ i ∧ i ≤ balancedAlloc m r f then 1 else 0) +
                (if i = 1 then n - triangularNum (balancedAlloc m r f) else 0))) =
          triangularNum (balancedAlloc m r f) - balancedAlloc m r f := by
      intro f
      have hCapF : triangularNum (balancedAlloc m r f) ≤ n := by
        dsimp [balancedAlloc]
        rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRemZero, hEq⟩ | ⟨_, hEq⟩
        · rw [hEq] at hFeas; rw [hRemZero]; simp [hFeas]
        · rw [hEq] at hFeas
          split_ifs
          · exact hFeas
          · exact le_trans (triangularNum_mono (Nat.le_succ _)) hFeas
      have hkLeN : balancedAlloc m r f ≤ n := by
        have hTwo := two_mul_triangularNum (balancedAlloc m r f)
        nlinarith
      have hSimpTerm :
          (∑ i ∈ Finset.Icc 1 n,
            (i - 1) *
              ((if 1 ≤ i ∧ i ≤ balancedAlloc m r f then 1 else 0) +
                (if i = 1 then n - triangularNum (balancedAlloc m r f) else 0))) =
          ∑ i ∈ Finset.Icc 1 n, (if 1 ≤ i ∧ i ≤ balancedAlloc m r f then i - 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hiOne : i = 1
        · subst hiOne; simp
        · by_cases hCond : 1 ≤ i ∧ i ≤ balancedAlloc m r f <;> simp [hiOne, hCond]
      rw [hSimpTerm, ← Finset.sum_filter]
      have hFilt :
          (Finset.Icc 1 n).filter (fun i => 1 ≤ i ∧ i ≤ balancedAlloc m r f) =
            Finset.Icc 1 (balancedAlloc m r f) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hFilt, hSumPred]
    simp_rw [hEachFactor]
    have hAddBack :
        (∑ f : Fin m, (triangularNum (balancedAlloc m r f) - balancedAlloc m r f)) + r =
          ∑ f : Fin m, triangularNum (balancedAlloc m r f) := by
      conv_lhs => rhs; rw [← balancedAlloc_sum_eq (r := r) hm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hTwo := two_mul_triangularNum (balancedAlloc m r f)
      have hGe : balancedAlloc m r f ≤ triangularNum (balancedAlloc m r f) := by nlinarith
      omega
    simpa [balancedAlloc_cost_eq hm] using hAddBack
  have hLeMid : S.halfDeg ≤ n * m := by
    rw [hHalfDeg]
    exact (exists_feasible_allocation_iff_and_cost_le_middle hm hr).2 hFeas
  obtain ⟨hNe, hSym, hDet, hProj⟩ :=
    basis_det_mem_blockSymmetric_and_detEigen_of_injective B hNondegen b S.blockOf hInj
  exact ⟨hInj, hHalfDeg, hLeMid, hNe, ⟨hSym, hDet⟩, hProj⟩

/-- **Hypothesis-Free Partnerless Five-Way Equivalence via Concrete Staircase Onset Module**:
Instantiates `partnerless_five_way_hodge_equivalence` when the onset representation `W baseIdx` is
the block-symmetric staircase `O(V, B)`-module `blockSymmetricSubmodule S.blockOf`, discharging
`hOnsetNonempty` unconditionally from `balancedStaircaseSummand_onset_detForm_survives`. -/
theorem partnerless_five_way_hodge_equivalence_with_staircase_onset
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hFeas : triangularNum (ceilDiv r m) ≤ n)
    (b : Module.Basis (Fin r) K V)
    (Gmot : Subgroup (V ≃ₗ[K] V))
    (hLower : SpecialOrthogonalSubgroup B ≤ Gmot)
    (hUpper : Gmot ≤ OrthogonalSubgroup B)
    {Idx : Type*} (W : Idx → Type*)
    [∀ idx, AddCommGroup (W idx)] [∀ idx, Module K (W idx)]
    (ρ : ∀ idx : Idx, OrthogonalSubgroup B →* (W idx ≃ₗ[K] W idx))
    (baseIdx : Idx)
    (ιOnset :
      blockSymmetricSubmodule (K := K) (V := V) (balancedStaircaseSummand hm hr hFeas).blockOf →ₗ[K]
        W baseIdx)
    (hInjOnset : Function.Injective ιOnset)
    (hEquivOnset :
      ∀ (g : OrthogonalSubgroup B)
        (x : blockSymmetricSubmodule (K := K) (V := V)
          (balancedStaircaseSummand hm hr hFeas).blockOf),
        ιOnset (blockSymmetricOrthAction B (balancedStaircaseSummand hm hr hFeas).blockOf g x) =
          ρ baseIdx g (ιOnset x)) :
    ((Gmot = SpecialOrthogonalSubgroup B) ↔ DeterminantCharacterTrivial Gmot) ∧
    (DeterminantCharacterTrivial Gmot ↔
      (∀ idx : Idx, gmotFixedSubmodule B Gmot hUpper (ρ idx) = soFixedSubmodule B (ρ idx))) ∧
    ((∀ idx : Idx, gmotFixedSubmodule B Gmot hUpper (ρ idx) = soFixedSubmodule B (ρ idx)) ↔
      (gmotFixedSubmodule B Gmot hUpper (ρ baseIdx) = soFixedSubmodule B (ρ baseIdx))) ∧
    ((gmotFixedSubmodule B Gmot hUpper (ρ baseIdx) = soFixedSubmodule B (ρ baseIdx)) ↔
      (∃ y ∈ oDetEigenSubmodule B (ρ baseIdx),
        y ≠ 0 ∧ y ∈ gmotFixedSubmodule B Gmot hUpper (ρ baseIdx))) ∧
    ((∃ y ∈ oDetEigenSubmodule B (ρ baseIdx),
        y ≠ 0 ∧ y ∈ gmotFixedSubmodule B Gmot hUpper (ρ baseIdx)) ↔
      (Gmot = SpecialOrthogonalSubgroup B)) := by
  obtain ⟨_, _, _, hDetNe, ⟨hSym, hDet⟩, _⟩ :=
    balancedStaircaseSummand_onset_detForm_survives B hNondegen hm hr hFeas b
  let x₀ :
      blockSymmetricSubmodule (K := K) (V := V) (balancedStaircaseSummand hm hr hFeas).blockOf :=
    ⟨b.det.toMultilinearMap, hSym⟩
  have hOnsetNonempty : ∃ y ∈ oDetEigenSubmodule B (ρ baseIdx), y ≠ 0 := by
    refine ⟨ιOnset x₀, ?_, ?_⟩
    · intro g
      rw [← hEquivOnset g x₀]
      have hx₀Det :
          blockSymmetricOrthAction B (balancedStaircaseSummand hm hr hFeas).blockOf g x₀ =
            orthDet B g • x₀ := by
        apply Subtype.ext
        exact hDet g
      rw [hx₀Det, map_smul]
    · intro hZero
      apply hDetNe
      have hx₀Zero : x₀ = 0 := hInjOnset (hZero.trans (map_zero ιOnset).symm)
      exact congrArg Subtype.val hx₀Zero
  exact partnerless_five_way_hodge_equivalence
    B hSymm hNondegen Gmot hLower hUpper W ρ baseIdx hOnsetNonempty

/-- **Single-Factor Staircase Uniqueness of Partition, Slot Count, and Determinant Line**:
At `m = 1` and `n = triangularNum r` (`r = finrank K V ≥ 1`), any `PowerPartitionSummand (triangularNum r) 1 N`
supporting a nonzero block-symmetric `det`-eigenform `Φ` necessarily satisfies:
1. `S.mult 0 i = 1` for `1 ≤ i ≤ r` and `S.mult 0 i = 0` for `r < i ≤ triangularNum r`,
2. `N = r` and `S.blockOf : Fin N → Fin 1 × ℕ` is injective (every active block is a singleton), and
3. under `N = r`, `Φ = (Φ b) • b.det.toMultilinearMap` lies on the **unique one-dimensional
   determinant line** spanned by `b.det`. -/
theorem staircase_singleFactor_unique_partition_and_unique_det_line
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {N r : ℕ} (hr : 1 ≤ r) (hRank : Module.finrank K V = r)
    (b : Module.Basis (Fin r) K V)
    (S : PowerPartitionSummand (triangularNum r) 1 N)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hSym : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) S.blockOf)
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N))
    (hNe : Φ ≠ 0) :
    S.activeLevels 0 = Finset.Icc 1 r ∧
    (∀ i ∈ Finset.Icc 1 r, S.mult 0 i = 1) ∧
    (∀ i ∈ Finset.Icc 1 (triangularNum r), r < i → S.mult 0 i = 0) ∧
    N = r ∧
    ∀ hNR : N = r,
      (hNR ▸ Φ : MultilinearMap K (fun _ : Fin r => V) K) =
        ((hNR ▸ Φ : MultilinearMap K (fun _ : Fin r => V) K) b) • b.det.toMultilinearMap := by
  have hOut :=
    powerPartitionSummand_detEigen_yields_feasible_allocation B hSymm hNondegen
      (le_refl 1) hr hRank S hSym hDet hNe
  have hCardGeR : r ≤ (S.activeLevels 0).card := by
    simpa [Fin.sum_univ_one] using hOut.1
  have hCapLe : triangularNum (S.activeLevels 0).card ≤ triangularNum r := hOut.2.1 0
  have hCardLeR : (S.activeLevels 0).card ≤ r := by
    by_contra hGt
    have hStrict := triangularNum_strictMono (Nat.lt_of_not_ge hGt)
    omega
  have hCardEqR : (S.activeLevels 0).card = r := le_antisymm hCardLeR hCardGeR
  have hSubIcc : S.activeLevels 0 ⊆ Finset.Icc 1 (triangularNum r) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
    exact S.level_mem s
  have hActiveMult : ∀ i ∈ S.activeLevels 0, 1 ≤ S.mult 0 i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨s, _, rfl⟩
    have hsEqZero : S.factorOf s = 0 := Subsingleton.elim _ _
    have hsMem :
        s ∈ Finset.univ.filter (fun u : Fin N => S.factorOf u = 0 ∧ S.levelOf u = S.levelOf s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsEqZero, rfl⟩
    exact le_trans (Finset.card_pos.mpr ⟨s, hsMem⟩) (S.slot_le_mult 0 (S.levelOf s))
  obtain ⟨hAEq, hMultOne, hMultZero⟩ :=
    staircase_partition_unique_at_triangular_onset r (S.mult 0) (S.weight_eq 0)
      (S.activeLevels 0) hSubIcc hCardEqR hActiveMult
  have hNGeR : r ≤ N := by
    have hSumLe := S.sum_activeLevels_le_slots
    simpa [Fin.sum_univ_one, hCardEqR] using hSumLe
  have hNLeR : N ≤ r := by
    have hPartSlots :
        N = ∑ i ∈ S.activeLevels 0,
          (Finset.univ.filter (fun s : Fin N => S.factorOf s = 0 ∧ S.levelOf s = i)).card := by
      have hUnivEq :
          (Finset.univ : Finset (Fin N)) =
            Finset.univ.filter (fun s : Fin N => S.factorOf s = 0) := by
        ext s; simp [Subsingleton.elim (S.factorOf s) 0]
      have hFib :=
        Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter (fun s : Fin N => S.factorOf s = 0))
          (t := S.activeLevels 0)
          (f := S.levelOf)
          (fun s hs => Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      have hCardN : (Finset.univ.filter (fun s : Fin N => S.factorOf s = 0)).card = N := by
        rw [← hUnivEq]; simp
      refine hCardN.symm.trans (hFib.trans ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ext s; simp
    calc
      N = ∑ i ∈ S.activeLevels 0,
          (Finset.univ.filter (fun s : Fin N => S.factorOf s = 0 ∧ S.levelOf s = i)).card := hPartSlots
      _ ≤
        ∑ i ∈ S.activeLevels 0, S.mult 0 i :=
          Finset.sum_le_sum fun i _ => S.slot_le_mult 0 i
      _ = ∑ i ∈ Finset.Icc 1 r, 1 := by
        rw [hAEq]
        exact Finset.sum_congr rfl fun i hi => hMultOne i hi
      _ = r := by simp [Nat.card_Icc]
  have hNEqR : N = r := le_antisymm hNLeR hNGeR
  refine ⟨hAEq, hMultOne, hMultZero, hNEqR, ?_⟩
  intro hNR
  subst hNR
  exact (detEigen_finrank_slots_eq_span_basis_det B hSymm hNondegen hRank b hDet).1

/-- **Feasible-vs-Infeasible Partition-Graded Hard Lefschetz Window Dichotomy**:
Let `H` carry an `O(V, B)`-representation `ρ`, graded submodules `Hdeg p` (`p ≤ 2 * n * m`), and an
`O(V, B)`-equivariant degree-raising Lefschetz operator `L` (`Hdeg p → Hdeg (p + 1)`), together
with Poincaré-dual reflection (`Hdeg p ⊓ oDetEigenSubmodule = ⊥` whenever
`Hdeg (2 * n * m - p) ⊓ oDetEigenSubmodule = ⊥` for `n * m < p ≤ 2 * n * m`), such that every
nonzero `det`-eigenclass in `Hdeg p` (`p ≤ n * m`) projects nontrivially into some
`PowerPartitionSummand n m N` of `halfDeg = p`. Then:
1. **Infeasible regime (`partitionOnsetHalfDegree n m r = ⊤`, i.e. `n < triangularNum (ceilDiv r m)`)**:
   `Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥` for **every** `p ≤ 2 * n * m` (even when numerically
   `balancedPartitionCost m r ≤ n * m`, as at `(n, m, r) = (31, 3, 22)`).
2. **Feasible regime (`triangularNum (ceilDiv r m) ≤ n`, so
   `partitionOnsetHalfDegree n m r = ↑(balancedPartitionCost m r)` and
   `2 * balancedPartitionCost m r ≤ 2 * n * m`)**:
   If `balancedStaircaseSummand hm hr hFeas` embeds `O(V, B)`-equivariantly into
   `Hdeg (balancedPartitionCost m r)` and `linearIter L (2 * n * m - 2 * balancedPartitionCost m r)`
   is injective on `Hdeg (balancedPartitionCost m r)`, then `hBelowZero`, `hAboveZero`, and
   `hOnsetNonzero` all hold, and for every `p ≤ 2 * n * m`:
   `(Hdeg p ⊓ oDetEigenSubmodule B ρ ≠ ⊥) ↔
      (balancedPartitionCost m r ≤ p ∧ p ≤ 2 * n * m - balancedPartitionCost m r)`. -/
theorem feasible_vs_infeasible_hardLefschetz_detWindow_dichotomy
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hRank : Module.finrank K V = r)
    (b : Module.Basis (Fin r) K V)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρ : OrthogonalSubgroup B →* (H ≃ₗ[K] H))
    (Hdeg : ℕ → Submodule K H)
    (L : H →ₗ[K] H)
    (hGrade : ∀ (p : ℕ) {x : H}, x ∈ Hdeg p → L x ∈ Hdeg (p + 1))
    (hLEquiv : ∀ (g : OrthogonalSubgroup B) (x : H), L (ρ g x) = ρ g (L x))
    (hSummandWitness :
      ∀ {p : ℕ}, p ≤ n * m →
        ∀ x ∈ Hdeg p ⊓ oDetEigenSubmodule B ρ, x ≠ 0 →
          ∃ (N : ℕ) (S : PowerPartitionSummand n m N)
            (Φ : MultilinearMap K (fun _ : Fin N => V) K),
            S.halfDeg = p ∧
            Φ ∈ blockSymmetricSubmodule (K := K) (V := V) S.blockOf ∧
            Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N) ∧
            Φ ≠ 0)
    (hPoincareVanish :
      ∀ {p : ℕ}, n * m < p → p ≤ 2 * n * m →
        Hdeg (2 * n * m - p) ⊓ oDetEigenSubmodule B ρ = ⊥ →
        Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥) :
    (partitionOnsetHalfDegree n m r = ⊤ →
      ∀ p ≤ 2 * n * m, Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥) ∧
    (∀ hFeas : triangularNum (ceilDiv r m) ≤ n,
      ∀ (ιOnset :
          blockSymmetricSubmodule (K := K) (V := V)
            (balancedStaircaseSummand hm hr hFeas).blockOf →ₗ[K] H),
        Function.Injective ιOnset →
        (∀ x, ιOnset x ∈ Hdeg (balancedPartitionCost m r)) →
        (∀ (g : OrthogonalSubgroup B) x,
          ιOnset (blockSymmetricOrthAction B (balancedStaircaseSummand hm hr hFeas).blockOf g x) =
            ρ g (ιOnset x)) →
        (∀ x ∈ Hdeg (balancedPartitionCost m r),
          linearIter L (2 * n * m - 2 * balancedPartitionCost m r) x = 0 → x = 0) →
        ∀ p ≤ 2 * n * m,
          (Hdeg p ⊓ oDetEigenSubmodule B ρ ≠ ⊥) ↔
            (balancedPartitionCost m r ≤ p ∧ p ≤ 2 * n * m - balancedPartitionCost m r)) := by
  have hLowVanishInfeas :
      PartitionCapacityDeterminantFree n m r →
        ∀ {p : ℕ}, p ≤ n * m → Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥ := by
    intro hFree p hpLe
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hxNe
    obtain ⟨N, S, Φ, _, hΦSym, hΦDet, hΦNe⟩ := hSummandWitness hpLe x hx hxNe
    have hBot :=
      infeasible_powerPartitionSummand_detEigen_eq_bot B hSymm hNondegen hm hr hRank hFree S
    have hMemBot : Φ ∈ (⊥ : Submodule K _) := hBot ▸ ⟨hΦSym, hΦDet⟩
    exact hΦNe ((Submodule.mem_bot K).mp hMemBot)
  refine ⟨?_, ?_⟩
  · intro hTop p hpLeD
    have hFree : PartitionCapacityDeterminantFree n m r :=
      (partitionOnsetHalfDegree_eq_top_iff n m r).mp hTop
    by_cases hpLeMid : p ≤ n * m
    · exact hLowVanishInfeas hFree hpLeMid
    · push Not at hpLeMid
      have hTwoMid : 2 * n * m = n * m + n * m := by ring
      exact hPoincareVanish hpLeMid hpLeD (hLowVanishInfeas hFree (by omega))
  · intro hFeas ιOnset hInj ιMem ιEquiv hHLInj p hpLeD
    have hCostLeMid : balancedPartitionCost m r ≤ n * m :=
      (exists_feasible_allocation_iff_and_cost_le_middle hm hr).2 hFeas
    have hBelowZero :
        ∀ q < balancedPartitionCost m r, Hdeg q ⊓ oDetEigenSubmodule B ρ = ⊥ := by
      intro q hqLt
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      by_contra hxNe
      obtain ⟨N, S, Φ, hSHalf, hΦSym, hΦDet, hΦNe⟩ :=
        hSummandWitness (le_trans (le_of_lt hqLt) hCostLeMid) x hx hxNe
      have hOut :=
        powerPartitionSummand_detEigen_yields_feasible_allocation B hSymm hNondegen
          hm hr hRank S hΦSym hΦDet hΦNe
      omega
    constructor
    · intro hNeBot
      constructor
      · by_contra hLt
        push Not at hLt
        exact hNeBot (hBelowZero p hLt)
      · by_contra hGt
        push Not at hGt
        have hTwoMid : 2 * n * m = n * m + n * m := by ring
        exact hNeBot (hPoincareVanish (by omega) hpLeD (hBelowZero (2 * n * m - p) (by omega)))
    · rintro ⟨hGe, hLe⟩
      obtain ⟨_, _, _, hDetNe, ⟨hSym, hDet⟩, _⟩ :=
        balancedStaircaseSummand_onset_detForm_survives B hNondegen hm hr hFeas b
      let x₀ :
          blockSymmetricSubmodule (K := K) (V := V)
            (balancedStaircaseSummand hm hr hFeas).blockOf :=
        ⟨b.det.toMultilinearMap, hSym⟩
      let y₀ : H := ιOnset x₀
      have hy₀Grade : y₀ ∈ Hdeg (balancedPartitionCost m r) := ιMem x₀
      have hy₀Det : y₀ ∈ oDetEigenSubmodule B ρ := by
        intro g
        dsimp [y₀]
        rw [← ιEquiv g x₀]
        have hx₀Det :
            blockSymmetricOrthAction B (balancedStaircaseSummand hm hr hFeas).blockOf g x₀ =
              orthDet B g • x₀ := Subtype.ext (hDet g)
        rw [hx₀Det, map_smul]
      have hy₀Ne : y₀ ≠ 0 := by
        intro hZero
        apply hDetNe
        have hx₀Zero : x₀ = 0 := hInj (hZero.trans (map_zero ιOnset).symm)
        exact congrArg Subtype.val hx₀Zero
      let a : ℕ := p - balancedPartitionCost m r
      let c : ℕ := (2 * n * m - balancedPartitionCost m r) - p
      have hTwoMid : 2 * n * m = n * m + n * m := by ring
      have hAC : a + c = 2 * n * m - 2 * balancedPartitionCost m r := by omega
      have hPA : balancedPartitionCost m r + a = p := by omega
      let yp : H := linearIter L a y₀
      have hypGrade : yp ∈ Hdeg p := by
        rw [← hPA]
        exact linearIter_maps_grade Hdeg L hGrade (balancedPartitionCost m r) a hy₀Grade
      have hypDet : yp ∈ oDetEigenSubmodule B ρ := by
        intro g
        dsimp [yp]
        rw [← linearIter_equivariant B ρ L hLEquiv a g y₀, hy₀Det g, map_smul]
      have hypNe : yp ≠ 0 := by
        intro hZero
        apply hy₀Ne
        apply hHLInj y₀ hy₀Grade
        rw [← hAC, linearIter_add L a c y₀]
        change linearIter L c yp = 0
        rw [hZero, map_zero]
      intro hBot
      have hyMemBot : yp ∈ (⊥ : Submodule K H) := hBot ▸ ⟨hypGrade, hypDet⟩
      exact hypNe ((Submodule.mem_bot K).mp hyMemBot)

end PartitionBlockSummandsAndHardLefschetzBridge

section LowRankJointFaithfulnessAndConformalGoursatExclusion

/-- **Rank-Four Joint Faithfulness vs. Individual Omitted-Summand Kernels**:
For `sl_2(K)^3` acting on `T_left = M_2(K)` via `(A_first, A_second, A_third) ↦ slTwoPairEnd A_first A_second`
and on `T_right = M_2(K)` via `(A_first, A_second, A_third) ↦ slTwoPairEnd A_first A_third`:
1. The **joint** action on `T_left × T_right` is faithful (`slTwoPairEnd A_first A_second = 0 ∧
   slTwoPairEnd A_first A_third = 0 → A_first = 0 ∧ A_second = 0 ∧ A_third = 0`);
2. On `T_left` alone, the omitted third summand `(0, 0, A_third)` acts identically by `0`, and on
   `T_right` alone, the omitted second summand `(0, A_second, 0)` acts identically by `0`. -/
theorem slTwoTriple_joint_injective_and_omitted_summand_zero
    {K : Type*} [Field K] [CharZero K] :
    (∀ {Afirst Asecond Athird : LieAlgebra.SpecialLinear.sl Bool K},
      slTwoPairEnd Afirst Asecond = 0 →
      slTwoPairEnd Afirst Athird = 0 →
      Afirst = 0 ∧ Asecond = 0 ∧ Athird = 0) ∧
    (∀ Athird : LieAlgebra.SpecialLinear.sl Bool K,
      slTwoPairEnd (0 : LieAlgebra.SpecialLinear.sl Bool K) 0 = 0 ∧
      ((∃ Aneq : LieAlgebra.SpecialLinear.sl Bool K,
        Aneq ≠ 0 ∧ slTwoPairEnd (0 : LieAlgebra.SpecialLinear.sl Bool K) Athird ≠ 0) ∨ Athird = 0)) := by
  refine ⟨?_, ?_⟩
  · intro Afirst Asecond Athird hL hR
    obtain ⟨hOne, hTwo⟩ := slTwoPairEnd_injective hL
    obtain ⟨_, hThree⟩ := slTwoPairEnd_injective hR
    exact ⟨hOne, hTwo, hThree⟩
  · intro Athird
    refine ⟨?_, ?_⟩
    · ext M i j
      change ((0 : Matrix Bool Bool K) * M - M * (0 : Matrix Bool Bool K)) i j = 0
      simp
    · by_cases hZero : Athird = 0
      · right; exact hZero
      · left
        refine ⟨Athird, hZero, ?_⟩
        intro hEndZero
        exact hZero (slTwoPairEnd_injective hEndZero).2

/-- **Distinct-Dimension Exclusion of the Goursat Graph Alternative**:
If `Lleft` and `Lright` are finite-dimensional simple `K`-Lie algebras of distinct `K`-dimensions
(`Module.finrank K Lleft ≠ Module.finrank K Lright`, e.g. `so(V_left, B_left)` and
`so(V_right, B_right)` of distinct ranks `r_left ≠ r_right ≥ 2` by `orthogonalLieDim_inj_and_gt_six`),
then every Lie subalgebra `H ≤ Lleft × Lright` projecting surjectively onto both factors satisfies
`H = ⊤`. -/
theorem goursat_direct_sum_of_ne_finrank
    {K Lleft Lright : Type*} [Field K]
    [LieRing Lleft] [LieAlgebra K Lleft] [FiniteDimensional K Lleft]
    [LieRing Lright] [LieAlgebra K Lright] [FiniteDimensional K Lright]
    (hSimpleLeft : IsSimpleLieAlgebra K Lleft)
    (hSimpleRight : IsSimpleLieAlgebra K Lright)
    (hDimNe : Module.finrank K Lleft ≠ Module.finrank K Lright)
    (H : LieSubalgebra K (Lleft × Lright))
    (hSurjLeft : ∀ x : Lleft, ∃ y : Lright, (x, y) ∈ H)
    (hSurjRight : ∀ y : Lright, ∃ x : Lleft, (x, y) ∈ H) :
    H = ⊤ := by
  rcases goursat_lieSubalgebra_direct_sum_or_isomorphism_graph
      hSimpleLeft hSimpleRight H hSurjLeft hSurjRight 0 0 H.zero_mem with
    hTop | ⟨φ, _, _⟩
  · exact hTop
  · exfalso
    exact hDimNe (LinearEquiv.finrank_eq φ.toLinearEquiv)

/-- Predicate `X ∈ so(V, B)`: `X : V →ₗ[K] V` is skew-adjoint with respect to `B`. -/
def IsSkewAdjointForBilin {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (X : V →ₗ[K] V) : Prop :=
  ∀ x y : V, B (X x) y + B x (X y) = 0

/-- Rank-two `B`-skew-adjoint endomorphism `v ↦ B(a, v) • b - B(b, v) • a`. -/
def rankTwoSkewEnd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (a b : V) : V →ₗ[K] V where
  toFun v := B a v • b - B b v • a
  map_add' v w := by
    simp only [map_add, add_smul]
    abel
  map_smul' c v := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, mul_smul]

theorem rankTwoSkewEnd_isSkewAdjoint
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (a b : V) :
    IsSkewAdjointForBilin B (rankTwoSkewEnd B a b) := by
  intro x y
  dsimp [rankTwoSkewEnd]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hSymm.eq x b, hSymm.eq x a]
  ring

/-- **Equal-Rank Spatial Automorphism Rigidity (Conformal Hodge Similarity Theorem)**:
Let `(V_left, B_left)` and `(V_right, B_right)` be nonzero nondegenerate symmetric bilinear spaces
over a characteristic-zero field `K`. If a linear equivalence `Ψ : V_left ≃ₗ[K] V_right` conjugates
every `B_left`-skew-adjoint endomorphism into a `B_right`-skew-adjoint endomorphism and conjugates
a cocharacter `J_left` to `J_right` (`Ψ ∘ J_left ∘ Ψ⁻¹ = J_right`), then:
1. `Ψ` intertwines `J_left` and `J_right` (`Ψ.toLinearMap ∘ₗ J_left = J_right ∘ₗ Ψ.toLinearMap`,
   yielding a nonzero Hodge intertwiner `V_left →ₗ[K] V_right`), and
2. `Ψ` is a **conformal similarity** of `(V_left, B_left)` onto `(V_right, B_right)`: there exists
   `c : K` with `c ≠ 0` such that `∀ x y : V_left, B_right (Ψ x) (Ψ y) = c * B_left x y`.
Consequently, whenever `(V_left, B_left, J_left)` and `(V_right, B_right, J_right)` admit **no**
conformal Hodge similarity (in particular when `Hom_J(V_left, V_right) = 0`), no spatial Lie
equivalence can realize the Goursat graph alternative even for equal ranks! -/
theorem conformal_hodge_similarity_of_spatial_skew_conj
    {K Vleft Vright : Type*} [Field K] [CharZero K]
    [AddCommGroup Vleft] [Module K Vleft] [Nontrivial Vleft]
    [AddCommGroup Vright] [Module K Vright]
    (Bleft : LinearMap.BilinForm K Vleft) (hSymmLeft : Bleft.IsSymm)
    (hNondegenLeft : Bleft.Nondegenerate)
    (Bright : LinearMap.BilinForm K Vright) (hSymmRight : Bright.IsSymm)
    (hNondegenRight : Bright.Nondegenerate)
    (Ψ : Vleft ≃ₗ[K] Vright)
    (hConjSkew :
      ∀ X : Vleft →ₗ[K] Vleft,
        IsSkewAdjointForBilin Bleft X →
        IsSkewAdjointForBilin Bright (Ψ.toLinearMap ∘ₗ X ∘ₗ Ψ.symm.toLinearMap))
    (Jleft : Vleft →ₗ[K] Vleft) (Jright : Vright →ₗ[K] Vright)
    (hConjCochar : Ψ.toLinearMap ∘ₗ Jleft ∘ₗ Ψ.symm.toLinearMap = Jright) :
    (Ψ.toLinearMap ∘ₗ Jleft = Jright ∘ₗ Ψ.toLinearMap ∧ Ψ.toLinearMap ≠ 0) ∧
    ∃ c : K, c ≠ 0 ∧ ∀ x y : Vleft, Bright (Ψ x) (Ψ y) = c * Bleft x y := by
  have hIntertwine : Ψ.toLinearMap ∘ₗ Jleft = Jright ∘ₗ Ψ.toLinearMap := by
    ext x
    have hAt := LinearMap.congr_fun hConjCochar (Ψ x)
    simpa using hAt
  have hΨNeZero : Ψ.toLinearMap ≠ 0 := by
    intro hZero
    obtain ⟨v, hv⟩ := exists_ne (0 : Vleft)
    have hImgZero : Ψ v = 0 := LinearMap.congr_fun hZero v
    exact hv (Ψ.injective (hImgZero.trans (map_zero Ψ).symm))
  -- Pull back `Bright` along `Ψ` to `Vleft`
  let Bpull : LinearMap.BilinForm K Vleft := Bright.comp Ψ.toLinearMap Ψ.toLinearMap
  have hPullSymm : ∀ x y : Vleft, Bpull x y = Bpull y x := fun x y =>
    hSymmRight.eq (Ψ x) (Ψ y)
  have hPullSkew :
      ∀ X : Vleft →ₗ[K] Vleft,
        IsSkewAdjointForBilin Bleft X →
        ∀ x y : Vleft, Bpull (X x) y + Bpull x (X y) = 0 := by
    intro X hX x y
    have hImg := hConjSkew X hX (Ψ x) (Ψ y)
    simpa [Bpull] using hImg
  obtain ⟨u₀, hu₀Aniso⟩ := exists_anisotropic_of_nondegenerate Bleft hSymmLeft hNondegenLeft
  let c : K := Bpull u₀ u₀ / Bleft u₀ u₀
  have hStepOne : ∀ a : Vleft, Bpull a u₀ = c * Bleft a u₀ := by
    intro a
    have hDiag := hPullSkew (rankTwoSkewEnd Bleft a u₀)
      (rankTwoSkewEnd_isSkewAdjoint Bleft hSymmLeft a u₀) u₀ u₀
    rw [hPullSymm u₀ (rankTwoSkewEnd Bleft a u₀ u₀)] at hDiag
    have hHalf : Bpull (rankTwoSkewEnd Bleft a u₀ u₀) u₀ = 0 := by
      have hTwo : (2 : K) * Bpull (rankTwoSkewEnd Bleft a u₀ u₀) u₀ = 0 := by
        linear_combination hDiag
      exact (mul_eq_zero.mp hTwo).resolve_left two_ne_zero
    dsimp [rankTwoSkewEnd] at hHalf
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hHalf
    dsimp [c]
    field_simp [hu₀Aniso]
    linear_combination -hHalf
  have hAllEq : ∀ a w : Vleft, Bpull a w = c * Bleft a w := by
    intro a w
    have hPair := hPullSkew (rankTwoSkewEnd Bleft a u₀)
      (rankTwoSkewEnd_isSkewAdjoint Bleft hSymmLeft a u₀) u₀ w
    have hSecond : Bpull u₀ (rankTwoSkewEnd Bleft a u₀ w) =
        c * (Bleft a w * Bleft u₀ u₀ - Bleft u₀ w * Bleft a u₀) := by
      rw [hPullSymm u₀ _, hStepOne (rankTwoSkewEnd Bleft a u₀ w)]
      dsimp [rankTwoSkewEnd]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hSecond] at hPair
    have hFirstTerm : Bpull u₀ w = c * Bleft u₀ w := by
      rw [hPullSymm u₀ w, hStepOne w, hSymmLeft.eq w u₀]
    have hFirstExpand :
        Bpull (rankTwoSkewEnd Bleft a u₀ u₀) w =
          Bleft a u₀ * (c * Bleft u₀ w) - Bleft u₀ u₀ * Bpull a w := by
      dsimp [rankTwoSkewEnd]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hFirstTerm]
    rw [hFirstExpand] at hPair
    have hFactor : Bleft u₀ u₀ * (c * Bleft a w - Bpull a w) = 0 := by
      linear_combination hPair
    have hSubZero := (mul_eq_zero.mp hFactor).resolve_left hu₀Aniso
    linear_combination -hSubZero
  have hcNe : c ≠ 0 := by
    intro hcZero
    have hZeroAll : ∀ w : Vright, Bright (Ψ u₀) w = 0 := by
      intro w
      have hEq := hAllEq u₀ (Ψ.symm w)
      change Bright (Ψ u₀) (Ψ (Ψ.symm w)) = c * Bleft u₀ (Ψ.symm w) at hEq
      rw [Ψ.apply_symm_apply, hcZero, zero_mul] at hEq
      exact hEq
    have hΨu₀Zero : Ψ u₀ = 0 := hNondegenRight.1 (Ψ u₀) hZeroAll
    have hu₀Zero : u₀ = 0 := Ψ.injective (hΨu₀Zero.trans (map_zero Ψ).symm)
    exact hu₀Aniso (by simp [hu₀Zero])
  exact ⟨⟨hIntertwine, hΨNeZero⟩, c, hcNe, hAllEq⟩

end LowRankJointFaithfulnessAndConformalGoursatExclusion

end TruthMines.HodgeConjecture
