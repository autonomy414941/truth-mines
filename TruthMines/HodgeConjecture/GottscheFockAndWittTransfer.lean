import TruthMines.HodgeConjecture.MultilinearBlockDeterminantBridge
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Göttsche Direct-Sum Block Modules, Sharp Heterogeneous Determinant Thresholds, and Ambient Witt Transfer

Establishes the pure-kernel multilinear and representation-theoretic bridge between direct-sum
partition-weighted block-symmetric `O(V, B)`-modules `(V × U)^M` (where `O(V, B)` acts trivially on
`U`) and the pure-`V` `PowerPartitionSummand` model, proves the sharp necessary-and-sufficient (`↔`)
determinant-vanishing threshold across all heterogeneous weight tuples `(n_1, ..., n_m)`, and
formalizes constructive ambient Witt subspace-transitivity over algebraically closed fields:

1. **Concrete Göttsche Direct-Sum `(V × U)`-Block Modules, `hSummandWitness` Reduction, and
   Necessity of `det = -1` `O(V, B)`-Equivariance**:
   Expands any multilinear form on `V × (∀ d : Fin D, Ufam d)` across pure-grade slot choices
   `γ : Fin M → Option (Fin D)`, proving that every nonzero block-symmetric `det`-eigenform
   (homogeneous of half-degree `p` when graded) restricts along its `V`-slots to an explicit
   nonzero block-symmetric `det`-eigenform in `PowerPartitionSummand n m N` (`S.halfDeg = p`).
   Consequently, `hSummandWitness` reduces to exhibiting a finite family of **`O(V, B)`-equivariant**
   linear maps from homogeneous Göttsche block modules whose sum covers `soFixedSubmodule`
   (`gottsche_graded_source_discharges_hSummandWitness`). Conversely, an `SO(V, B)`-equivariant
   bijection alone does **not** preserve `det`-eigenspace vanishing
   (`soEquivariant_iso_does_not_preserve_detEigen`), proving that full `O(V, B)`-equivariance across
   determinant-`-1` reflections is indispensable.
2. **Sharp Necessary-and-Sufficient (`↔`) Heterogeneous Göttsche Determinant Threshold**:
   Defines `maxStaircaseParts k = max {s ≤ k | triangularNum s ≤ k}` and proves the exact
   invariant-theoretic classification (`mixedGottscheBlock_detEigen_eq_bot_iff`): across all
   `MixedGottscheBlockSummand m M` of weight profile `weights : Fin m → ℕ`, the block-symmetric
   `O(V, B)` `det`-eigenspace on `(V × U)^M` vanishes identically (`= ⊥`) **if and only if**
   `∑_{f=1}^m maxStaircaseParts (weights f) < finrank K V`.
3. **Orthogonal Subspace Extension (`T ≤ V_surf` over `K`) and Constructive Ambient Witt
   Subspace-Transitivity (`W_1, W_2 ≤ E` over `IsAlgClosed K`)**:
   Constructs orthogonal bases over any characteristic-zero field, canonical `det`-preserving lifts
   `O(T) →* O(E)` across `E ≃ T × T^⊥`, orthonormal bases over `[IsAlgClosed K]`, and ambient
   orthogonal transformations `g₀ ∈ O(E, B_E)` mapping any rank-`r` nondegenerate subspace
   `W_1 ≤ V_surf ≤ E` onto any rank-`r` nondegenerate subspace `T ≤ E`, transferring Göttsche
   `det`-vanishing from `W_1` to `T` for all `1 ≤ r ≤ finrank K V_surf`.
4. **Arithmetic Parameter Separation Certificates (`r = 21` and Mixed-Weight Tuples)**:
   Records arithmetic parameter separations between `PartitionCapacityDeterminantFree` and
   `FreePolynomialDeterminantFree` at `r = 21` (`m ∈ {2, 4, 5, 10}`) and heterogeneous mixed-weight
   capacity sums (`(152, 14)` for `< 21`, `(170, 14)` and `(135, 14, 2)` for `< 22`).
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators

section GottscheDirectSumBlockModules

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Extension of `g ∈ O(V, B)` to `V × U` acting as `g` on `V` and as the identity on the
`O(V, B)`-trivial summand `U`. -/
def prodOrthLinearEquiv (B : LinearMap.BilinForm K V) (U : Type*) [AddCommGroup U] [Module K U]
    (g : OrthogonalSubgroup B) : (V × U) ≃ₗ[K] (V × U) where
  toFun x := ((g : V ≃ₗ[K] V) x.1, x.2)
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]
  invFun x := ((g : V ≃ₗ[K] V).symm x.1, x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Diagonal `O(V, B)`-representation on `M`-slot multilinear forms over `V × U`, acting via
`g⁻¹` on the `V`-coordinate and trivially on `U`. -/
def gottscheDirectSumOrthAction (B : LinearMap.BilinForm K V)
    (U : Type*) [AddCommGroup U] [Module K U] (M : ℕ) :
    OrthogonalSubgroup B →*
      (MultilinearMap K (fun _ : Fin M => V × U) K ≃ₗ[K]
        MultilinearMap K (fun _ : Fin M => V × U) K) where
  toFun g :=
    { toLinearMap :=
        multilinearPullback M (prodOrthLinearEquiv B U g⁻¹).toLinearMap
      invFun :=
        multilinearPullback M (prodOrthLinearEquiv B U g).toLinearMap
      left_inv := fun Ψ => by
        ext w
        change Ψ (fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V)
          ((g : V ≃ₗ[K] V) (w j).1), (w j).2)) = Ψ w
        have hEq :
            (fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V)
              ((g : V ≃ₗ[K] V) (w j).1), (w j).2)) = w := by
          ext j
          · exact (g : V ≃ₗ[K] V).symm_apply_apply (w j).1
          · rfl
        rw [hEq]
      right_inv := fun Ψ => by
        ext w
        change Ψ (fun j => ((g : V ≃ₗ[K] V)
          (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (w j).1), (w j).2)) = Ψ w
        have hEq :
            (fun j => ((g : V ≃ₗ[K] V)
              (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (w j).1), (w j).2)) = w := by
          ext j
          · exact (g : V ≃ₗ[K] V).apply_symm_apply (w j).1
          · rfl
        rw [hEq] }
  map_one' := by ext Ψ w; rfl
  map_mul' _ _ := by ext Ψ w; rfl

@[simp]
theorem gottscheDirectSumOrthAction_apply (B : LinearMap.BilinForm K V)
    (U : Type*) [AddCommGroup U] [Module K U] (M : ℕ)
    (g : OrthogonalSubgroup B)
    (Ψ : MultilinearMap K (fun _ : Fin M => V × U) K)
    (w : Fin M → V × U) :
    gottscheDirectSumOrthAction B U M g Ψ w =
      Ψ (fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (w j).1, (w j).2)) := rfl

theorem gottscheDirectSumOrthAction_comm_slotPerm
    (B : LinearMap.BilinForm K V) (U : Type*) [AddCommGroup U] [Module K U] (M : ℕ)
    (g : OrthogonalSubgroup B) (σ : Equiv.Perm (Fin M))
    (Ψ : MultilinearMap K (fun _ : Fin M => V × U) K) :
    gottscheDirectSumOrthAction B U M g (multilinearSlotPerm K (V × U) M σ Ψ) =
      multilinearSlotPerm K (V × U) M σ (gottscheDirectSumOrthAction B U M g Ψ) := by
  ext w
  rfl

theorem gottscheDirectSumOrthAction_mem_blockSymmetric
    (B : LinearMap.BilinForm K V) (U : Type*) [AddCommGroup U] [Module K U]
    {M : ℕ} {BIdx : Type*} (blockOf : Fin M → BIdx)
    (g : OrthogonalSubgroup B)
    {Ψ : MultilinearMap K (fun _ : Fin M => V × U) K}
    (hΨ : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × U) blockOf) :
    gottscheDirectSumOrthAction B U M g Ψ ∈
      blockSymmetricSubmodule (K := K) (V := V × U) blockOf := by
  intro σ hσ
  rw [← gottscheDirectSumOrthAction_comm_slotPerm, hΨ σ hσ]

/-- Restricted `O(V, B)`-representation on the block-symmetric Göttsche submodule
`blockSymmetricSubmodule (V := V × U) blockOf`. -/
def gottscheBlockSymmetricOrthAction
    (B : LinearMap.BilinForm K V) (U : Type*) [AddCommGroup U] [Module K U]
    {M : ℕ} {BIdx : Type*} (blockOf : Fin M → BIdx) :
    OrthogonalSubgroup B →*
      (blockSymmetricSubmodule (K := K) (V := V × U) blockOf ≃ₗ[K]
        blockSymmetricSubmodule (K := K) (V := V × U) blockOf) where
  toFun g :=
    { toFun := fun x =>
        ⟨gottscheDirectSumOrthAction B U M g x.1,
          gottscheDirectSumOrthAction_mem_blockSymmetric B U blockOf g x.2⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add _ x.1 y.1
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul _ c x.1
      invFun := fun x =>
        ⟨gottscheDirectSumOrthAction B U M g⁻¹ x.1,
          gottscheDirectSumOrthAction_mem_blockSymmetric B U blockOf g⁻¹ x.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        change (gottscheDirectSumOrthAction B U M g⁻¹ *
          gottscheDirectSumOrthAction B U M g) x.1 = x.1
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := fun x => by
        apply Subtype.ext
        change (gottscheDirectSumOrthAction B U M g *
          gottscheDirectSumOrthAction B U M g⁻¹) x.1 = x.1
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- Pure-component projection of a single slot `(v, u) ∈ V × (∀ d : Fin D, Ufam d)` indexed by
`Option (Fin D)`: `none` selects `(v, 0)` (transcendental `V`-slot of half-degree `1`), and
`some d` selects `(0, Pi.single d (u d))` (trivial `Ufam d`-slot of half-degree `d.1`). -/
def gradedSlotSingle {D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (c : Option (Fin D)) (x : V × (∀ d : Fin D, Ufam d)) :
    V × (∀ d : Fin D, Ufam d) :=
  match c with
  | none => (x.1, 0)
  | some d => (0, Pi.single d (x.2 d))

omit [Module K V] in
theorem sum_gradedSlotSingle {D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (x : V × (∀ d : Fin D, Ufam d)) :
    (∑ c : Option (Fin D), gradedSlotSingle (K := K) (V := V) c x) = x := by
  rw [Fintype.sum_option]
  dsimp [gradedSlotSingle]
  ext
  · simp [Prod.fst_sum]
  · rename_i d'
    simp [Prod.snd_sum, Finset.sum_apply]

/-- Slot-wise pure-grade projection of an `M`-tuple `w : Fin M → V × (∀ d : Fin D, Ufam d)`
along `γ : Fin M → Option (Fin D)`. -/
def gradedSlotProj {M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (γ : Fin M → Option (Fin D))
    (w : Fin M → V × (∀ d : Fin D, Ufam d)) (j : Fin M) :
    V × (∀ d : Fin D, Ufam d) :=
  gradedSlotSingle (K := K) (V := V) (γ j) (w j)

/-- Partial slot projection operating only on coordinates in `A ⊆ Fin M` (for inductive multilinearity
expansion across `(Fin M → Option (Fin D))`). -/
private def hybridGradedSlot {M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (A : Finset (Fin M)) (γ : ∀ j : Fin M, j ∈ A → Option (Fin D))
    (w : Fin M → V × (∀ d : Fin D, Ufam d)) (j : Fin M) :
    V × (∀ d : Fin D, Ufam d) :=
  if hj : j ∈ A then gradedSlotSingle (K := K) (V := V) (γ j hj) (w j) else w j

/-- **Multilinear Direct-Sum Graded Expansion**:
Every multilinear form `Ψ` on `(V × (∀ d : Fin D, Ufam d))^M` equals the sum of its evaluations
over all `(D + 1)^M` pure-component slot configurations `γ : Fin M → Option (Fin D)`. -/
theorem multilinear_graded_prod_sum_over_configs
    {M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (Ψ : MultilinearMap K (fun _ : Fin M => V × (∀ d : Fin D, Ufam d)) K)
    (w : Fin M → V × (∀ d : Fin D, Ufam d)) :
    Ψ w = ∑ γ : Fin M → Option (Fin D),
      Ψ (gradedSlotProj (K := K) (V := V) γ w) := by
  have hAux :
      ∀ (A : Finset (Fin M)),
        Ψ w = ∑ γ : (∀ j : Fin M, j ∈ A → Option (Fin D)),
          Ψ (hybridGradedSlot (K := K) (V := V) A γ w) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      let uDef : ∀ j : Fin M, j ∈ (∅ : Finset (Fin M)) → Option (Fin D) :=
        fun _ h => False.elim (Finset.notMem_empty _ h)
      rw [Finset.sum_eq_single uDef]
      · congr 1
      · intro γ _ hNe
        exact False.elim (hNe (funext fun _ => funext fun h => False.elim (Finset.notMem_empty _ h)))
      · intro hNot
        exact False.elim (hNot (Finset.mem_univ uDef))
    | @insert a A ha ih =>
      let eSplit :
          (∀ j : Fin M, j ∈ insert a A → Option (Fin D)) ≃
            Option (Fin D) × (∀ j : Fin M, j ∈ A → Option (Fin D)) :=
        { toFun := fun γ => (γ a (Finset.mem_insert_self a A),
            fun j hj => γ j (Finset.mem_insert_of_mem hj))
          invFun := fun p j hj =>
            if hja : j = a then p.1
            else p.2 j ((Finset.mem_insert.mp hj).resolve_left hja)
          left_inv := fun γ => by
            funext j hj
            by_cases hja : j = a
            · subst hja; simp
            · simp [hja]
          right_inv := fun p => by
            rcases p with ⟨c, γ₀⟩
            apply Prod.ext
            · simp
            · funext j hj
              have hne : j ≠ a := fun h => ha (h ▸ hj)
              simp [hne] }
      rw [Fintype.sum_equiv eSplit _ (fun p => Ψ (hybridGradedSlot (insert a A) (eSplit.symm p) w))
        (fun γ => by rw [eSplit.symm_apply_apply]), Fintype.sum_prod_type_right]
      rw [ih]
      refine Finset.sum_congr rfl fun γ₀ _ => ?_
      have hUpdate :
          ∀ c : Option (Fin D),
            hybridGradedSlot (K := K) (V := V) (insert a A) (eSplit.symm (c, γ₀)) w =
              Function.update (hybridGradedSlot (K := K) (V := V) A γ₀ w) a
                (gradedSlotSingle (K := K) (V := V) c (w a)) := by
        intro c
        funext j
        by_cases hja : j = a
        · subst hja
          simp [hybridGradedSlot, eSplit]
        · have hMemIff : j ∈ insert a A ↔ j ∈ A := by simp [hja]
          by_cases hjA : j ∈ A
          · have hjIns : j ∈ insert a A := Finset.mem_insert_of_mem hjA
            simp [hybridGradedSlot, eSplit, hja, hjA, hjIns]
          · have hjNotIns : j ∉ insert a A := fun h => hjA (hMemIff.mp h)
            simp [hybridGradedSlot, hja, hjA, hjNotIns]
      simp_rw [hUpdate]
      rw [← Ψ.map_update_sum Finset.univ a
        (fun c => gradedSlotSingle (K := K) (V := V) c (w a))
        (hybridGradedSlot (K := K) (V := V) A γ₀ w), sum_gradedSlotSingle]
      have hBase : Function.update (hybridGradedSlot (K := K) (V := V) A γ₀ w) a (w a) =
          hybridGradedSlot (K := K) (V := V) A γ₀ w := by
        funext j
        by_cases hja : j = a
        · subst hja; simp [Function.update_self, hybridGradedSlot, ha]
        · simp [Function.update_of_ne hja]
      rw [hBase]
  have hUniv := hAux Finset.univ
  let eUniv : (∀ j : Fin M, j ∈ (Finset.univ : Finset (Fin M)) → Option (Fin D)) ≃
      (Fin M → Option (Fin D)) :=
    { toFun := fun γ j => γ j (Finset.mem_univ j)
      invFun := fun γ j _ => γ j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hUniv]
  refine Fintype.sum_equiv eUniv _ _ fun γ => ?_
  congr 1
  funext j
  simp [hybridGradedSlot, gradedSlotProj, eUniv]

/-- Extension of a permutation `τSub` of `{j : Fin M // j ∈ S}` by the identity outside `S`. -/
def extendSubtypePerm {M : ℕ} {S : Finset (Fin M)}
    (τSub : Equiv.Perm {j : Fin M // j ∈ S}) : Equiv.Perm (Fin M) where
  toFun j := if hj : j ∈ S then (τSub ⟨j, hj⟩).1 else j
  invFun j := if hj : j ∈ S then (τSub.symm ⟨j, hj⟩).1 else j
  left_inv j := by
    by_cases hj : j ∈ S
    · have hMem : (τSub ⟨j, hj⟩).1 ∈ S := (τSub ⟨j, hj⟩).2
      simp only [hj, hMem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp [hj]
  right_inv j := by
    by_cases hj : j ∈ S
    · have hMem : (τSub.symm ⟨j, hj⟩).1 ∈ S := (τSub.symm ⟨j, hj⟩).2
      simp only [hj, hMem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp [hj]

@[simp]
theorem extendSubtypePerm_of_mem {M : ℕ} {S : Finset (Fin M)}
    (τSub : Equiv.Perm {j : Fin M // j ∈ S}) {j : Fin M} (hj : j ∈ S) :
    extendSubtypePerm τSub j = (τSub ⟨j, hj⟩).1 := by
  simp [extendSubtypePerm, hj]

@[simp]
theorem extendSubtypePerm_of_not_mem {M : ℕ} {S : Finset (Fin M)}
    (τSub : Equiv.Perm {j : Fin M // j ∈ S}) {j : Fin M} (hj : j ∉ S) :
    extendSubtypePerm τSub j = j := by
  simp [extendSubtypePerm, hj]

/-- Embeds an `N`-tuple `v : Fin N → V` into `(V × U)^M` along `e : Fin N ≃ {j // j ∈ S}`, placing
`(v (e⁻¹ j), 0)` on `j ∈ S` and freezing `(0, u₀ j)` on `j ∉ S`. -/
def liftToGottscheSlots {U : Type*} [AddCommGroup U] [Module K U]
    {M N : ℕ} {S : Finset (Fin M)}
    (e : Fin N ≃ {j : Fin M // j ∈ S}) (u₀ : Fin M → U)
    (v : Fin N → V) (j : Fin M) : V × U :=
  if hj : j ∈ S then (v (e.symm ⟨j, hj⟩), 0) else (0, u₀ j)

/-- Pure-`V` multilinear restriction of `Ψ : MultilinearMap K (fun _ : Fin M => V × U) K` along
`e : Fin N ≃ {j // j ∈ S}` with frozen `U`-background `u₀`. -/
def restrictGottscheToPureV {U : Type*} [AddCommGroup U] [Module K U]
    {M N : ℕ} {S : Finset (Fin M)}
    (e : Fin N ≃ {j : Fin M // j ∈ S}) (u₀ : Fin M → U)
    (Ψ : MultilinearMap K (fun _ : Fin M => V × U) K) :
    MultilinearMap K (fun _ : Fin N => V) K where
  toFun v := Ψ (liftToGottscheSlots (K := K) e u₀ v)
  map_update_add' v i x y := by
    have hUpd :
        ∀ z : V,
          liftToGottscheSlots (K := K) e u₀ (Function.update v i z) =
            Function.update (liftToGottscheSlots (K := K) e u₀ v) (e i).1 (z, 0) := by
      intro z
      funext j
      by_cases hje : j = (e i).1
      · subst hje
        have hMem : (e i).1 ∈ S := (e i).2
        have hSymm : e.symm ⟨(e i).1, hMem⟩ = i := e.symm_apply_apply i
        simp [liftToGottscheSlots, hMem, hSymm]
      · simp only [Function.update_of_ne hje]
        by_cases hjS : j ∈ S
        · have hNeI : e.symm ⟨j, hjS⟩ ≠ i := by
            intro hEq
            apply hje
            have hAp := congrArg (fun t => (e t).1) hEq
            simpa using hAp
          simp [liftToGottscheSlots, hjS, hNeI]
        · simp [liftToGottscheSlots, hjS]
    have hPairAdd : ((x + y : V), (0 : U)) = (x, 0) + (y, 0) := by ext <;> simp
    rw [hUpd (x + y), hUpd x, hUpd y, hPairAdd, Ψ.map_update_add]
  map_update_smul' v i c x := by
    have hUpd :
        ∀ z : V,
          liftToGottscheSlots (K := K) e u₀ (Function.update v i z) =
            Function.update (liftToGottscheSlots (K := K) e u₀ v) (e i).1 (z, 0) := by
      intro z
      funext j
      by_cases hje : j = (e i).1
      · subst hje
        have hMem : (e i).1 ∈ S := (e i).2
        have hSymm : e.symm ⟨(e i).1, hMem⟩ = i := e.symm_apply_apply i
        simp [liftToGottscheSlots, hMem, hSymm]
      · simp only [Function.update_of_ne hje]
        by_cases hjS : j ∈ S
        · have hNeI : e.symm ⟨j, hjS⟩ ≠ i := by
            intro hEq
            apply hje
            have hAp := congrArg (fun t => (e t).1) hEq
            simpa using hAp
          simp [liftToGottscheSlots, hjS, hNeI]
        · simp [liftToGottscheSlots, hjS]
    have hPairSmul : ((c • x : V), (0 : U)) = c • ((x : V), (0 : U)) := by ext <;> simp
    rw [hUpd (c • x), hUpd x, hPairSmul, Ψ.map_update_smul]

/-- Restricting a block-symmetric `det`-eigenform on `(V × U)^M` along `e : Fin N ≃ {j // j ∈ S}`
preserves both block symmetry (with induced block map `s ↦ blockOf (e s).1`) and `det`-equivariance
under `O(V, B)`. -/
theorem restrictGottscheToPureV_mem_blockSymmetric_and_detEigen
    [CharZero K] (B : LinearMap.BilinForm K V)
    {U : Type*} [AddCommGroup U] [Module K U]
    {M N : ℕ} {BIdx : Type*} (blockOf : Fin M → BIdx)
    {S : Finset (Fin M)} (e : Fin N ≃ {j : Fin M // j ∈ S}) (u₀ : Fin M → U)
    {Ψ : MultilinearMap K (fun _ : Fin M => V × U) K}
    (hSym : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × U) blockOf)
    (hDet : Ψ ∈ oDetEigenSubmodule B (gottscheDirectSumOrthAction B U M)) :
    restrictGottscheToPureV (K := K) e u₀ Ψ ∈
        blockSymmetricSubmodule (K := K) (V := V) (fun s : Fin N => blockOf (e s).1) ∧
      restrictGottscheToPureV (K := K) e u₀ Ψ ∈
        oDetEigenSubmodule B (multilinearOrthAction B N) := by
  constructor
  · intro τ hτ
    ext v
    let τSub : Equiv.Perm {j : Fin M // j ∈ S} := e.symm.trans (τ.trans e)
    let σ : Equiv.Perm (Fin M) := extendSubtypePerm τSub
    have hσBlock : σ ∈ BlockPermSubgroup blockOf := by
      intro j
      by_cases hj : j ∈ S
      · dsimp [σ, τSub]
        rw [extendSubtypePerm_of_mem _ hj]
        have hτAt := hτ (e.symm ⟨j, hj⟩)
        simpa using hτAt
      · dsimp [σ]
        rw [extendSubtypePerm_of_not_mem _ hj]
    have hSlotEq :
        liftToGottscheSlots (K := K) e u₀ (v ∘ τ) =
          liftToGottscheSlots (K := K) e u₀ v ∘ σ := by
      funext j
      by_cases hj : j ∈ S
      · have hσMem : σ j ∈ S := by
          dsimp [σ]
          rw [extendSubtypePerm_of_mem _ hj]
          exact (τSub ⟨j, hj⟩).2
        have hSubEq : (⟨σ j, hσMem⟩ : {k : Fin M // k ∈ S}) = e (τ (e.symm ⟨j, hj⟩)) := by
          apply Subtype.ext
          dsimp [σ, τSub]
          exact extendSubtypePerm_of_mem _ hj
        simp only [Function.comp_apply, liftToGottscheSlots, hj, hσMem, ↓reduceDIte]
        rw [hSubEq, Equiv.symm_apply_apply]
      · have hσEq : σ j = j := extendSubtypePerm_of_not_mem _ hj
        simp [Function.comp_apply, liftToGottscheSlots, hj, hσEq]
    change Ψ (liftToGottscheSlots (K := K) e u₀ (v ∘ τ)) =
      Ψ (liftToGottscheSlots (K := K) e u₀ v)
    rw [hSlotEq]
    exact MultilinearMap.congr_fun (hSym σ hσBlock) (liftToGottscheSlots (K := K) e u₀ v)
  · intro g
    ext v
    have hActEq :
        liftToGottscheSlots (K := K) e u₀ (fun s => ((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (v s)) =
          fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V)
            (liftToGottscheSlots (K := K) e u₀ v j).1,
            (liftToGottscheSlots (K := K) e u₀ v j).2) := by
      funext j
      by_cases hj : j ∈ S <;> simp [liftToGottscheSlots, hj]
    change Ψ (liftToGottscheSlots (K := K) e u₀
        (fun s => ((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (v s))) =
      orthDet B g * Ψ (liftToGottscheSlots (K := K) e u₀ v)
    rw [hActEq]
    exact MultilinearMap.congr_fun (hDet g) (liftToGottscheSlots (K := K) e u₀ v)

/-- Ungraded pure-`V` projection theorem: every nonzero block-symmetric `det`-eigenform on
`(V × U)^M` restricts along some subset `S ⊆ Fin M` (`N = S.card`) to a nonzero pure-`V`
block-symmetric `det`-eigenform. -/
theorem gottscheDirectSum_detEigen_projects_to_pureV
    [CharZero K] (B : LinearMap.BilinForm K V)
    {U : Type*} [AddCommGroup U] [Module K U]
    {M : ℕ} {BIdx : Type*} (blockOf : Fin M → BIdx)
    {Ψ : MultilinearMap K (fun _ : Fin M => V × U) K}
    (hSym : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × U) blockOf)
    (hDet : Ψ ∈ oDetEigenSubmodule B (gottscheDirectSumOrthAction B U M))
    (hNe : Ψ ≠ 0) :
    ∃ (S : Finset (Fin M)) (e : Fin S.card ≃ {j : Fin M // j ∈ S})
      (Φ : MultilinearMap K (fun _ : Fin S.card => V) K),
      Φ ∈ blockSymmetricSubmodule (K := K) (V := V) (fun s => blockOf (e s).1) ∧
      Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B S.card) ∧
      Φ ≠ 0 := by
  have hExistsW : ∃ w₀ : Fin M → V × U, Ψ w₀ ≠ 0 := by
    by_contra hAll
    push Not at hAll
    apply hNe
    ext w
    exact hAll w
  obtain ⟨w₀, hw₀Ne⟩ := hExistsW
  let Ufam : Fin 1 → Type _ := fun _ => U
  let eProd : (V × (∀ d : Fin 1, Ufam d)) ≃ₗ[K] (V × U) :=
    { toFun := fun p => (p.1, p.2 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => (p.1, fun _ => p.2)
      left_inv := fun p => by
        ext
        · rfl
        · rename_i d; fin_cases d; rfl
      right_inv := fun _ => rfl }
  let Ψ1 : MultilinearMap K (fun _ : Fin M => V × (∀ d : Fin 1, Ufam d)) K :=
    Ψ.compLinearMap (fun _ => eProd.toLinearMap)
  let w1 : Fin M → V × (∀ d : Fin 1, Ufam d) := fun j => eProd.symm (w₀ j)
  have hΨ1Ne : Ψ1 w1 ≠ 0 := by
    have hComp : (fun j => eProd (w1 j)) = w₀ := by
      funext j
      exact eProd.apply_symm_apply (w₀ j)
    change Ψ (fun j => eProd (w1 j)) ≠ 0
    rwa [hComp]
  rw [multilinear_graded_prod_sum_over_configs (K := K) (V := V) Ψ1 w1] at hΨ1Ne
  obtain ⟨γ, _, hγNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΨ1Ne
  let S : Finset (Fin M) := Finset.univ.filter (fun j : Fin M => γ j = none)
  let e : Fin S.card ≃ {j : Fin M // j ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let u₀ : Fin M → U := fun j => (eProd (gradedSlotProj (K := K) (V := V) γ w1 j)).2
  let Φ := restrictGottscheToPureV (K := K) e u₀ Ψ
  obtain ⟨hΦSym, hΦDet⟩ :=
    restrictGottscheToPureV_mem_blockSymmetric_and_detEigen B blockOf e u₀ hSym hDet
  refine ⟨S, e, Φ, hΦSym, hΦDet, ?_⟩
  intro hΦZero
  apply hγNe
  let v₀ : Fin S.card → V := fun s => (w₀ (e s).1).1
  have hEvalZero : Φ v₀ = 0 := by simp [hΦZero]
  have hMatch :
      liftToGottscheSlots (K := K) e u₀ v₀ =
        fun j => eProd.toLinearMap (gradedSlotProj (K := K) (V := V) γ w1 j) := by
    ext j
    · by_cases hj : j ∈ S
      · have hγNone : γ j = none := (Finset.mem_filter.mp hj).2
        simp [liftToGottscheSlots, hj, v₀, gradedSlotProj, gradedSlotSingle, hγNone, eProd, w1]
      · have hγSome : γ j ≠ none := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        cases hγ : γ j with
        | none => exact False.elim (hγSome hγ)
        | some d =>
          simp [liftToGottscheSlots, hj, gradedSlotProj, gradedSlotSingle, hγ, eProd]
    · by_cases hj : j ∈ S
      · have hγNone : γ j = none := (Finset.mem_filter.mp hj).2
        simp [liftToGottscheSlots, hj, gradedSlotProj, gradedSlotSingle, hγNone, eProd]
      · simp [liftToGottscheSlots, hj, u₀, eProd]
  change Ψ1 (gradedSlotProj (K := K) (V := V) γ w1) = 0
  change Ψ (fun j => eProd.toLinearMap (gradedSlotProj (K := K) (V := V) γ w1 j)) = 0
  rw [← hMatch]
  exact hEvalZero

/-- Half-degree of a pure-grade slot configuration `γ : Fin M → Option (Fin D)` inside a weight-`n`
Göttsche block summand on `X^m`: de Cataldo–Migliorini partition shift
`∑_{f, i} (i - 1) * mult f i` plus `# {j | γ j = none}` (transcendental `V`-slots of half-degree
`1`) plus `∑_{γ j = some d} d.1` (trivial `Ufam d`-slots of half-degree `d.1`). -/
def gottscheConfigHalfDeg (n m : ℕ) {M D : ℕ} (mult : Fin m → ℕ → ℕ)
    (γ : Fin M → Option (Fin D)) : ℕ :=
  (∑ f : Fin m, ∑ i ∈ Finset.Icc 1 n, (i - 1) * mult f i) +
    (Finset.univ.filter (fun j : Fin M => γ j = none)).card +
    (∑ j : Fin M, match γ j with | none => 0 | some d => d.1)

/-- Concrete equal-weight-`n` Göttsche block summand data on an `m`-fold power `(S^[n])^m`,
where all `M` symmetric-power slots take values in `H^*(S) = V ⊕ U`. -/
structure GottscheBlockSummand (n m M : ℕ) where
  mult : Fin m → ℕ → ℕ
  weight_eq : ∀ f : Fin m, (∑ i ∈ Finset.Icc 1 n, i * mult f i) = n
  factorOf : Fin M → Fin m
  levelOf : Fin M → ℕ
  level_mem : ∀ j : Fin M, levelOf j ∈ Finset.Icc 1 n
  slot_le_mult :
    ∀ (f : Fin m) (i : ℕ),
      (Finset.univ.filter (fun j : Fin M => factorOf j = f ∧ levelOf j = i)).card ≤ mult f i

/-- Combined block label `(factorOf j, levelOf j)` of slot `j : Fin M`. -/
def GottscheBlockSummand.blockOf {n m M : ℕ} (G : GottscheBlockSummand n m M) (j : Fin M) :
    Fin m × ℕ :=
  (G.factorOf j, G.levelOf j)

/-- Restricts a `GottscheBlockSummand n m M` to a subset `S ⊆ Fin M` of `V`-slots
(`e : Fin N ≃ {j // j ∈ S}`) with trivial-slot half-degree `trivDeg`, producing a concrete
`PowerPartitionSummand n m N`. -/
def GottscheBlockSummand.toPowerPartitionSummand {n m M N : ℕ}
    (G : GottscheBlockSummand n m M) {S : Finset (Fin M)}
    (e : Fin N ≃ {j : Fin M // j ∈ S}) (trivDeg : ℕ) :
    PowerPartitionSummand n m N where
  mult := G.mult
  weight_eq := G.weight_eq
  factorOf s := G.factorOf (e s).1
  levelOf s := G.levelOf (e s).1
  level_mem s := G.level_mem (e s).1
  slot_le_mult f i := by
    let emb : {s : Fin N // G.factorOf (e s).1 = f ∧ G.levelOf (e s).1 = i} ↪
        {j : Fin M // G.factorOf j = f ∧ G.levelOf j = i} :=
      { toFun := fun s => ⟨(e s.1).1, s.2⟩
        inj' := fun s₁ s₂ h => by
          have hVal :
              ((⟨(e s₁.1).1, s₁.2⟩ : {j : Fin M // G.factorOf j = f ∧ G.levelOf j = i})).1 =
                ((⟨(e s₂.1).1, s₂.2⟩ : {j : Fin M // G.factorOf j = f ∧ G.levelOf j = i})).1 :=
            congrArg Subtype.val h
          exact Subtype.ext (e.injective (Subtype.ext hVal)) }
    have hCardLe :
        (Finset.univ.filter (fun s : Fin N => G.factorOf (e s).1 = f ∧ G.levelOf (e s).1 = i)).card ≤
          (Finset.univ.filter (fun j : Fin M => G.factorOf j = f ∧ G.levelOf j = i)).card := by
      simpa [Fintype.card_subtype] using Fintype.card_le_of_embedding emb
    exact le_trans hCardLe (G.slot_le_mult f i)
  trivDeg := trivDeg

/-- Homogeneity of a Göttsche multilinear form `Ψ` of exact half-degree `p`: `Ψ` vanishes on every
pure-grade slot configuration `γ` whose half-degree differs from `p`. -/
def IsGottscheHomogeneousOfHalfDeg {n m M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (G : GottscheBlockSummand n m M) (p : ℕ)
    (Ψ : MultilinearMap K (fun _ : Fin M => V × (∀ d : Fin D, Ufam d)) K) : Prop :=
  ∀ (γ : Fin M → Option (Fin D)) (w : Fin M → V × (∀ d : Fin D, Ufam d)),
    gottscheConfigHalfDeg n m G.mult γ ≠ p →
      Ψ (gradedSlotProj (K := K) (V := V) γ w) = 0

/-- **Unconditional Graded Göttsche Projection to `PowerPartitionSummand` (Core `hSummandWitness`
Step)**:
Every nonzero block-symmetric `det`-eigenform `Ψ` on `V × (∀ d : Fin D, Ufam d)` homogeneous of
half-degree `p` inside a `GottscheBlockSummand n m M` restricts to an explicit nonzero
block-symmetric `det`-eigenform `Φ` in an explicit `PowerPartitionSummand n m N` of **exact**
half-degree `S.halfDeg = p`. -/
theorem gottscheHomogeneous_detEigen_projects_to_powerPartitionSummand
    [CharZero K] (B : LinearMap.BilinForm K V)
    {n m M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (G : GottscheBlockSummand n m M) (p : ℕ)
    {Ψ : MultilinearMap K (fun _ : Fin M => V × (∀ d : Fin D, Ufam d)) K}
    (hHomog : IsGottscheHomogeneousOfHalfDeg (K := K) (V := V) G p Ψ)
    (hSym : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × (∀ d : Fin D, Ufam d)) G.blockOf)
    (hDet : Ψ ∈ oDetEigenSubmodule B
      (gottscheDirectSumOrthAction B (∀ d : Fin D, Ufam d) M))
    (hNe : Ψ ≠ 0) :
    ∃ (N : ℕ) (S : PowerPartitionSummand n m N)
      (Φ : MultilinearMap K (fun _ : Fin N => V) K),
      S.halfDeg = p ∧
      Φ ∈ blockSymmetricSubmodule (K := K) (V := V) S.blockOf ∧
      Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N) ∧
      Φ ≠ 0 := by
  have hExistsW : ∃ w₀ : Fin M → V × (∀ d : Fin D, Ufam d), Ψ w₀ ≠ 0 := by
    by_contra hAll
    push Not at hAll
    apply hNe
    ext w
    exact hAll w
  obtain ⟨w₀, hw₀Ne⟩ := hExistsW
  rw [multilinear_graded_prod_sum_over_configs (K := K) (V := V) Ψ w₀] at hw₀Ne
  obtain ⟨γ, _, hγNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw₀Ne
  have hDegEq : gottscheConfigHalfDeg n m G.mult γ = p := by
    by_contra hNeDeg
    exact hγNe (hHomog γ w₀ hNeDeg)
  let SV : Finset (Fin M) := Finset.univ.filter (fun j : Fin M => γ j = none)
  let e : Fin SV.card ≃ {j : Fin M // j ∈ SV} :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let trivDeg : ℕ := ∑ j : Fin M, match γ j with | none => 0 | some d => d.1
  let S : PowerPartitionSummand n m SV.card := G.toPowerPartitionSummand e trivDeg
  let u₀ : Fin M → (∀ d : Fin D, Ufam d) :=
    fun j => (gradedSlotProj (K := K) (V := V) γ w₀ j).2
  let Φ := restrictGottscheToPureV (K := K) e u₀ Ψ
  obtain ⟨hΦSym, hΦDet⟩ :=
    restrictGottscheToPureV_mem_blockSymmetric_and_detEigen B G.blockOf e u₀ hSym hDet
  refine ⟨SV.card, S, Φ, hDegEq, hΦSym, hΦDet, ?_⟩
  intro hΦZero
  apply hγNe
  let v₀ : Fin SV.card → V := fun s => (w₀ (e s).1).1
  have hEvalZero : Φ v₀ = 0 := by simp [hΦZero]
  have hMatch :
      liftToGottscheSlots (K := K) e u₀ v₀ =
        gradedSlotProj (K := K) (V := V) γ w₀ := by
    ext j
    · by_cases hj : j ∈ SV
      · have hγNone : γ j = none := (Finset.mem_filter.mp hj).2
        simp [liftToGottscheSlots, hj, v₀, gradedSlotProj, gradedSlotSingle, hγNone]
      · have hγSome : γ j ≠ none := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        cases hγ : γ j with
        | none => exact False.elim (hγSome hγ)
        | some d =>
          simp [liftToGottscheSlots, hj, gradedSlotProj, gradedSlotSingle, hγ]
    · by_cases hj : j ∈ SV
      · have hγNone : γ j = none := (Finset.mem_filter.mp hj).2
        simp [liftToGottscheSlots, hj, gradedSlotProj, gradedSlotSingle, hγNone]
      · simp [liftToGottscheSlots, hj, u₀]
  change Ψ (gradedSlotProj (K := K) (V := V) γ w₀) = 0
  rw [← hMatch]
  exact hEvalZero

end GottscheDirectSumBlockModules

section HeterogeneousMixedDimensionAndEquivariantSource

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Maximum number of distinct positive part sizes supported by a partition of `n`:
`max {k ∈ [0, n] | triangularNum k ≤ n}`. -/
def maxStaircaseParts (n : ℕ) : ℕ :=
  ((Finset.Icc 0 n).filter (fun k => triangularNum k ≤ n)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, by simp⟩⟩

theorem triangularNum_le_iff_le_maxStaircaseParts (k n : ℕ) :
    triangularNum k ≤ n ↔ k ≤ maxStaircaseParts n := by
  let S : Finset ℕ := (Finset.Icc 0 n).filter (fun s => triangularNum s ≤ n)
  have hNe : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, by simp⟩⟩
  change triangularNum k ≤ n ↔ k ≤ S.max' hNe
  constructor
  · intro hTri
    have hkLeTri : k ≤ triangularNum k := by
      have hTwo := two_mul_triangularNum k
      nlinarith
    have hkMem : k ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le k, le_trans hkLeTri hTri⟩, hTri⟩
    exact Finset.le_max' S k hkMem
  · intro hkLe
    have hMaxMem : S.max' hNe ∈ S := Finset.max'_mem S hNe
    have hMaxTri : triangularNum (S.max' hNe) ≤ n := (Finset.mem_filter.mp hMaxMem).2
    exact le_trans (triangularNum_mono hkLe) hMaxTri

/-- Concrete heterogeneous mixed-dimension Göttsche block summand data on an `m`-factor product
`∏_{f=1}^m S^[weights f]` with factor-dependent partition weights `weights : Fin m → ℕ`. -/
structure MixedGottscheBlockSummand (m M : ℕ) where
  weights : Fin m → ℕ
  mult : Fin m → ℕ → ℕ
  weight_eq : ∀ f : Fin m, (∑ i ∈ Finset.Icc 1 (weights f), i * mult f i) = weights f
  factorOf : Fin M → Fin m
  levelOf : Fin M → ℕ
  level_mem : ∀ j : Fin M, levelOf j ∈ Finset.Icc 1 (weights (factorOf j))
  slot_le_mult :
    ∀ (f : Fin m) (i : ℕ),
      (Finset.univ.filter (fun j : Fin M => factorOf j = f ∧ levelOf j = i)).card ≤ mult f i

/-- Combined block label `(factorOf j, levelOf j)` of slot `j : Fin M`. -/
def MixedGottscheBlockSummand.blockOf {m M : ℕ} (G : MixedGottscheBlockSummand m M) (j : Fin M) :
    Fin m × ℕ :=
  (G.factorOf j, G.levelOf j)

/-- Embeds an equal-weight `GottscheBlockSummand n m M` as a `MixedGottscheBlockSummand m M` with
constant weight profile `fun _ => n`. -/
def GottscheBlockSummand.toMixed {n m M : ℕ} (G : GottscheBlockSummand n m M) :
    MixedGottscheBlockSummand m M where
  weights _ := n
  mult := G.mult
  weight_eq := G.weight_eq
  factorOf := G.factorOf
  levelOf := G.levelOf
  level_mem := G.level_mem
  slot_le_mult := G.slot_le_mult

/-- **Heterogeneous Mixed-Dimension Göttsche Determinant-Free Theorem**:
Whenever `(∑ f : Fin m, maxStaircaseParts (G.weights f)) < Module.finrank K V`, every mixed-weight
Göttsche `(V × U)`-block module has trivial block-symmetric `det`-eigenspace (`= ⊥`). -/
theorem mixedGottscheBlock_detEigen_eq_bot
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {U : Type*} [AddCommGroup U] [Module K U]
    {m M : ℕ} (G : MixedGottscheBlockSummand m M)
    (hCapLt : (∑ f : Fin m, maxStaircaseParts (G.weights f)) < Module.finrank K V) :
    blockSymmetricSubmodule (K := K) (V := V × U) G.blockOf ⊓
      oDetEigenSubmodule B (gottscheDirectSumOrthAction B U M) = ⊥ := by
  rw [eq_bot_iff]
  intro Ψ ⟨hSym, hDet⟩
  rw [Submodule.mem_bot]
  by_contra hNe
  obtain ⟨S, e, Φ, hΦSym, hΦDet, hΦNe⟩ :=
    gottscheDirectSum_detEigen_projects_to_pureV B G.blockOf hSym hDet hNe
  have hRankLe :=
    card_active_blocks_ge_finrank_of_blockSymmetric_detEigen_ne_zero
      B hSymm hNondegen (fun s : Fin S.card => G.blockOf (e s).1) hΦSym hΦDet hΦNe
  let activeF : Fin m → Finset ℕ := fun f =>
    (Finset.univ.filter (fun s : Fin S.card => G.factorOf (e s).1 = f)).image
      (fun s => G.levelOf (e s).1)
  have hImgSub :
      Finset.univ.image (fun s : Fin S.card => G.blockOf (e s).1) ⊆
        Finset.univ.biUnion (fun f : Fin m => (activeF f).image (fun i => (f, i))) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨G.factorOf (e s).1, Finset.mem_univ _, Finset.mem_image.mpr ⟨G.levelOf (e s).1, ?_, rfl⟩⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩, rfl⟩
  have hCardLeSum :
      (Finset.univ.image (fun s : Fin S.card => G.blockOf (e s).1)).card ≤
        ∑ f : Fin m, (activeF f).card := by
    calc
      (Finset.univ.image (fun s : Fin S.card => G.blockOf (e s).1)).card ≤
          (Finset.univ.biUnion (fun f : Fin m => (activeF f).image (fun i => (f, i)))).card :=
        Finset.card_le_card hImgSub
      _ ≤ ∑ f : Fin m, ((activeF f).image (fun i => (f, i))).card := Finset.card_biUnion_le
      _ ≤ ∑ f : Fin m, (activeF f).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hFactorLe : ∀ f : Fin m, (activeF f).card ≤ maxStaircaseParts (G.weights f) := by
    intro f
    rw [← triangularNum_le_iff_le_maxStaircaseParts]
    have hPos : ∀ i ∈ activeF f, 1 ≤ i := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨s, hs, rfl⟩
      have hf : G.factorOf (e s).1 = f := (Finset.mem_filter.mp hs).2
      have hMem := G.level_mem (e s).1
      rw [hf] at hMem
      exact (Finset.mem_Icc.mp hMem).1
    have hSubIcc : activeF f ⊆ Finset.Icc 1 (G.weights f) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨s, hs, rfl⟩
      have hf : G.factorOf (e s).1 = f := (Finset.mem_filter.mp hs).2
      have hMem := G.level_mem (e s).1
      rwa [hf] at hMem
    have hMultPos : ∀ i ∈ activeF f, 1 ≤ G.mult f i := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨s, hs, rfl⟩
      have hf : G.factorOf (e s).1 = f := (Finset.mem_filter.mp hs).2
      have hjMem :
          (e s).1 ∈ Finset.univ.filter
            (fun j : Fin M => G.factorOf j = f ∧ G.levelOf j = G.levelOf (e s).1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, rfl⟩
      exact le_trans (Finset.card_pos.mpr ⟨(e s).1, hjMem⟩)
        (G.slot_le_mult f (G.levelOf (e s).1))
    have hTriLe : triangularNum (activeF f).card ≤ ∑ i ∈ activeF f, i :=
      (triangularNum_le_sum_pos_and_eq_iff (activeF f).card (activeF f) rfl hPos).1
    calc
      triangularNum (activeF f).card ≤ ∑ i ∈ activeF f, i := hTriLe
      _ ≤ ∑ i ∈ activeF f, i * G.mult f i := by
        refine Finset.sum_le_sum fun i hi => ?_
        simpa using Nat.mul_le_mul_left i (hMultPos i hi)
      _ ≤ ∑ i ∈ Finset.Icc 1 (G.weights f), i * G.mult f i :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubIcc (fun _ _ _ => Nat.zero_le _)
      _ = G.weights f := G.weight_eq f
  have hSumLe :
      (∑ f : Fin m, (activeF f).card) ≤ ∑ f : Fin m, maxStaircaseParts (G.weights f) :=
    Finset.sum_le_sum fun f _ => hFactorLe f
  omega

private theorem exists_suballoc_eq_of_le_sum :
    ∀ {m : ℕ} (cap : Fin m → ℕ) {r : ℕ},
      r ≤ ∑ f : Fin m, cap f →
      ∃ a : Fin m → ℕ, (∀ f : Fin m, a f ≤ cap f) ∧ (∑ f : Fin m, a f) = r
  | 0, cap, r, hr => by
    simp at hr
    subst hr
    exact ⟨Fin.elim0, fun f => Fin.elim0 f, by simp⟩
  | m + 1, cap, r, hr => by
    rw [Fin.sum_univ_succ] at hr
    let r0 : ℕ := min r (cap 0)
    have hrTail : r - r0 ≤ ∑ j : Fin m, cap j.succ := by
      dsimp [r0]
      omega
    obtain ⟨aTail, haTailLe, haTailSum⟩ :=
      exists_suballoc_eq_of_le_sum (fun j : Fin m => cap j.succ) hrTail
    refine ⟨Fin.cases r0 aTail, ?_, ?_⟩
    · intro f
      refine Fin.cases ?_ ?_ f
      · exact Nat.min_le_right r (cap 0)
      · intro j; exact haTailLe j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hr0Le : r0 ≤ r := Nat.min_le_left r (cap 0)
      omega

/-- **Converse Staircase-Survival Theorem on Mixed-Weight Göttsche `(V × U)`-Block Modules**:
Whenever `Module.finrank K V ≤ ∑ f : Fin m, maxStaircaseParts (weights f)`, for every `K`-module `U`
there exists a `MixedGottscheBlockSummand m (Module.finrank K V)` of exact weight profile `weights`
supporting a nonzero block-symmetric `O(V, B)` `det`-eigenform on `(V × U)^(Module.finrank K V)`. -/
theorem exists_mixedGottscheBlock_detEigen_ne_bot_of_finrank_le_sum
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    (U : Type*) [AddCommGroup U] [Module K U]
    {m : ℕ} (weights : Fin m → ℕ)
    (hGe : Module.finrank K V ≤ ∑ f : Fin m, maxStaircaseParts (weights f)) :
    ∃ (M : ℕ) (G : MixedGottscheBlockSummand m M),
      G.weights = weights ∧
      blockSymmetricSubmodule (K := K) (V := V × U) G.blockOf ⊓
        oDetEigenSubmodule B (gottscheDirectSumOrthAction B U M) ≠ ⊥ := by
  let r : ℕ := Module.finrank K V
  obtain ⟨a, haLe, haSum⟩ :=
    exists_suballoc_eq_of_le_sum (fun f => maxStaircaseParts (weights f)) hGe
  have haTri : ∀ f : Fin m, triangularNum (a f) ≤ weights f :=
    fun f => (triangularNum_le_iff_le_maxStaircaseParts (a f) (weights f)).mpr (haLe f)
  have hCardSigma : Fintype.card (Σ f : Fin m, Fin (a f)) = r := by
    simp [Fintype.card_sigma, haSum, r]
  let eSlot : Fin r ≃ Σ f : Fin m, Fin (a f) := (Fintype.equivFinOfCardEq hCardSigma).symm
  let multFn : Fin m → ℕ → ℕ := fun f i =>
    (if 1 ≤ i ∧ i ≤ a f then 1 else 0) +
      (if i = 1 then weights f - triangularNum (a f) else 0)
  have hWeightEq : ∀ f : Fin m, (∑ i ∈ Finset.Icc 1 (weights f), i * multFn f i) = weights f := by
    intro f
    by_cases hw0 : weights f = 0
    · simp [hw0]
    · have hwPos : 1 ≤ weights f := Nat.pos_of_ne_zero hw0
      have haLeW : a f ≤ weights f := by
        have hTwo := two_mul_triangularNum (a f)
        have hTriF := haTri f
        nlinarith
      have hSplit :
          (∑ i ∈ Finset.Icc 1 (weights f), i * multFn f i) =
            (∑ i ∈ Finset.Icc 1 (weights f), (if 1 ≤ i ∧ i ≤ a f then i else 0)) +
              (∑ i ∈ Finset.Icc 1 (weights f),
                (if i = 1 then weights f - triangularNum (a f) else 0)) := by
        dsimp [multFn]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h1 h2 h2
        · subst h2; ring
        · ring
        · subst h2; ring
        · ring
      rw [hSplit]
      have hFirst :
          (∑ i ∈ Finset.Icc 1 (weights f), (if 1 ≤ i ∧ i ≤ a f then i else 0)) =
            triangularNum (a f) := by
        rw [← Finset.sum_filter]
        have hFilt :
            (Finset.Icc 1 (weights f)).filter (fun i => 1 ≤ i ∧ i ≤ a f) =
              Finset.Icc 1 (a f) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        rw [hFilt, sum_Icc_one_eq_triangularNum]
      have hSecond :
          (∑ i ∈ Finset.Icc 1 (weights f),
            (if i = 1 then weights f - triangularNum (a f) else 0)) =
              weights f - triangularNum (a f) := by
        rw [← Finset.sum_filter]
        have hFilt : (Finset.Icc 1 (weights f)).filter (fun i => i = 1) = {1} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          omega
        rw [hFilt, Finset.sum_singleton]
      rw [hFirst, hSecond]
      have hTriF := haTri f
      omega
  have hBlockInjRaw :
      Function.Injective (fun j : Fin r => ((eSlot j).1, ((eSlot j).2 : ℕ) + 1)) := by
    intro j₁ j₂ hEq
    have hFst : (eSlot j₁).1 = (eSlot j₂).1 := (Prod.mk.inj hEq).1
    have hSndVal : ((eSlot j₁).2 : ℕ) = ((eSlot j₂).2 : ℕ) :=
      Nat.add_right_cancel (Prod.mk.inj hEq).2
    apply eSlot.injective
    rcases h1 : eSlot j₁ with ⟨f₁, k₁⟩
    rcases h2 : eSlot j₂ with ⟨f₂, k₂⟩
    rw [h1, h2] at hFst hSndVal
    dsimp at hFst hSndVal
    subst hFst
    congr
    exact Fin.ext hSndVal
  let G : MixedGottscheBlockSummand m r :=
    { weights := weights
      mult := multFn
      weight_eq := hWeightEq
      factorOf := fun j => (eSlot j).1
      levelOf := fun j => ((eSlot j).2 : ℕ) + 1
      level_mem := fun j => by
        rw [Finset.mem_Icc]
        refine ⟨Nat.le_add_left 1 _, ?_⟩
        have hkLt : ((eSlot j).2 : ℕ) < a (eSlot j).1 := (eSlot j).2.isLt
        have haLeTri : a (eSlot j).1 ≤ triangularNum (a (eSlot j).1) := by
          have hTwo := two_mul_triangularNum (a (eSlot j).1)
          nlinarith
        have hTriF := haTri (eSlot j).1
        omega
      slot_le_mult := fun f i => by
        by_cases hNonempty :
            (Finset.univ.filter
              (fun j : Fin r => (eSlot j).1 = f ∧ ((eSlot j).2 : ℕ) + 1 = i)).Nonempty
        · obtain ⟨j₀, hj₀⟩ := hNonempty
          have hj₀Pair : (eSlot j₀).1 = f ∧ ((eSlot j₀).2 : ℕ) + 1 = i :=
            (Finset.mem_filter.mp hj₀).2
          have hCardLeOne :
              (Finset.univ.filter
                (fun j : Fin r => (eSlot j).1 = f ∧ ((eSlot j).2 : ℕ) + 1 = i)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro j₁ hj₁ j₂ hj₂
            have h₁ := (Finset.mem_filter.mp hj₁).2
            have h₂ := (Finset.mem_filter.mp hj₂).2
            exact hBlockInjRaw (Prod.ext (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm))
          have hiRange : 1 ≤ i ∧ i ≤ a f := by
            rw [← hj₀Pair.1, ← hj₀Pair.2]
            have hkLt : ((eSlot j₀).2 : ℕ) < a (eSlot j₀).1 := (eSlot j₀).2.isLt
            omega
          have hMultGeOne : 1 ≤ multFn f i := by
            simp only [multFn, hiRange, and_self, ↓reduceIte]
            omega
          exact le_trans hCardLeOne hMultGeOne
        · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty, Finset.card_empty]
          exact Nat.zero_le _ }
  refine ⟨r, G, rfl, ?_⟩
  let b : Module.Basis (Fin r) K V := Module.finBasis K V
  have hDetPure :=
    basis_det_mem_blockSymmetric_and_detEigen_of_injective B hNondegen b G.blockOf hBlockInjRaw
  let Ψ : MultilinearMap K (fun _ : Fin r => V × U) K :=
    b.det.toMultilinearMap.compLinearMap (fun _ => LinearMap.fst K V U)
  have hΨNe : Ψ ≠ 0 := by
    intro hZero
    have hVal : Ψ (fun i => (b i, (0 : U))) = 0 := by simp [hZero]
    have hOne : Ψ (fun i => (b i, (0 : U))) = 1 := by
      change b.det b = 1
      exact b.det_self
    exact one_ne_zero (hOne.symm.trans hVal)
  have hΨSym : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × U) G.blockOf := by
    intro σ hσ
    have hσOne : σ = 1 := by
      apply Equiv.ext
      intro j
      exact hBlockInjRaw (hσ j)
    rw [hσOne, map_one]
    rfl
  have hΨDet : Ψ ∈ oDetEigenSubmodule B (gottscheDirectSumOrthAction B U r) := by
    intro g
    ext w
    have hPureEq := MultilinearMap.congr_fun (hDetPure.2.2.1 g) (fun j => (w j).1)
    exact hPureEq
  intro hBot
  have hMem : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × U) G.blockOf ⊓
      oDetEigenSubmodule B (gottscheDirectSumOrthAction B U r) := ⟨hΨSym, hΨDet⟩
  rw [hBot, Submodule.mem_bot] at hMem
  exact hΨNe hMem

/-- **Sharp Necessary-and-Sufficient (`↔`) Heterogeneous Göttsche Determinant-Free Classification**:
Over any characteristic-zero field `K`, for any finite-dimensional nondegenerate symmetric bilinear
space `(V, B)`, any `K`-module `U`, and any heterogeneous weight profile `weights : Fin m → ℕ`,
every `MixedGottscheBlockSummand m M` of weight profile `weights` has trivial block-symmetric
`O(V, B)` `det`-eigenspace on `(V × U)^M` **if and only if**
`(∑ f : Fin m, maxStaircaseParts (weights f)) < Module.finrank K V`. -/
theorem mixedGottscheBlock_detEigen_eq_bot_iff
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    (U : Type*) [AddCommGroup U] [Module K U]
    {m : ℕ} (weights : Fin m → ℕ) :
    (∀ (M : ℕ) (G : MixedGottscheBlockSummand m M),
      G.weights = weights →
      blockSymmetricSubmodule (K := K) (V := V × U) G.blockOf ⊓
        oDetEigenSubmodule B (gottscheDirectSumOrthAction B U M) = ⊥) ↔
      (∑ f : Fin m, maxStaircaseParts (weights f)) < Module.finrank K V := by
  constructor
  · intro hAllBot
    by_contra hNotLt
    have hGe : Module.finrank K V ≤ ∑ f : Fin m, maxStaircaseParts (weights f) :=
      Nat.le_of_not_lt hNotLt
    obtain ⟨M, G, hGW, hNeBot⟩ :=
      exists_mixedGottscheBlock_detEigen_ne_bot_of_finrank_le_sum B hNondegen U weights hGe
    exact hNeBot (hAllBot M G hGW)
  · intro hLt M G hGW
    rw [← hGW] at hLt
    exact mixedGottscheBlock_detEigen_eq_bot (U := U) B hSymm hNondegen G hLt

/-- Equal-weight corollary: in the infeasible regime `PartitionCapacityDeterminantFree n m r`,
every `GottscheBlockSummand n m M` on `(V × U)^M` has trivial block-symmetric `det`-eigenspace. -/
theorem gottscheBlock_detEigen_eq_bot_of_partitionCapacityDeterminantFree
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {U : Type*} [AddCommGroup U] [Module K U]
    {n m M r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hRank : Module.finrank K V = r)
    (hInfeas : PartitionCapacityDeterminantFree n m r)
    (G : GottscheBlockSummand n m M) :
    blockSymmetricSubmodule (K := K) (V := V × U) G.blockOf ⊓
      oDetEigenSubmodule B (gottscheDirectSumOrthAction B U M) = ⊥ := by
  have hMaxLt : maxStaircaseParts n < ceilDiv r m := by
    by_contra hGe
    push Not at hGe
    have hTriLe : triangularNum (ceilDiv r m) ≤ n :=
      (triangularNum_le_iff_le_maxStaircaseParts (ceilDiv r m) n).mpr hGe
    dsimp [PartitionCapacityDeterminantFree] at hInfeas
    omega
  have hMaxLePred : maxStaircaseParts n ≤ ceilDiv r m - 1 := by omega
  have hSumLt : (∑ _f : Fin m, maxStaircaseParts n) < r := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hCeilPred : ceilDiv r m - 1 = (r - 1) / m := by
      dsimp [ceilDiv]
      have hSplit : r + m - 1 = (r - 1) + m := by omega
      rw [hSplit, Nat.add_div_right (r - 1) (by omega : 0 < m), Nat.add_sub_cancel]
    rw [hCeilPred] at hMaxLePred
    have hMulLe1 : m * maxStaircaseParts n ≤ m * ((r - 1) / m) :=
      Nat.mul_le_mul_left m hMaxLePred
    have hMulLe2 : m * ((r - 1) / m) ≤ r - 1 := Nat.mul_div_le (r - 1) m
    omega
  rw [← hRank] at hSumLt
  exact mixedGottscheBlock_detEigen_eq_bot B hSymm hNondegen G.toMixed hSumLt

/-- Diagonal `O(V, B)`-representation on a dependent product `∀ a : α, W a`. -/
def piOrthAction (B : LinearMap.BilinForm K V)
    {α : Type*} {W : α → Type*} [∀ a, AddCommGroup (W a)] [∀ a, Module K (W a)]
    (ρ : ∀ a : α, OrthogonalSubgroup B →* (W a ≃ₗ[K] W a)) :
    OrthogonalSubgroup B →* ((∀ a : α, W a) ≃ₗ[K] (∀ a : α, W a)) where
  toFun g :=
    { toFun := fun x a => ρ a g (x a)
      map_add' := fun x y => by ext a; exact map_add (ρ a g) (x a) (y a)
      map_smul' := fun c x => by ext a; exact map_smul (ρ a g) c (x a)
      invFun := fun x a => (ρ a g).symm (x a)
      left_inv := fun x => by ext a; exact (ρ a g).symm_apply_apply (x a)
      right_inv := fun x => by ext a; exact (ρ a g).apply_symm_apply (x a) }
  map_one' := by ext x a; simp
  map_mul' g h := by ext x a; simp

omit [CharZero K] in
theorem mem_oDetEigen_piOrthAction_iff (B : LinearMap.BilinForm K V)
    {α : Type*} {W : α → Type*} [∀ a, AddCommGroup (W a)] [∀ a, Module K (W a)]
    (ρ : ∀ a : α, OrthogonalSubgroup B →* (W a ≃ₗ[K] W a))
    (x : ∀ a : α, W a) :
    x ∈ oDetEigenSubmodule B (piOrthAction B ρ) ↔
      ∀ a : α, x a ∈ oDetEigenSubmodule B (ρ a) := by
  constructor
  · intro hx a g
    exact congrFun (hx g) a
  · intro hx g
    funext a
    exact hx a g

omit [CharZero K] in
/-- Any bijective `O(V, B)`-equivariant linear map automatically maps `soFixedSubmodule` onto
`soFixedSubmodule` without any reductivity assumption. -/
theorem equivariant_bijective_maps_soFixed_surjective
    (B : LinearMap.BilinForm K V)
    {Wsrc Wdst : Type*} [AddCommGroup Wsrc] [Module K Wsrc] [AddCommGroup Wdst] [Module K Wdst]
    (ρsrc : OrthogonalSubgroup B →* (Wsrc ≃ₗ[K] Wsrc))
    (ρdst : OrthogonalSubgroup B →* (Wdst ≃ₗ[K] Wdst))
    (proj : Wsrc →ₗ[K] Wdst)
    (hEquiv : ∀ (g : OrthogonalSubgroup B) (x : Wsrc), proj (ρsrc g x) = ρdst g (proj x))
    (hBij : Function.Bijective proj) :
    ∀ y ∈ soFixedSubmodule B ρdst, ∃ x ∈ soFixedSubmodule B ρsrc, proj x = y := by
  let e : Wsrc ≃ₗ[K] Wdst := LinearEquiv.ofBijective proj hBij
  intro y hy
  refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  intro g hg
  apply hBij.1
  have hProj : proj (e.symm y) = y := e.apply_symm_apply y
  rw [hEquiv, hProj, hy g hg]

/-- Trivial one-dimensional `O(V, B)`-representation on `K`. -/
def trivialOrthActionOnField (B : LinearMap.BilinForm K V) :
    OrthogonalSubgroup B →* (K ≃ₗ[K] K) where
  toFun _ := LinearEquiv.refl K K
  map_one' := rfl
  map_mul' _ _ := rfl

/-- One-dimensional determinant `O(V, B)`-representation `g ↦ (x ↦ orthDet B g * x)` on `K`. -/
noncomputable def detOrthActionOnField (B : LinearMap.BilinForm K V) :
    OrthogonalSubgroup B →* (K ≃ₗ[K] K) where
  toFun g :=
    { toFun := fun x => orthDet B g * x
      map_add' := fun x y => mul_add (orthDet B g) x y
      map_smul' := fun c x => by
        simp only [smul_eq_mul, RingHom.id_apply]
        ring
      invFun := fun x => orthDet B g⁻¹ * x
      left_inv := fun x => by
        dsimp
        rw [← mul_assoc, orthDet_inv B g, one_mul]
      right_inv := fun x => by
        dsimp
        rw [← mul_assoc, mul_comm (orthDet B g) (orthDet B g⁻¹), orthDet_inv B g, one_mul] }
  map_one' := by
    ext x
    change orthDet B 1 * x = x
    rw [orthDet_one, one_mul]
  map_mul' g h := by
    ext x
    change orthDet B (g * h) * x = orthDet B g * (orthDet B h * x)
    rw [orthDet_mul, mul_assoc]

/-- **Necessity of Full `O(V, B)`-Equivariance Across Determinant-`-1` Reflections**:
On any finite-dimensional nonzero nondegenerate symmetric bilinear space `(V, B)` over a
characteristic-zero field `K`, the identity isomorphism `LinearEquiv.refl K K` from the
one-dimensional trivial `O(V, B)`-module `(K, trivialOrthActionOnField B)` to the one-dimensional
determinant `O(V, B)`-module `(K, detOrthActionOnField B)` is `SO(V, B)`-equivariant and maps
`soFixedSubmodule` bijectively onto `soFixedSubmodule`, yet
`oDetEigenSubmodule B (trivialOrthActionOnField B) = ⊥` whereas
`oDetEigenSubmodule B (detOrthActionOnField B) = ⊤ ≠ ⊥`. Thus an `SO(V, B)`-equivariant surjection
or isomorphism alone cannot transfer `det`-eigenspace vanishing. -/
theorem soEquivariant_iso_does_not_preserve_detEigen
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate) :
    ∃ (ρTriv ρDet : OrthogonalSubgroup B →* (K ≃ₗ[K] K)) (φ : K ≃ₗ[K] K),
      (∀ (g : OrthogonalSubgroup B),
        (g : V ≃ₗ[K] V) ∈ SpecialOrthogonalSubgroup B →
        ∀ x : K, φ (ρTriv g x) = ρDet g (φ x)) ∧
      (∀ y ∈ soFixedSubmodule B ρDet, ∃ x ∈ soFixedSubmodule B ρTriv, φ x = y) ∧
      oDetEigenSubmodule B ρTriv = ⊥ ∧
      oDetEigenSubmodule B ρDet = ⊤ ∧
      oDetEigenSubmodule B ρDet ≠ ⊥ := by
  refine ⟨trivialOrthActionOnField B, detOrthActionOnField B, LinearEquiv.refl K K,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg x
    change x = orthDet B g * x
    have hgDet : orthDet B g = 1 := hg.2
    rw [hgDet, one_mul]
  · intro y _
    refine ⟨y, ?_, rfl⟩
    intro _ _
    rfl
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    obtain ⟨s, _, hsDet⟩ := exists_orthogonal_reflection_det_neg_one B hSymm hNondegen
    have hEq : x = orthDet B s * x := hx s
    rw [hsDet] at hEq
    have hTwo : (2 : K) * x = 0 := by linear_combination hEq
    exact (mul_eq_zero.mp hTwo).resolve_left two_ne_zero
  · rw [eq_top_iff]
    intro x _ g
    rfl
  · intro hTopEqBot
    have hOneMem : (1 : K) ∈ oDetEigenSubmodule B (detOrthActionOnField B) := fun _ => rfl
    rw [hTopEqBot, Submodule.mem_bot] at hOneMem
    exact one_ne_zero hOneMem

/-- Termwise reflection-odd projection on an indexed family of `O(V, B)`-modules without
forming a `Pi`-module representation. -/
theorem exists_detEigen_family_of_soFixed_sum
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {α : Type*} [Fintype α]
    {W : α → Type*} [∀ a, AddCommGroup (W a)] [∀ a, Module K (W a)]
    (ρFam : ∀ a : α, OrthogonalSubgroup B →* (W a ≃ₗ[K] W a))
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρ : OrthogonalSubgroup B →* (H ≃ₗ[K] H))
    (ι : ∀ a : α, W a →ₗ[K] H)
    (hEquiv : ∀ (a : α) (g : OrthogonalSubgroup B) (z : W a),
      ι a (ρFam a g z) = ρ g (ι a z))
    {y : H} (hyDet : y ∈ oDetEigenSubmodule B ρ)
    (x : ∀ a : α, W a)
    (hxSO : ∀ a : α, x a ∈ soFixedSubmodule B (ρFam a))
    (hxSum : (∑ a : α, ι a (x a)) = y) :
    ∃ xDet : ∀ a : α, W a,
      (∀ a : α, xDet a ∈ oDetEigenSubmodule B (ρFam a)) ∧
      (∑ a : α, ι a (xDet a)) = y := by
  obtain ⟨s, hsSq, hsDet⟩ := exists_orthogonal_reflection_det_neg_one B hSymm hNondegen
  have hTwoNe : (2 : K) ≠ 0 := two_ne_zero
  let xDet : ∀ a : α, W a := fun a => (2⁻¹ : K) • (x a - ρFam a s (x a))
  refine ⟨xDet, ?_, ?_⟩
  · intro a
    have hReflSO : ρFam a s (x a) ∈ soFixedSubmodule B (ρFam a) := by
      intro g hg
      have hConjSO : ((s * g * s : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
          SpecialOrthogonalSubgroup B := by
        refine ⟨(s * g * s).property, ?_⟩
        change orthDet B (s * g * s) = 1
        have hgDet : orthDet B g = 1 := hg.2
        rw [orthDet_mul, orthDet_mul, hsDet, hgDet]
        ring
      have hMulEq : g * s = s * (s * g * s) := by
        calc
          g * s = 1 * g * s := by simp
          _ = (s * s) * g * s := by rw [hsSq]
          _ = s * (s * g * s) := by simp [mul_assoc]
      calc
        ρFam a g (ρFam a s (x a)) = ρFam a (g * s) (x a) := by
          rw [map_mul]; rfl
        _ = ρFam a (s * (s * g * s)) (x a) := by rw [hMulEq]
        _ = ρFam a s (ρFam a (s * g * s) (x a)) := by
          rw [map_mul]; rfl
        _ = ρFam a s (x a) := by rw [hxSO a (s * g * s) hConjSO]
    have hxDetSO : xDet a ∈ soFixedSubmodule B (ρFam a) :=
      Submodule.smul_mem _ (2⁻¹ : K) (Submodule.sub_mem _ (hxSO a) hReflSO)
    rw [soFixed_mem_oDetEigen_iff_reflection_neg B hNondegen (ρFam a) hsDet hxDetSO]
    dsimp [xDet]
    have hInvol : ρFam a s (ρFam a s (x a)) = x a := by
      change (ρFam a s * ρFam a s) (x a) = x a
      rw [← map_mul, hsSq, map_one]; rfl
    rw [map_smul, map_sub, hInvol, ← neg_sub (x a) (ρFam a s (x a)), smul_neg]
  · have hTerm : ∀ a : α, ι a (xDet a) = (2⁻¹ : K) • (ι a (x a) - ρ s (ι a (x a))) := by
      intro a
      dsimp [xDet]
      rw [map_smul, map_sub, hEquiv]
    simp_rw [hTerm]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← map_sum, hxSum]
    have hyNeg : ρ s y = -y := by
      have hEq := hyDet s
      rw [hsDet, neg_one_smul] at hEq
      exact hEq
    rw [hyNeg, sub_neg_eq_add, ← two_smul K y, smul_smul, inv_mul_cancel₀ hTwoNe, one_smul]

/-- **Reduction of `det`-Vanishing and Motivic Galois Equality to an `O(V, B)`-Equivariant
Mixed-Weight Göttsche Cover**:
Let `(H, ρ)` be an `O(V, B)`-representation equipped with a finite family `{ι a}` (`a : α`,
`[Fintype α]`) of **`O(V, B)`-equivariant** linear maps from mixed-weight Göttsche `(V × U a)`-block
modules `G a` whose sum covers `soFixedSubmodule B ρ` (for example, an `O(V, B)`-equivariant linear
isomorphism `⨁_a M_a ≃ H` via `equivariant_bijective_maps_soFixed_surjective`). Whenever every
summand satisfies `(∑ f : Fin m, maxStaircaseParts ((G a).weights f)) < Module.finrank K V`:
1. `oDetEigenSubmodule B ρ = ⊥` (zero `det`-type classes exist in `H`), and
2. for every subgroup `SO(V, B) ≤ Gmot ≤ O(V, B)`,
   `gmotFixedSubmodule B Gmot hUpper ρ = soFixedSubmodule B ρ`. -/
theorem gottsche_mixed_source_detEigen_eq_bot_and_hodge_equality
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {α : Type*} [Fintype α]
    {m : ℕ} (M : α → ℕ) (U : α → Type*)
    [∀ a, AddCommGroup (U a)] [∀ a, Module K (U a)]
    (G : ∀ a : α, MixedGottscheBlockSummand m (M a))
    (hCapLt : ∀ a : α, (∑ f : Fin m, maxStaircaseParts ((G a).weights f)) < Module.finrank K V)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρ : OrthogonalSubgroup B →* (H ≃ₗ[K] H))
    (ι : ∀ a : α,
      blockSymmetricSubmodule (K := K) (V := V × U a) (G a).blockOf →ₗ[K] H)
    (hEquiv : ∀ (a : α) (g : OrthogonalSubgroup B) x,
      ι a (gottscheBlockSymmetricOrthAction B (U a) (G a).blockOf g x) = ρ g (ι a x))
    (hSurjSO : ∀ y ∈ soFixedSubmodule B ρ,
      ∃ x : ∀ a : α, blockSymmetricSubmodule (K := K) (V := V × U a) (G a).blockOf,
        (∀ a : α, x a ∈ soFixedSubmodule B
          (gottscheBlockSymmetricOrthAction B (U a) (G a).blockOf)) ∧
        (∑ a : α, ι a (x a)) = y) :
    oDetEigenSubmodule B ρ = ⊥ ∧
      ∀ (Gmot : Subgroup (V ≃ₗ[K] V)),
        SpecialOrthogonalSubgroup B ≤ Gmot →
        ∀ (hUpper : Gmot ≤ OrthogonalSubgroup B),
          gmotFixedSubmodule B Gmot hUpper ρ = soFixedSubmodule B ρ := by
  have hDetBot : oDetEigenSubmodule B ρ = ⊥ := by
    rw [eq_bot_iff]
    intro y hyDet
    rw [Submodule.mem_bot]
    obtain ⟨x, hxSO, hxSum⟩ := hSurjSO y (oDetEigen_le_soFixed B ρ hyDet)
    obtain ⟨xDet, hxDetFam, hxDetSum⟩ :=
      exists_detEigen_family_of_soFixed_sum B hSymm hNondegen
        (fun a => gottscheBlockSymmetricOrthAction B (U a) (G a).blockOf)
        ρ ι hEquiv hyDet x hxSO hxSum
    have hxZero : ∀ a : α, xDet a = 0 := by
      intro a
      apply Subtype.ext
      have hSubDet : (xDet a).1 ∈
          oDetEigenSubmodule B (gottscheDirectSumOrthAction B (U a) (M a)) :=
        fun g => congrArg Subtype.val (hxDetFam a g)
      have hBot := mixedGottscheBlock_detEigen_eq_bot (U := U a) B hSymm hNondegen (G a) (hCapLt a)
      have hMemInter : (xDet a).1 ∈
          blockSymmetricSubmodule (K := K) (V := V × U a) (G a).blockOf ⊓
            oDetEigenSubmodule B (gottscheDirectSumOrthAction B (U a) (M a)) :=
        ⟨(xDet a).2, hSubDet⟩
      rw [hBot, Submodule.mem_bot] at hMemInter
      exact hMemInter
    rw [← hxDetSum]
    simp [hxZero]
  refine ⟨hDetBot, ?_⟩
  intro Gmot hLower hUpper
  obtain ⟨_, hSup⟩ := canonical_orthogonal_parity_decomposition B hSymm hNondegen ρ
  rw [hDetBot, sup_bot_eq] at hSup
  obtain ⟨hOLe, hGmotLe⟩ := oFixed_le_gmotFixed_and_gmotFixed_le_soFixed B Gmot hLower hUpper ρ
  rw [hSup] at hOLe
  exact le_antisymm hGmotLe hOLe

/-- Homogeneous half-degree-`p` block-symmetric Göttsche submodule of
`MultilinearMap K (fun _ : Fin M => V × (∀ d : Fin D, Ufam d)) K`. -/
def gottscheHomogeneousBlockSubmodule {n m M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (G : GottscheBlockSummand n m M) (p : ℕ) :
    Submodule K (MultilinearMap K (fun _ : Fin M => V × (∀ d : Fin D, Ufam d)) K) where
  carrier :=
    {Ψ | Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × (∀ d : Fin D, Ufam d)) G.blockOf ∧
      IsGottscheHomogeneousOfHalfDeg (K := K) (V := V) G p Ψ}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ => rfl⟩
  add_mem' {Ψ₁ Ψ₂} h₁ h₂ :=
    ⟨Submodule.add_mem _ h₁.1 h₂.1, fun γ w hNe => by
      change Ψ₁ (gradedSlotProj γ w) + Ψ₂ (gradedSlotProj γ w) = 0
      rw [h₁.2 γ w hNe, h₂.2 γ w hNe, add_zero]⟩
  smul_mem' c {Ψ} h :=
    ⟨Submodule.smul_mem _ c h.1, fun γ w hNe => by
      change c * Ψ (gradedSlotProj γ w) = 0
      rw [h.2 γ w hNe, mul_zero]⟩

omit [CharZero K] in
theorem gottscheDirectSumOrthAction_mem_homogeneousBlock
    (B : LinearMap.BilinForm K V)
    {n m M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (G : GottscheBlockSummand n m M) (p : ℕ) (g : OrthogonalSubgroup B)
    {Ψ : MultilinearMap K (fun _ : Fin M => V × (∀ d : Fin D, Ufam d)) K}
    (hΨ : Ψ ∈ gottscheHomogeneousBlockSubmodule (K := K) (V := V) G p) :
    gottscheDirectSumOrthAction B (∀ d : Fin D, Ufam d) M g Ψ ∈
      gottscheHomogeneousBlockSubmodule (K := K) (V := V) G p := by
  refine ⟨gottscheDirectSumOrthAction_mem_blockSymmetric B _ G.blockOf g hΨ.1, ?_⟩
  intro γ w hNe
  have hComm :
      (fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V)
        (gradedSlotProj (K := K) (V := V) γ w j).1,
        (gradedSlotProj (K := K) (V := V) γ w j).2)) =
      gradedSlotProj (K := K) (V := V) γ
        (fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (w j).1, (w j).2)) := by
    funext j
    cases hγ : γ j <;> simp [gradedSlotProj, gradedSlotSingle, hγ]
  change Ψ (fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V)
    (gradedSlotProj (K := K) (V := V) γ w j).1,
    (gradedSlotProj (K := K) (V := V) γ w j).2)) = 0
  rw [hComm]
  exact hΨ.2 γ _ hNe

/-- Restricted `O(V, B)`-representation on `gottscheHomogeneousBlockSubmodule G p`. -/
def gottscheHomogeneousBlockOrthAction
    (B : LinearMap.BilinForm K V)
    {n m M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (G : GottscheBlockSummand n m M) (p : ℕ) :
    OrthogonalSubgroup B →*
      (gottscheHomogeneousBlockSubmodule (K := K) (V := V) (Ufam := Ufam) G p ≃ₗ[K]
        gottscheHomogeneousBlockSubmodule (K := K) (V := V) (Ufam := Ufam) G p) where
  toFun g :=
    { toFun := fun x =>
        ⟨gottscheDirectSumOrthAction B (∀ d : Fin D, Ufam d) M g x.1,
          gottscheDirectSumOrthAction_mem_homogeneousBlock B G p g x.2⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add _ x.1 y.1
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul _ c x.1
      invFun := fun x =>
        ⟨gottscheDirectSumOrthAction B (∀ d : Fin D, Ufam d) M g⁻¹ x.1,
          gottscheDirectSumOrthAction_mem_homogeneousBlock B G p g⁻¹ x.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        change ((gottscheDirectSumOrthAction B (∀ d : Fin D, Ufam d) M g⁻¹ *
          gottscheDirectSumOrthAction B (∀ d : Fin D, Ufam d) M g) x.1) = x.1
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun x => by
        apply Subtype.ext
        change ((gottscheDirectSumOrthAction B (∀ d : Fin D, Ufam d) M g *
          gottscheDirectSumOrthAction B (∀ d : Fin D, Ufam d) M g⁻¹) x.1) = x.1
        rw [← map_mul, mul_inv_cancel, map_one]; rfl }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- **Reduction of `hSummandWitness` to an `O(V, B)`-Equivariant Graded Göttsche Cover**:
Given a graded `O(V, B)`-representation `(H, Hdeg)` equipped in each half-degree `p ≤ n * m` with a
finite family `{ι p a}` of **`O(V, B)`-equivariant** linear maps (`hEquiv`) from homogeneous
half-degree-`p` Göttsche `V × (∀ d : Fin D, Ufam d)` block modules whose sum covers
`Hdeg p ⊓ soFixedSubmodule B ρ` (`hSurjSO`), every nonzero `det`-eigenclass in `Hdeg p` yields an
explicit nonzero block-symmetric `det`-eigenform in a `PowerPartitionSummand n m N` with
`S.halfDeg = p`, satisfying the `hSummandWitness` hypothesis of
`feasible_vs_infeasible_hardLefschetz_detWindow_dichotomy`. -/
theorem gottsche_graded_source_discharges_hSummandWitness
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {n m D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρ : OrthogonalSubgroup B →* (H ≃ₗ[K] H))
    (Hdeg : ℕ → Submodule K H)
    (α : ℕ → Type*) [∀ p, Fintype (α p)]
    (M : ∀ p : ℕ, α p → ℕ)
    (G : ∀ (p : ℕ) (a : α p), GottscheBlockSummand n m (M p a))
    (ι : ∀ (p : ℕ) (a : α p),
      gottscheHomogeneousBlockSubmodule (K := K) (V := V) (Ufam := Ufam) (G p a) p →ₗ[K] H)
    (hEquiv : ∀ (p : ℕ) (a : α p) (g : OrthogonalSubgroup B) x,
      ι p a (gottscheHomogeneousBlockOrthAction B (G p a) p g x) = ρ g (ι p a x))
    (hSurjSO : ∀ {p : ℕ}, p ≤ n * m →
      ∀ y ∈ Hdeg p ⊓ soFixedSubmodule B ρ,
        ∃ x : ∀ a : α p,
            gottscheHomogeneousBlockSubmodule (K := K) (V := V) (Ufam := Ufam) (G p a) p,
          (∀ a : α p, x a ∈ soFixedSubmodule B
            (gottscheHomogeneousBlockOrthAction B (G p a) p)) ∧
          (∑ a : α p, ι p a (x a)) = y) :
    ∀ {p : ℕ}, p ≤ n * m →
      ∀ y ∈ Hdeg p ⊓ oDetEigenSubmodule B ρ, y ≠ 0 →
        ∃ (N : ℕ) (S : PowerPartitionSummand n m N)
          (Φ : MultilinearMap K (fun _ : Fin N => V) K),
          S.halfDeg = p ∧
          Φ ∈ blockSymmetricSubmodule (K := K) (V := V) S.blockOf ∧
          Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N) ∧
          Φ ≠ 0 := by
  intro p hpLe y ⟨hyDeg, hyDet⟩ hyNe
  obtain ⟨x, hxSO, hxSum⟩ := hSurjSO hpLe y ⟨hyDeg, oDetEigen_le_soFixed B ρ hyDet⟩
  obtain ⟨xDet, hxDetFam, hxDetSum⟩ :=
    exists_detEigen_family_of_soFixed_sum B hSymm hNondegen
      (fun a => gottscheHomogeneousBlockOrthAction (K := K) (V := V) (Ufam := Ufam) B (G p a) p)
      ρ (ι p) (hEquiv p) hyDet x hxSO hxSum
  have hExistsA : ∃ a : α p, (xDet a).1 ≠ 0 := by
    by_contra hAllZero
    push Not at hAllZero
    apply hyNe
    have hxZero : ∀ a : α p, xDet a = 0 := fun a => Subtype.ext (hAllZero a)
    rw [← hxDetSum]
    simp [hxZero]
  obtain ⟨a, haNe⟩ := hExistsA
  have hΨDet : (xDet a).1 ∈ oDetEigenSubmodule B
      (gottscheDirectSumOrthAction B (∀ d : Fin D, Ufam d) (M p a)) :=
    fun g => congrArg Subtype.val (hxDetFam a g)
  exact gottscheHomogeneous_detEigen_projects_to_powerPartitionSummand
    B (G p a) p (xDet a).2.2 (xDet a).2.1 hΨDet haNe

/-- **Graded Hard Lefschetz Window Dichotomy Under an `O(V, B)`-Equivariant Göttsche Cover**:
Combines `gottsche_graded_source_discharges_hSummandWitness` with
`feasible_vs_infeasible_hardLefschetz_detWindow_dichotomy`: for any graded `O(V, B)`-representation
`(H, Hdeg, L)` equipped with `O(V, B)`-equivariant maps `{ι p a}` from homogeneous Göttsche
`V × (∀ d : Fin D, Ufam d)` block modules whose sum covers `Hdeg p ⊓ soFixedSubmodule B ρ` for
`p ≤ n * m`, and satisfying Poincaré-dual vanishing:
1. In the **infeasible regime** `partitionOnsetHalfDegree n m r = ⊤` (`n < triangularNum (ceilDiv r m)`),
   `Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥` holds for all `p ≤ 2 * n * m` without requiring `ιOnset`;
2. In the **feasible regime** `triangularNum (ceilDiv r m) ≤ n`, given an injective
   `O(V, B)`-equivariant onset embedding `ιOnset` and Hard Lefschetz iterate injectivity,
   `(Hdeg p ⊓ oDetEigenSubmodule B ρ ≠ ⊥) ↔
      (balancedPartitionCost m r ≤ p ∧ p ≤ 2 * n * m - balancedPartitionCost m r)`. -/
theorem gottsche_graded_hardLefschetz_detWindow_dichotomy
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {n m r D : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hRank : Module.finrank K V = r)
    (b : Module.Basis (Fin r) K V)
    {Ufam : Fin D → Type*} [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρ : OrthogonalSubgroup B →* (H ≃ₗ[K] H))
    (Hdeg : ℕ → Submodule K H)
    (L : H →ₗ[K] H)
    (hGrade : ∀ (p : ℕ) {x : H}, x ∈ Hdeg p → L x ∈ Hdeg (p + 1))
    (hLEquiv : ∀ (g : OrthogonalSubgroup B) (x : H), L (ρ g x) = ρ g (L x))
    (α : ℕ → Type*) [∀ p, Fintype (α p)]
    (M : ∀ p : ℕ, α p → ℕ)
    (G : ∀ (p : ℕ) (a : α p), GottscheBlockSummand n m (M p a))
    (ι : ∀ (p : ℕ) (a : α p),
      gottscheHomogeneousBlockSubmodule (K := K) (V := V) (Ufam := Ufam) (G p a) p →ₗ[K] H)
    (hEquiv : ∀ (p : ℕ) (a : α p) (g : OrthogonalSubgroup B) x,
      ι p a (gottscheHomogeneousBlockOrthAction B (G p a) p g x) = ρ g (ι p a x))
    (hSurjSO : ∀ {p : ℕ}, p ≤ n * m →
      ∀ y ∈ Hdeg p ⊓ soFixedSubmodule B ρ,
        ∃ x : ∀ a : α p,
            gottscheHomogeneousBlockSubmodule (K := K) (V := V) (Ufam := Ufam) (G p a) p,
          (∀ a : α p, x a ∈ soFixedSubmodule B
            (gottscheHomogeneousBlockOrthAction B (G p a) p)) ∧
          (∑ a : α p, ι p a (x a)) = y)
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
            (balancedPartitionCost m r ≤ p ∧ p ≤ 2 * n * m - balancedPartitionCost m r)) :=
  feasible_vs_infeasible_hardLefschetz_detWindow_dichotomy
    B hSymm hNondegen hm hr hRank b ρ Hdeg L hGrade hLEquiv
    (gottsche_graded_source_discharges_hSummandWitness
      B hSymm hNondegen ρ Hdeg α M G ι hEquiv hSurjSO)
    hPoincareVanish

end HeterogeneousMixedDimensionAndEquivariantSource

section OrthogonalSubspaceLiftAndAmbientWittTransitivity

variable {K : Type*} [Field K] [CharZero K]

/-- Restriction of a bilinear form `BE` on `E` to a submodule `T ≤ E`. -/
def bilinRestrict {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (T : Submodule K E) :
    LinearMap.BilinForm K T :=
  BE.comp T.subtype T.subtype

omit [CharZero K] in
@[simp]
theorem bilinRestrict_apply {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (T : Submodule K E) (x y : T) :
    bilinRestrict BE T x y = BE x.1 y.1 := rfl

omit [CharZero K] in
theorem bilinRestrict_isSymm {E : Type*} [AddCommGroup E] [Module K E]
    {BE : LinearMap.BilinForm K E} (hSymm : BE.IsSymm) (T : Submodule K E) :
    (bilinRestrict BE T).IsSymm :=
  { eq := fun x y => hSymm.eq x.1 y.1 }

/-- Right-orthogonal complement `{x ∈ E | ∀ t ∈ T, BE x t = 0}` of a submodule `T ≤ E`. -/
def orthPerp {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (T : Submodule K E) : Submodule K E where
  carrier := {x : E | ∀ t : T, BE x t.1 = 0}
  zero_mem' _ := by simp
  add_mem' {x y} hx hy t := by simp [map_add, hx t, hy t]
  smul_mem' c {x} hx t := by simp [map_smul, hx t]

private def unitSumFinEquiv (d : ℕ) : Unit ⊕ Fin d ≃ Fin (d + 1) where
  toFun
    | Sum.inl () => 0
    | Sum.inr i => i.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by
    cases x with
    | inl u => cases u; simp
    | inr i => simp
  right_inv j := by
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i; simp

/-- **Constructive Orthogonal Diagonalization in Characteristic Zero**:
Every finite-dimensional nondegenerate symmetric bilinear space `(W, BW)` over a characteristic-zero
field `K` of dimension `d` admits an orthogonal basis `b : Module.Basis (Fin d) K W` with
`BW (b i) (b i) ≠ 0` and `BW (b i) (b j) = 0` for `i ≠ j`. -/
theorem exists_orthogonal_basis :
    ∀ (d : ℕ) {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = d →
      ∀ (BW : LinearMap.BilinForm K W), BW.IsSymm → BW.Nondegenerate →
        ∃ b : Module.Basis (Fin d) K W,
          (∀ i : Fin d, BW (b i) (b i) ≠ 0) ∧
          (∀ i j : Fin d, i ≠ j → BW (b i) (b j) = 0)
  | 0, W, _, _, _, hRank, BW, _, _ => by
    refine ⟨Module.finBasisOfFinrankEq K W hRank, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | d + 1, W, _, _, _, hRank, BW, hSymm, hNondegen => by
    let bTmp : Module.Basis (Fin (d + 1)) K W := Module.finBasisOfFinrankEq K W hRank
    have : Nontrivial W := ⟨⟨0, bTmp 0, (bTmp.ne_zero 0).symm⟩⟩
    obtain ⟨v, hv⟩ := exists_anisotropic_of_nondegenerate BW hSymm hNondegen
    let H : Submodule K W := LinearMap.ker (BW.flip v)
    let e : (K × H) ≃ₗ[K] W := anisotropicSplitEquiv BW hv
    have hRankProd : Module.finrank K (K × H) = d + 1 :=
      (LinearEquiv.finrank_eq e).trans hRank
    rw [Module.finrank_prod, Module.finrank_self] at hRankProd
    have hRankH : Module.finrank K H = d := by omega
    let BH : LinearMap.BilinForm K H := bilinRestrict BW H
    have hSymmH : BH.IsSymm := bilinRestrict_isSymm hSymm H
    have hNondegenH : BH.Nondegenerate := by
      rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      apply Subtype.ext
      apply hNondegen.1 x.1
      intro w
      have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
      rw [hw]
      change BW x.1 ((e.symm w).1 • v + (e.symm w).2.1) = 0
      have hxV : BW x.1 v = 0 := x.2
      have hxH : BW x.1 (e.symm w).2.1 = 0 := LinearMap.congr_fun hx (e.symm w).2
      simp [map_add, map_smul, hxV, hxH]
    obtain ⟨bH, hbHAniso, hbHOrtho⟩ := exists_orthogonal_basis d hRankH BH hSymmH hNondegenH
    let bUnit : Module.Basis Unit K K := Module.Basis.singleton Unit K
    let bW : Module.Basis (Fin (d + 1)) K W :=
      ((bUnit.prod bH).map e).reindex (unitSumFinEquiv d)
    have hbWZero : bW 0 = v := by
      dsimp [bW, bUnit, e, anisotropicSplitEquiv, unitSumFinEquiv]
      simp
    have hbWSucc : ∀ i : Fin d, bW i.succ = (bH i).1 := by
      intro i
      dsimp [bW, bUnit, e, anisotropicSplitEquiv, unitSumFinEquiv]
      simp
    refine ⟨bW, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [hbWZero]; exact hv
      · intro k; rw [hbWSucc k]; exact hbHAniso k
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro hij; exact False.elim (hij rfl)
        · intro l _
          rw [hbWZero, hbWSucc l, hSymm.eq v (bH l).1]
          exact (bH l).2
      · intro k
        refine Fin.cases ?_ ?_ j
        · intro _
          rw [hbWSucc k, hbWZero]
          exact (bH k).2
        · intro l hij
          rw [hbWSucc k, hbWSucc l]
          exact hbHOrtho k l (fun hkl => hij (congrArg Fin.succ hkl))

private noncomputable def orthSubspaceProj
    {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (T : Submodule K E) [FiniteDimensional K T]
    (hNondegenT : (bilinRestrict BE T).Nondegenerate) : E →ₗ[K] T :=
  let bT : Module.Basis (Fin (Module.finrank K T)) K T :=
    Classical.choose (exists_orthogonal_basis (Module.finrank K T) rfl
      (bilinRestrict BE T) (bilinRestrict_isSymm hSymmE T) hNondegenT)
  { toFun := fun x =>
      ∑ i : Fin (Module.finrank K T),
        (BE x (bT i).1 / BE (bT i).1 (bT i).1) • bT i
    map_add' := fun x y => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hAdd :
          BE (x + y) (bT i).1 / BE (bT i).1 (bT i).1 =
            BE x (bT i).1 / BE (bT i).1 (bT i).1 + BE y (bT i).1 / BE (bT i).1 (bT i).1 := by
        simp only [map_add, LinearMap.add_apply]
        ring
      rw [hAdd, add_smul]
    map_smul' := fun c x => by
      dsimp
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hSmul :
          BE (c • x) (bT i).1 / BE (bT i).1 (bT i).1 =
            c * (BE x (bT i).1 / BE (bT i).1 (bT i).1) := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hSmul, mul_smul] }

private theorem sub_orthSubspaceProj_mem_orthPerp
    {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (T : Submodule K E) [FiniteDimensional K T]
    (hNondegenT : (bilinRestrict BE T).Nondegenerate) (x : E) :
    x - (orthSubspaceProj BE hSymmE T hNondegenT x).1 ∈ orthPerp BE T := by
  let bT : Module.Basis (Fin (Module.finrank K T)) K T :=
    Classical.choose (exists_orthogonal_basis (Module.finrank K T) rfl
      (bilinRestrict BE T) (bilinRestrict_isSymm hSymmE T) hNondegenT)
  have hbTSpec :=
    Classical.choose_spec (exists_orthogonal_basis (Module.finrank K T) rfl
      (bilinRestrict BE T) (bilinRestrict_isSymm hSymmE T) hNondegenT)
  intro t
  have ht : t = ∑ j : Fin (Module.finrank K T), (bT.repr t j) • bT j := (bT.sum_repr t).symm
  have hBasisZero :
      ∀ j : Fin (Module.finrank K T),
        BE (x - (orthSubspaceProj BE hSymmE T hNondegenT x).1) (bT j).1 = 0 := by
    intro j
    change BE (x - (∑ i : Fin (Module.finrank K T),
      (BE x (bT i).1 / BE (bT i).1 (bT i).1) • bT i : T).1) (bT j).1 = 0
    simp only [map_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · have hAniso : BE (bT j).1 (bT j).1 ≠ 0 := hbTSpec.1 j
      rw [div_mul_cancel₀ _ hAniso, sub_self]
    · intro i _ hij
      have hZ : BE (bT i).1 (bT j).1 = 0 := hbTSpec.2 i j hij
      rw [hZ, mul_zero]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ j))
  rw [ht]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, smul_eq_mul,
    hBasisZero, mul_zero, Finset.sum_const_zero]

/-- Orthogonal direct-sum decomposition `(T × orthPerp BE T) ≃ₗ[K] E` for any finite-dimensional
nondegenerate subspace `T ≤ E` of a symmetric bilinear space `(E, BE)`. -/
noncomputable def orthogonalSubspaceSplitEquiv
    {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (T : Submodule K E) [FiniteDimensional K T]
    (hNondegenT : (bilinRestrict BE T).Nondegenerate) :
    (T × orthPerp BE T) ≃ₗ[K] E where
  toFun p := p.1.1 + p.2.1
  map_add' p q := by simp; abel
  map_smul' c p := by simp [smul_add]
  invFun x :=
    (orthSubspaceProj BE hSymmE T hNondegenT x,
      ⟨x - (orthSubspaceProj BE hSymmE T hNondegenT x).1,
        sub_orthSubspaceProj_mem_orthPerp BE hSymmE T hNondegenT x⟩)
  left_inv p := by
    have hDisj : ∀ t : T, t.1 ∈ orthPerp BE T → t = 0 :=
      fun t ht => hNondegenT.1 t (fun t' => ht t')
    have hDiffPerp :
        (p.1 - orthSubspaceProj BE hSymmE T hNondegenT (p.1.1 + p.2.1)).1 ∈ orthPerp BE T := by
      have hEq :
          (p.1 - orthSubspaceProj BE hSymmE T hNondegenT (p.1.1 + p.2.1)).1 =
            ((p.1.1 + p.2.1) - (orthSubspaceProj BE hSymmE T hNondegenT (p.1.1 + p.2.1)).1) -
              p.2.1 := by
        simp; abel
      rw [hEq]
      exact (orthPerp BE T).sub_mem
        (sub_orthSubspaceProj_mem_orthPerp BE hSymmE T hNondegenT (p.1.1 + p.2.1)) p.2.2
    have hProjEq : orthSubspaceProj BE hSymmE T hNondegenT (p.1.1 + p.2.1) = p.1 :=
      (sub_eq_zero.mp (hDisj _ hDiffPerp)).symm
    apply Prod.ext
    · exact hProjEq
    · apply Subtype.ext
      dsimp
      rw [hProjEq]
      abel
  right_inv x := by dsimp; abel

@[simp]
theorem orthogonalSubspaceSplitEquiv_apply
    {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (T : Submodule K E) [FiniteDimensional K T]
    (hNondegenT : (bilinRestrict BE T).Nondegenerate)
    (p : T × orthPerp BE T) :
    orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT p = p.1.1 + p.2.1 := rfl

theorem orthPerp_nondegenerate
    {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm) (hNondegenE : BE.Nondegenerate)
    (T : Submodule K E) [FiniteDimensional K T]
    (hNondegenT : (bilinRestrict BE T).Nondegenerate) :
    (bilinRestrict BE (orthPerp BE T)).Nondegenerate := by
  let splitE := orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT
  have hLeft :
      ∀ u : orthPerp BE T, (∀ v : orthPerp BE T, BE u.1 v.1 = 0) → u = 0 := by
    intro u hu
    apply Subtype.ext
    apply hNondegenE.1 u.1
    intro x
    have hx : x = splitE (splitE.symm x) := (splitE.apply_symm_apply x).symm
    rw [hx]
    dsimp [splitE]
    rw [map_add]
    have huT : BE u.1 (splitE.symm x).1.1 = 0 := u.2 (splitE.symm x).1
    have huPerp : BE u.1 (splitE.symm x).2.1 = 0 := hu (splitE.symm x).2
    rw [huT, huPerp, add_zero]
  refine ⟨hLeft, fun u hu => hLeft u fun v => (hSymmE.eq u.1 v.1).trans (hu v)⟩

theorem finrank_add_finrank_orthPerp
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (T : Submodule K E) (hNondegenT : (bilinRestrict BE T).Nondegenerate) :
    Module.finrank K T + Module.finrank K (orthPerp BE T) = Module.finrank K E := by
  have hEq := LinearEquiv.finrank_eq (orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT)
  rwa [Module.finrank_prod] at hEq

/-- Canonical extension of `h ∈ O(T, B_E|_T)` to `O(E, B_E)` acting as `h` on `T` and as the
identity on `orthPerp BE T`. -/
noncomputable def liftOrthogonalSubspace
    {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (T : Submodule K E) [FiniteDimensional K T]
    (hNondegenT : (bilinRestrict BE T).Nondegenerate) :
    OrthogonalSubgroup (bilinRestrict BE T) →* OrthogonalSubgroup BE where
  toFun h :=
    ⟨(orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT).symm.trans
      ((prodOrthLinearEquiv (bilinRestrict BE T) (orthPerp BE T) h).trans
        (orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT)), by
      let splitE := orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT
      intro x y
      let px := splitE.symm x
      let py := splitE.symm y
      have hx : x = splitE px := (splitE.apply_symm_apply x).symm
      have hy : y = splitE py := (splitE.apply_symm_apply y).symm
      change BE (splitE (prodOrthLinearEquiv _ _ h px))
        (splitE (prodOrthLinearEquiv _ _ h py)) = BE x y
      rw [hx, hy]
      dsimp [prodOrthLinearEquiv, splitE]
      simp only [map_add, LinearMap.add_apply]
      have h1 : BE (h.1 px.1).1 py.2.1 = 0 := by
        rw [hSymmE.eq _ py.2.1]; exact py.2.2 (h.1 px.1)
      have h2 : BE px.2.1 (h.1 py.1).1 = 0 := px.2.2 (h.1 py.1)
      have h3 : BE px.1.1 py.2.1 = 0 := by
        rw [hSymmE.eq _ py.2.1]; exact py.2.2 px.1
      have h4 : BE px.2.1 py.1.1 = 0 := px.2.2 py.1
      have hOrth : BE (h.1 px.1).1 (h.1 py.1).1 = BE px.1.1 py.1.1 := h.2 px.1 py.1
      rw [h1, h2, h3, h4, hOrth]⟩
  map_one' := by
    apply Subtype.ext
    ext x
    let splitE := orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT
    change splitE (prodOrthLinearEquiv _ _ 1 (splitE.symm x)) = x
    have hId : prodOrthLinearEquiv (bilinRestrict BE T) (orthPerp BE T) 1 (splitE.symm x) =
        splitE.symm x := by ext <;> rfl
    rw [hId, splitE.apply_symm_apply]
  map_mul' g h := by
    apply Subtype.ext
    ext x
    let splitE := orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT
    change splitE (prodOrthLinearEquiv _ _ (g * h) (splitE.symm x)) =
      splitE (prodOrthLinearEquiv _ _ g (splitE.symm (splitE (prodOrthLinearEquiv _ _ h (splitE.symm x)))))
    rw [splitE.symm_apply_apply]
    rfl

theorem liftOrthogonalSubspace_apply_mem
    {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (T : Submodule K E) [FiniteDimensional K T]
    (hNondegenT : (bilinRestrict BE T).Nondegenerate)
    (h : OrthogonalSubgroup (bilinRestrict BE T)) (t : T) :
    ((liftOrthogonalSubspace BE hSymmE T hNondegenT h : OrthogonalSubgroup BE) : E ≃ₗ[K] E) t.1 =
      (h.1 t).1 := by
  let splitE := orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT
  have hSymmEq : splitE.symm t.1 = (t, 0) := by
    apply splitE.injective
    rw [splitE.apply_symm_apply]
    dsimp [splitE]
    simp
  change splitE (prodOrthLinearEquiv _ _ h (splitE.symm t.1)) = (h.1 t).1
  rw [hSymmEq]
  dsimp [prodOrthLinearEquiv, splitE]
  simp

theorem liftOrthogonalSubspace_apply_perp
    {E : Type*} [AddCommGroup E] [Module K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (T : Submodule K E) [FiniteDimensional K T]
    (hNondegenT : (bilinRestrict BE T).Nondegenerate)
    (h : OrthogonalSubgroup (bilinRestrict BE T)) (u : orthPerp BE T) :
    ((liftOrthogonalSubspace BE hSymmE T hNondegenT h : OrthogonalSubgroup BE) : E ≃ₗ[K] E) u.1 =
      u.1 := by
  let splitE := orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT
  have hSymmEq : splitE.symm u.1 = (0, u) := by
    apply splitE.injective
    rw [splitE.apply_symm_apply]
    dsimp [splitE]
    simp
  change splitE (prodOrthLinearEquiv _ _ h (splitE.symm u.1)) = u.1
  rw [hSymmEq]
  dsimp [prodOrthLinearEquiv, splitE]
  simp

/-- Lifting `h ∈ O(T, B_E|_T)` by the identity on `T^⊥` preserves determinant (`orthDet`). -/
theorem orthDet_liftOrthogonalSubspace
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (T : Submodule K E) (hNondegenT : (bilinRestrict BE T).Nondegenerate)
    (h : OrthogonalSubgroup (bilinRestrict BE T)) :
    orthDet BE (liftOrthogonalSubspace BE hSymmE T hNondegenT h) =
      orthDet (bilinRestrict BE T) h := by
  let splitE := orthogonalSubspaceSplitEquiv BE hSymmE T hNondegenT
  let b1 := Module.finBasis K T
  let b2 := Module.finBasis K (orthPerp BE T)
  let bProd := b1.prod b2
  let bE := bProd.map splitE
  let L : E →ₗ[K] E :=
    (((liftOrthogonalSubspace BE hSymmE T hNondegenT h : OrthogonalSubgroup BE) : E ≃ₗ[K] E) :
      E →ₗ[K] E)
  change LinearMap.det L = LinearMap.det (h.1 : T →ₗ[K] T)
  rw [← LinearMap.det_toMatrix bE L, ← LinearMap.det_toMatrix b1 (h.1 : T →ₗ[K] T)]
  have hMat :
      LinearMap.toMatrix bE bE L =
        Matrix.fromBlocks (LinearMap.toMatrix b1 b1 (h.1 : T →ₗ[K] T)) 0 0 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    cases j with
    | inl j1 =>
      have hbE : bE (Sum.inl j1) = (b1 j1).1 := by
        dsimp [bE, bProd, splitE]; simp
      have hL : L (bE (Sum.inl j1)) = splitE (h.1 (b1 j1), 0) := by
        rw [hbE]
        change ((liftOrthogonalSubspace BE hSymmE T hNondegenT h : OrthogonalSubgroup BE) :
          E ≃ₗ[K] E) (b1 j1).1 = _
        rw [liftOrthogonalSubspace_apply_mem]
        dsimp [splitE]; simp
      rw [hL]
      have hRepr : bE.repr (splitE (h.1 (b1 j1), 0)) = bProd.repr (h.1 (b1 j1), 0) := by
        dsimp [bE]; simp
      rw [hRepr]
      cases i with
      | inl i1 =>
        simp [bProd, LinearMap.toMatrix_apply]
      | inr i2 =>
        simp [bProd]
    | inr j2 =>
      have hbE : bE (Sum.inr j2) = (b2 j2).1 := by
        dsimp [bE, bProd, splitE]; simp
      have hL : L (bE (Sum.inr j2)) = splitE (0, b2 j2) := by
        rw [hbE]
        change ((liftOrthogonalSubspace BE hSymmE T hNondegenT h : OrthogonalSubgroup BE) :
          E ≃ₗ[K] E) (b2 j2).1 = _
        rw [liftOrthogonalSubspace_apply_perp]
        dsimp [splitE]; simp
      rw [hL]
      have hRepr : bE.repr (splitE (0, b2 j2)) = bProd.repr (0, b2 j2) := by
        dsimp [bE]; simp
      rw [hRepr]
      cases i with
      | inl i1 =>
        simp [bProd]
      | inr i2 =>
        by_cases hij : i2 = j2
        · subst hij; simp [bProd]
        · simp [bProd, hij]
  rw [hMat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Every finite-dimensional nondegenerate symmetric bilinear space `(Vsurf, Bsurf)` in
characteristic zero contains a nondegenerate subspace `W1 ≤ Vsurf` of exact dimension `r` for every
`r ≤ Module.finrank K Vsurf`. -/
theorem exists_nondegenerate_subspace_of_le_finrank
    {Vsurf : Type*} [AddCommGroup Vsurf] [Module K Vsurf] [FiniteDimensional K Vsurf]
    (Bsurf : LinearMap.BilinForm K Vsurf) (hSymm : Bsurf.IsSymm) (hNondegen : Bsurf.Nondegenerate)
    {r : ℕ} (hrLe : r ≤ Module.finrank K Vsurf) :
    ∃ W1 : Submodule K Vsurf,
      Module.finrank K W1 = r ∧ (bilinRestrict Bsurf W1).Nondegenerate := by
  obtain ⟨b, hbAniso, hbOrtho⟩ :=
    exists_orthogonal_basis (Module.finrank K Vsurf) rfl Bsurf hSymm hNondegen
  let vSub : Fin r → Vsurf := fun i => b (Fin.castLE hrLe i)
  have hLinInd : LinearIndependent K vSub :=
    b.linearIndependent.comp (Fin.castLE hrLe) (Fin.castLE_injective hrLe)
  let W1 : Submodule K Vsurf := Submodule.span K (Set.range vSub)
  let bW1 : Module.Basis (Fin r) K W1 := Module.Basis.span hLinInd
  have hRankW1 : Module.finrank K W1 = r := by
    rw [Module.finrank_eq_card_basis bW1, Fintype.card_fin]
  refine ⟨W1, hRankW1, ?_⟩
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hReprZero : ∀ i : Fin r, bW1.repr x i = 0 := by
    intro i
    have hPairZero : Bsurf x.1 (bW1 i).1 = 0 := LinearMap.congr_fun hx (bW1 i)
    have hxSum : x = ∑ j : Fin r, (bW1.repr x j) • bW1 j := (bW1.sum_repr x).symm
    rw [hxSum] at hPairZero
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hPairZero
    have hbW1Val : ∀ j : Fin r, (bW1 j).1 = b (Fin.castLE hrLe j) := fun j =>
      congrArg Subtype.val (Module.Basis.span_apply hLinInd j)
    simp_rw [hbW1Val] at hPairZero
    rw [Finset.sum_eq_single i] at hPairZero
    · exact (mul_eq_zero.mp hPairZero).resolve_right (hbAniso (Fin.castLE hrLe i))
    · intro j _ hji
      have hNe : Fin.castLE hrLe j ≠ Fin.castLE hrLe i :=
        fun hEq => hji (Fin.castLE_injective hrLe hEq)
      rw [hbOrtho _ _ hNe, mul_zero]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ i))
  exact bW1.repr.injective (by ext i; simp [hReprZero i])

/-- **Direct Subspace Restriction over Arbitrary Characteristic-Zero Fields (`T ≤ Vsurf`, e.g.
Actual Surface Hilbert Schemes over `ℚ`)**:
Whenever `T ≤ Vsurf` is a nondegenerate subspace of dimension `r ≥ 1` and `(H, ρSurf)` is
`O(Vsurf, Bsurf)`-equivariantly isomorphic to a finite direct sum of mixed-weight `(Vsurf × U a)`
Göttsche block modules `G a` satisfying `∑ f, maxStaircaseParts ((G a).weights f) < r`, the
restricted `O(T, Bsurf|_T)`-representation has trivial `det`-eigenspace (`= ⊥`) and satisfies
`gmotFixedSubmodule = soFixedSubmodule` for every `SO(T) ≤ Gmot ≤ O(T)`. -/
theorem subspace_of_surface_gottsche_iso_detEigen_eq_bot
    {Vsurf : Type*} [AddCommGroup Vsurf] [Module K Vsurf] [FiniteDimensional K Vsurf]
    (Bsurf : LinearMap.BilinForm K Vsurf) (hSymm : Bsurf.IsSymm)
    (T : Submodule K Vsurf) [Nontrivial T]
    (hNondegenT : (bilinRestrict Bsurf T).Nondegenerate)
    {α : Type*} [Fintype α]
    {m : ℕ} (M : α → ℕ) (U : α → Type*)
    [∀ a, AddCommGroup (U a)] [∀ a, Module K (U a)]
    (G : ∀ a : α, MixedGottscheBlockSummand m (M a))
    (hCapLt : ∀ a : α, (∑ f : Fin m, maxStaircaseParts ((G a).weights f)) < Module.finrank K T)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρSurf : OrthogonalSubgroup Bsurf →* (H ≃ₗ[K] H))
    (iso : (∀ a : α,
      blockSymmetricSubmodule (K := K) (V := Vsurf × U a) (G a).blockOf) ≃ₗ[K] H)
    (hIsoEquiv : ∀ (g : OrthogonalSubgroup Bsurf) x,
      iso (piOrthAction Bsurf
        (fun a => gottscheBlockSymmetricOrthAction Bsurf (U a) (G a).blockOf) g x) =
        ρSurf g (iso x)) :
    let BT := bilinRestrict Bsurf T
    let ρT := ρSurf.comp (liftOrthogonalSubspace Bsurf hSymm T hNondegenT)
    oDetEigenSubmodule BT ρT = ⊥ ∧
      ∀ (Gmot : Subgroup (T ≃ₗ[K] T)),
        SpecialOrthogonalSubgroup BT ≤ Gmot →
        ∀ (hUpper : Gmot ≤ OrthogonalSubgroup BT),
          gmotFixedSubmodule BT Gmot hUpper ρT = soFixedSubmodule BT ρT := by
  let BT := bilinRestrict Bsurf T
  have hSymmT : BT.IsSymm := bilinRestrict_isSymm hSymm T
  let liftT := liftOrthogonalSubspace Bsurf hSymm T hNondegenT
  let ρT := ρSurf.comp liftT
  let splitS := orthogonalSubspaceSplitEquiv Bsurf hSymm T hNondegenT
  let U' : α → Type _ := fun a => orthPerp Bsurf T × U a
  let reassoc : ∀ a : α, (T × U' a) ≃ₗ[K] (Vsurf × U a) := fun a =>
    { toFun := fun p => (splitS (p.1, p.2.1), p.2.2)
      map_add' := fun p q => by
        apply Prod.ext
        · exact map_add splitS (p.1, p.2.1) (q.1, q.2.1)
        · rfl
      map_smul' := fun c p => by
        apply Prod.ext
        · exact map_smul splitS c (p.1, p.2.1)
        · rfl
      invFun := fun q => ((splitS.symm q.1).1, ((splitS.symm q.1).2, q.2))
      left_inv := fun p => by
        rcases p with ⟨p1, p21, p22⟩
        dsimp
        rw [splitS.symm_apply_apply (p1, p21)]
      right_inv := fun q => by
        dsimp
        apply Prod.ext
        · exact splitS.apply_symm_apply q.1
        · rfl }
  let pullBlock : ∀ a : α,
      blockSymmetricSubmodule (K := K) (V := Vsurf × U a) (G a).blockOf ≃ₗ[K]
        blockSymmetricSubmodule (K := K) (V := T × U' a) (G a).blockOf := fun a =>
    { toFun := fun x =>
        ⟨x.1.compLinearMap (fun _ => (reassoc a).toLinearMap), by
          intro σ hσ
          ext w
          exact MultilinearMap.congr_fun (x.2 σ hσ) (fun j => reassoc a (w j))⟩
      map_add' := fun x y => by apply Subtype.ext; ext w; rfl
      map_smul' := fun c x => by apply Subtype.ext; ext w; rfl
      invFun := fun y =>
        ⟨y.1.compLinearMap (fun _ => (reassoc a).symm.toLinearMap), by
          intro σ hσ
          ext w
          exact MultilinearMap.congr_fun (y.2 σ hσ) (fun j => (reassoc a).symm (w j))⟩
      left_inv := fun x => by
        apply Subtype.ext; ext w
        change x.1 (fun j => reassoc a ((reassoc a).symm (w j))) = x.1 w
        have hEq : (fun j => reassoc a ((reassoc a).symm (w j))) = w := by
          ext j <;> simp
        rw [hEq]
      right_inv := fun y => by
        apply Subtype.ext; ext w
        change y.1 (fun j => (reassoc a).symm (reassoc a (w j))) = y.1 w
        have hEq : (fun j => (reassoc a).symm (reassoc a (w j))) = w := by
          ext j <;> simp
        rw [hEq] }
  let ι : ∀ a : α,
      blockSymmetricSubmodule (K := K) (V := T × U' a) (G a).blockOf →ₗ[K] H :=
    fun a =>
      { toFun := fun y =>
          iso (fun b =>
            open Classical in
            if h : b = a then h ▸ (pullBlock a).symm y else 0)
        map_add' := fun y₁ y₂ => by
          rw [← map_add]
          congr 1
          ext b
          by_cases h : b = a
          · subst h; simp [map_add]
          · simp [h]
        map_smul' := fun c y => by
          rw [← map_smul]
          congr 1
          ext b
          by_cases h : b = a
          · subst h; simp [map_smul]
          · simp [h] }
  have hPullEquiv :
      ∀ (a : α) (h : OrthogonalSubgroup BT) y,
        (pullBlock a).symm (gottscheBlockSymmetricOrthAction BT (U' a) (G a).blockOf h y) =
          gottscheBlockSymmetricOrthAction Bsurf (U a) (G a).blockOf (liftT h)
            ((pullBlock a).symm y) := by
    intro a h y
    apply Subtype.ext
    ext w
    have hCoord :
        ∀ j : Fin (M a),
          (reassoc a).symm ((((liftT h)⁻¹ : OrthogonalSubgroup Bsurf) : Vsurf ≃ₗ[K] Vsurf) (w j).1,
            (w j).2) =
          ((((h⁻¹ : OrthogonalSubgroup BT) : T ≃ₗ[K] T) ((reassoc a).symm (w j)).1),
            ((reassoc a).symm (w j)).2) := by
      intro j
      have hLiftInv : (liftT h)⁻¹ = liftT h⁻¹ := (map_inv liftT h).symm
      have hLiftApply :
          (((liftT h)⁻¹ : OrthogonalSubgroup Bsurf) : Vsurf ≃ₗ[K] Vsurf) (w j).1 =
            splitS (((h⁻¹ : OrthogonalSubgroup BT) : T ≃ₗ[K] T) (splitS.symm (w j).1).1,
              (splitS.symm (w j).1).2) := by
        rw [hLiftInv]
        have hwSplit : (w j).1 = (splitS.symm (w j).1).1.1 + (splitS.symm (w j).1).2.1 :=
          (splitS.apply_symm_apply (w j).1).symm
        conv_lhs => rw [hwSplit]
        rw [map_add,
          liftOrthogonalSubspace_apply_mem Bsurf hSymm T hNondegenT h⁻¹ (splitS.symm (w j).1).1,
          liftOrthogonalSubspace_apply_perp Bsurf hSymm T hNondegenT h⁻¹ (splitS.symm (w j).1).2]
        rfl
      change ((splitS.symm ((((liftT h)⁻¹ : OrthogonalSubgroup Bsurf) : Vsurf ≃ₗ[K] Vsurf)
          (w j).1)).1,
        ((splitS.symm ((((liftT h)⁻¹ : OrthogonalSubgroup Bsurf) : Vsurf ≃ₗ[K] Vsurf)
          (w j).1)).2, (w j).2)) =
        (((h⁻¹ : OrthogonalSubgroup BT) : T ≃ₗ[K] T) (splitS.symm (w j).1).1,
          ((splitS.symm (w j).1).2, (w j).2))
      rw [hLiftApply, splitS.symm_apply_apply]
    change y.1 (fun j => (((h⁻¹ : OrthogonalSubgroup BT) : T ≃ₗ[K] T)
      ((reassoc a).symm (w j)).1, ((reassoc a).symm (w j)).2)) =
      y.1 (fun j => (reassoc a).symm ((((liftT h)⁻¹ : OrthogonalSubgroup Bsurf) : Vsurf ≃ₗ[K] Vsurf)
        (w j).1, (w j).2))
    simp_rw [hCoord]
  have hιEquiv :
      ∀ (a : α) (h : OrthogonalSubgroup BT) y,
        ι a (gottscheBlockSymmetricOrthAction BT (U' a) (G a).blockOf h y) = ρT h (ι a y) := by
    intro a h y
    dsimp [ι, ρT]
    rw [← hIsoEquiv (liftT h)]
    congr 1
    ext b
    by_cases hba : b = a
    · subst hba
      simp [piOrthAction, hPullEquiv]
    · simp [piOrthAction, hba]
  have hSurjSO :
      ∀ y ∈ soFixedSubmodule BT ρT,
        ∃ x : ∀ a : α, blockSymmetricSubmodule (K := K) (V := T × U' a) (G a).blockOf,
          (∀ a : α, x a ∈ soFixedSubmodule BT
            (gottscheBlockSymmetricOrthAction BT (U' a) (G a).blockOf)) ∧
          (∑ a : α, ι a (x a)) = y := by
    intro y hy
    let x : ∀ a : α, blockSymmetricSubmodule (K := K) (V := T × U' a) (G a).blockOf :=
      fun a => pullBlock a (iso.symm y a)
    have hSumEq : (∑ a : α, ι a (x a)) = y := by
      dsimp [ι, x]
      rw [← map_sum]
      have hInner :
          (∑ a : α, fun b : α =>
            open Classical in
            if h : b = a then h ▸ (pullBlock a).symm (pullBlock a (iso.symm y a)) else 0) =
          iso.symm y := by
        funext b
        rw [Finset.sum_apply, Finset.sum_eq_single b]
        · simp [(pullBlock b).symm_apply_apply (iso.symm y b)]
        · intro a _ hab
          have hba : b ≠ a := hab.symm
          simp [hba]
        · intro hNot; exact False.elim (hNot (Finset.mem_univ b))
      rw [hInner]
      exact iso.apply_symm_apply y
    refine ⟨x, ?_, hSumEq⟩
    intro a h hhSO
    apply (pullBlock a).symm.injective
    have hFamEq :
        (fun b : α =>
          (pullBlock b).symm
            (gottscheBlockSymmetricOrthAction BT (U' b) (G b).blockOf h (x b))) =
        iso.symm y := by
      apply iso.injective
      have hStep :
          (fun b : α =>
            (pullBlock b).symm
              (gottscheBlockSymmetricOrthAction BT (U' b) (G b).blockOf h (x b))) =
          piOrthAction Bsurf
            (fun b => gottscheBlockSymmetricOrthAction Bsurf (U b) (G b).blockOf)
            (liftT h) (iso.symm y) := by
        funext b
        rw [hPullEquiv b h (x b)]
        dsimp [piOrthAction, x]
        rw [(pullBlock b).symm_apply_apply (iso.symm y b)]
      rw [hStep, hIsoEquiv (liftT h) (iso.symm y), iso.apply_symm_apply y]
      exact hy h hhSO
    have hAtA := congrFun hFamEq a
    dsimp [x] at hAtA ⊢
    rw [hAtA, (pullBlock a).symm_apply_apply (iso.symm y a)]
  have hDetMatch : oDetEigenSubmodule BT ρT = ⊥ ∧
      ∀ (Gmot : Subgroup (T ≃ₗ[K] T)),
        SpecialOrthogonalSubgroup BT ≤ Gmot →
        ∀ (hUpper : Gmot ≤ OrthogonalSubgroup BT),
          gmotFixedSubmodule BT Gmot hUpper ρT = soFixedSubmodule BT ρT :=
    gottsche_mixed_source_detEigen_eq_bot_and_hodge_equality
      BT hSymmT hNondegenT M U' G hCapLt ρT ι hιEquiv hSurjSO
  exact hDetMatch

/-- **Constructive Orthonormal Diagonalization over Algebraically Closed Fields**:
Over any algebraically closed characteristic-zero field `K`, every `d`-dimensional nondegenerate
symmetric bilinear space `(W, BW)` admits an orthonormal basis `b : Module.Basis (Fin d) K W`
satisfying `BW (b i) (b j) = if i = j then 1 else 0`. -/
theorem exists_orthonormal_basis_of_isAlgClosed [IsAlgClosed K]
    {d : ℕ} {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hRank : Module.finrank K W = d)
    (BW : LinearMap.BilinForm K W) (hSymm : BW.IsSymm) (hNondegen : BW.Nondegenerate) :
    ∃ b : Module.Basis (Fin d) K W,
      ∀ i j : Fin d, BW (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨b, hbAniso, hbOrtho⟩ := exists_orthogonal_basis d hRank BW hSymm hNondegen
  have hSq : ∀ i : Fin d, ∃ s : K, BW (b i) (b i) = s * s :=
    fun i => IsAlgClosed.isSquare (BW (b i) (b i))
  let s : Fin d → K := fun i => Classical.choose (hSq i)
  have hsEq : ∀ i : Fin d, BW (b i) (b i) = s i * s i :=
    fun i => Classical.choose_spec (hSq i)
  have hsNe : ∀ i : Fin d, s i ≠ 0 := by
    intro i hZero
    apply hbAniso i
    rw [hsEq i, hZero, zero_mul]
  let diagEquiv : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
    { toFun := fun f i => (s i)⁻¹ * f i
      map_add' := fun f g => by ext i; simp [mul_add]
      map_smul' := fun c f => by ext i; simp; ring
      invFun := fun f i => s i * f i
      left_inv := fun f => by
        ext i; dsimp; rw [← mul_assoc, mul_inv_cancel₀ (hsNe i), one_mul]
      right_inv := fun f => by
        ext i; dsimp; rw [← mul_assoc, inv_mul_cancel₀ (hsNe i), one_mul] }
  let scaleEquiv : W ≃ₗ[K] W := b.equivFun.trans (diagEquiv.trans b.equivFun.symm)
  let bNorm : Module.Basis (Fin d) K W := b.map scaleEquiv
  have hbNormApply : ∀ i : Fin d, bNorm i = (s i)⁻¹ • b i := by
    intro i
    apply b.equivFun.injective
    have hLhs : b.equivFun (bNorm i) = diagEquiv (b.equivFun (b i)) := by
      have hMap : bNorm i = b.equivFun.symm (diagEquiv (b.equivFun (b i))) := by
        dsimp [bNorm, scaleEquiv]
      rw [hMap, b.equivFun.apply_symm_apply]
    have hRhs : b.equivFun ((s i)⁻¹ • b i) = (s i)⁻¹ • b.equivFun (b i) :=
      map_smul b.equivFun (s i)⁻¹ (b i)
    rw [hLhs, hRhs]
    funext k
    change (s k)⁻¹ * b.equivFun (b i) k = (s i)⁻¹ * b.equivFun (b i) k
    by_cases hki : k = i
    · subst hki; rfl
    · have hZ : b.equivFun (b i) k = 0 := by
        change b.repr (b i) k = 0
        rw [b.repr_self, Finsupp.single_eq_of_ne hki]
      simp [hZ]
  refine ⟨bNorm, fun i j => ?_⟩
  rw [hbNormApply i, hbNormApply j]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hsEq i]
    field_simp [hsNe i]
  · simp [hij, hbOrtho i j hij]

/-- **Constructive Ambient Witt Subspace-Transitivity over Algebraically Closed Fields**:
For any two nondegenerate subspaces `W1, W2 ≤ E` of equal finite dimension `r` inside a
finite-dimensional nondegenerate symmetric bilinear space `(E, BE)` over an algebraically closed
characteristic-zero field `K`, there exists an ambient orthogonal transformation
`g0 ∈ OrthogonalSubgroup BE` mapping `W1` bijectively onto `W2` (`Submodule.map g0.1 W1 = W2`). -/
theorem exists_ambient_orthogonal_mapping_subspace [IsAlgClosed K]
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm) (hNondegenE : BE.Nondegenerate)
    (W1 W2 : Submodule K E) {r : ℕ}
    (hRank1 : Module.finrank K W1 = r) (hRank2 : Module.finrank K W2 = r)
    (hNondegen1 : (bilinRestrict BE W1).Nondegenerate)
    (hNondegen2 : (bilinRestrict BE W2).Nondegenerate) :
    ∃ g0 : OrthogonalSubgroup BE,
      (∀ w : W1, (g0 : E ≃ₗ[K] E) w.1 ∈ W2) ∧
      (∀ w : W2, (g0 : E ≃ₗ[K] E).symm w.1 ∈ W1) ∧
      Submodule.map (g0 : E ≃ₗ[K] E).toLinearMap W1 = W2 := by
  let q : ℕ := Module.finrank K (orthPerp BE W1)
  have hSum1 := finrank_add_finrank_orthPerp BE hSymmE W1 hNondegen1
  have hSum2 := finrank_add_finrank_orthPerp BE hSymmE W2 hNondegen2
  have hRankPerp2 : Module.finrank K (orthPerp BE W2) = q := by omega
  obtain ⟨e1, he1⟩ := exists_orthonormal_basis_of_isAlgClosed hRank1
    (bilinRestrict BE W1) (bilinRestrict_isSymm hSymmE W1) hNondegen1
  obtain ⟨e2, he2⟩ := exists_orthonormal_basis_of_isAlgClosed hRank2
    (bilinRestrict BE W2) (bilinRestrict_isSymm hSymmE W2) hNondegen2
  obtain ⟨f1, hf1⟩ := exists_orthonormal_basis_of_isAlgClosed (d := q) rfl
    (bilinRestrict BE (orthPerp BE W1)) (bilinRestrict_isSymm hSymmE _)
    (orthPerp_nondegenerate BE hSymmE hNondegenE W1 hNondegen1)
  obtain ⟨f2, hf2⟩ := exists_orthonormal_basis_of_isAlgClosed hRankPerp2
    (bilinRestrict BE (orthPerp BE W2)) (bilinRestrict_isSymm hSymmE _)
    (orthPerp_nondegenerate BE hSymmE hNondegenE W2 hNondegen2)
  let split1 := orthogonalSubspaceSplitEquiv BE hSymmE W1 hNondegen1
  let split2 := orthogonalSubspaceSplitEquiv BE hSymmE W2 hNondegen2
  let B1 : Module.Basis (Fin r ⊕ Fin q) K E := (e1.prod f1).map split1
  let B2 : Module.Basis (Fin r ⊕ Fin q) K E := (e2.prod f2).map split2
  have hB1Gram : ∀ α β : Fin r ⊕ Fin q, BE (B1 α) (B1 β) = if α = β then 1 else 0 := by
    intro α β
    cases α with
    | inl i =>
      cases β with
      | inl j =>
        have h1 : B1 (Sum.inl i) = (e1 i).1 := by dsimp [B1, split1]; simp
        have h2 : B1 (Sum.inl j) = (e1 j).1 := by dsimp [B1, split1]; simp
        rw [h1, h2]
        simpa using he1 i j
      | inr l =>
        have h1 : B1 (Sum.inl i) = (e1 i).1 := by dsimp [B1, split1]; simp
        have h2 : B1 (Sum.inr l) = (f1 l).1 := by dsimp [B1, split1]; simp
        rw [h1, h2, hSymmE.eq _ (f1 l).1, (f1 l).2 (e1 i)]
        simp
    | inr k =>
      cases β with
      | inl j =>
        have h1 : B1 (Sum.inr k) = (f1 k).1 := by dsimp [B1, split1]; simp
        have h2 : B1 (Sum.inl j) = (e1 j).1 := by dsimp [B1, split1]; simp
        rw [h1, h2, (f1 k).2 (e1 j)]
        simp
      | inr l =>
        have h1 : B1 (Sum.inr k) = (f1 k).1 := by dsimp [B1, split1]; simp
        have h2 : B1 (Sum.inr l) = (f1 l).1 := by dsimp [B1, split1]; simp
        rw [h1, h2]
        simpa using hf1 k l
  have hB2Gram : ∀ α β : Fin r ⊕ Fin q, BE (B2 α) (B2 β) = if α = β then 1 else 0 := by
    intro α β
    cases α with
    | inl i =>
      cases β with
      | inl j =>
        have h1 : B2 (Sum.inl i) = (e2 i).1 := by dsimp [B2, split2]; simp
        have h2 : B2 (Sum.inl j) = (e2 j).1 := by dsimp [B2, split2]; simp
        rw [h1, h2]
        simpa using he2 i j
      | inr l =>
        have h1 : B2 (Sum.inl i) = (e2 i).1 := by dsimp [B2, split2]; simp
        have h2 : B2 (Sum.inr l) = (f2 l).1 := by dsimp [B2, split2]; simp
        rw [h1, h2, hSymmE.eq _ (f2 l).1, (f2 l).2 (e2 i)]
        simp
    | inr k =>
      cases β with
      | inl j =>
        have h1 : B2 (Sum.inr k) = (f2 k).1 := by dsimp [B2, split2]; simp
        have h2 : B2 (Sum.inl j) = (e2 j).1 := by dsimp [B2, split2]; simp
        rw [h1, h2, (f2 k).2 (e2 j)]
        simp
      | inr l =>
        have h1 : B2 (Sum.inr k) = (f2 k).1 := by dsimp [B2, split2]; simp
        have h2 : B2 (Sum.inr l) = (f2 l).1 := by dsimp [B2, split2]; simp
        rw [h1, h2]
        simpa using hf2 k l
  let g0Equiv : E ≃ₗ[K] E := B1.equiv B2 (Equiv.refl (Fin r ⊕ Fin q))
  have hg0Orth : g0Equiv ∈ OrthogonalSubgroup BE := by
    intro x y
    conv_rhs => rw [← B1.sum_repr x, ← B1.sum_repr y]
    conv_lhs => rw [← B1.sum_repr x, ← B1.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      g0Equiv, Module.Basis.equiv_apply, Equiv.refl_apply, hB1Gram, hB2Gram]
  have hMapFwd : ∀ w : W1, g0Equiv w.1 ∈ W2 := by
    intro w
    have hw : w = ∑ i : Fin r, (e1.repr w i) • e1 i := (e1.sum_repr w).symm
    have hwVal : w.1 = ∑ i : Fin r, (e1.repr w i) • B1 (Sum.inl i) := by
      conv_lhs => rw [hw]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hB : B1 (Sum.inl i) = (e1 i).1 := by dsimp [B1, split1]; simp
      rw [hB]
    rw [hwVal, map_sum]
    refine Submodule.sum_mem W2 fun i _ => ?_
    rw [map_smul]
    have hImg : g0Equiv (B1 (Sum.inl i)) = (e2 i).1 := by
      dsimp [g0Equiv]
      rw [Module.Basis.equiv_apply, Equiv.refl_apply]
      dsimp [B2, split2]; simp
    rw [hImg]
    exact W2.smul_mem _ (e2 i).2
  have hMapBwd : ∀ w : W2, g0Equiv.symm w.1 ∈ W1 := by
    intro w
    have hw : w = ∑ i : Fin r, (e2.repr w i) • e2 i := (e2.sum_repr w).symm
    have hwVal : w.1 = ∑ i : Fin r, (e2.repr w i) • B2 (Sum.inl i) := by
      conv_lhs => rw [hw]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hB : B2 (Sum.inl i) = (e2 i).1 := by dsimp [B2, split2]; simp
      rw [hB]
    rw [hwVal, map_sum]
    refine Submodule.sum_mem W1 fun i _ => ?_
    rw [map_smul]
    have hImg : g0Equiv.symm (B2 (Sum.inl i)) = (e1 i).1 := by
      apply g0Equiv.injective
      rw [g0Equiv.apply_symm_apply]
      have hB1 : (e1 i).1 = B1 (Sum.inl i) := by dsimp [B1, split1]; simp
      rw [hB1]
      dsimp [g0Equiv]
      rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [hImg]
    exact W1.smul_mem _ (e1 i).2
  refine ⟨⟨g0Equiv, hg0Orth⟩, hMapFwd, hMapBwd, ?_⟩
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact hMapFwd ⟨w, hw⟩
  · intro w hw
    refine ⟨g0Equiv.symm w, hMapBwd ⟨w, hw⟩, g0Equiv.apply_symm_apply w⟩

/-- **Ambient Orthogonal Conjugation Equivalence of Subspace Determinant Eigenspaces**:
If `g0 ∈ OrthogonalSubgroup BE` maps a nondegenerate subspace `W1 ≤ E` bijectively onto `W2 ≤ E`,
then for any `O(E, BE)`-representation `(H, ρE)`, `ρE g0` maps the `O(W1)`-`det`-eigenspace
bijectively onto the `O(W2)`-`det`-eigenspace; in particular one vanishes (`= ⊥`) if and only if
the other vanishes (`= ⊥`). -/
theorem ambient_orthogonal_conjugation_detEigen_eq_bot_iff
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm)
    (W1 W2 : Submodule K E)
    (hNondegen1 : (bilinRestrict BE W1).Nondegenerate)
    (hNondegen2 : (bilinRestrict BE W2).Nondegenerate)
    (g0 : OrthogonalSubgroup BE)
    (hFwd : ∀ w : W1, (g0 : E ≃ₗ[K] E) w.1 ∈ W2)
    (hBwd : ∀ w : W2, (g0 : E ≃ₗ[K] E).symm w.1 ∈ W1)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρE : OrthogonalSubgroup BE →* (H ≃ₗ[K] H)) :
    let lift1 := liftOrthogonalSubspace BE hSymmE W1 hNondegen1
    let lift2 := liftOrthogonalSubspace BE hSymmE W2 hNondegen2
    (oDetEigenSubmodule (bilinRestrict BE W1) (ρE.comp lift1) = ⊥) ↔
      (oDetEigenSubmodule (bilinRestrict BE W2) (ρE.comp lift2) = ⊥) := by
  let BW1 := bilinRestrict BE W1
  let BW2 := bilinRestrict BE W2
  let lift1 := liftOrthogonalSubspace BE hSymmE W1 hNondegen1
  let lift2 := liftOrthogonalSubspace BE hSymmE W2 hNondegen2
  let ψW : W1 ≃ₗ[K] W2 :=
    { toFun := fun w => ⟨(g0 : E ≃ₗ[K] E) w.1, hFwd w⟩
      map_add' := fun x y => by apply Subtype.ext; simp [map_add]
      map_smul' := fun c x => by apply Subtype.ext; simp [map_smul]
      invFun := fun w => ⟨(g0 : E ≃ₗ[K] E).symm w.1, hBwd w⟩
      left_inv := fun w => by apply Subtype.ext; exact (g0 : E ≃ₗ[K] E).symm_apply_apply w.1
      right_inv := fun w => by apply Subtype.ext; exact (g0 : E ≃ₗ[K] E).apply_symm_apply w.1 }
  have hPerpBwd : ∀ u : orthPerp BE W2, (g0 : E ≃ₗ[K] E).symm u.1 ∈ orthPerp BE W1 := by
    intro u w1
    have hOrth := (g0⁻¹ : OrthogonalSubgroup BE).2 u.1 ((g0 : E ≃ₗ[K] E) w1.1)
    change BE ((g0 : E ≃ₗ[K] E).symm u.1) ((g0 : E ≃ₗ[K] E).symm ((g0 : E ≃ₗ[K] E) w1.1)) =
      BE u.1 ((g0 : E ≃ₗ[K] E) w1.1) at hOrth
    rw [(g0 : E ≃ₗ[K] E).symm_apply_apply] at hOrth
    exact hOrth.trans (u.2 ⟨(g0 : E ≃ₗ[K] E) w1.1, hFwd w1⟩)
  let conjTo1 : OrthogonalSubgroup BW2 → OrthogonalSubgroup BW1 := fun h2 =>
    ⟨ψW.trans (h2.1.trans ψW.symm), fun x y => by
      change BE ((g0 : E ≃ₗ[K] E).symm (h2.1 (ψW x)).1)
        ((g0 : E ≃ₗ[K] E).symm (h2.1 (ψW y)).1) = BE x.1 y.1
      have hInv := (g0⁻¹ : OrthogonalSubgroup BE).2 (h2.1 (ψW x)).1 (h2.1 (ψW y)).1
      change BE ((g0 : E ≃ₗ[K] E).symm (h2.1 (ψW x)).1)
        ((g0 : E ≃ₗ[K] E).symm (h2.1 (ψW y)).1) =
        BE (h2.1 (ψW x)).1 (h2.1 (ψW y)).1 at hInv
      have hOrth2 : BE (h2.1 (ψW x)).1 (h2.1 (ψW y)).1 = BE (ψW x).1 (ψW y).1 :=
        h2.2 (ψW x) (ψW y)
      rw [hInv, hOrth2]
      exact g0.2 x.1 y.1⟩
  have hLiftConj :
      ∀ h2 : OrthogonalSubgroup BW2,
        lift2 h2 = g0 * lift1 (conjTo1 h2) * g0⁻¹ := by
    intro h2
    apply Subtype.ext
    ext z
    let split2 := orthogonalSubspaceSplitEquiv BE hSymmE W2 hNondegen2
    have hz : z = (split2.symm z).1.1 + (split2.symm z).2.1 :=
      (split2.apply_symm_apply z).symm
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    change ((lift2 h2 : OrthogonalSubgroup BE) : E ≃ₗ[K] E)
        ((split2.symm z).1.1 + (split2.symm z).2.1) =
      (g0 : E ≃ₗ[K] E) (((lift1 (conjTo1 h2) : OrthogonalSubgroup BE) : E ≃ₗ[K] E)
        ((g0 : E ≃ₗ[K] E).symm ((split2.symm z).1.1 + (split2.symm z).2.1)))
    rw [map_add, liftOrthogonalSubspace_apply_mem, liftOrthogonalSubspace_apply_perp]
    rw [map_add, map_add]
    have hMem1 :
        ((lift1 (conjTo1 h2) : OrthogonalSubgroup BE) : E ≃ₗ[K] E)
          ((g0 : E ≃ₗ[K] E).symm (split2.symm z).1.1) =
        ((conjTo1 h2).1 ⟨(g0 : E ≃ₗ[K] E).symm (split2.symm z).1.1, hBwd (split2.symm z).1⟩).1 :=
      liftOrthogonalSubspace_apply_mem BE hSymmE W1 hNondegen1 (conjTo1 h2)
        ⟨(g0 : E ≃ₗ[K] E).symm (split2.symm z).1.1, hBwd (split2.symm z).1⟩
    have hPerp1 :
        ((lift1 (conjTo1 h2) : OrthogonalSubgroup BE) : E ≃ₗ[K] E)
          ((g0 : E ≃ₗ[K] E).symm (split2.symm z).2.1) =
        (g0 : E ≃ₗ[K] E).symm (split2.symm z).2.1 :=
      liftOrthogonalSubspace_apply_perp BE hSymmE W1 hNondegen1 (conjTo1 h2)
        ⟨(g0 : E ≃ₗ[K] E).symm (split2.symm z).2.1, hPerpBwd (split2.symm z).2⟩
    rw [hMem1, hPerp1, map_add, (g0 : E ≃ₗ[K] E).apply_symm_apply]
    congr 1
    have hΨArg :
        ψW ⟨(g0 : E ≃ₗ[K] E).symm (split2.symm z).1.1, hBwd (split2.symm z).1⟩ =
          (split2.symm z).1 :=
      Subtype.ext ((g0 : E ≃ₗ[K] E).apply_symm_apply _)
    change (h2.1 (split2.symm z).1).1 =
      (g0 : E ≃ₗ[K] E)
        (ψW.symm (h2.1 (ψW ⟨(g0 : E ≃ₗ[K] E).symm (split2.symm z).1.1,
          hBwd (split2.symm z).1⟩))).1
    rw [hΨArg]
    exact ((g0 : E ≃ₗ[K] E).apply_symm_apply (h2.1 (split2.symm z).1).1).symm
  have hDetConj : ∀ h2 : OrthogonalSubgroup BW2, orthDet BW2 h2 = orthDet BW1 (conjTo1 h2) := by
    intro h2
    have hDetInv : orthDet BE g0 * orthDet BE g0⁻¹ = 1 := by
      rw [mul_comm, orthDet_inv]
    rw [← orthDet_liftOrthogonalSubspace BE hSymmE W2 hNondegen2 h2,
      ← orthDet_liftOrthogonalSubspace BE hSymmE W1 hNondegen1 (conjTo1 h2),
      hLiftConj h2, orthDet_mul, orthDet_mul, mul_comm (orthDet BE g0), mul_assoc,
      hDetInv, mul_one]
  have hImgFwd :
      ∀ {x : H}, x ∈ oDetEigenSubmodule BW1 (ρE.comp lift1) →
        ρE g0 x ∈ oDetEigenSubmodule BW2 (ρE.comp lift2) := by
    intro x hx h2
    change ρE (lift2 h2) (ρE g0 x) = orthDet BW2 h2 • ρE g0 x
    rw [hLiftConj h2, hDetConj h2]
    have hGroup : (g0 * lift1 (conjTo1 h2) * g0⁻¹) * g0 = g0 * lift1 (conjTo1 h2) := by group
    have hxAt : ρE (lift1 (conjTo1 h2)) x = orthDet BW1 (conjTo1 h2) • x := hx (conjTo1 h2)
    calc
      ρE (g0 * lift1 (conjTo1 h2) * g0⁻¹) (ρE g0 x)
          = ρE ((g0 * lift1 (conjTo1 h2) * g0⁻¹) * g0) x := by
            rw [← LinearEquiv.mul_apply, ← map_mul]
      _ = ρE g0 (ρE (lift1 (conjTo1 h2)) x) := by
            rw [hGroup, map_mul, LinearEquiv.mul_apply]
      _ = ρE g0 (orthDet BW1 (conjTo1 h2) • x) := by
            rw [hxAt]
      _ = orthDet BW1 (conjTo1 h2) • ρE g0 x := map_smul _ _ _
  constructor
  · intro hBot1
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    have hPreDet : (ρE g0).symm y ∈ oDetEigenSubmodule BW1 (ρE.comp lift1) := by
      intro h1
      let h2 : OrthogonalSubgroup BW2 :=
        ⟨ψW.symm.trans (h1.1.trans ψW), fun a b => by
          change BE ((g0 : E ≃ₗ[K] E) (h1.1 (ψW.symm a)).1)
            ((g0 : E ≃ₗ[K] E) (h1.1 (ψW.symm b)).1) = BE a.1 b.1
          have hOrth1 :
              BE (h1.1 (ψW.symm a)).1 (h1.1 (ψW.symm b)).1 = BE (ψW.symm a).1 (ψW.symm b).1 :=
            h1.2 (ψW.symm a) (ψW.symm b)
          rw [g0.2, hOrth1]
          have hInv := (g0⁻¹ : OrthogonalSubgroup BE).2 a.1 b.1
          simpa [ψW] using hInv⟩
      have hConjId : conjTo1 h2 = h1 := by
        apply Subtype.ext
        apply LinearEquiv.ext
        intro w
        apply Subtype.ext
        dsimp [conjTo1, h2, ψW]
        simp
      have hyAt := hy h2
      change ρE (lift2 h2) y = orthDet BW2 h2 • y at hyAt
      rw [hLiftConj h2, hDetConj h2, hConjId] at hyAt
      apply (ρE g0).injective
      rw [map_smul, (ρE g0).apply_symm_apply]
      change (ρE g0 * ρE (lift1 h1) * (ρE g0).symm) y = _
      have hInvEq : (ρE g0).symm = ρE g0⁻¹ := by
        ext z; change (ρE g0).symm z = ρE g0⁻¹ z
        apply (ρE g0).injective
        rw [(ρE g0).apply_symm_apply, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [hInvEq, ← map_mul, ← map_mul]
      exact hyAt
    have hPreZero : (ρE g0).symm y = 0 := by
      have hMem : (ρE g0).symm y ∈ (⊥ : Submodule K H) := hBot1 ▸ hPreDet
      exact (Submodule.mem_bot K).mp hMem
    have hAp := congrArg (ρE g0) hPreZero
    simpa using hAp
  · intro hBot2
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hImgMem : ρE g0 x ∈ (⊥ : Submodule K H) := hBot2 ▸ hImgFwd hx
    exact (ρE g0).injective (((Submodule.mem_bot K).mp hImgMem).trans (map_zero (ρE g0)).symm)

/-- **Ambient Witt + Göttsche Transfer Theorem (`hodge_conjecture_227` §4 Mechanism)**:
Over any algebraically closed characteristic-zero field `K`, let `(E, BE)` be a finite-dimensional
nondegenerate symmetric bilinear space (e.g. `v^⊥ ⊗ K` of dimension `23`), let `Vsurf ≤ E` be a
nondegenerate subspace (e.g. `H^2(S, K)` of dimension `22`), and let `T ≤ E` be **any**
nondegenerate subspace of dimension `r` with `1 ≤ r ≤ Module.finrank K Vsurf` (including
`r = Module.finrank K Vsurf = 22` with `T ⊈ Vsurf`). If `(H, ρE)` is an `O(E, BE)`-representation
whose `O(Vsurf)`-restriction is `O(Vsurf)`-equivariantly isomorphic to a finite direct sum of
mixed-weight `(Vsurf × U a)` Göttsche block modules `G a` satisfying
`∑ f, maxStaircaseParts ((G a).weights f) < r`, then the `O(T, BE|_T)`-determinant eigenspace of `H`
vanishes (`= ⊥`) and `gmotFixedSubmodule = soFixedSubmodule` for every `SO(T) ≤ Gmot ≤ O(T)`. -/
theorem ambient_witt_surface_gottsche_iso_detEigen_eq_bot [IsAlgClosed K]
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (BE : LinearMap.BilinForm K E) (hSymmE : BE.IsSymm) (hNondegenE : BE.Nondegenerate)
    (Vsurf T : Submodule K E)
    (hNondegenSurf : (bilinRestrict BE Vsurf).Nondegenerate)
    (hNondegenT : (bilinRestrict BE T).Nondegenerate)
    {r : ℕ} (hr : 1 ≤ r) (hrLe : r ≤ Module.finrank K Vsurf)
    (hRankT : Module.finrank K T = r)
    {α : Type*} [Fintype α]
    {m : ℕ} (M : α → ℕ) (U : α → Type*)
    [∀ a, AddCommGroup (U a)] [∀ a, Module K (U a)]
    (G : ∀ a : α, MixedGottscheBlockSummand m (M a))
    (hCapLt : ∀ a : α, (∑ f : Fin m, maxStaircaseParts ((G a).weights f)) < r)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρE : OrthogonalSubgroup BE →* (H ≃ₗ[K] H))
    (iso : (∀ a : α,
      blockSymmetricSubmodule (K := K) (V := Vsurf × U a) (G a).blockOf) ≃ₗ[K] H)
    (hIsoEquiv : ∀ (g : OrthogonalSubgroup (bilinRestrict BE Vsurf)) x,
      iso (piOrthAction (bilinRestrict BE Vsurf)
        (fun a => gottscheBlockSymmetricOrthAction (bilinRestrict BE Vsurf) (U a) (G a).blockOf)
        g x) =
      ρE (liftOrthogonalSubspace BE hSymmE Vsurf hNondegenSurf g) (iso x)) :
    let BT := bilinRestrict BE T
    let ρT := ρE.comp (liftOrthogonalSubspace BE hSymmE T hNondegenT)
    oDetEigenSubmodule BT ρT = ⊥ ∧
      ∀ (Gmot : Subgroup (T ≃ₗ[K] T)),
        SpecialOrthogonalSubgroup BT ≤ Gmot →
        ∀ (hUpper : Gmot ≤ OrthogonalSubgroup BT),
          gmotFixedSubmodule BT Gmot hUpper ρT = soFixedSubmodule BT ρT := by
  let Bsurf := bilinRestrict BE Vsurf
  have hSymmSurf : Bsurf.IsSymm := bilinRestrict_isSymm hSymmE Vsurf
  obtain ⟨W1sub, hRankW1sub, hNondegenW1sub⟩ :=
    exists_nondegenerate_subspace_of_le_finrank Bsurf hSymmSurf hNondegenSurf hrLe
  let bW1sub : Module.Basis (Fin r) K W1sub := Module.finBasisOfFinrankEq K W1sub hRankW1sub
  have : Nontrivial W1sub :=
    ⟨⟨0, bW1sub ⟨0, by omega⟩, (bW1sub.ne_zero ⟨0, by omega⟩).symm⟩⟩
  let bT : Module.Basis (Fin r) K T := Module.finBasisOfFinrankEq K T hRankT
  have : Nontrivial T :=
    ⟨⟨0, bT ⟨0, by omega⟩, (bT.ne_zero ⟨0, by omega⟩).symm⟩⟩
  have hCapW1 : ∀ a : α,
      (∑ f : Fin m, maxStaircaseParts ((G a).weights f)) < Module.finrank K W1sub := by
    intro a; rw [hRankW1sub]; exact hCapLt a
  let liftSurf := liftOrthogonalSubspace BE hSymmE Vsurf hNondegenSurf
  have hW1subBot :
      oDetEigenSubmodule (bilinRestrict Bsurf W1sub)
        ((ρE.comp liftSurf).comp (liftOrthogonalSubspace Bsurf hSymmSurf W1sub hNondegenW1sub)) = ⊥ :=
    (subspace_of_surface_gottsche_iso_detEigen_eq_bot
      Bsurf hSymmSurf W1sub hNondegenW1sub M U G hCapW1
      (ρE.comp liftSurf) iso hIsoEquiv).1
  -- Embed `W1sub ≤ Vsurf` as a submodule `W1E ≤ E`
  let W1E : Submodule K E := Submodule.map Vsurf.subtype W1sub
  let eW1 : W1sub ≃ₗ[K] W1E := Submodule.equivMapOfInjective Vsurf.subtype Subtype.val_injective W1sub
  have hRankW1E : Module.finrank K W1E = r :=
    (LinearEquiv.finrank_eq eW1).symm.trans hRankW1sub
  have hNondegenW1E : (bilinRestrict BE W1E).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hZeroSub : eW1.symm x = 0 := by
      apply hNondegenW1sub.1 (eW1.symm x)
      intro y
      have hAt := LinearMap.congr_fun hx (eW1 y)
      have hValX : (eW1 (eW1.symm x)).1 = x.1 := congrArg Subtype.val (eW1.apply_symm_apply x)
      change BE ((eW1.symm x).1.1) (y.1.1) = 0
      have hxEq : ((eW1.symm x).1.1) = x.1 := by
        rw [← hValX]; rfl
      have hyEq : (y.1.1) = (eW1 y).1 := rfl
      rw [hxEq, hyEq]
      exact hAt
    have hAp := congrArg eW1 hZeroSub
    simpa using hAp
  -- Compare `liftOrthogonalSubspace BE W1E` with `liftSurf ∘ liftOrthogonalSubspace Bsurf W1sub`
  let isoOrthW1 : OrthogonalSubgroup (bilinRestrict BE W1E) →*
      OrthogonalSubgroup (bilinRestrict Bsurf W1sub) :=
    { toFun := fun h =>
        ⟨eW1.trans (h.1.trans eW1.symm), fun x y => by
          have hVal : ∀ z : W1E, ((eW1.symm z).1.1) = z.1 := fun z => by
            have hAp := congrArg Subtype.val (eW1.apply_symm_apply z)
            exact hAp
          change BE ((eW1.symm (h.1 (eW1 x))).1.1) ((eW1.symm (h.1 (eW1 y))).1.1) =
            BE x.1.1 y.1.1
          rw [hVal, hVal]
          exact h.2 (eW1 x) (eW1 y)⟩
      map_one' := by apply Subtype.ext; ext x; simp
      map_mul' := fun g h => by apply Subtype.ext; ext x; simp }
  have hLiftFactor :
      ∀ h : OrthogonalSubgroup (bilinRestrict BE W1E),
        liftOrthogonalSubspace BE hSymmE W1E hNondegenW1E h =
          liftSurf (liftOrthogonalSubspace Bsurf hSymmSurf W1sub hNondegenW1sub (isoOrthW1 h)) := by
    intro h
    apply Subtype.ext
    ext z
    let splitSurf := orthogonalSubspaceSplitEquiv BE hSymmE Vsurf hNondegenSurf
    let splitSub := orthogonalSubspaceSplitEquiv Bsurf hSymmSurf W1sub hNondegenW1sub
    have hz1 : z = (splitSurf.symm z).1.1 + (splitSurf.symm z).2.1 :=
      (splitSurf.apply_symm_apply z).symm
    let vS : Vsurf := (splitSurf.symm z).1
    let uE : orthPerp BE Vsurf := (splitSurf.symm z).2
    have hvS : vS.1 = (splitSub.symm vS).1.1.1 + (splitSub.symm vS).2.1.1 := by
      have hSubEq : vS = (splitSub.symm vS).1.1 + (splitSub.symm vS).2.1 :=
        (splitSub.apply_symm_apply vS).symm
      exact congrArg Subtype.val hSubEq
    have hzDecomp : z = (splitSub.symm vS).1.1.1 + ((splitSub.symm vS).2.1.1 + uE.1) := by
      rw [hz1]; change vS.1 + uE.1 = _; rw [hvS]; abel
    have hMemW1E : (splitSub.symm vS).1.1.1 ∈ W1E :=
      ⟨(splitSub.symm vS).1.1, (splitSub.symm vS).1.2, rfl⟩
    have hMemPerpW1E : (splitSub.symm vS).2.1.1 + uE.1 ∈ orthPerp BE W1E := by
      intro t
      rcases t with ⟨y, ⟨w, hw, hyEq⟩⟩
      change BE ((splitSub.symm vS).2.1.1 + uE.1) y = 0
      rw [← hyEq]
      change BE ((splitSub.symm vS).2.1.1 + uE.1) w.1 = 0
      rw [map_add, LinearMap.add_apply]
      have h1 : BE (splitSub.symm vS).2.1.1 w.1 = 0 :=
        (splitSub.symm vS).2.2 ⟨w, hw⟩
      have h2 : BE uE.1 w.1 = 0 := uE.2 w
      rw [h1, h2, add_zero]
    rw [hzDecomp]
    change ((liftOrthogonalSubspace BE hSymmE W1E hNondegenW1E h : OrthogonalSubgroup BE) :
        E ≃ₗ[K] E) ((splitSub.symm vS).1.1.1 + ((splitSub.symm vS).2.1.1 + uE.1)) =
      ((liftSurf (liftOrthogonalSubspace Bsurf hSymmSurf W1sub hNondegenW1sub (isoOrthW1 h)) :
        OrthogonalSubgroup BE) : E ≃ₗ[K] E)
        ((splitSub.symm vS).1.1.1 + ((splitSub.symm vS).2.1.1 + uE.1))
    rw [map_add,
      liftOrthogonalSubspace_apply_mem BE hSymmE W1E hNondegenW1E h ⟨_, hMemW1E⟩,
      liftOrthogonalSubspace_apply_perp BE hSymmE W1E hNondegenW1E h ⟨_, hMemPerpW1E⟩]
    have hAddAssoc :
        (splitSub.symm vS).1.1.1 + ((splitSub.symm vS).2.1.1 + uE.1) = vS.1 + uE.1 := by
      rw [hvS]; abel
    rw [hAddAssoc, map_add,
      liftOrthogonalSubspace_apply_mem BE hSymmE Vsurf hNondegenSurf _ vS,
      liftOrthogonalSubspace_apply_perp BE hSymmE Vsurf hNondegenSurf _ uE]
    have hvSObj : vS = (splitSub.symm vS).1.1 + (splitSub.symm vS).2.1 :=
      (splitSub.apply_symm_apply vS).symm
    conv_rhs =>
      arg 1
      rw [hvSObj, map_add,
        liftOrthogonalSubspace_apply_mem Bsurf hSymmSurf W1sub hNondegenW1sub _ (splitSub.symm vS).1,
        liftOrthogonalSubspace_apply_perp Bsurf hSymmSurf W1sub hNondegenW1sub _ (splitSub.symm vS).2]
    change (h.1 ⟨(splitSub.symm vS).1.1.1, hMemW1E⟩).1 + ((splitSub.symm vS).2.1.1 + uE.1) =
      (((isoOrthW1 h).1 (splitSub.symm vS).1).1.1 + (splitSub.symm vS).2.1.1) + uE.1
    have hTermEq :
        (((isoOrthW1 h).1 (splitSub.symm vS).1).1.1) =
          (h.1 ⟨(splitSub.symm vS).1.1.1, hMemW1E⟩).1 := by
      dsimp [isoOrthW1]
      have hSubArg : eW1 (splitSub.symm vS).1 = ⟨(splitSub.symm vS).1.1.1, hMemW1E⟩ :=
        Subtype.ext rfl
      rw [hSubArg]
      exact congrArg Subtype.val (eW1.apply_symm_apply _)
    rw [hTermEq]
    abel
  have hW1EBot :
      oDetEigenSubmodule (bilinRestrict BE W1E)
        (ρE.comp (liftOrthogonalSubspace BE hSymmE W1E hNondegenW1E)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hxSub :
        x ∈ oDetEigenSubmodule (bilinRestrict Bsurf W1sub)
          ((ρE.comp liftSurf).comp
            (liftOrthogonalSubspace Bsurf hSymmSurf W1sub hNondegenW1sub)) := by
      intro hSub
      let hE : OrthogonalSubgroup (bilinRestrict BE W1E) :=
        ⟨eW1.symm.trans (hSub.1.trans eW1), fun a b => by
          have ha : (eW1 (hSub.1 (eW1.symm a))).1 = (hSub.1 (eW1.symm a)).1.1 := rfl
          have hb : (eW1 (hSub.1 (eW1.symm b))).1 = (hSub.1 (eW1.symm b)).1.1 := rfl
          change BE (eW1 (hSub.1 (eW1.symm a))).1 (eW1 (hSub.1 (eW1.symm b))).1 = BE a.1 b.1
          rw [ha, hb]
          have hOrth := hSub.2 (eW1.symm a) (eW1.symm b)
          change BE (hSub.1 (eW1.symm a)).1.1 (hSub.1 (eW1.symm b)).1.1 =
            BE (eW1.symm a).1.1 (eW1.symm b).1.1 at hOrth
          have ha0 : (eW1.symm a).1.1 = a.1 := congrArg Subtype.val (eW1.apply_symm_apply a)
          have hb0 : (eW1.symm b).1.1 = b.1 := congrArg Subtype.val (eW1.apply_symm_apply b)
          rwa [ha0, hb0] at hOrth⟩
      have hIsoId : isoOrthW1 hE = hSub := by
        apply Subtype.ext; ext w; simp [isoOrthW1, hE]
      have hxAt := hx hE
      change ρE (liftOrthogonalSubspace BE hSymmE W1E hNondegenW1E hE) x =
        orthDet (bilinRestrict BE W1E) hE • x at hxAt
      have hDetEq :
          orthDet (bilinRestrict BE W1E) hE = orthDet (bilinRestrict Bsurf W1sub) hSub := by
        rw [← orthDet_liftOrthogonalSubspace BE hSymmE W1E hNondegenW1E hE,
          hLiftFactor hE, hIsoId,
          orthDet_liftOrthogonalSubspace BE hSymmE Vsurf hNondegenSurf,
          orthDet_liftOrthogonalSubspace Bsurf hSymmSurf W1sub hNondegenW1sub]
      rw [hLiftFactor hE, hIsoId, hDetEq] at hxAt
      exact hxAt
    have hMem : x ∈ (⊥ : Submodule K H) := hW1subBot ▸ hxSub
    exact (Submodule.mem_bot K).mp hMem
  obtain ⟨g0, hg0Fwd, hg0Bwd, _⟩ :=
    exists_ambient_orthogonal_mapping_subspace BE hSymmE hNondegenE
      W1E T hRankW1E hRankT hNondegenW1E hNondegenT
  have hTBot :
      oDetEigenSubmodule (bilinRestrict BE T)
        (ρE.comp (liftOrthogonalSubspace BE hSymmE T hNondegenT)) = ⊥ :=
    (ambient_orthogonal_conjugation_detEigen_eq_bot_iff
      BE hSymmE W1E T hNondegenW1E hNondegenT g0 hg0Fwd hg0Bwd ρE).mp hW1EBot
  refine ⟨hTBot, ?_⟩
  let BT := bilinRestrict BE T
  let ρT := ρE.comp (liftOrthogonalSubspace BE hSymmE T hNondegenT)
  intro Gmot hLower hUpper
  obtain ⟨_, hSup⟩ :=
    canonical_orthogonal_parity_decomposition BT (bilinRestrict_isSymm hSymmE T) hNondegenT ρT
  rw [hTBot, sup_bot_eq] at hSup
  obtain ⟨hOLe, hGmotLe⟩ := oFixed_le_gmotFixed_and_gmotFixed_le_soFixed BT Gmot hLower hUpper ρT
  rw [hSup] at hOLe
  exact le_antisymm hGmotLe hOLe

end OrthogonalSubspaceLiftAndAmbientWittTransitivity

section ConcreteParameterSeparations

/-- Arithmetic parameter ranges at `r = 21` where `PartitionCapacityDeterminantFree n m 21` holds
while `FreePolynomialDeterminantFree n m 21` fails:
- `m = 2`: `n ∈ [61, 65]` (`ceilDiv 21 2 = 11`, `triangularNum 11 = 66` vs `n ≤ 60`),
- `m = 4`: `n ∈ [17, 20]` (`ceilDiv 21 4 = 6`, `triangularNum 6 = 21` vs `n ≤ 16`),
- `m = 5`: `n ∈ [11, 14]` (`ceilDiv 21 5 = 5`, `triangularNum 5 = 15` vs `n ≤ 10`),
- `m = 10`: `n ∈ [4, 5]` (`ceilDiv 21 10 = 3`, `triangularNum 3 = 6` vs `n ≤ 3`). -/
theorem concrete_partitionCapacity_r21_improvements :
    (∀ n ∈ Finset.Icc 61 65,
      PartitionCapacityDeterminantFree n 2 21 ∧ ¬ FreePolynomialDeterminantFree n 2 21) ∧
    (∀ n ∈ Finset.Icc 17 20,
      PartitionCapacityDeterminantFree n 4 21 ∧ ¬ FreePolynomialDeterminantFree n 4 21) ∧
    (∀ n ∈ Finset.Icc 11 14,
      PartitionCapacityDeterminantFree n 5 21 ∧ ¬ FreePolynomialDeterminantFree n 5 21) ∧
    (∀ n ∈ Finset.Icc 4 5,
      PartitionCapacityDeterminantFree n 10 21 ∧ ¬ FreePolynomialDeterminantFree n 10 21) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega

/-- Arithmetic evaluations of `maxStaircaseParts` and heterogeneous capacity sums:
- `maxStaircaseParts 152 + maxStaircaseParts 14 = 16 + 4 = 20 < 21`,
- `maxStaircaseParts 170 + maxStaircaseParts 14 = 17 + 4 = 21 < 22`,
- `maxStaircaseParts 135 + maxStaircaseParts 14 + maxStaircaseParts 2 = 15 + 4 + 1 = 20 < 22`. -/
theorem concrete_mixedDimension_gottsche_improvements :
    maxStaircaseParts 152 = 16 ∧
    maxStaircaseParts 14 = 4 ∧
    maxStaircaseParts 152 + maxStaircaseParts 14 < 21 ∧
    maxStaircaseParts 170 = 17 ∧
    maxStaircaseParts 170 + maxStaircaseParts 14 < 22 ∧
    maxStaircaseParts 135 = 15 ∧
    maxStaircaseParts 2 = 1 ∧
    maxStaircaseParts 135 + maxStaircaseParts 14 + maxStaircaseParts 2 < 22 := by
  have hChar : ∀ {k n : ℕ}, triangularNum k ≤ n → n < triangularNum (k + 1) →
      maxStaircaseParts n = k := by
    intro k n hLe hLt
    apply le_antisymm
    · by_contra hGt
      push Not at hGt
      have hSuccLe : k + 1 ≤ maxStaircaseParts n := hGt
      have hTriLe := (triangularNum_le_iff_le_maxStaircaseParts (k + 1) n).mpr hSuccLe
      omega
    · exact (triangularNum_le_iff_le_maxStaircaseParts k n).mp hLe
  have h152 : maxStaircaseParts 152 = 16 := hChar (by decide) (by decide)
  have h14 : maxStaircaseParts 14 = 4 := hChar (by decide) (by decide)
  have h170 : maxStaircaseParts 170 = 17 := hChar (by decide) (by decide)
  have h135 : maxStaircaseParts 135 = 15 := hChar (by decide) (by decide)
  have h2 : maxStaircaseParts 2 = 1 := hChar (by decide) (by decide)
  refine ⟨h152, h14, by omega, h170, by omega, h135, h2, by omega⟩

end ConcreteParameterSeparations

end TruthMines.HodgeConjecture
