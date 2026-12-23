/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TruthMines.Core.NumberTheory.Arith.Local.Adic
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.FiniteQuotient

/-!
# Topology

Canonical module topology and scalar congruence neighbourhoods of finite-free orders.
-/

@[expose] public noncomputable section

set_option autoImplicit false

section FiniteFreeOrderTopology

/-! Canonical module topology and genuine scalar congruence ideals
for arbitrary finite-free, possibly noncommutative orders. -/


open scoped TensorProduct BigOperators
open Algebra Module
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Reduction of a finite-free order by scalar coefficients, prior
to identifying its kernel with the actual scalar congruence ideal. -/
def scalarOrderReduction (I : Ideal R) : A →ₐ[R] (R ⧸ I) ⊗[R] A :=
  Algebra.TensorProduct.includeRight

def scalarOrderCongruenceIdeal (I : Ideal R) : Ideal A :=
  RingHom.ker (scalarOrderReduction (A := A) I).toRingHom

instance (I : Ideal R) : (scalarOrderCongruenceIdeal (A := A) I).IsTwoSided :=
  inferInstanceAs ((RingHom.ker (scalarOrderReduction (A := A) I).toRingHom).IsTwoSided)

variable {ι : Type*} (b : Basis ι R A)
include b

theorem scalarOrderCongruenceIdeal_mem_iff (I : Ideal R) (x : A) :
    x ∈ scalarOrderCongruenceIdeal I ↔ ∀ i, b.repr x i ∈ I := by
  let T := R ⧸ I
  let c := b.baseChange T
  have hr (i : ι) : c.repr ((1 : T) ⊗ₜ[R] x) i = Ideal.Quotient.mk I (b.repr x i) := by
    rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    rfl
  change ((1 : T) ⊗ₜ[R] x) = 0 ↔ _
  constructor
  · intro h i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hr, h, map_zero, Finsupp.zero_apply]
  · intro h
    apply c.repr.injective
    ext i
    rw [hr, map_zero, Finsupp.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact h i

theorem scalarOrderCongruenceIdeal_mono {I J : Ideal R} (h : I ≤ J) :
    scalarOrderCongruenceIdeal (A := A) I ≤ scalarOrderCongruenceIdeal J := by
  intro x hx
  rw [scalarOrderCongruenceIdeal_mem_iff b] at hx ⊢
  exact fun i => h (hx i)

theorem finite_scalarOrderCongruenceQuotient [Finite ι] (I : Ideal R) [Finite (R ⧸ I)] :
    Finite (A ⧸ scalarOrderCongruenceIdeal (A := A) I) := by
  let T := R ⧸ I
  let : Module.Finite T (T ⊗[R] A) := Module.Finite.of_basis (b.baseChange T)
  let : Finite (T ⊗[R] A) := Module.finite_of_finite T
  exact Finite.of_injective _ (RingHom.kerLift_injective (scalarOrderReduction (A := A) I).toRingHom)

theorem scalarOrderCongruenceIdeal_separates (I : Ideal R) [IsHausdorff I R] (x y : A)
    (h : ∀ m : ℕ, Ideal.Quotient.mk (scalarOrderCongruenceIdeal (A := A) (I^(m+1))) x =
      Ideal.Quotient.mk (scalarOrderCongruenceIdeal (A := A) (I^(m+1))) y) :
    x = y := by
  apply b.repr.injective
  ext i
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  apply Ideal.pow_le_pow_right (Nat.le_succ m)
  have hm : x-y ∈ scalarOrderCongruenceIdeal (I^(m+1)) := Ideal.Quotient.eq.mp (h m)
  have hh := (scalarOrderCongruenceIdeal_mem_iff b _ _).mp hm i
  simpa only [map_sub, Finsupp.sub_apply] using hh

variable [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace A] [IsModuleTopology R A]

private def orderBasisHomeomorph [Fintype ι] : A ≃ₜ (ι → R) := by
  let : ContinuousAdd A := IsModuleTopology.toContinuousAdd R A
  exact
    { __ := b.equivFun.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }

theorem finiteFreeOrder_compact [Fintype ι] [CompactSpace R] : CompactSpace A := by
  refine ⟨?_⟩
  have he : ((orderBasisHomeomorph b).symm '' (Set.univ : Set (ι → R))) = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ]
    exact (orderBasisHomeomorph b).symm.surjective
  rw [← he]
  exact isCompact_univ.image (orderBasisHomeomorph b).continuous_invFun

theorem finiteFreeOrder_t2 [Fintype ι] [T2Space R] : T2Space A :=
  (orderBasisHomeomorph b).isEmbedding.t2Space

theorem compactFiniteFreeOrderUnits [Fintype ι] [CompactSpace R] [T2Space R] : CompactSpace Aˣ := by
  let : CompactSpace A := finiteFreeOrder_compact b
  let : T2Space A := finiteFreeOrder_t2 b
  let : Module.Finite R A := Module.Finite.of_basis b
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing R A
  have h := Submonoid.units_isCompact (S := (⊤ : Submonoid A))
    (show IsCompact (Set.univ : Set A) from isCompact_univ)
  have he : (((⊤ : Submonoid A).units : Subgroup Aˣ) : Set Aˣ) = Set.univ := by
    ext x
    change x ∈ (⊤ : Submonoid A).units ↔ x ∈ Set.univ
    simp
  exact ⟨by simpa only [he] using h⟩

/-- The two-sided scalar ideal is open whenever the base ideal is open. -/
theorem scalarOrderCongruenceIdeal_isOpen [Finite ι] (I : Ideal R) (hI : IsOpen (I : Set R)) :
    IsOpen (scalarOrderCongruenceIdeal (A := A) I : Set A) := by
  have he : (scalarOrderCongruenceIdeal (A := A) I : Set A) =
      ⋂ i : ι, (b.coord i) ⁻¹' (I : Set R) := by
    ext x
    change x ∈ scalarOrderCongruenceIdeal I ↔ _
    rw [scalarOrderCongruenceIdeal_mem_iff b, Set.mem_iInter]
    rfl
  rw [he]
  let : ContinuousAdd A := IsModuleTopology.toContinuousAdd R A
  exact isOpen_iInter_of_finite fun i =>
    hI.preimage (IsModuleTopology.continuous_of_linearMap (b.coord i))

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end FiniteFreeOrderTopology

section GeneralTensorOrderTopology

/-! Real relative order topology from a finite scalar basis, and
cofinality of scalar depth in all finite two-sided order quotients. -/


open scoped TensorProduct BigOperators
open Algebra Module IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R M S : Type*} [CommRing R] [Ring M] [Algebra R M] [CommRing S] [Algebra R S]
variable {κ : Type*} [Fintype κ] (b : Basis κ R S)
variable (J : Ideal M) [J.IsTwoSided]

/-- The exact two-sided quotient reduces every scalar normal-basis
coordinate by the same base order quotient, even for noncommutative orders. -/
theorem orderTensorReduction_coordinates (z : M ⊗[R] S) (i : κ) :
    tensorRightCoords b (orderTensorReduction (R := R) (S := S) J z) i =
      orderQuotientHom (R := R) J (tensorRightCoords b z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul x s =>
    change tensorRightCoords b (orderQuotientHom (R := R) J x ⊗ₜ s) i =
      orderQuotientHom (R := R) J (tensorRightCoords b (x ⊗ₜ s) i)
    rw [tensorRightCoords_tmul, tensorRightCoords_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem orderTensorReduction_ker_iff (z : M ⊗[R] S) :
    orderTensorReduction (R := R) (S := S) J z = 0 ↔ ∀ i, tensorRightCoords b z i ∈ J := by
  constructor
  · intro h i
    have hh := orderTensorReduction_coordinates b J z i
    rw [h, map_zero, Pi.zero_apply] at hh
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh.symm
  · intro h
    apply (tensorRightCoords b).injective
    ext i
    rw [orderTensorReduction_coordinates, map_zero, Pi.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i)

variable [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace M] [IsModuleTopology R M]
  [TopologicalSpace (M ⊗[R] S)] [IsModuleTopology R (M ⊗[R] S)]

include b in
omit [IsTopologicalRing R] in
theorem orderTensorReduction_open_ker (hJ : IsOpen (J : Set M)) :
    IsOpen (RingHom.ker (orderTensorReduction (R := R) (S := S) J).toRingHom :
      Set (M ⊗[R] S)) := by
  let : ContinuousAdd M := IsModuleTopology.toContinuousAdd R M
  let : ContinuousAdd (M ⊗[R] S) := IsModuleTopology.toContinuousAdd R (M ⊗[R] S)
  let f (i : κ) : (M ⊗[R] S) →ₗ[R] M :=
    (LinearMap.proj i : (κ → M) →ₗ[R] M).comp (tensorRightCoords b).toLinearMap
  have he : (RingHom.ker (orderTensorReduction (R := R) (S := S) J).toRingHom :
      Set (M ⊗[R] S)) = ⋂ i, f i ⁻¹' (J : Set M) := by
    ext z
    change orderTensorReduction (R := R) (S := S) J z = 0 ↔ _
    rw [orderTensorReduction_ker_iff b J z, Set.mem_iInter]
    rfl
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    hJ.preimage (IsModuleTopology.continuous_of_linearMap (f i))

private theorem continuous_ringHom_open_ker {W T : Type*} [Ring W] [Ring T]
    [TopologicalSpace W] [ContinuousSub W] [TopologicalSpace T]
    (f : W →+* T) (h : IsOpen (RingHom.ker f : Set W)) : Continuous f := by
  rw [continuous_def]
  intro s _
  have he : f ⁻¹' s = ⋃ y : f ⁻¹' s, (fun x : W => x - y.val) ⁻¹' (RingHom.ker f : Set W) := by
    ext x
    constructor
    · intro hx
      refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
      change f (x-x) = 0
      rw [sub_self,map_zero]
    · intro hx
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hx
      have hh : f (x - y.val) = 0 := hy
      rw [map_sub, sub_eq_zero] at hh
      change f x ∈ s
      rw [hh]
      exact y.property
  rw [he]
  exact isOpen_iUnion fun _ => h.preimage (continuous_id.sub continuous_const)

omit [TopologicalSpace (M ⊗[R] S)] [IsModuleTopology R (M ⊗[R] S)] in
theorem baseOrderUnitReduction_continuous [Module.Finite R M] [TopologicalSpace (M ⧸ J)]
    (hJ : IsOpen (J : Set M)) : Continuous (baseOrderUnitReduction (R := R) J) := by
  let : IsTopologicalRing M := IsModuleTopology.isTopologicalRing R M
  let f := (orderQuotientHom (R := R) J).toRingHom
  have he : RingHom.ker f = J := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  exact Continuous.units_map f.toMonoidHom (continuous_ringHom_open_ker f (he.symm ▸ hJ))

include b in
theorem orderTensorReduction_continuous [Module.Finite R M] [TopologicalSpace ((M ⧸ J) ⊗[R] S)]
    (hJ : IsOpen (J : Set M)) : Continuous (orderTensorReduction (R := R) (S := S) J) := by
  let : Module.Finite R S := Module.Finite.of_basis b
  let : IsTopologicalRing (M ⊗[R] S) := IsModuleTopology.isTopologicalRing R _
  exact continuous_ringHom_open_ker _ (orderTensorReduction_open_ker b J hJ)

omit [IsTopologicalRing R] [TopologicalSpace M] [IsModuleTopology R M] in
/-- Arithmetic coefficient actions on the actual compact order
are continuous for its canonical module topology. -/
theorem tensorRightAut_continuous (σ : S ≃ₐ[R] S) :
    Continuous (tensorRightAut (A := M) σ) := by
  let : ContinuousAdd (M ⊗[R] S) := IsModuleTopology.toContinuousAdd R (M ⊗[R] S)
  exact IsModuleTopology.continuous_of_linearMap (tensorRightAut (A := M) σ).toLinearMap

section Cofinality

omit [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace M] [IsModuleTopology R M] in
/-- Every finite-index two-sided ideal of a finite free order
contains one true scalar congruence ideal. -/
theorem exists_scalarOrderCongruenceIdeal_le_finiteIndex [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)] [Finite (M ⧸ J)]
    {ι : Type*} [Fintype ι] (c : Basis ι R M) :
    ∃ m : ℕ, 0 < m ∧ scalarOrderCongruenceIdeal (A := M) (maximalIdeal R ^ m) ≤ J := by
  obtain ⟨m,hm,hI⟩ := exists_positive_pow_scalar_ker (R := R) (A := M ⧸ J)
  refine ⟨m,hm,fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  have hx' := (scalarOrderCongruenceIdeal_mem_iff c _ x).mp hx
  change orderQuotientHom (R := R) J x = 0
  rw [← c.sum_repr x, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, Algebra.smul_def]
  have ht : (algebraMap R (M ⧸ J)) (c.repr x i) = 0 := hI (hx' i)
  rw [ht, zero_mul]

end Cofinality
end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end GeneralTensorOrderTopology

section CompactOrderLimitInputs

/-! The genuine right-oriented relative unit quotient and
all factor maps used in the compact order norm. -/


open scoped TensorProduct
open Algebra Module IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {R M S : Type*} [CommRing R] [Ring M] [Algebra R M] [CommRing S] [Algebra R S]
variable {I J : Ideal M} [I.IsTwoSided] [J.IsTwoSided]

/-- Unit reduction on the relative order with the coefficient
factor on the right, the convention of the finite order norm. -/
def rightOrderUnitReduction (I : Ideal M) [I.IsTwoSided] : (M ⊗[R] S)ˣ →* ((M ⧸ I) ⊗[R] S)ˣ :=
  Units.map (orderTensorReduction (R := R) (S := S) I).toRingHom.toMonoidHom

theorem baseOrderUnitReduction_factor (h : I ≤ J) (u : Mˣ) :
    baseOrderUnitFactor (R := R) h (baseOrderUnitReduction (R := R) I u) =
      baseOrderUnitReduction (R := R) J u :=
  Units.ext rfl

theorem rightOrderUnitReduction_factor (h : I ≤ J) (u : (M ⊗[R] S)ˣ) :
    relativeOrderUnitFactor h (rightOrderUnitReduction I u) = rightOrderUnitReduction J u := by
  apply Units.ext
  change orderTensorFactor h (orderTensorReduction I u.val) = orderTensorReduction J u.val
  generalize u.val = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rightOrderUnitReduction_frob (I : Ideal M) [I.IsTwoSided]
    (σ : S ≃ₐ[R] S) (u : (M ⊗[R] S)ˣ) :
    rightOrderUnitReduction I (orderUnitFrob σ u) = orderUnitFrob σ (rightOrderUnitReduction I u) := by
  apply Units.ext
  change orderTensorReduction I (tensorRightAut σ u.val) =
    tensorRightAut σ (orderTensorReduction I u.val)
  generalize u.val = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rightOrderUnitReduction_flip (I : Ideal M) [I.IsTwoSided] (u : (S ⊗[R] M)ˣ) :
    rightOrderUnitReduction I
        (Units.mapEquiv (Algebra.TensorProduct.comm R S M).toRingEquiv.toMulEquiv u) =
      relativeOrderUnitReduction I u := by
  apply Units.ext
  change orderTensorReduction I (Algebra.TensorProduct.comm R S M u.val) =
    Algebra.TensorProduct.comm R S (M ⧸ I) (relativeOrderRingReduction I u.val)
  generalize u.val = z
  induction z using TensorProduct.inductionOn with
  | tmul s x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rightOrderUnitReduction_surjective [IsLocalRing R] [IsLocalRing S]
    [Module.Free R M] [Module.Finite R M] (I : Ideal M) [I.IsTwoSided] [Finite (M ⧸ I)]
    {κ : Type*} [Fintype κ] (b : Basis κ R S) :
    Function.Surjective (rightOrderUnitReduction (R := R) (S := S) I) := by
  intro y
  obtain ⟨u,hu⟩ := relativeOrderUnitReduction_surjective I b y
  exact ⟨_,(rightOrderUnitReduction_flip I u).trans hu⟩

theorem scalarOrderBaseUnits_separates (I : Ideal R) [IsHausdorff I R]
    {ι : Type*} (c : Basis ι R M) (x y : Mˣ)
    (h : ∀ m : ℕ,
      baseOrderUnitReduction (R := R) (scalarOrderCongruenceIdeal (I^(m+1))) x =
      baseOrderUnitReduction (R := R) (scalarOrderCongruenceIdeal (I^(m+1))) y) :
    x = y := by
  apply Units.ext
  exact scalarOrderCongruenceIdeal_separates c I x.val y.val (fun m => congrArg Units.val (h m))

theorem scalarOrderRelativeUnits_separates (I : Ideal R) [IsHausdorff I R]
    {ι κ : Type*} [Fintype κ] (c : Basis ι R M) (b : Basis κ R S) (x y : (M ⊗[R] S)ˣ)
    (h : ∀ m : ℕ,
      rightOrderUnitReduction (scalarOrderCongruenceIdeal (I^(m+1))) x =
      rightOrderUnitReduction (scalarOrderCongruenceIdeal (I^(m+1))) y) :
    x = y := by
  apply Units.ext
  apply (tensorRightCoords b).injective
  funext j
  apply scalarOrderCongruenceIdeal_separates c I
  intro m
  let J := scalarOrderCongruenceIdeal (A := M) (I^(m+1))
  have hm : orderTensorReduction (R := R) (S := S) J x.val =
      orderTensorReduction (R := R) (S := S) J y.val := congrArg Units.val (h m)
  have hj := congrArg (fun z => tensorRightCoords b z j) hm
  change orderQuotientHom (R := R) J (tensorRightCoords b x.val j) =
    orderQuotientHom (R := R) J (tensorRightCoords b y.val j)
  simpa only [orderTensorReduction_coordinates] using hj

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end CompactOrderLimitInputs
