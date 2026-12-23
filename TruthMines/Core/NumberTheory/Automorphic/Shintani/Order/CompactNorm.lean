/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.Norm
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.CompactLimit
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.FiniteCounting
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.Topology

/-!
# CompactNorm

Integral norm correspondence for native finite-place orders, all finite reductions, and Iwahori orders.
-/

@[expose] public noncomputable section

set_option autoImplicit false

section ActualCompactGeneralOrderNorm

/-! Integral arithmetic Shintani norms for arbitrary finite free
orders, recovered from the compatible genuine two-sided quotients. -/


open scoped TensorProduct
open Algebra IsLocalRing Module MulAction NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

set_option maxHeartbeats 1200000 in
/-- On actual completed unramified coefficient rings, compact
integral order classes are matched at every true scalar depth. -/
theorem finitePlaceCompactOrderNorm_exists
    {M : Type*} [Ring M] [Algebra (integers v.place.Completion) M]
    [Module.Free (integers v.place.Completion) M] [Module.Finite (integers v.place.Completion) M]
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let _S := integers w.place.Completion
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let d := w.relF (algebraMap K L)
    let F := orderUnitFrob (A := M) σ
    let J (m : ℕ) := scalarOrderCongruenceIdeal (A := M) (maximalIdeal R ^ (m+1))
    let c := Module.Free.chooseBasis R M
    letI (m : ℕ) : Finite (R ⧸ maximalIdeal R ^ (m+1)) := actual_finite_congruence_ring v (m+1)
    letI (m : ℕ) : Finite (M ⧸ J m) := finite_scalarOrderCongruenceQuotient c _
    ∃ N : Quotient (twistedSetoid F d) ≃ ConjClasses Mˣ,
      ∀ x m, ConjClasses.map (baseOrderUnitReduction (R := R) (J m)) (N x) =
        finitePlaceOrderNorm (A := M ⧸ J m) hw he hg
          (twistedClassMap F (orderUnitFrob σ) (rightOrderUnitReduction (J m))
            (rightOrderUnitReduction_frob (J m) σ) d x) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let U := (M ⊗[R] S)ˣ
  let c := Module.Free.chooseBasis R M
  let D := stabilizer Gal(L/K) (Place.fin w)
  let : Fintype D := Fintype.ofFinite _
  obtain ⟨b,_⟩ := exists_actual_integral_normal_basis (K := K) (L := L) (v := v) (w := w) hw he
  let : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  let : TopologicalSpace M := moduleTopology R M
  let : IsModuleTopology R M := ⟨rfl⟩
  let : TopologicalSpace (M ⊗[R] S) := moduleTopology R _
  let : IsModuleTopology R (M ⊗[R] S) := ⟨rfl⟩
  let : Module.Finite R S := Module.Finite.of_basis b
  let : Module.Finite R (M ⊗[R] S) := Module.Finite.of_basis (c.tensorProduct b)
  let : IsTopologicalRing M := IsModuleTopology.isTopologicalRing R _
  let : IsTopologicalRing (M ⊗[R] S) := IsModuleTopology.isTopologicalRing R _
  let : CompactSpace Mˣ := compactFiniteFreeOrderUnits c
  let : CompactSpace U := compactFiniteFreeOrderUnits (c.tensorProduct b)
  let J (m : ℕ) := scalarOrderCongruenceIdeal (A := M) (maximalIdeal R ^ (m+1))
  let A (m : ℕ) := (M ⧸ J m) ⊗[R] S
  let B (m : ℕ) := M ⧸ J m
  let (m : ℕ) : Finite (R ⧸ maximalIdeal R ^ (m+1)) := actual_finite_congruence_ring v (m+1)
  let (m : ℕ) : Finite (B m) := finite_scalarOrderCongruenceQuotient c _
  let (m : ℕ) : Finite (A m) := finitePlaceOrderTensorFinite (A := B m) hw he
  let (m : ℕ) : TopologicalSpace (A m) := ⊥
  let (m : ℕ) : DiscreteTopology (A m) := ⟨rfl⟩
  let (m : ℕ) : TopologicalSpace (B m) := ⊥
  let (m : ℕ) : DiscreteTopology (B m) := ⟨rfl⟩
  let (m : ℕ) : TopologicalSpace (A m)ˣ := inferInstance
  let (m : ℕ) : T2Space (A m)ˣ := inferInstance
  let (m : ℕ) : TopologicalSpace (B m)ˣ := inferInstance
  let (m : ℕ) : T2Space (B m)ˣ := inferInstance
  let σ := actualIntegerFrobHom hw ⟨g,FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let d := w.relF (algebraMap K L)
  let F : MulAut U := orderUnitFrob σ
  let Fq (m : ℕ) : MulAut (A m)ˣ := orderUnitFrob σ
  let hF := finitePlaceOrderUnitFrob_period (A := M) hw he hg
  let r (m : ℕ) := rightOrderUnitReduction (R := R) (S := S) (J m)
  let s (m : ℕ) := baseOrderUnitReduction (R := R) (J m)
  let hr (m : ℕ) := rightOrderUnitReduction_frob (J m) σ
  let N (m : ℕ) := finitePlaceOrderNorm (A := B m) hw he hg
  let p := twistCongruenceProfile F Fq r hr d
  let q := fun (x : ConjClasses Mˣ) m => ConjClasses.map (s m) x
  have hJ (m : ℕ) : IsOpen (J m : Set M) :=
    scalarOrderCongruenceIdeal_isOpen c _ (Local.isOpen_ideal (pow_ne_zero _ (IsDiscreteValuationRing.not_a_field _)))
  have hFc : Continuous F := Continuous.units_map _ (tensorRightAut_continuous (M := M) σ)
  have hrC (m : ℕ) : Continuous (r m) := Continuous.units_map _ (orderTensorReduction_continuous b _ (hJ m))
  have hsC (m : ℕ) : Continuous (s m) := baseOrderUnitReduction_continuous (R := R) (J m) (hJ m)
  have hrS (m : ℕ) : Function.Surjective (r m) := rightOrderUnitReduction_surjective (J m) b
  have hsS (m : ℕ) : Function.Surjective (s m) := baseOrderUnitReduction_surjective (R := R) (J m)
  let jle {j k : ℕ} (h : j ≤ k) : J k ≤ J j :=
    scalarOrderCongruenceIdeal_mono c (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
  let aMap {j k : ℕ} (h : j ≤ k) : (A k)ˣ →* (A j)ˣ := relativeOrderUnitFactor (jle h)
  let bMap {j k : ℕ} (h : j ≤ k) : (B k)ˣ →* (B j)ˣ := baseOrderUnitFactor (R := R) (jle h)
  let aF {j k : ℕ} (h : j ≤ k) := relativeOrderUnitFactor_frob (jle h) σ
  let aClass {j k : ℕ} (h : j ≤ k) := twistedClassMap (Fq k) (Fq j) (aMap h) (aF h) d
  let bClass {j k : ℕ} (h : j ≤ k) := ConjClasses.map (bMap h)
  have ha (j k : ℕ) (h : j ≤ k) (u : U) : aMap h (r k u) = r j u :=
    rightOrderUnitReduction_factor (jle h) u
  have hb (j k : ℕ) (h : j ≤ k) (u : Mˣ) : bMap h (s k u) = s j u :=
    baseOrderUnitReduction_factor (R := R) (jle h) u
  have hpa {j k : ℕ} (h : j ≤ k) (x : Quotient (twistedSetoid F d)) :
      aClass h (p x k) = p x j :=
    twistClassMap_factor F (Fq k) (Fq j) d (r k) (aMap h) (r j) (hr k) (aF h) (hr j) (ha j k h) x
  have hqb {j k : ℕ} (h : j ≤ k) (x : ConjClasses Mˣ) : bClass h (q x k) = q x j :=
    ordinaryClassMap_factor (s k) (bMap h) (s j) (hb j k h) x
  have hN {j k : ℕ} (h : j ≤ k) (x : Quotient (twistedSetoid (Fq k) d)) :
      N j (aClass h x) = bClass h (N k x) := finitePlaceOrderNorm_natural (jle h) hw he hg x
  have hp : Function.Injective p := twistCongruenceProfile_injective F Fq d hF
    hFc r hr hrC hrS (scalarOrderRelativeUnits_separates (maximalIdeal R) c b)
    (by intro j k h x y hxy; rw [← ha j k h x, ← ha j k h y, hxy])
  have hq : Function.Injective q := ordinaryCongruenceProfile_injective s hsC hsS
    (scalarOrderBaseUnits_separates (maximalIdeal R) c)
    (by intro j k h x y hxy; rw [← hb j k h x, ← hb j k h y, hxy])
  have hf (x : Quotient (twistedSetoid F d)) : ∃ y, ∀ m, q y m = N m (p x m) := by
    exact ordinaryCongruenceProfile_exists s hsC hsS (fun m => N m (p x m)) (by
      intro j k h y hy
      change q y k = N k (p x k) at hy
      change q y j = N j (p x j)
      rw [← hqb h y, hy, ← hN h, hpa h])
  have hg' (y : ConjClasses Mˣ) : ∃ x, ∀ m, p x m = (N m).symm (q y m) := by
    obtain ⟨x,hx⟩ := twistCongruenceProfile_exists F Fq d hF r hr hrC hrS
      (fun m => (N m).symm (q y m)) (by
        intro j k h z hz
        let x : Quotient (twistedSetoid F d) := Quotient.mk _ z
        change p x k = (N k).symm (q y k) at hz
        change p x j = (N j).symm (q y j)
        apply (N j).injective
        rw [(N j).apply_symm_apply, ← hpa h x, hN h, hz, (N k).apply_symm_apply, hqb h])
    exact ⟨x,congrFun hx⟩
  exact equivalence_of_norm_profiles p q hp hq N hf hg'

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end ActualCompactGeneralOrderNorm

section ActualCompactOrderAllFiniteReductions

/-! Reduction of the actual compact order norm to every finite
two-sided quotient, not only to scalar depth. -/


open scoped TensorProduct
open Algebra IsLocalRing Module NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
  {M : Type*} [Ring M] [Algebra (integers v.place.Completion) M]
  [Module.Free (integers v.place.Completion) M] [Module.Finite (integers v.place.Completion) M]

def finitePlaceCompactOrderNorm
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    Quotient (twistedSetoid (orderUnitFrob (A := M) σ) (w.relF (algebraMap K L))) ≃ ConjClasses Mˣ :=
  (finitePlaceCompactOrderNorm_exists (M := M) hw he hg).choose

set_option maxHeartbeats 1000000 in
/-- The integral order norm reduces to the finite norm on every genuine
two-sided quotient of finite index, regardless of its ideal shape. -/
theorem finitePlaceCompactOrderNorm_allFiniteReductions
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (J : Ideal M) [J.IsTwoSided] [Finite (M ⧸ J)] :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let F := orderUnitFrob (A := M) σ
    let d := w.relF (algebraMap K L)
    ∀ x : Quotient (twistedSetoid F d),
      ConjClasses.map (baseOrderUnitReduction (R := R) J) (finitePlaceCompactOrderNorm hw he hg x) =
        finitePlaceOrderNorm (A := M ⧸ J) hw he hg
          (twistedClassMap F (orderUnitFrob σ) (rightOrderUnitReduction J)
            (rightOrderUnitReduction_frob J σ) d x) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let F := orderUnitFrob (A := M) σ
  let d := w.relF (algebraMap K L)
  let c := Module.Free.chooseBasis R M
  let : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  let : TopologicalSpace M := moduleTopology R M
  let : IsModuleTopology R M := ⟨rfl⟩
  obtain ⟨m,hm,hJ⟩ := exists_scalarOrderCongruenceIdeal_le_finiteIndex J c
  have hs : m - 1 + 1 = m := by omega
  let I := scalarOrderCongruenceIdeal (A := M) (maximalIdeal R ^ (m-1+1))
  have hIJ : I ≤ J := by simpa only [I,hs] using hJ
  let : Finite (R ⧸ maximalIdeal R ^ (m-1+1)) := actual_finite_congruence_ring v _
  let : Finite (M ⧸ I) := finite_scalarOrderCongruenceQuotient c _
  let rI := rightOrderUnitReduction (R := R) (S := S) I
  let rJ := rightOrderUnitReduction (R := R) (S := S) J
  let FI := orderUnitFrob (A := M ⧸ I) σ
  let FJ := orderUnitFrob (A := M ⧸ J) σ
  let pI := twistedClassMap F FI rI (rightOrderUnitReduction_frob I σ) d
  let pJ := twistedClassMap F FJ rJ (rightOrderUnitReduction_frob J σ) d
  let pIJ := twistedClassMap FI FJ (relativeOrderUnitFactor hIJ) (relativeOrderUnitFactor_frob hIJ σ) d
  let sI := baseOrderUnitReduction (R := R) I
  let sJ := baseOrderUnitReduction (R := R) J
  let sIJ := baseOrderUnitFactor (R := R) hIJ
  let N := finitePlaceCompactOrderNorm (M := M) hw he hg
  dsimp only
  intro x
  have hI : ConjClasses.map sI (N x) = finitePlaceOrderNorm (A := M ⧸ I) hw he hg (pI x) :=
    (finitePlaceCompactOrderNorm_exists (M := M) hw he hg).choose_spec x (m-1)
  have hTw : pIJ (pI x) = pJ x := twistClassMap_factor F FI FJ d rI
    (relativeOrderUnitFactor hIJ) rJ (rightOrderUnitReduction_frob I σ) (relativeOrderUnitFactor_frob hIJ σ)
    (rightOrderUnitReduction_frob J σ) (rightOrderUnitReduction_factor hIJ) x
  change ConjClasses.map sJ (N x) = finitePlaceOrderNorm (A := M ⧸ J) hw he hg (pJ x)
  rw [← ordinaryClassMap_factor sI sIJ sJ (baseOrderUnitReduction_factor (R := R) hIJ), hI, ← hTw]
  exact (finitePlaceOrderNorm_natural hIJ hw he hg (pI x)).symm

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end ActualCompactOrderAllFiniteReductions

section ActualCompactOrderIntrinsicNormSplit

/-! Actual integral conjugacy, not only finite torsion, detects the
ordered arithmetic norm on arbitrary compact order unit groups. -/


open scoped TensorProduct
open Algebra IsLocalRing Module MulAction NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
  {M : Type*} [Ring M] [Algebra (integers v.place.Completion) M]
  [Module.Free (integers v.place.Completion) M] [Module.Finite (integers v.place.Completion) M]

set_option maxHeartbeats 700000 in
/-- Actual ordinary classes in either of the two compact orders are
separated by their canonical scalar congruence profiles. -/
theorem finitePlaceIntegralOrderOrdinaryProfiles_injective
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v) (he : w.relE (algebraMap K L) = 1) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let S := integers w.place.Completion
    let J (m : ℕ) := scalarOrderCongruenceIdeal (A := M) (maximalIdeal R ^ (m+1))
    Function.Injective (fun (x : ConjClasses Mˣ) m =>
      ConjClasses.map (baseOrderUnitReduction (R := R) (J m)) x) ∧
    Function.Injective (fun (x : ConjClasses (M ⊗[R] S)ˣ) m =>
      ConjClasses.map (rightOrderUnitReduction (R := R) (S := S) (J m)) x) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let c := Module.Free.chooseBasis R M
  let D := stabilizer Gal(L/K) (Place.fin w)
  let : Fintype D := Fintype.ofFinite _
  obtain ⟨b,_⟩ := exists_actual_integral_normal_basis (K := K) (L := L) (v := v) (w := w) hw he
  let : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  let : TopologicalSpace M := moduleTopology R M
  let : IsModuleTopology R M := ⟨rfl⟩
  let : TopologicalSpace (M ⊗[R] S) := moduleTopology R _
  let : IsModuleTopology R (M ⊗[R] S) := ⟨rfl⟩
  let : Module.Finite R S := Module.Finite.of_basis b
  let : Module.Finite R (M ⊗[R] S) := Module.Finite.of_basis (c.tensorProduct b)
  let : IsTopologicalRing M := IsModuleTopology.isTopologicalRing R _
  let : IsTopologicalRing (M ⊗[R] S) := IsModuleTopology.isTopologicalRing R _
  let : CompactSpace Mˣ := compactFiniteFreeOrderUnits c
  let : CompactSpace (M ⊗[R] S)ˣ := compactFiniteFreeOrderUnits (c.tensorProduct b)
  let J (m : ℕ) := scalarOrderCongruenceIdeal (A := M) (maximalIdeal R ^ (m+1))
  let A (m : ℕ) := (M ⧸ J m) ⊗[R] S
  let B (m : ℕ) := M ⧸ J m
  let (m : ℕ) : Finite (R ⧸ maximalIdeal R ^ (m+1)) := actual_finite_congruence_ring v (m+1)
  let (m : ℕ) : Finite (B m) := finite_scalarOrderCongruenceQuotient c _
  let (m : ℕ) : TopologicalSpace (A m) := ⊥
  let (m : ℕ) : DiscreteTopology (A m) := ⟨rfl⟩
  let (m : ℕ) : TopologicalSpace (B m) := ⊥
  let (m : ℕ) : DiscreteTopology (B m) := ⟨rfl⟩
  let (m : ℕ) : TopologicalSpace (A m)ˣ := inferInstance
  let (m : ℕ) : T2Space (A m)ˣ := inferInstance
  let (m : ℕ) : TopologicalSpace (B m)ˣ := inferInstance
  let (m : ℕ) : T2Space (B m)ˣ := inferInstance
  let r (m : ℕ) := rightOrderUnitReduction (R := R) (S := S) (J m)
  let s (m : ℕ) := baseOrderUnitReduction (R := R) (J m)
  have hJ (m : ℕ) : IsOpen (J m : Set M) :=
    scalarOrderCongruenceIdeal_isOpen c _ (Local.isOpen_ideal (pow_ne_zero _ (IsDiscreteValuationRing.not_a_field _)))
  have hrC (m : ℕ) : Continuous (r m) := Continuous.units_map _ (orderTensorReduction_continuous b _ (hJ m))
  have hsC (m : ℕ) : Continuous (s m) := baseOrderUnitReduction_continuous (R := R) (J m) (hJ m)
  have hrS (m : ℕ) : Function.Surjective (r m) := rightOrderUnitReduction_surjective (J m) b
  have hsS (m : ℕ) : Function.Surjective (s m) := baseOrderUnitReduction_surjective (R := R) (J m)
  let jle {j k : ℕ} (h : j ≤ k) : J k ≤ J j :=
    scalarOrderCongruenceIdeal_mono c (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
  have ha (j k : ℕ) (h : j ≤ k) (u : (M ⊗[R] S)ˣ) :
      relativeOrderUnitFactor (jle h) (r k u) = r j u := rightOrderUnitReduction_factor (jle h) u
  have hb (j k : ℕ) (h : j ≤ k) (u : Mˣ) :
      baseOrderUnitFactor (R := R) (jle h) (s k u) = s j u :=
    baseOrderUnitReduction_factor (R := R) (jle h) u
  exact ⟨ordinaryCongruenceProfile_injective s hsC hsS (scalarOrderBaseUnits_separates (maximalIdeal R) c)
      (by intro j k h x y hxy; rw [← hb j k h x, ← hb j k h y, hxy]),
    ordinaryCongruenceProfile_injective r hrC hrS (scalarOrderRelativeUnits_separates (maximalIdeal R) c b)
      (by intro j k h x y hxy; rw [← ha j k h x, ← ha j k h y, hxy])⟩

set_option maxHeartbeats 800000 in
/-- The order norm class is characterized by actual conjugacy of the
ordered Frobenius product to the image in the extended integral order. -/
theorem finitePlaceCompactOrderNorm_eq_mk_iff
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let S := integers w.place.Completion
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let F := orderUnitFrob (A := M) σ
    let d := w.relF (algebraMap K L)
    let i := Units.map (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := M) (B := S)).toMonoidHom
    ∀ (x : fixedGroup (F ^ d)) (y : Mˣ),
      finitePlaceCompactOrderNorm hw he hg (Quotient.mk _ x) = ConjClasses.mk y ↔
        IsConj (twistedNorm F d x.val) (i y) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let U := (M ⊗[R] S)ˣ
  let c := Module.Free.chooseBasis R M
  let J (m : ℕ) := scalarOrderCongruenceIdeal (A := M) (maximalIdeal R ^ (m+1))
  let B (m : ℕ) := M ⧸ J m
  let (m : ℕ) : Finite (R ⧸ maximalIdeal R ^ (m+1)) := actual_finite_congruence_ring v (m+1)
  let (m : ℕ) : Finite (B m) := finite_scalarOrderCongruenceQuotient c _
  let σ := actualIntegerFrobHom hw ⟨g,FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let d := w.relF (algebraMap K L)
  let F : MulAut U := orderUnitFrob σ
  let Fq (m : ℕ) := orderUnitFrob (A := B m) σ
  let i : Mˣ →* U :=
    Units.map (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := M) (B := S)).toMonoidHom
  let r (m : ℕ) := rightOrderUnitReduction (R := R) (S := S) (J m)
  let s (m : ℕ) := baseOrderUnitReduction (R := R) (J m)
  let q := fun (x : ConjClasses Mˣ) m => ConjClasses.map (s m) x
  let N := finitePlaceCompactOrderNorm (M := M) hw he hg
  dsimp only
  intro x y
  change N (Quotient.mk _ x) = ConjClasses.mk y ↔ IsConj (twistedNorm F d x.val) (i y)
  let z := Quotient.mk (twistedSetoid F d) x
  let a : U := twistedNorm F d x.val
  let b' : U := i y
  have h (m : ℕ) : q (N z) m = q (ConjClasses.mk y) m ↔
      ConjClasses.map (r m) (ConjClasses.mk a) = ConjClasses.map (r m) (ConjClasses.mk b') := by
    have hN : q (N z) m = finitePlaceOrderNorm (A := B m) hw he hg
        (twistedClassMap F (Fq m) (r m) (rightOrderUnitReduction_frob (J m) σ) d z) :=
      (finitePlaceCompactOrderNorm_exists (M := M) hw he hg).choose_spec z m
    rw [hN]
    let X := twistedFixedMap F (Fq m) (r m) (rightOrderUnitReduction_frob (J m) σ) d x
    let i' := Units.map (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B m) (B := S)).toMonoidHom
    change finitePlaceOrderNorm (A := B m) hw he hg (Quotient.mk _ X) =
      ConjClasses.mk (s m y) ↔ ConjClasses.mk (r m a) = ConjClasses.mk (r m b')
    have hnorm : finitePlaceOrderNorm (A := B m) hw he hg (Quotient.mk _ X) =
      ConjClasses.mk (s m y) ↔ IsConj (twistedNorm (Fq m) d X.val) (i' (s m y)) :=
      (finitePlaceOrderNormClasses (A := B m) hw he hg).choose_spec.1 X (s m y)
    have htw : r m a = twistedNorm (Fq m) d X.val :=
      twistedNorm_map_intertwining (r m) F (Fq m) (rightOrderUnitReduction_frob (J m) σ) d x.val
    have hi' : r m b' = i' (s m y) := Units.ext rfl
    rw [hnorm, ConjClasses.mk_eq_mk_iff_isConj, htw, hi']
  have hp := finitePlaceIntegralOrderOrdinaryProfiles_injective (M := M) hw he
  constructor
  · intro hxy
    apply ConjClasses.mk_eq_mk_iff_isConj.mp
    apply hp.2
    exact funext fun m => (h m).mp (congrArg (fun y => q y m) hxy)
  · intro hxy
    apply hp.1
    exact funext fun m =>
      (h m).mpr (congrArg (ConjClasses.map (r m)) (ConjClasses.mk_eq_mk_iff_isConj.mpr hxy))

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end ActualCompactOrderIntrinsicNormSplit

section ActualIwahoriOrderNorm

/-! Regression: the integral norm on the genuine Iwahori matrix order,
at its ambient entrywise congruence subgroups. -/


open scoped TensorProduct
open Algebra Matrix IsLocalRing Module NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

/-- The actual integral order of matrices upper triangular modulo
the maximal ideal, using the existing block-triangular subalgebra. -/
def finitePlaceIwahoriOrder (v : FinPlace K) (n : ℕ) :
    Subalgebra (integers v.place.Completion) (Matrix (Fin n) (Fin n) (integers v.place.Completion)) :=
  let R := integers v.place.Completion
  (Matrix.blockTriangularSubalgebra R (CongruenceRing v 1) (id : Fin n → Fin n)).comap
    (IsScalarTower.toAlgHom R R (CongruenceRing v 1)).mapMatrix

theorem finitePlaceIwahoriOrder_mem_iff (v : FinPlace K) (n : ℕ)
    (x : Matrix (Fin n) (Fin n) (integers v.place.Completion)) :
    x ∈ finitePlaceIwahoriOrder v n ↔ ∀ i j, j < i → x i j ∈ maximalIdeal (integers v.place.Completion) := by
  change ((IsScalarTower.toAlgHom (integers v.place.Completion) (integers v.place.Completion)
    (CongruenceRing v 1)).mapMatrix x).BlockTriangular (id : Fin n → Fin n) ↔ _
  simp only [Matrix.BlockTriangular, id_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  change Ideal.Quotient.mk (maximalIdeal (integers v.place.Completion)^1) (x i j) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]

/-- Entrywise ambient matrix reduction: for Iwahori this need not
equal the purely scalar congruence ideal in the order. -/
def iwahoriAmbientReduction (v : FinPlace K) (n m : ℕ) :
    finitePlaceIwahoriOrder v n →ₐ[integers v.place.Completion] Matrix (Fin n) (Fin n) (CongruenceRing v m) :=
  let R := integers v.place.Completion
  (IsScalarTower.toAlgHom R R (CongruenceRing v m)).mapMatrix.comp (finitePlaceIwahoriOrder v n).val

abbrev iwahoriAmbientKernel (v : FinPlace K) (n m : ℕ) : Ideal (finitePlaceIwahoriOrder v n) :=
  RingHom.ker (iwahoriAmbientReduction v n m).toRingHom

instance (v : FinPlace K) (n m : ℕ) : Finite ((finitePlaceIwahoriOrder v n) ⧸ iwahoriAmbientKernel v n m) := by
  let : Finite (CongruenceRing v m) := actual_finite_congruence_ring v m
  exact Finite.of_injective _ (RingHom.kerLift_injective (iwahoriAmbientReduction v n m).toRingHom)

set_option maxHeartbeats 650000 in
/-- The actual integral Iwahori norm respects the ambient entrywise
congruence quotients, not only its scalar multiples. -/
theorem iwahoriCompactOrderNorm_atAmbientDepth
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (n m : ℕ) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let A := finitePlaceIwahoriOrder v n
    letI : Module.Finite R A := Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
    letI : IsTorsionFree R A := inferInstanceAs (IsTorsionFree R A.toSubmodule)
    letI : Module.Free R A := inferInstance
    let J := iwahoriAmbientKernel v n m
    let d := w.relF (algebraMap K L)
    let σ := actualIntegerFrobHom hw ⟨g,FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let F := orderUnitFrob (A := A) σ
    ∀ x : Quotient (twistedSetoid F d),
      ConjClasses.map (baseOrderUnitReduction (R := R) J) (finitePlaceCompactOrderNorm hw he hg x) =
        finitePlaceOrderNorm (A := A ⧸ J) hw he hg
          (twistedClassMap F (orderUnitFrob σ) (rightOrderUnitReduction J)
            (rightOrderUnitReduction_frob J σ) d x) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let A := finitePlaceIwahoriOrder v n
  let : Module.Finite R A := Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  let : IsTorsionFree R A := inferInstanceAs (IsTorsionFree R A.toSubmodule)
  let : Module.Free R A := inferInstance
  exact finitePlaceCompactOrderNorm_allFiniteReductions hw he hg (iwahoriAmbientKernel v n m)

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end ActualIwahoriOrderNorm

section ActualOrderReductionBorel

/-! The measurability in the kernel-integral comparison is
automatic for the canonical module and quotient Borel spaces. -/


open scoped TensorProduct
open Algebra Module MulAction IsLocalRing NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
  {M : Type*} [Ring M] [Algebra (integers v.place.Completion) M]
  [Module.Free (integers v.place.Completion) M] [Module.Finite (integers v.place.Completion) M]
  [TopologicalSpace M] [IsModuleTopology (integers v.place.Completion) M]

/-- Finite index implies openness for a genuine two-sided ideal in
the finite free order with its canonical module topology. -/
theorem finitePlaceFiniteIndexOrderIdeal_isOpen (u : FinPlace K)
    {A : Type*} [Ring A] [Algebra (integers u.place.Completion) A]
    [Module.Free (integers u.place.Completion) A] [Module.Finite (integers u.place.Completion) A]
    [TopologicalSpace A] [IsModuleTopology (integers u.place.Completion) A]
    (J : Ideal A) [J.IsTwoSided] [Finite (A ⧸ J)] : IsOpen (J : Set A) := by
  let R := integers u.place.Completion
  let b := Module.Free.chooseBasis R A
  let : Fintype (Module.Free.ChooseBasisIndex R A) := Fintype.ofFinite _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing R A
  obtain ⟨m,_,hm⟩ := exists_scalarOrderCongruenceIdeal_le_finiteIndex J b
  let I := scalarOrderCongruenceIdeal (A := A) (maximalIdeal R ^ m)
  have hi : IsOpen (I : Set A) := scalarOrderCongruenceIdeal_isOpen b _
    (Local.isOpen_ideal (pow_ne_zero _ (IsDiscreteValuationRing.not_a_field _)))
  apply J.toAddSubgroup.isOpen_of_mem_nhds
  exact Filter.mem_of_superset (hi.mem_nhds (show (0 : A) ∈ I from I.zero_mem)) hm

/-- Every genuine finite quotient of the base unit group is
continuous, in particular with its discrete topology. -/
theorem finitePlaceBaseOrderUnitReduction_continuous
    (J : Ideal M) [J.IsTwoSided] [Finite (M ⧸ J)] [TopologicalSpace (M ⧸ J)] :
    Continuous (baseOrderUnitReduction (R := integers v.place.Completion) J) :=
  baseOrderUnitReduction_continuous J (finitePlaceFiniteIndexOrderIdeal_isOpen v J)

/-- Every genuine finite quotient of the relative unit group is
continuous for the native module topology. -/
theorem finitePlaceRightOrderUnitReduction_continuous
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    (J : Ideal M) [J.IsTwoSided] [Finite (M ⧸ J)] :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let S := integers w.place.Completion
    ∀ [TopologicalSpace (M ⊗[R] S)] [IsModuleTopology R (M ⊗[R] S)]
      [TopologicalSpace ((M ⧸ J) ⊗[R] S)],
      Continuous (rightOrderUnitReduction (R := R) (S := S) J) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let D := stabilizer Gal(L/K) (Place.fin w)
  let : Fintype D := Fintype.ofFinite _
  obtain ⟨b,_⟩ := exists_actual_integral_normal_basis (K := K) (L := L) (v := v) (w := w) hw he
  dsimp only
  intro _ _ _
  exact Continuous.units_map _ (orderTensorReduction_continuous b J (finitePlaceFiniteIndexOrderIdeal_isOpen v J))

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end ActualOrderReductionBorel
