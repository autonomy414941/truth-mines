/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCupHomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleCoefficientFunctor
public import Mathlib.Algebra.Homology.ConcreteCategory

/-! Compatibility of the actual homogeneous tuple representative classes
with arbitrary cochain maps, and naturality of the continuous cup product. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
set_option backward.isDefEq.respectTransparency false

variable {k H J : Type u} [CommRing k] [Group H] [Group J]
variable {A B C : Rep.{u} k H} {D E F : Rep.{u} k J}
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction H X] [MulAction J Y]

/-- The map on canonical cocycles of a cochain map between two tuple
complexes. -/
def tupleCycleMap (f : equivariantTupleComplex A X ⟶ equivariantTupleComplex D Y)
    (n : ℕ) : tupleCycles A X n →ₗ[k] tupleCycles D Y n where
  toFun a := ⟨f.f n a.val, by
    change (equivariantTupleComplex D Y).d n (n+1) (f.f n a.val) = 0
    have ha : (equivariantTupleComplex A X).d n (n+1) a.val = 0 := a.prop
    have h := congrArg (fun g => g a.val) (f.comm n (n+1))
    change (equivariantTupleComplex D Y).d n (n+1) (f.f n a.val) =
      f.f (n+1) ((equivariantTupleComplex A X).d n (n+1) a.val) at h
    rw [ha,map_zero (f.f (n+1)).hom] at h
    exact h⟩
  map_add' a b := by
    apply Subtype.ext
    exact map_add (f.f n).hom a.val b.val
  map_smul' r a := by
    apply Subtype.ext
    change f.f n (r • a.val) = r • f.f n a.val
    exact map_smul (f.f n).hom r a.val

/-- The quotient class interpreted in the actual tuple homology object. -/
def tupleHomologyClass (A : Rep.{u} k H) (X : Type u)
    [TopologicalSpace X] [MulAction H X] (n : ℕ) (a : tupleCycles A X n) :
    (equivariantTupleComplex A X).homology n :=
  (tupleHomologyQuotientEquiv A X n).symm (Submodule.Quotient.mk a)

theorem tupleHomologyClass_surjective (A : Rep.{u} k H) (X : Type u)
    [TopologicalSpace X] [MulAction H X] (n : ℕ) :
    Function.Surjective (tupleHomologyClass A X n) := by
  intro x
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective (tupleBoundaries A X n)
    (tupleHomologyQuotientEquiv A X n x)
  exact ⟨a,(tupleHomologyQuotientEquiv A X n).injective (by
    rw [tupleHomologyClass,LinearEquiv.apply_symm_apply,ha])⟩

/-- The actual representative in the complex's homology is the
homology projection of its actual cycles object. -/
theorem tupleHomologyClass_cyclesMk (n : ℕ) (a : tupleCycles A X n) :
    tupleHomologyClass A X n a =
    (equivariantTupleComplex A X).homologyπ n
      ((equivariantTupleComplex A X).cyclesMk a.val (n+1) (tupleComplex_upNext n) a.prop) := by
  let K := equivariantTupleComplex A X
  let i := K.isoSc' (n-1) n (n+1) (tupleComplex_upPrev n) (tupleComplex_upNext n)
  let z := K.cyclesMk a.val (n+1) (tupleComplex_upNext n) a.prop
  apply (tupleHomologyQuotientEquiv A X n).injective
  change (tupleHomologyQuotientEquiv A X n) ((tupleHomologyQuotientEquiv A X n).symm
    (Submodule.Quotient.mk a)) =
      (tupleShort A X n).moduleCatHomologyIso.hom
        (ShortComplex.homologyMap i.hom (K.homologyπ n z))
  rw [LinearEquiv.apply_symm_apply]
  change _ = (tupleShort A X n).moduleCatHomologyIso.hom
    (ShortComplex.homologyMap i.hom ((K.sc n).homologyπ z))
  let S := tupleShort A X n
  let t := ShortComplex.cyclesMap i.hom z
  let y := S.moduleCatCyclesIso.hom t
  have h1 : ShortComplex.homologyMap i.hom ((K.sc n).homologyπ z) = S.homologyπ t :=
    congrArg (fun f => f z) (ShortComplex.homologyπ_naturality i.hom)
  have h2 : S.moduleCatHomologyIso.hom (S.homologyπ t) =
      Submodule.Quotient.mk y :=
    congrArg (fun f => f t) S.π_moduleCatCyclesIso_hom
  have hy : y = a := by
    apply Subtype.ext
    have h3 : S.moduleCatLeftHomologyData.i y = S.iCycles t :=
      congrArg (fun f => f t) S.moduleCatCyclesIso_hom_i
    have h4 : S.iCycles t = i.hom.τ₂ ((K.sc n).iCycles z) :=
      congrArg (fun f => f z) (ShortComplex.cyclesMap_i i.hom)
    have h5 : K.iCycles n z = a.val :=
      K.i_cyclesMk a.val (n+1) (tupleComplex_upNext n) a.prop
    change S.moduleCatLeftHomologyData.i y = a.val
    rw [h3,h4]
    change (𝟙 (K.X n)) (K.iCycles n z) = a.val
    rw [ConcreteCategory.id_apply,h5]
  exact (congrArg S.moduleCatHomologyIso.hom h1 |>.trans h2 |>.trans
    (congrArg Submodule.Quotient.mk hy)).symm

/-- The class construction commutes with every actual cochain map. -/
theorem tupleHomologyClass_map
    (f : equivariantTupleComplex A X ⟶ equivariantTupleComplex D Y)
    (n : ℕ) (a : tupleCycles A X n) :
    homologyMap f n (tupleHomologyClass A X n a) =
      tupleHomologyClass D Y n (tupleCycleMap f n a) := by
  rw [tupleHomologyClass_cyclesMk,tupleHomologyClass_cyclesMk]
  let K := equivariantTupleComplex A X
  let L := equivariantTupleComplex D Y
  let z := K.cyclesMk a.val (n+1) (tupleComplex_upNext n) a.prop
  let b := tupleCycleMap f n a
  let w := L.cyclesMk b.val (n+1) (tupleComplex_upNext n) b.prop
  have h1 : homologyMap f n (K.homologyπ n z) =
      L.homologyπ n (cyclesMap f n z) :=
    congrArg (fun m => m z) (homologyπ_naturality (φ := f) (i := n))
  refine h1.trans (congrArg (L.homologyπ n) ?_)
  apply (ModuleCat.mono_iff_injective (L.iCycles n)).1 inferInstance
  have h2 : L.iCycles n (cyclesMap f n z) = f.f n (K.iCycles n z) :=
    congrArg (fun m => m z) (cyclesMap_i f n)
  have h3 : K.iCycles n z = a.val := K.i_cyclesMk a.val (n+1) (tupleComplex_upNext n) a.prop
  have h4 : L.iCycles n w = b.val := L.i_cyclesMk b.val (n+1) (tupleComplex_upNext n) b.prop
  change L.iCycles n (cyclesMap f n z) = L.iCycles n w
  rw [h2,h3,h4]
  rfl


section Native

variable [TopologicalSpace k] [DiscreteTopology k]
variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [TopologicalSpace J] [IsTopologicalGroup J] [LocallyCompactSpace J]

theorem nativeTupleClass_compare (A : Rep.{u} k H) (n : ℕ) (a : tupleCycles A H n) :
    nativeContinuousTupleCohomologyEquiv A n (nativeTupleClass A n a) =
      tupleHomologyClass A H n a :=
  (nativeContinuousTupleCohomologyEquiv A n).apply_symm_apply (tupleHomologyClass A H n a)

/-- The actual continuous change-of-group map takes a homogeneous
cocycle class to the class of its natural tuple pullback. -/
theorem nativeTupleClass_map (φ : J →ₜ* H) (f : Rep.res φ A ⟶ D)
    (n : ℕ) (a : tupleCycles A H n) :
    _root_.ContinuousCohomology.map φ (discreteTopHom f) n (nativeTupleClass A n a) =
      nativeTupleClass D n (tupleCycleMap (nativeContinuousTupleMap φ f) n a) := by
  apply (nativeContinuousTupleCohomologyEquiv D n).injective
  rw [nativeContinuousTupleCohomologyEquiv_map,nativeTupleClass_compare,nativeTupleClass_compare]
  exact tupleHomologyClass_map (nativeContinuousTupleMap φ f) n a

variable (P : A →ₗ[k] B →ₗ[k] C)
variable (hP : ∀ (g : H) a b, P (A.ρ g a) (B.ρ g b) = C.ρ g (P a b))
variable (Q : D →ₗ[k] E →ₗ[k] F)
variable (hQ : ∀ (g : J) a b, Q (D.ρ g a) (E.ρ g b) = F.ρ g (Q a b))
variable (φ : J →ₜ* H) (f : Rep.res φ A ⟶ D) (g : Rep.res φ B ⟶ E) (t : Rep.res φ C ⟶ F)
variable (ht : ∀ a b, t.hom (P a b) = Q (f.hom a) (g.hom b))
include ht

/-- A compatible triple of intertwiners preserves cup products already
on the actual homogeneous cocycles. -/
theorem tupleCycleCup_nativeMap (p q n : ℕ) (h : p+q=n)
    (a : tupleCycles A H p) (b : tupleCycles B H q) :
    tupleCycleMap (nativeContinuousTupleMap φ t) n (tupleCycleCup P hP p q n h a b) =
      tupleCycleCup Q hQ p q n h
        (tupleCycleMap (nativeContinuousTupleMap φ f) p a)
        (tupleCycleMap (nativeContinuousTupleMap φ g) q b) := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change (((nativeContinuousTupleMap φ t).f n
    (continuousTupleCupAt P hP p q n h a.val b.val) :
      equivariantTupleSubmodule F J n).val v) = _
  rw [nativeContinuousTupleMap_eval,continuousTupleCupAt_eval,ht]
  change _ = (continuousTupleCupAt Q hQ p q n h
      ((nativeContinuousTupleMap φ f).f p a.val)
      ((nativeContinuousTupleMap φ g).f q b.val)).val v
  rw [continuousTupleCupAt_eval,nativeContinuousTupleMap_eval,nativeContinuousTupleMap_eval]
  rfl

/-- NSW Proposition 1.5.3(i)–(iii) and 1.4.2 in a common form: the native
cup product commutes with any compatible continuous change of group and
coefficients, hence with restriction, conjugation and inflation. -/
theorem nativeContinuousCupAt_map (p q n : ℕ) (h : p+q=n)
    (a : continuousCohomology p (discreteTopRep A))
    (b : continuousCohomology q (discreteTopRep B)) :
    _root_.ContinuousCohomology.map φ (discreteTopHom t) n
      (nativeContinuousCupAt P hP p q n h a b) =
      nativeContinuousCupAt Q hQ p q n h
        (_root_.ContinuousCohomology.map φ (discreteTopHom f) p a)
        (_root_.ContinuousCohomology.map φ (discreteTopHom g) q b) := by
  obtain ⟨a,rfl⟩ := nativeTupleClass_surjective A p a
  obtain ⟨b,rfl⟩ := nativeTupleClass_surjective B q b
  rw [nativeContinuousCupAt_class,nativeTupleClass_map,nativeTupleClass_map,nativeTupleClass_map,
    nativeContinuousCupAt_class]
  exact congrArg (nativeTupleClass F n) (tupleCycleCup_nativeMap P hP Q hQ φ f g t ht p q n h a b)

end Native

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
