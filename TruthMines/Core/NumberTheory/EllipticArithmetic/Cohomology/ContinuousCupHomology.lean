/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCupCochain
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! Descent of the continuous cup product to actual homology. The
kernel and quotient are precisely Mathlib's module-category homology
data for the existing equivariant tuple complex. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
set_option backward.isDefEq.respectTransparency false
variable {k H : Type u} [CommRing k] [Group H]
variable {A B C : Rep.{u} k H}
variable (P : A →ₗ[k] B →ₗ[k] C)
variable (hP : ∀ (g : H) a b, P (A.ρ g a) (B.ρ g b) = C.ρ g (P a b))
variable {X : Type u} [TopologicalSpace X] [MulAction H X]

/-- The explicit short complex at degree n, with the incoming differential
zero at n=0. -/
abbrev tupleShort (A : Rep.{u} k H) (X : Type u)
    [TopologicalSpace X] [MulAction H X] (n : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  (equivariantTupleComplex A X).sc' (n-1) n (n+1)

abbrev tupleCycles (A : Rep.{u} k H) (X : Type u)
    [TopologicalSpace X] [MulAction H X] (n : ℕ) :=
  LinearMap.ker (tupleShort A X n).g.hom

abbrev tupleBoundaries (A : Rep.{u} k H) (X : Type u)
    [TopologicalSpace X] [MulAction H X] (n : ℕ) :=
  LinearMap.range (tupleShort A X n).moduleCatToCycles

private theorem cup_d_at (p q n : ℕ) (h : p+q=n)
    (a : equivariantTupleSubmodule A X p) (b : equivariantTupleSubmodule B X q) :
    (equivariantTupleComplex C X).d n (n+1)
      (continuousTupleCupAt P hP p q n h a b) =
      continuousTupleCupAt P hP (p+1) q (n+1) (by omega)
        ((equivariantTupleComplex A X).d p (p+1) a) b +
      (-1 : ℤ)^p • continuousTupleCupAt P hP p (q+1) (n+1) (by omega)
        a ((equivariantTupleComplex B X).d q (q+1) b) := by
  subst n
  exact continuousTupleCupAt_d P hP p q a b

/-- The cup of two cocycles, as a bilinear map into the actual kernel of the
outgoing differential. -/
def tupleCycleCup (p q n : ℕ) (h : p+q=n) :
    tupleCycles A X p →ₗ[k] tupleCycles B X q →ₗ[k] tupleCycles C X n where
  toFun a := {
    toFun b := ⟨continuousTupleCupAt P hP p q n h a.val b.val, by
      change (equivariantTupleComplex C X).d n (n+1)
        (continuousTupleCupAt P hP p q n h a.val b.val) = 0
      have ha : (equivariantTupleComplex A X).d p (p+1) a.val = 0 := a.prop
      have hb : (equivariantTupleComplex B X).d q (q+1) b.val = 0 := b.prop
      rw [cup_d_at (X := X) P hP p q n h a.val b.val,ha,hb]
      change continuousTupleCupAt P hP (p+1) q (n+1) (by omega)
        (0 : equivariantTupleSubmodule A X (p+1)) b.val +
        (-1 : ℤ)^p • continuousTupleCupAt P hP p (q+1) (n+1) (by omega)
        a.val (0 : equivariantTupleSubmodule B X (q+1)) = 0
      rw [map_zero (continuousTupleCupAt P hP (p+1) q (n+1) (by omega)),
        LinearMap.zero_apply,map_zero,smul_zero,add_zero]⟩
    map_add' b b' := by
      apply Subtype.ext
      exact map_add (continuousTupleCupAt P hP p q n h a.val) b.val b'.val
    map_smul' r b := by
      apply Subtype.ext
      exact map_smul (continuousTupleCupAt P hP p q n h a.val) r b.val }
  map_add' a a' := by
    apply DFunLike.ext
    intro b
    apply Subtype.ext
    change continuousTupleCupAt P hP p q n h (a.val+a'.val) b.val =
      continuousTupleCupAt P hP p q n h a.val b.val + continuousTupleCupAt P hP p q n h a'.val b.val
    exact congrArg (fun L => L b.val) (map_add (continuousTupleCupAt P hP p q n h) a.val a'.val)
  map_smul' r a := by
    apply DFunLike.ext
    intro b
    apply Subtype.ext
    change continuousTupleCupAt P hP p q n h (r • a.val) b.val =
      r • continuousTupleCupAt P hP p q n h a.val b.val
    exact congrArg (fun L => L b.val) (map_smul (continuousTupleCupAt P hP p q n h) r a.val)

private theorem boundary_zero (D : Rep.{u} k H) (a : tupleCycles D X 0)
    (ha : a ∈ tupleBoundaries D X 0) : a = 0 := by
  obtain ⟨t,rfl⟩ := ha
  apply Subtype.ext
  change (equivariantTupleComplex D X).d 0 0 t = 0
  rw [HomologicalComplex.shape]
  · rfl
  · simp

/-- An incoming boundary in the left factor cups to a boundary. -/
theorem tupleCycleCup_boundary_left (p q n : ℕ) (h : p+q=n)
    (a : tupleCycles A X p) (b : tupleCycles B X q)
    (ha : a ∈ tupleBoundaries A X p) :
    tupleCycleCup P hP p q n h a b ∈ tupleBoundaries C X n := by
  cases p with
  | zero =>
    rw [boundary_zero A a ha,map_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ p =>
    have hn : n = p+q+1 := by omega
    revert h
    subst n
    intro h
    obtain ⟨t,ht⟩ := ha
    have hta : (equivariantTupleComplex A X).d p (p+1) t = a.val := congrArg Subtype.val ht
    have hb : (equivariantTupleComplex B X).d q (q+1) b.val = 0 := b.prop
    refine ⟨continuousTupleCup P hP p q t b.val,?_⟩
    apply Subtype.ext
    change (equivariantTupleComplex C X).d (p+q) (p+q+1)
      (continuousTupleCup P hP p q t b.val) =
      continuousTupleCupAt P hP (p+1) q (p+q+1) (by omega) a.val b.val
    rw [continuousTupleCupAt_d P hP p q t b.val,hta,hb,map_zero,smul_zero,add_zero]

/-- A cocycle cupped with an incoming boundary in the right factor is
a boundary, using the sign of the Leibniz rule. -/
theorem tupleCycleCup_boundary_right (p q n : ℕ) (h : p+q=n)
    (a : tupleCycles A X p) (b : tupleCycles B X q)
    (hb : b ∈ tupleBoundaries B X q) :
    tupleCycleCup P hP p q n h a b ∈ tupleBoundaries C X n := by
  cases q with
  | zero =>
    rw [boundary_zero B b hb,map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    have hn : n = p+q+1 := by omega
    revert h
    subst n
    intro h
    obtain ⟨t,ht⟩ := hb
    have htb : (equivariantTupleComplex B X).d q (q+1) t = b.val := congrArg Subtype.val ht
    have ha : (equivariantTupleComplex A X).d p (p+1) a.val = 0 := a.prop
    refine ⟨(-1 : ℤ)^p • continuousTupleCup P hP p q a.val t,?_⟩
    apply Subtype.ext
    change (equivariantTupleComplex C X).d (p+q) (p+q+1)
      ((-1 : ℤ)^p • continuousTupleCup P hP p q a.val t) =
      continuousTupleCupAt P hP p (q+1) (p+q+1) (by omega) a.val b.val
    rw [map_zsmul ((equivariantTupleComplex C X).d (p+q) (p+q+1)).hom]
    rw [continuousTupleCupAt_d P hP p q a.val t,ha,htb,map_zero,LinearMap.zero_apply,zero_add,smul_smul,← mul_pow]
    simp


/-- The cup product on cycles modulo boundaries, using the canonical
module-category homology quotient and the bilinear quotient eliminator. -/
def tupleQuotientCup (p q n : ℕ) (h : p+q=n) :
    (tupleCycles A X p ⧸ tupleBoundaries A X p) →ₗ[k]
      (tupleCycles B X q ⧸ tupleBoundaries B X q) →ₗ[k]
      (tupleCycles C X n ⧸ tupleBoundaries C X n) := by
  let f := (tupleCycleCup P hP p q n h).compr₂ₛₗ (tupleBoundaries C X n).mkQ
  refine f.liftQ₂ (tupleBoundaries A X p) (tupleBoundaries B X q) ?_ ?_
  · intro a ha
    apply LinearMap.mem_ker.mpr
    apply DFunLike.ext
    intro b
    change Submodule.Quotient.mk (tupleCycleCup P hP p q n h a b) = 0
    exact (Submodule.Quotient.mk_eq_zero (tupleBoundaries C X n)).mpr (tupleCycleCup_boundary_left P hP p q n h a b ha)
  · intro b hb
    apply LinearMap.mem_ker.mpr
    apply DFunLike.ext
    intro a
    change Submodule.Quotient.mk (tupleCycleCup P hP p q n h a b) = 0
    exact (Submodule.Quotient.mk_eq_zero (tupleBoundaries C X n)).mpr (tupleCycleCup_boundary_right P hP p q n h a b hb)

@[simp] theorem tupleQuotientCup_mk (p q n : ℕ) (h : p+q=n)
    (a : tupleCycles A X p) (b : tupleCycles B X q) :
    tupleQuotientCup P hP p q n h (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
    Submodule.Quotient.mk (tupleCycleCup P hP p q n h a b) := rfl

theorem tupleComplex_upPrev (n : ℕ) : (ComplexShape.up ℕ).prev n = n-1 := by
  cases n with
  | zero =>
    apply ComplexShape.prev_eq_self'
    intro k hk
    change k+1=0 at hk
    omega
  | succ n =>
    exact ComplexShape.prev_eq' _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)

theorem tupleComplex_upNext (n : ℕ) : (ComplexShape.up ℕ).next n = n+1 :=
  ComplexShape.next_eq' _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)

/-- The actual homology object equals the standard explicit module
quotient of its cycles by its boundaries. -/
def tupleHomologyQuotientEquiv (D : Rep.{u} k H) (X : Type u)
    [TopologicalSpace X] [MulAction H X] (n : ℕ) :
    ((equivariantTupleComplex D X).homology n : Type u) ≃ₗ[k]
      (tupleCycles D X n ⧸ tupleBoundaries D X n) :=
  (ShortComplex.homologyMapIso ((equivariantTupleComplex D X).isoSc'
    (n-1) n (n+1) (tupleComplex_upPrev n) (tupleComplex_upNext n))).toLinearEquiv.trans
    (tupleShort D X n).moduleCatHomologyIso.toLinearEquiv

section Native

variable [TopologicalSpace k] [DiscreteTopology k]
variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]

open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

/-- The existing native continuous cohomology, in its actual module
quotient of locally constant equivariant tuples. -/
def nativeTupleQuotientEquiv (D : Rep.{u} k H) (n : ℕ) :
    (continuousCohomology n (discreteTopRep D) : Type u) ≃ₗ[k]
      (tupleCycles D H n ⧸ tupleBoundaries D H n) :=
  (nativeContinuousTupleCohomologyEquiv D n).trans (tupleHomologyQuotientEquiv D H n)

/-- The native class of a locally constant homogeneous cocycle. -/
def nativeTupleClass (D : Rep.{u} k H) (n : ℕ) (a : tupleCycles D H n) :
    continuousCohomology n (discreteTopRep D) :=
  (nativeTupleQuotientEquiv D n).symm (Submodule.Quotient.mk a)

theorem nativeTupleClass_surjective (D : Rep.{u} k H) (n : ℕ) :
    Function.Surjective (nativeTupleClass D n) := by
  intro x
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective (tupleBoundaries D H n) (nativeTupleQuotientEquiv D n x)
  exact ⟨a,(nativeTupleQuotientEquiv D n).injective (by
    rw [nativeTupleClass,LinearEquiv.apply_symm_apply,ha])⟩

/-- The native continuous cohomological cup product for any equivariant
bilinear coefficient pairing, in all nonnegative degrees. -/
def nativeContinuousCupAt (p q n : ℕ) (h : p+q=n) :
    (continuousCohomology p (discreteTopRep A) : Type u) →ₗ[k]
      (continuousCohomology q (discreteTopRep B) : Type u) →ₗ[k]
      (continuousCohomology n (discreteTopRep C) : Type u) :=
  (((tupleQuotientCup (X := H) P hP p q n h).compl₁₂
    (nativeTupleQuotientEquiv A p).toLinearMap
    (nativeTupleQuotientEquiv B q).toLinearMap).compr₂ₛₗ
      (nativeTupleQuotientEquiv C n).symm.toLinearMap)

def nativeContinuousCup (p q : ℕ) :
    (continuousCohomology p (discreteTopRep A) : Type u) →ₗ[k]
      (continuousCohomology q (discreteTopRep B) : Type u) →ₗ[k]
      (continuousCohomology (p+q) (discreteTopRep C) : Type u) :=
  nativeContinuousCupAt P hP p q (p+q) rfl

@[simp] theorem nativeContinuousCupAt_class (p q n : ℕ) (h : p+q=n)
    (a : tupleCycles A H p) (b : tupleCycles B H q) :
    nativeContinuousCupAt P hP p q n h (nativeTupleClass A p a) (nativeTupleClass B q b) =
    nativeTupleClass C n (tupleCycleCup P hP p q n h a b) := by
  unfold nativeContinuousCupAt nativeTupleClass
  simp
  exact (congrArg₂ (fun x y => tupleQuotientCup P hP p q n h x y)
    ((nativeTupleQuotientEquiv A p).apply_symm_apply (Submodule.Quotient.mk a))
    ((nativeTupleQuotientEquiv B q).apply_symm_apply (Submodule.Quotient.mk b))).trans
      (tupleQuotientCup_mk P hP p q n h a b)

end Native

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
