module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GaloisFiber
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Equivariant functions and descent for finite étale algebras

Recover a finite étale algebra by evaluating on its geometric fibre. In the
reverse direction, the algebra of equivariant functions on a finite continuous
Galois set is a finite product of the fixed fields of open stabilizers. Neither
construction replaces the separable closure by an algebraic closure in positive
characteristic.

Reference: Stacks Project, Lemma 58.2.2 (03QR).
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-- Descent as an actual subalgebra of functions to the separable closure. -/
def equivariantFunctions (X : Type u) [MulAction (Ω ≃ₐ[K] Ω) X] :
    Subalgebra K (X → Ω) where
  carrier := { f | ∀ (g : Ω ≃ₐ[K] Ω) (x : X), f (g • x) = g (f x) }
  mul_mem' := by
    intro f h hf hh g x
    change f (g • x) * h (g • x) = g (f x * h x)
    rw [hf, hh, map_mul]
  one_mem' := by intro g x; exact (map_one g).symm
  add_mem' := by
    intro f h hf hh g x
    change f (g • x) + h (g • x) = g (f x + h x)
    rw [hf, hh, map_add]
  zero_mem' := by intro g x; exact (map_zero g).symm
  algebraMap_mem' := by
    intro k g x
    change algebraMap K Ω k = g (algebraMap K Ω k)
    exact (g.commutes k).symm

@[simp] theorem equivariantFunctions_apply_smul {X : Type u} [MulAction (Ω ≃ₐ[K] Ω) X]
    (a : equivariantFunctions (K := K) (Ω := Ω) X) (g : Ω ≃ₐ[K] Ω) (x : X) :
    a.val (g • x) = g (a.val x) :=
  a.property g x

section RecoverAlgebra

attribute [local instance] algHomPostcompositionAction

variable (A : Type u) [CommRing A] [Algebra K A]

/-- The evaluation map from a finite étale algebra to equivariant functions on
its genuine geometric fibre. -/
def descentEvaluation :
    A →ₐ[K] equivariantFunctions (K := K) (Ω := Ω) (A →ₐ[K] Ω) where
  toFun a := ⟨fun f ↦ f a, fun _ _ ↦ rfl⟩
  map_one' := by ext f; exact map_one f
  map_mul' a b := by ext f; exact map_mul f a b
  map_zero' := by ext f; exact map_zero f
  map_add' a b := by ext f; exact map_add f a b
  commutes' k := by ext f; exact f.commutes k

@[simp] theorem descentEvaluation_apply (a : A) (f : A →ₐ[K] Ω) :
    (descentEvaluation (Ω := Ω) A a).val f = f a := rfl

variable [IsSepClosure K Ω] [Algebra.Etale K A]

/-- Galois descent for every finite étale algebra, expressed by bijectivity of
the natural evaluation on the homomorphism fibre. -/
theorem descentEvaluation_bijective :
    Function.Bijective (descentEvaluation (K := K) (Ω := Ω) A) := by
  classical
  constructor
  · intro a b h
    exact algHoms_separate (fun f ↦ congrArg (fun z ↦ z.val f) h)
  · intro z
    obtain ⟨I, _, L, _, _, e, hL⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K A).mp inferInstance
    have : IsSepClosed Ω := IsSepClosure.sep_closed K
    let ψ (i : I) : L i →ₐ[K] Ω :=
      letI := (hL i).2
      IsSepClosed.lift
    let fibre (i : I) : A →ₐ[K] Ω := ((ψ i).comp (Pi.evalAlgHom K L i)).comp e.toAlgHom
    have hz (i : I) : z.val (fibre i) ∈ (ψ i).fieldRange := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (ψ i).fieldRange,
        IntermediateField.mem_fixedField_iff]
      intro g hg
      have hgf : g • fibre i = fibre i := by
        ext a
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
          (AlgHom.mem_fieldRange.mpr ⟨e a i, rfl⟩)
      exact ((equivariantFunctions_apply_smul z g (fibre i)).symm.trans (congrArg z.val hgf))
    have hx (i : I) : ∃ b : L i, ψ i b = z.val (fibre i) := AlgHom.mem_fieldRange.mp (hz i)
    choose b hb using hx
    refine ⟨e.symm b, ?_⟩
    ext f
    change f (e.symm b) = z.val f
    obtain ⟨⟨i, χ⟩, hf, _⟩ := existsUnique_product_factor (f.comp e.symm.toAlgHom)
    obtain ⟨g, hg⟩ := exists_automorphism_between_embeddings (ψ i) χ
    have hgf : g • fibre i = f := by
      ext a
      have hh := DFunLike.congr_fun hf (e a)
      have hh' := DFunLike.congr_fun hg (e a i)
      change g (ψ i (e a i)) = f a
      have hh'' : f a = χ (e a i) := by simpa using hh
      exact hh'.trans hh''.symm
    have hv := DFunLike.congr_fun hf b
    calc
      f (e.symm b) = χ (b i) := hv
      _ = g (ψ i (b i)) := (DFunLike.congr_fun hg (b i)).symm
      _ = g (z.val (fibre i)) := congrArg g (hb i)
      _ = z.val f := by rw [← equivariantFunctions_apply_smul, hgf]

/-- Canonical reconstruction of a finite étale algebra from the Galois action
on its geometric fibre. -/
def descentEvaluationEquiv :
    A ≃ₐ[K] equivariantFunctions (K := K) (Ω := Ω) (A →ₐ[K] Ω) :=
  AlgEquiv.ofBijective _ (descentEvaluation_bijective A)

@[simp] theorem descentEvaluationEquiv_apply (a : A) (f : A →ₐ[K] Ω) :
    (descentEvaluationEquiv A a).val f = f a := rfl

end RecoverAlgebra

section RecoverSet

variable (K Ω) (X : Type u) [MulAction (Ω ≃ₐ[K] Ω) X]

/-- Orbit index of a point in a finite Galois set. -/
abbrev OrbitIndex := MulAction.orbitRel.Quotient (Ω ≃ₐ[K] Ω) X

/-- The quotient map to the orbit set. -/
def orbitIndex (x : X) : OrbitIndex K Ω X := Quotient.mk'' x

private theorem orbitIndex_smul (g : Ω ≃ₐ[K] Ω) (x : X) :
    orbitIndex K Ω X (g • x) = orbitIndex K Ω X x :=
  MulAction.orbitRel.Quotient.quotient_smul_eq

private theorem orbitIndex_out (i : OrbitIndex K Ω X) :
    orbitIndex K Ω X i.out = i :=
  Quotient.out_eq' i

/-- The stabilizer-fixed field of a representative of an orbit. -/
def orbitField (i : OrbitIndex K Ω X) : IntermediateField K Ω :=
  IntermediateField.fixedField (MulAction.stabilizer (Ω ≃ₐ[K] Ω) i.out)

/-- Every point belongs to the orbit of its chosen representative. -/
theorem exists_orbit_transport (x : X) :
    ∃ g : Ω ≃ₐ[K] Ω, g • (orbitIndex K Ω X x).out = x := by
  rw [← MulAction.mem_orbit_iff]
  apply (MulAction.orbitRel_apply).mp
  apply Quotient.eq''.mp
  exact (orbitIndex_out K Ω X (orbitIndex K Ω X x)).symm

/-- A chosen transporter from the representative of a point's orbit. -/
def orbitTransport (x : X) : Ω ≃ₐ[K] Ω :=
  Classical.choose (exists_orbit_transport K Ω X x)

theorem orbitTransport_smul (x : X) :
    orbitTransport K Ω X x • (orbitIndex K Ω X x).out = x :=
  Classical.choose_spec (exists_orbit_transport K Ω X x)

private theorem transport_independent (i : OrbitIndex K Ω X)
    (a : orbitField K Ω X i) {g h : Ω ≃ₐ[K] Ω}
    (he : g • i.out = h • i.out) : g a = h a := by
  have hh : h⁻¹ * g ∈ MulAction.stabilizer (Ω ≃ₐ[K] Ω) i.out := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, he, inv_smul_smul]
  have ha := ((IntermediateField.mem_fixedField_iff _ _).mp a.property) (h⁻¹ * g) hh
  have ha' := congrArg h ha
  change h (h.symm (g a)) = h a at ha'
  simpa using ha'

/-- Evaluate a Galois-equivariant function at orbit representatives. The
values belong to the stabilizer-fixed fields. -/
def orbitCoordinates :
    equivariantFunctions (K := K) (Ω := Ω) X →ₐ[K]
      (∀ i : OrbitIndex K Ω X, orbitField K Ω X i) where
  toFun f i := ⟨f.val i.out, by
    rw [orbitField, IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [← equivariantFunctions_apply_smul f g, MulAction.mem_stabilizer_iff.mp hg]⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl

@[simp] theorem orbitCoordinates_apply (f : equivariantFunctions (K := K) (Ω := Ω) X)
    (i : OrbitIndex K Ω X) :
    ((orbitCoordinates K Ω X f i : orbitField K Ω X i) : Ω) = f.val i.out := rfl

/-- Evaluation at the chosen representative coordinatizes every equivariant
function, without any finiteness or continuity assumption. -/
theorem orbitCoordinates_bijective :
    Function.Bijective (orbitCoordinates K Ω X) := by
  classical
  constructor
  · intro f h he
    ext x
    let i := orbitIndex K Ω X x
    let g := orbitTransport K Ω X x
    have hg : g • i.out = x := orbitTransport_smul K Ω X x
    have hh : f.val i.out = h.val i.out := congrArg (fun a ↦ (a i : Ω)) he
    rw [← hg, equivariantFunctions_apply_smul, equivariantFunctions_apply_smul, hh]
  · intro a
    let f (x : X) : Ω := orbitTransport K Ω X x (a (orbitIndex K Ω X x))
    have hf : ∀ (g : Ω ≃ₐ[K] Ω) (x : X), f (g • x) = g (f x) := by
      intro g x
      let i := orbitIndex K Ω X x
      let h := orbitTransport K Ω X x
      have hi : orbitIndex K Ω X (g • x) = i := orbitIndex_smul K Ω X g x
      have ht : orbitTransport K Ω X (g • x) • i.out = (g * h) • i.out := by
        rw [mul_smul, orbitTransport_smul K Ω X x]
        convert orbitTransport_smul K Ω X (g • x) using 1; rw [hi]
      have hval := transport_independent K Ω X i (a i) ht
      change orbitTransport K Ω X (g • x) (a (orbitIndex K Ω X (g • x))) = g (h (a i))
      rw [hi]
      exact hval
    refine ⟨⟨f, hf⟩, ?_⟩
    ext i
    change f i.out = a i
    have hi := orbitIndex_out K Ω X i
    have ht : orbitTransport K Ω X i.out • i.out = (1 : Ω ≃ₐ[K] Ω) • i.out := by
      rw [one_smul]
      convert orbitTransport_smul K Ω X i.out using 1; rw [hi]
    change orbitTransport K Ω X i.out (a (orbitIndex K Ω X i.out)) = a i
    rw [hi]
    exact transport_independent K Ω X i (a i) ht

/-- The equivariant-function algebra is the product of the stabilizer-fixed
fields. -/
def orbitCoordinatesEquiv :
    equivariantFunctions (K := K) (Ω := Ω) X ≃ₐ[K]
      (∀ i : OrbitIndex K Ω X, orbitField K Ω X i) :=
  AlgEquiv.ofBijective _ (orbitCoordinates_bijective K Ω X)

@[simp] theorem orbitCoordinatesEquiv_apply
    (f : equivariantFunctions (K := K) (Ω := Ω) X) (i : OrbitIndex K Ω X) :
    ((orbitCoordinatesEquiv K Ω X f i : orbitField K Ω X i) : Ω) = f.val i.out := rfl

end RecoverSet

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
