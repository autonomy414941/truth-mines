/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularNormalCone

/-! # Every homogeneous component of the intrinsic normal cone comparison -/

open scoped DirectSum
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "B" => R ⧸ I

def coneMonomialLinear (n : ℕ) : ↥(I^n : Ideal R) →ₗ[R] normalRing I :=
  (Ideal.Quotient.mkₐ R _).toLinearMap.comp
    (((Polynomial.monomial n : R →ₗ[R] Polynomial R).comp (I^n : Ideal R).subtype).codRestrict
      (reesAlgebra I).toSubmodule (fun a ↦ reesAlgebra.monomial_mem.mpr a.property))

theorem coneMonomialLinear_apply (n : ℕ) (b : ↥(I^n : Ideal R)) :
    coneMonomialLinear I n b = coneMonomial I n b := rfl

/-- The nth homogeneous component consists of the initial forms of actual elements of I^n. -/
def normalHomogeneous (n : ℕ) : Submodule B (normalRing I) where
  carrier := Set.range (coneMonomialLinear I n)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := fun ⟨p,hp⟩ ⟨q,hq⟩ ↦ ⟨p+q,by rw [map_add,hp,hq]⟩
  smul_mem' := fun r x ⟨p,hp⟩ ↦ by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨r • p,by rw [map_smul,hp]; exact (IsScalarTower.algebraMap_smul B r x).symm⟩

theorem normalHomogeneous_zero : normalHomogeneous I 0 = 1 := by
  ext x
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨Ideal.Quotient.mk I p.val,?_⟩
    change Ideal.Quotient.mk _ (algebraMap R (reesAlgebra I) p.val) = _
    apply congrArg (Ideal.Quotient.mk _)
    exact Subtype.ext (by change Polynomial.C p.val = Polynomial.monomial 0 p.val; rfl)
  · rintro ⟨r,rfl⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨⟨r,by simp⟩,?_⟩
    apply congrArg (Ideal.Quotient.mk _)
    exact Subtype.ext (by change Polynomial.monomial 0 r = Polynomial.C r; rfl)

theorem normalHomogeneous_mul (m n : ℕ) :
    normalHomogeneous I m * normalHomogeneous I n = normalHomogeneous I (m+n) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact ⟨⟨p.val*q.val,by rw [pow_add]; exact Ideal.mul_mem_mul p.property q.property⟩,
      (coneMonomial_mul I m n p q).symm⟩
  · rintro z ⟨p,rfl⟩
    let W := normalHomogeneous I m * normalHomogeneous I n
    have hgen (a : R) (ha : a ∈ (I^m : Ideal R)*(I^n : Ideal R)) :
        ∃ ha' : a ∈ I^(m+n), coneMonomialLinear I (m+n) ⟨a,ha'⟩ ∈ W := by
      apply Submodule.mul_induction_on (C := fun a : R ↦
        ∃ ha' : a ∈ I^(m+n), coneMonomialLinear I (m+n) ⟨a,ha'⟩ ∈ W) ha
      · intro r hr s hs
        refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul hr hs,?_⟩
        rw [coneMonomialLinear_apply,← coneMonomial_mul I m n ⟨r,hr⟩ ⟨s,hs⟩]
        exact Submodule.mul_mem_mul ⟨⟨r,hr⟩,rfl⟩ ⟨⟨s,hs⟩,rfl⟩
      · rintro r s ⟨h1,hr⟩ ⟨h2,hs⟩
        refine ⟨(I^(m+n)).add_mem h1 h2,?_⟩
        change coneMonomialLinear I (m+n) ((⟨r,h1⟩ : ↥(I^(m+n) : Ideal R)) + ⟨s,h2⟩) ∈ W
        rw [map_add]
        exact W.add_mem hr hs
    exact (hgen p.val (by rw [← pow_add]; exact p.property)).choose_spec

theorem normalHomogeneous_one_range :
    (cotangentInitial I).range = normalHomogeneous I 1 := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨a,rfl⟩ := I.toCotangent_surjective p
    exact ⟨⟨a.val,by simp⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨I.toCotangent ⟨p.val,by simpa using p.property⟩,rfl⟩

theorem normalHomogeneous_pow (n : ℕ) : (cotangentInitial I).range^n = normalHomogeneous I n := by
  induction n with
  | zero => rw [Submodule.pow_zero,normalHomogeneous_zero]
  | succ n ih => rw [Submodule.pow_succ,ih,normalHomogeneous_one_range,normalHomogeneous_mul]

/-- The canonical presentation takes precisely the nth symmetric power onto I^n/I^(n+1),
including n=0. -/
theorem normalSymmetricPresentation_homogeneous (n : ℕ) :
    (((SymmetricAlgebra.ι B I.Cotangent).range)^n).map (normalSymmetricPresentation I).toLinearMap =
      normalHomogeneous I n := by
  rw [Submodule.map_pow _ (normalSymmetricPresentation I) n,← normalHomogeneous_pow]
  apply congrArg (fun P : Submodule B (normalRing I) ↦ P^n)
  rw [← LinearMap.range_comp]
  apply congrArg LinearMap.range
  ext x
  obtain ⟨a,rfl⟩ := I.toCotangent_surjective x
  exact normalSymmetricPresentation_generator I a

theorem mem_normalHomogeneous_iff (n : ℕ) (x : normalRing I) :
    x ∈ normalHomogeneous I n ↔ ∃ y : gradedPiece I n,
      conormalGrading I x = DFinsupp.single (β := gradedPiece I) n y := by
  constructor
  · rintro ⟨p,rfl⟩; exact ⟨_,conormalGrading_monomial I n p⟩
  · rintro ⟨y,hy⟩
    obtain ⟨p,rfl⟩ := (nextPower I n).mkQ_surjective y
    exact ⟨p,(conormalGrading I).injective ((conormalGrading_monomial I n p).trans hy.symm)⟩

/-- The native nth symmetric power is carried isomorphically onto the actual initial
forms of degree n, with the unaltered canonical algebra map. -/
def regularSymmetricHomogeneousEquiv (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs)
    (n : ℕ) :
    ↥((SymmetricAlgebra.ι (R ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent).range ^ n) ≃ₗ[R ⧸ Ideal.ofList rs]
      normalHomogeneous (Ideal.ofList rs) n :=
  (Submodule.equivMapOfInjective (normalSymmetricPresentation (Ideal.ofList rs)).toLinearMap
    (regularSequenceNormalBundleEquiv rs h).injective _).trans
    (LinearEquiv.ofEq _ _ (normalSymmetricPresentation_homogeneous _ n))

/-- In the existing associated grading, the nth component is exactly the successive quotient. -/
def normalHomogeneousQuotient (n : ℕ) : normalHomogeneous I n ≃+ gradedPiece I n := by
  classical
  let f : normalHomogeneous I n →+ gradedPiece I n :=
    (DFinsupp.evalAddMonoidHom (β := gradedPiece I) n).comp
      ((conormalGrading I).toAddMonoidHom.comp (normalHomogeneous I n).subtype.toAddMonoidHom)
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    obtain ⟨r,hr⟩ := (mem_normalHomogeneous_iff I n x.val).mp x.property
    obtain ⟨s,hs⟩ := (mem_normalHomogeneous_iff I n y.val).mp y.property
    have h' : r = s := by
      change conormalGrading I x.val n = conormalGrading I y.val n at h
      simpa [hr,hs] using h
    exact Subtype.ext ((conormalGrading I).injective (hr.trans ((congrArg (DFinsupp.single n) h').trans hs.symm)))
  · intro y
    obtain ⟨a,rfl⟩ := (nextPower I n).mkQ_surjective y
    refine ⟨⟨coneMonomialLinear I n a,⟨a,rfl⟩⟩,?_⟩
    change conormalGrading I (coneMonomial I n a) n = _
    simp [conormalGrading_monomial]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation