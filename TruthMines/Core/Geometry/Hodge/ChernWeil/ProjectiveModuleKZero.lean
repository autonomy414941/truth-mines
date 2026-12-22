module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.BundleKZero
public import TruthMines.Core.Geometry.Hodge.ChernWeil.SmoothProjectiveImage
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Classes of actual finite projective smooth-function modules

The matrix-image presentation of the Grothendieck ring acts on genuinely
finite projective modules over the Mathlib ring of smooth complex-valued
functions. Its addition and multiplication are the classes of the actual
module direct sums and tensor products, independently of the projectors.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge.SmoothProjectorRep

open scoped ContDiff Manifold TensorProduct

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "S" => SmoothScalarRing E M
local notation "K₀" => GrothendieckRing (E := E) (M := M)

/-- A finite projective module yields its class in the Grothendieck ring,
via any smooth idempotent presenting it. -/
def ofProjectiveModule (P : Type*) [AddCommGroup P] [Module S P]
    (hP : Module.Finite S P) (hP' : Module.Projective S P) : K₀ := by
  letI := hP
  letI := hP'
  exact (exists_projectiveImage (E := E) (M := M) P).choose.toGrothendieckClass

/-- The class is identified by any presentation of the actual module. -/
theorem ofProjectiveModule_eq (P : Type*) [AddCommGroup P] [Module S P]
    (hP : Module.Finite S P) (hP' : Module.Projective S P)
    (p : SmoothProjectorRep E M) (e : p.projectiveImage ≃ₗ[S] P) :
    ofProjectiveModule P hP hP' = p.toGrothendieckClass := by
  let _ : Module.Finite S P := hP
  let _ : Module.Projective S P := hP'
  let q := (exists_projectiveImage (E := E) (M := M) P).choose
  let f := (exists_projectiveImage (E := E) (M := M) P).choose_spec.some
  change q.toGrothendieckClass = p.toGrothendieckClass
  exact toGrothendieckClass_congr ((equivalent_iff_projectiveImage q p).mpr ⟨f.trans e.symm⟩)

/-- The free rank-one module over the smooth-function ring is the
multiplicative unit in the actual projective Grothendieck ring. -/
theorem ofProjectiveModule_one :
    ofProjectiveModule (E := E) (M := M) S inferInstance inferInstance = (1 : K₀) := by
  rw [ofProjectiveModule_eq S _ _ (trivialLine (E := E) (M := M)) projectiveImage_trivialLine]
  apply sub_eq_zero.mp
  unfold toGrothendieckClass
  rw [← map_one (Ideal.Quotient.mk (grothendieckIdeal (E := E) (M := M))), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact (GrothendieckRelation.one (E := E) (M := M)).mem_ideal

/-- On any finite projective smooth-function module, the universal Chern
character recovers the genuine curvature-trace class in each degree
from every finite smooth projector presentation of that module. -/
theorem grothendieckChernCharacter_ofProjectiveModule_apply
    (P : Type*) [AddCommGroup P] [Module S P] (hP : Module.Finite S P) (hP' : Module.Projective S P)
    (p : SmoothProjectorRep E M) (e : p.projectiveImage ≃ₗ[S] P) (n : ℕ) :
    (grothendieckChernCharacter (ofProjectiveModule P hP hP')) n =
      SmoothFormMatrix.projectorChernClass p.mat p.idem n := by
  rw [ofProjectiveModule_eq P hP hP' p e, grothendieckChernCharacter_class, cch,
    SmoothFormMatrix.projectorTotalChernCharacter_apply]

variable (P Q : Type*) [AddCommGroup P] [Module (SmoothScalarRing E M) P]
  [Module.Finite (SmoothScalarRing E M) P] [Module.Projective (SmoothScalarRing E M) P]
  [AddCommGroup Q] [Module (SmoothScalarRing E M) Q]
  [Module.Finite (SmoothScalarRing E M) Q] [Module.Projective (SmoothScalarRing E M) Q]

/-- The passage to the Grothendieck class is invariant under genuine linear
isomorphisms, not just changes in a selected projector coordinate system. -/
theorem ofProjectiveModule_eq_of_iso (e : P ≃ₗ[S] Q) :
    ofProjectiveModule (E := E) (M := M) P inferInstance inferInstance = ofProjectiveModule (E := E) (M := M) Q inferInstance inferInstance := by
  obtain ⟨p,⟨f⟩⟩ := exists_projectiveImage (E := E) (M := M) P
  exact (ofProjectiveModule_eq P _ _ p f).trans (ofProjectiveModule_eq Q _ _ p (f.trans e)).symm

/-- The product of two actual finite projective modules is projective. -/
theorem projectiveModule_prod : Module.Projective S (P × Q) := by
  obtain ⟨p,⟨f⟩⟩ := exists_projectiveImage (E := E) (M := M) P
  obtain ⟨q,⟨g⟩⟩ := exists_projectiveImage (E := E) (M := M) Q
  let _ : Module.Projective S (p.directSum q).projectiveImage := projectiveImage_projective _
  exact Module.Projective.of_equiv' ((projectiveImage_directSum p q).trans (f.prodCongr g))

/-- Addition is induced by the actual direct sum of finite projective
smooth-function modules. -/
theorem ofProjectiveModule_add :
    ofProjectiveModule (E := E) (M := M) (P × Q) inferInstance (projectiveModule_prod (E := E) (M := M) P Q) =
      ofProjectiveModule (E := E) (M := M) P inferInstance inferInstance +
        ofProjectiveModule (E := E) (M := M) Q inferInstance inferInstance := by
  obtain ⟨p,⟨f⟩⟩ := exists_projectiveImage (E := E) (M := M) P
  obtain ⟨q,⟨g⟩⟩ := exists_projectiveImage (E := E) (M := M) Q
  rw [ofProjectiveModule_eq (P × Q) _ _ (p.directSum q)
      ((projectiveImage_directSum p q).trans (f.prodCongr g)),
    toGrothendieckClass_directSum, ofProjectiveModule_eq P _ _ p f, ofProjectiveModule_eq Q _ _ q g]

/-- The tensor product of two actual finite projective modules is again
finite projective, by the Kronecker presentation. -/
theorem finiteProjectiveModule_tensor :
    Module.Finite S (P ⊗[S] Q) ∧ Module.Projective S (P ⊗[S] Q) := by
  obtain ⟨p,⟨f⟩⟩ := exists_projectiveImage (E := E) (M := M) P
  obtain ⟨q,⟨g⟩⟩ := exists_projectiveImage (E := E) (M := M) Q
  let e := (projectiveImage_tensor p q).trans (TensorProduct.congr f g)
  let _ : Module.Finite S (p.tensor q).projectiveImage := projectiveImage_finite _
  let _ : Module.Projective S (p.tensor q).projectiveImage := projectiveImage_projective _
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Projective.of_equiv' e⟩

/-- Multiplication is induced by the actual tensor product of finite
projective smooth-function modules. -/
theorem ofProjectiveModule_mul :
    ofProjectiveModule (E := E) (M := M) (P ⊗[S] Q) (finiteProjectiveModule_tensor (E := E) (M := M) P Q).1 (finiteProjectiveModule_tensor (E := E) (M := M) P Q).2 =
      ofProjectiveModule (E := E) (M := M) P inferInstance inferInstance *
        ofProjectiveModule (E := E) (M := M) Q inferInstance inferInstance := by
  obtain ⟨p,⟨f⟩⟩ := exists_projectiveImage (E := E) (M := M) P
  obtain ⟨q,⟨g⟩⟩ := exists_projectiveImage (E := E) (M := M) Q
  rw [ofProjectiveModule_eq (P ⊗[S] Q) _ _ (p.tensor q)
      ((projectiveImage_tensor p q).trans (TensorProduct.congr f g)),
    toGrothendieckClass_tensor, ofProjectiveModule_eq P _ _ p f, ofProjectiveModule_eq Q _ _ q g]

end
end TruthMines.Core.Geometry.Hodge.SmoothProjectorRep
