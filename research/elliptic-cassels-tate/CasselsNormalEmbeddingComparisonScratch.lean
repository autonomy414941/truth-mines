import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option autoImplicit false
noncomputable section

namespace CasselsNormalEmbeddingComparisonScratch

variable {B F T : Type} [Field B] [Field F] [Field T] [Algebra B F] [Algebra B T]
    [IsGalois B F] [IsGalois B T]

private abbrev imageEquiv (e : F →ₐ[B] T) : F ≃ₐ[B] e.fieldRange :=
  AlgEquiv.ofInjectiveField e

local instance (e : F →ₐ[B] T) : IsGalois B e.fieldRange :=
  (imageEquiv e).transfer_galois.mp inferInstance

/-- The finite restriction through the image of a genuine embedding. -/
def restrictAlong (e : F →ₐ[B] T) : Gal(T/B) →* Gal(F/B) :=
  (AlgEquiv.autCongr (imageEquiv e).symm).toMonoidHom.comp
    (AlgEquiv.restrictNormalHom e.fieldRange)

theorem restrictAlong_surjective (e : F →ₐ[B] T) :
    Function.Surjective (restrictAlong e) :=
  (AlgEquiv.autCongr (imageEquiv e).symm).surjective.comp
    (AlgEquiv.restrictNormalHom_surjective (F := B) (K₁ := e.fieldRange) (E := T))

theorem restrictAlong_commutes (e : F →ₐ[B] T) (s : Gal(T/B)) (x : F) :
    e (restrictAlong e s x) = s (e x) := by
  let E := imageEquiv e
  let g := AlgEquiv.restrictNormalHom e.fieldRange s
  change ((E (E.symm (g (E x))) : e.fieldRange) : T) = s (e x)
  rw [E.apply_symm_apply]
  exact s.restrictNormal_commutes e.fieldRange (E x)

theorem restrictAlong_one_iff (e : F →ₐ[B] T) (s : Gal(T/B)) :
    restrictAlong e s = 1 ↔ ∀ x : F, s (e x) = e x := by
  constructor
  · intro hs x
    exact ((restrictAlong_commutes e s x).symm.trans
      (congrArg (fun t : Gal(F/B) => e (t x)) hs))
  · intro hs
    apply AlgEquiv.ext
    intro x
    apply e.injective
    exact (restrictAlong_commutes e s x).trans (hs x)

omit [IsGalois B T] in
/-- Two embeddings of a normal extension differ by an actual
automorphism of the source field, rather than a chosen larger
embedding or an abstract permutation of conjugates. -/
theorem exists_source_conjugate (e₁ e₂ : F →ₐ[B] T) :
    ∃ s : Gal(F/B), e₁.comp s.toAlgHom = e₂ := by
  let E := imageEquiv e₁
  let f := e₂.comp E.symm.toAlgHom
  let g := f.restrictNormal' e₁.fieldRange
  let s := AlgEquiv.autCongr E.symm g
  refine ⟨s,AlgHom.ext fun x => ?_⟩
  change ((E (E.symm (g (E x))) : e₁.fieldRange) : T) = e₂ x
  rw [E.apply_symm_apply]
  exact (f.restrictNormal_commutes e₁.fieldRange (E x)).trans
    (congrArg e₂ (E.symm_apply_apply x))

/-- The fixed field of the restriction kernel is precisely the actual
embedded source. The intermediary is the original fieldRange. -/
theorem exists_preimage_of_restriction_fixed (e : F →ₐ[B] T) (x : T)
    (hx : ∀ s : Gal(T/B), restrictAlong e s = 1 → s x = x) :
    ∃ a : F, e a = x := by
  let E := e.fieldRange
  letI : IsGalois E T := IsGalois.tower_top_of_isGalois B E T
  have hm (s : Gal(T/E)) : s x = x := by
    apply hx (s.restrictScalars B)
    apply (restrictAlong_one_iff e _).2
    intro a
    exact s.commutes (imageEquiv e a)
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_bot_iff_fixed x).mpr hm
  exact ⟨(imageEquiv e).symm a,(congrArg Subtype.val ((imageEquiv e).apply_symm_apply a)).trans ha⟩

#print axioms exists_source_conjugate
#print axioms exists_preimage_of_restriction_fixed

end CasselsNormalEmbeddingComparisonScratch
