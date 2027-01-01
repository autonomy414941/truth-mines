module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GradedCycleMaps

/-!
# Restriction of geometric principal cycles in a square

Both restriction and lifting of relations use this same square: a closed
integral subscheme in the open, an integral closed subscheme in the ambient
scheme, and an open embedding of the first into the second. At points in the
square the assertion is invariance of local order. At every other point both
coefficients are zero.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable {U X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (A : IntegralSubscheme U) (B : IntegralSubscheme X)
    (t : A.carrier ⟶ B.carrier) [IsOpenImmersion t]
    (sq : A.inclusion ≫ j = t ≫ B.inclusion)

include sq in
omit [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian X] [IsOpenImmersion j] in
/-- The two presentations have the same generic point in the ambient scheme. -/
theorem genericPoint_divisor_square :
    j (A.inclusion (genericPoint A.carrier)) = B.inclusion (genericPoint B.carrier) := by
  have eq := congrArg (fun m : A.carrier ⟶ X => m (genericPoint A.carrier)) sq
  change j (A.inclusion (genericPoint A.carrier)) =
    B.inclusion (t (genericPoint A.carrier)) at eq
  rwa [genericPoint_eq_of_isOpenImmersion t] at eq

include sq in
/-- Pointwise restriction of the whole pushed-forward principal cycle, not
just agreement at its generic point. -/
theorem restrict_divisor_square (hr : j ⁻¹' Set.range B.inclusion = Set.range A.inclusion)
    (f : B.carrier.functionField) :
    cycleRestrict ⟨j, j.isOpenEmbedding.injective⟩ (B.divisor f) =
      A.divisor ((openFunctionFieldIso t).hom f) := by
  ext u
  change B.divisor f (j u) = A.divisor _ u
  by_cases hu : u ∈ Set.range A.inclusion
  · obtain ⟨a, rfl⟩ := hu
    have he : j (A.inclusion a) = B.inclusion (t a) :=
      congrArg (fun m : A.carrier ⟶ X => m a) sq
    rw [he]
    exact (cycleExtend_apply_image (X := B.carrier) (Y := X)
        ⟨B.inclusion, B.inclusion.isClosedEmbedding.injective⟩ (principalCycle f) (t a)).trans
      ((principalCycle_restrict_open t f a).symm.trans
        (cycleExtend_apply_image (X := A.carrier) (Y := U)
          ⟨A.inclusion, A.inclusion.isClosedEmbedding.injective⟩ _ a).symm)
  · have hn : j u ∉ Set.range B.inclusion := fun h =>
      hu (hr ▸ (show u ∈ j ⁻¹' Set.range B.inclusion from h))
    exact (cycleExtend_apply_outside (X := B.carrier) (Y := X) _ _ hn).trans
      (cycleExtend_apply_outside (X := A.carrier) (Y := U) _ _ hu).symm

/-- The schematic closure supplies a genuine integral closed extension. -/
def IntegralSubscheme.closureAlongOpen (A : IntegralSubscheme U) (j : U ⟶ X)
    [IsOpenImmersion j] : IntegralSubscheme X where
  carrier := (A.inclusion ≫ j).image
  inclusion := (A.inclusion ≫ j).imageι
  integral := integral_scheme_image (A.inclusion ≫ j)

/-- Every generator of rational equivalence on the open is the restriction
of a single generator on its schematic closure, in the same degree. -/
theorem openGradedRestrict_lift_generator (δ : CycleDimensionFunction X) (k : ℤ)
    {c : degreeCycles (δ.onOpen j) k} (hc : IsRationalGenerator (δ.onOpen j) k c) :
    ∃ d : degreeCycles δ k, IsRationalGenerator δ k d ∧ openGradedRestrict j δ k d = c := by
  obtain ⟨A, h, f, hf, rfl⟩ := hc
  let B := A.closureAlongOpen j
  let t : A.carrier ⟶ B.carrier := (A.inclusion ≫ j).toImage
  have : IsOpenImmersion t := by
    change IsOpenImmersion (A.inclusion ≫ j).toImage
    infer_instance
  have sq : A.inclusion ≫ j = t ≫ B.inclusion := (Scheme.Hom.toImage_imageι _).symm
  have hdeg : δ.dim (B.inclusion (genericPoint B.carrier)) = k + 1 := by
    rw [← genericPoint_divisor_square j A B t sq]
    exact h
  let e := openFunctionFieldIso t
  let g := e.inv f
  have hfg : e.hom g = f := by
    change e.hom (e.inv f) = f
    simp
  have hg : g ≠ 0 := fun hz => hf (hfg.symm.trans (by rw [hz]; exact map_zero _))
  refine ⟨B.divisorInDegree δ k hdeg g, ⟨B, hdeg, g, hg, rfl⟩, Subtype.ext ?_⟩
  change cycleRestrict ⟨j, j.isOpenEmbedding.injective⟩ (B.divisor g) = A.divisor f
  calc
    _ = A.divisor (e.hom g) := restrict_divisor_square j A B t sq
      (inverse_image_range_closed_open A.inclusion j) g
    _ = _ := congrArg A.divisor hfg

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
