/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalPartFunctoriality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GradedProjectiveSquares
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCycleParts
/-! # Isomorphic presentations of a proper fundamental-cycle diagram -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
open ChowPush
universe u
variable {k : Type u} [Field k]
private theorem isoPushFamily {A B : Scheme.{u}} (v : A ⟶ B) [IsIso v]
    (s : B ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (t : A ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] (e : v ≫ s = t) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    push v s t e (fieldFundamentalFamily t) = fieldFundamentalFamily s := by
  subst t
  let := noetherianOverField s
  let := noetherianOverField (v ≫ s)
  rw [←flatPull_fundamentalFamily v s (pureDimension_openOverField v s),push_pull_iso]
/-- A direct-image identity of integral fundamental cycles transports to
all graded Chow groups under isomorphisms at either end of a proper diagram. -/
theorem pushFundamental_conjugate {A B X Y : Scheme.{u}} (x : A ≅ X) (y : B ≅ Y)
    (v : A ⟶ B) [IsProper v] (f : X ⟶ Y) [IsProper f] (sf : x.hom ≫ f = v ≫ y.hom)
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] (e : f ≫ s = t)
    (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b] [QuasiCompact b] (eb : y.hom ≫ s = b)
    (c d : ℕ) (hv : letI := noetherianOverField b
              letI := noetherianOverField (v ≫ b)
              c • overPush v b (fundamentalCycle A) = d • fundamentalCycle B) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    c • push f s t e (fieldFundamentalFamily t) = d • fieldFundamentalFamily s := by
  let := noetherianOverField s
  let := noetherianOverField t
  let := noetherianOverField b
  let := noetherianOverField (v ≫ b)
  have ea : x.hom ≫ t = v ≫ b := by rw [←e,←Category.assoc,sf,Category.assoc,eb]
  rw [←isoPushFamily x.hom t (v ≫ b) ea,push_comp]
  have es : (v ≫ y.hom) ≫ s = v ≫ b := by rw [Category.assoc,eb]
  change c • push (x.hom ≫ f) s (v ≫ b) _ _ = _
  rw [show push (x.hom ≫ f) s (v ≫ b) (by rw [Category.assoc,e,ea]) =
      push (v ≫ y.hom) s (v ≫ b) es from by congr 1]
  rw [←push_comp v y.hom s b eb (v ≫ b) rfl,
    ←map_nsmul,push_fundamentalFamily_of_cycle v b (v ≫ b) rfl c d hv,map_nsmul,isoPushFamily y.hom s b eb]
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
end
