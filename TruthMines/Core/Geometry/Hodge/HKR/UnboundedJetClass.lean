module

public import TruthMines.Core.Geometry.Hodge.HKR.JetGradedNaturality
public import TruthMines.Core.Geometry.Hodge.HKR.ComplexSchemeCharacteristic
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! # The genuine jet-connecting Atiyah morphism of an arbitrary complex

Independently of Hochschild/Kähler comparison, apply the first
principal-parts extension degreewise, sheafify on the scheme and take
the connecting map of the resulting short exact sequence of complexes.
No termwise flatness or global bundle representative is used. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

section General
variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

abbrev totalShortRows (K : HomologicalComplex (ShortComplex C) c) :
    ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (((ShortComplex.π₁Toπ₂ (C := C)).mapHomologicalComplex c).app K)
    (((ShortComplex.π₂Toπ₃ (C := C)).mapHomologicalComplex c).app K) (by
      ext n; exact (K.X n).zero)

theorem totalShortRows_shortExact (K : HomologicalComplex (ShortComplex C) c)
    (hK : ∀ n, (K.X n).ShortExact) : (totalShortRows K).ShortExact :=
  shortExact_of_degreewise_shortExact _ (fun n => hK n)

end General
variable {X S : Scheme.{u}} (f : X ⟶ S)

abbrev complexJetSequence (M : CochainComplex X.Modules ℤ) :=
  (totalShortRows (((standardJetsFunctor f).mapHomologicalComplex upZ).obj
    (complexChartCoefficient M))).map ((ordinaryModuleSheafification X).mapHomologicalComplex upZ)

theorem complexJetSequence_shortExact (M : CochainComplex X.Modules ℤ) :
    (complexJetSequence f M).ShortExact := by
  let J := ((standardJetsFunctor f).mapHomologicalComplex upZ).obj (complexChartCoefficient M)
  have h : (totalShortRows J).ShortExact :=
    totalShortRows_shortExact J (fun n => standardJets_shortExact f _)
  exact h.map_of_exact _

/-- Boundary of the actual short exact principal-parts sequence, with
the source the original object of the ordinary derived category. -/
def sheafComplexAtiyah (M : CochainComplex X.Modules ℤ) :
    Q.obj M ⟶ (Q.obj (complexJetSequence f M).X₁)⟦(1 : ℤ)⟧ :=
  Q.map (complexChartCounit M).inv ≫ triangleOfSESδ (complexJetSequence_shortExact f M)

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
