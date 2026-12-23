import CasselsDirectPadicBrauerLocalizationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsDirectPadicBrauerZeroScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsBrauerCompletionBaseChangeScratch CasselsBrauerLocalizationCompositeScratch
open CasselsRelativeBrauerDetectionScratch CasselsRelativeBrauerSemilinearScratch
open CasselsDirectPadicBrauerLocalizationScratch CasselsRelativeLocalCharacterScratch
open CategoryTheory

private theorem mono_comp_eq_zero_iff {A B C : ModuleCat ℤ}
    (f : A ⟶ B) (g : B ⟶ C) [Mono g] (x : A) :
    (f ≫ g) x = 0 ↔ f x = 0 := by
  change g.hom (f.hom x) = 0 ↔ f.hom x = 0
  rw [← LinearMap.map_zero g.hom]
  exact ((ModuleCat.mono_iff_injective g).1 inferInstance).eq_iff

private theorem mono_comp_agree_eq_zero_iff {A B C : ModuleCat ℤ}
    (d : A ⟶ C) (f : A ⟶ B) (g : B ⟶ C) [Mono g]
    (eq : d = f ≫ g) (x : A) :
    d x = 0 ↔ f x = 0 :=
  (congrArg (fun e : A ⟶ C => e x = 0) eq).to_iff.trans (mono_comp_eq_zero_iff f g x)

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (h : K ≤ L)
variable [(GKrel K L).Normal]

set_option maxHeartbeats 60000 in
/-- The pointed p-adic model detects the same zero class as the
completed-field localization with its explicit places. -/
theorem directPadicLocalizationAt_eq_zero_iff (x : letI := incAlg h; relativeH2 K L) :
    letI := incAlg h
    letI := galoisRel h
    directPadicLocalization ι h x = 0 ↔
      relativeLocalizationAt (Place.fin (finPlace L ι)) (Place.fin (finPlace K ι))
        (completionsOver ι h) x = 0 := by
  letI := incAlg h
  letI := galoisRel h
  let w := Place.fin (finPlace L ι)
  let v := Place.fin (finPlace K ι)
  let e := completionsOver ι h
  letI : Algebra v.Completion w.Completion := (Place.mapAlgebra (inc h) e).toAlgebra
  letI : Algebra (localField K ι) (localField L ι) := iAlg ι h
  let A := relativeH2 K L
  let B := relativeH2 v.Completion w.Completion
  let C := relativeH2 (localField K ι) (localField L ι)
  let f : A ⟶ B := relativeLocalizationAt w v e
  let J : B ≅ C := pointedRelativeH2Iso ι h
  have he : directPadicLocalization ι h = f ≫ J.hom := directPadicLocalization_eq_completion ι h
  letI : Mono J.hom := inferInstance
  exact mono_comp_agree_eq_zero_iff (directPadicLocalization ι h) f J.hom he x

#print axioms directPadicLocalizationAt_eq_zero_iff

end CasselsDirectPadicBrauerZeroScratch
