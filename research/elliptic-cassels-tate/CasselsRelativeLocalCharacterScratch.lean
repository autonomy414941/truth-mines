import CasselsCyclicClassNormCharacterScratch
import CasselsUnramifiedPrereq

open CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence

set_option autoImplicit false
noncomputable section
namespace CasselsRelativeLocalCharacterScratch

section Cyclic

variable (B T : Type) [Field B] [Field T] [Algebra B T]
    [FiniteDimensional B T] [IsGalois B T] [IsCyclic Gal(T/B)]

local instance : CommGroup Gal(T/B) := IsCyclic.commGroup

abbrev relativeH2 := groupCohomology (Rep.ofAlgebraAutOnUnits B T) 2

/-- The native even comparison, in multiplicative types for norm quotients. -/
def relativeClassMul (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g) :
    Bˣ →* Multiplicative (relativeH2 B T) where
  toFun x := Multiplicative.ofAdd
    (CasselsUnitInflationScratch.localCyclicClass B T g hg (Additive.ofMul x))
  map_one' := congrArg Multiplicative.ofAdd
    (map_zero (CasselsUnitInflationScratch.localCyclicClass B T g hg))
  map_mul' x y := congrArg Multiplicative.ofAdd
    (map_add (CasselsUnitInflationScratch.localCyclicClass B T g hg)
      (Additive.ofMul x) (Additive.ofMul y))

theorem relativeClassMul_surjective (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g) :
    Function.Surjective (relativeClassMul B T g hg) :=
  CasselsUnitInflationScratch.localCyclicClass_surjective B T g hg

theorem relativeClassMul_ker (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g) :
    (relativeClassMul B T g hg).ker = (Units.map (Algebra.norm B (S := T))).range :=
  SetLike.ext fun x =>
    CasselsUnitInflationScratch.localCyclicClass_eq_zero_iff B T g hg (Additive.ofMul x)

theorem exists_unique_relative_evaluation {U : Type} [Group U]
    (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g)
    (κ : Bˣ →* U) (hκ : (Units.map (Algebra.norm B (S := T))).range ≤ κ.ker) :
    ∃! f : Multiplicative (relativeH2 B T) →* U,
      ∀ x, f (relativeClassMul B T g hg x) = κ x := by
  let a := relativeClassMul B T g hg
  have ha : Function.Surjective a := relativeClassMul_surjective B T g hg
  obtain ⟨f,hf⟩ := exists_hom_of_surjective a ha κ (relativeClassMul_ker B T g hg ▸ hκ)
  refine ⟨f,hf,?_⟩
  intro b hb
  apply MonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := ha z
  exact (hb x).trans (hf x).symm

end Cyclic

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- At every actual completion of the cyclic extension cut out by a
global character, the matched local character acts on the actual
relative Brauer-cohomology group, not on a proxy unit space. -/
theorem exists_unique_local_matched_evaluation (χ : GalChar K)
    {v : Place K} {w : Place χ.H} (h : w.comap (algebraMap K χ.H) = v) :
    letI := Place.mapAlgebra _ h
    letI := Place.mapAlgebra_finite _ h
    letI := Place.mapAlgebra_isGalois h
    ∀ (g : Gal(w.Completion/v.Completion)) (hg : ∀ s, s ∈ Subgroup.zpowers g),
    letI : IsCyclic Gal(w.Completion/v.Completion) := ⟨⟨g,hg⟩⟩
    ∃! f : Multiplicative (relativeH2 v.Completion w.Completion) →* (↥qbar)ˣ,
      ∀ x, f (relativeClassMul v.Completion w.Completion g hg x) =
        (χ.hecke.component v).toUnits x := by
  let := Place.mapAlgebra _ h
  let := Place.mapAlgebra_finite _ h
  let := Place.mapAlgebra_isGalois h
  intro g hg
  let : IsCyclic Gal(w.Completion/v.Completion) := ⟨⟨g,hg⟩⟩
  apply exists_unique_relative_evaluation v.Completion w.Completion g hg (χ.hecke.component v).toUnits
  rintro _ ⟨x,rfl⟩
  apply Units.ext
  exact CasselsCyclicClassNormCharacterScratch.local_matched_character_of_norm χ h x

#print axioms exists_unique_local_matched_evaluation

end CasselsRelativeLocalCharacterScratch
