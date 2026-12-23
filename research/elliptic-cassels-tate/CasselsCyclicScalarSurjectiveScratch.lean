import CasselsCanonicalBrauerKernelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCyclicScalarSurjectiveScratch

open TruthMines.Core.NumberTheory.Transcendence
open CategoryTheory Rep groupCohomology
open CasselsCanonicalBrauerKernelScratch CasselsFiniteCharacterBrauerScratch
open CasselsRelativeLocalCharacterScratch CasselsBrauerBocksteinScratch

variable (B T : Type) [Field B] [Field T] [Algebra B T] [FiniteDimensional B T] [IsGalois B T]
local instance : NeZero (Nat.card Gal(T/B)) := ⟨Nat.card_pos.ne'⟩
local notation "A" => Rep.ofAlgebraAutOnUnits B T

/-- Every class on a faithful cyclic finite stage is the actual
scalar Bockstein of a base-field unit. -/
theorem scalarCyclicClass_surjective (ψ : Gal(T/B) →* qbarˣ) (hf : Function.Injective ψ) :
    Function.Surjective (scalarCyclicClass B T ψ) := by
  intro x
  obtain ⟨z,hz,hx⟩ := finite_characterBrauer_surjective A ψ hf x
  let u := (show Additive Tˣ from z).toMul
  have hu : (u : T) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(T/B)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g _
    exact congrArg (fun y : A => (show Additive Tˣ from y).toMul.val) (hz g)
  rw [IsGalois.fixedField_top] at hu
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp hu
  let a := Units.mk0 b (fun hz => u.ne_zero (hb.symm.trans (hz ▸ map_zero (algebraMap B T))))
  have he : z = Additive.ofMul (Units.map (algebraMap B T).toMonoidHom a) :=
    congrArg Additive.ofMul (Units.ext hb.symm)
  let w : A := Additive.ofMul (Units.map (algebraMap B T).toMonoidHom a)
  have hw (g : Gal(T/B)) : (A).ρ g w = w :=
    congrArg Additive.ofMul (Units.ext (g.commutes a.val))
  let C : {s : A // ∀ g, (A).ρ g s = s} → H2 A :=
    fun s => (characterBrauer _ A s.val s.prop (finiteRationalCharacter ψ)).toAdd
  have hc : C ⟨z,hz⟩ = C ⟨w,hw⟩ := congrArg C (Subtype.ext he)
  exact ⟨a,(hx.trans hc).symm⟩

#print axioms scalarCyclicClass_surjective

end CasselsCyclicScalarSurjectiveScratch
