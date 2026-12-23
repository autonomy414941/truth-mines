import CasselsScalarBocksteinBilinearityScratch
import CasselsH2ActualGaloisTowerScratch

set_option autoImplicit false
noncomputable section

namespace CasselsScalarBocksteinNaturalityScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Transcendence
open CasselsCanonicalBrauerKernelScratch CasselsBrauerBocksteinScratch
open CasselsRelativeLocalCharacterScratch CasselsFiniteTateCharacterScratch
open CasselsFiniteCharacterBrauerScratch CasselsH2ActualGaloisTowerScratch
open CasselsNativeCyclicBaseChangeScratch

section Natural

variable {B E C T : Type} [Field B] [Field E] [Field C] [Field T]
variable [Algebra B E] [Algebra C T]
variable [FiniteDimensional B E] [IsGalois B E] [FiniteDimensional C T] [IsGalois C T]

local notation "G" => Gal(E/B)
local notation "H" => Gal(T/C)
local notation "A" => Rep.ofAlgebraAutOnUnits B E
local notation "D" => Rep.ofAlgebraAutOnUnits C T

local instance : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
local instance : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩

private theorem repMap_cyclic (r : H →* G) (m : res r A ⟶ D)
    (ψ : G →* qbarˣ) (x : A) (y : D)
    (hx : ∀ g, (A).ρ g x = x) (hy : ∀ g, (D).ρ g y = y) (h : m.hom x = y) :
    groupCohomology.map r m 2 (characterBrauer G A x hx (finiteRationalCharacter ψ)).toAdd =
      (characterBrauer H D y hy (finiteRationalCharacter (ψ.comp r))).toAdd := by
  subst y
  have hχ : finiteRationalCharacter (ψ.comp r) = (finiteRationalCharacter ψ).comp r :=
    rationalCharacter_restrict r (Nat.card G) (Nat.card H) ψ (finite_root_pow ψ)
      (finite_root_pow (ψ.comp r))
  rw [hχ]
  exact characterBrauer_restrict G r m (finiteRationalCharacter ψ) x hx hy

/-- The actual cyclic scalar class commutes with a field-unit
coefficient map and restriction of the character. In particular
the finite extension used to represent the class can grow. -/
theorem scalarCyclicClass_map (r : H →* G) (f : B →+* C) (i : E →+* T)
    (hf : ∀ z, i (algebraMap B E z) = algebraMap C T (f z))
    (hi : ∀ g z, i (r g z) = g (i z))
    (ψ : G →* qbarˣ) (a : Bˣ) :
    groupCohomology.map r (coefficientUnitMap r i hi) 2 (scalarCyclicClass B E ψ a) =
      scalarCyclicClass C T (ψ.comp r) (Units.map f.toMonoidHom a) := by
  let m := coefficientUnitMap r i hi
  let x : A := Additive.ofMul (Units.map (algebraMap B E).toMonoidHom a)
  let y : D := Additive.ofMul (Units.map (algebraMap C T).toMonoidHom (Units.map f.toMonoidHom a))
  have hx (s : G) : (A).ρ s x = x := congrArg Additive.ofMul (Units.ext (s.commutes a.val))
  have hy (s : H) : (D).ρ s y = y := congrArg Additive.ofMul (Units.ext (s.commutes (f a.val)))
  have h : m.hom x = y := congrArg Additive.ofMul (Units.ext (hf a.val))
  exact repMap_cyclic r m ψ x y hx hy h

end Natural

section Inflation

variable (F E W : Type) [Field F] [Field E] [Field W]
variable [Algebra F E] [Algebra E W] [Algebra F W] [IsScalarTower F E W]
variable [FiniteDimensional F E] [FiniteDimensional F W] [IsGalois F E] [IsGalois F W]

theorem scalarCyclicClass_towerInflation (ψ : Gal(E/F) →* qbarˣ) (a : Fˣ) :
    towerInflation F E W (scalarCyclicClass F E ψ a) =
      scalarCyclicClass F W (ψ.comp (AlgEquiv.restrictNormalHom E)) a := by
  let r : Gal(W/F) →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  have h : Units.map (RingHom.id F).toMonoidHom a = a := Units.ext rfl
  have hx := scalarCyclicClass_map r (RingHom.id F) (algebraMap E W)
    (fun z => (IsScalarTower.algebraMap_apply F E W z).symm)
    (fun g z => g.restrictNormal_commutes E z) ψ a
  exact hx.trans (congrArg (scalarCyclicClass F W (ψ.comp r)) h)

end Inflation

#print axioms scalarCyclicClass_map
#print axioms scalarCyclicClass_towerInflation

end CasselsScalarBocksteinNaturalityScratch
