import CasselsScalarBocksteinBilinearityScratch
import CasselsPointedCyclicBrauerKernelScratch
import CasselsRationalHeckeReciprocityScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCyclicLocalScalarHomScratch

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Transcendence
open CasselsPointedCyclicBrauerKernelScratch CasselsRelativeBrauerSemilinearScratch
open CasselsScalarBocksteinBilinearityScratch CasselsPointedFiniteBrauerInvariantScratch
open CasselsRationalRootNormalizationScratch CasselsRationalHeckeReciprocityScratch
open CasselsFiniteCharacterBrauerScratch CasselsRationalCircleTorsionScratch

/-- The injective arithmetic-positive root character on the
normalized invariant group. -/
def rootMul : Multiplicative rationalModIntegers →* qbarˣ where
  toFun x := (rationalRoot x.toAdd).toMul
  map_one' := congrArg Additive.toMul (map_zero rationalRoot)
  map_mul' x y := congrArg Additive.toMul (map_add rationalRoot x.toAdd y.toAdd)

theorem rootMul_injective : Function.Injective rootMul :=
  fun _ _ h => Multiplicative.toAdd.injective (rationalRoot_injective (Additive.toMul.injective h))

private theorem eval_finiteChar_pow_card_one {G : Type} [Group G] [Finite G]
    (f : (G →* qbarˣ) →* qbarˣ) (ψ : G →* qbarˣ) :
    f ψ ^ Nat.card G = 1 := by
  have h : ψ ^ Nat.card G = 1 := by
    apply MonoidHom.ext
    intro s
    exact Units.ext (finite_root_pow ψ s)
  rw [← map_pow,h,map_one]

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

local notation "v" => Place.fin (finPlace K ι)
local notation "w" => Place.fin (finPlace χ.H ι)
local notation "h" => completionsOver ι χ.le_H
local notation "B" => Place.Completion v
local notation "T" => Place.Completion w

def brauerScalarHom : Bˣ →* qbarˣ :=
  let aBT := (Place.mapAlgebra (inc χ.le_H) h).toAlgebra
  let fBT := Place.mapAlgebra_finite (inc χ.le_H) h
  let gBT := Place.mapAlgebra_isGalois h
  rootMul.comp ((pointedCompletionInvariant ι χ.le_H).toMultiplicative.comp
    (scalarCyclicScalarHom B T (pointedCutoutCharacter χ ι)))

def heckeScalarHom : Bˣ →* qbarˣ :=
  rootMul.comp (rationalComponent χ.hecke v)

theorem brauerScalarHom_apply (a : Bˣ) :
    brauerScalarHom χ ι a = (rationalRoot (pointedCyclicScalarValue χ ι a)).toMul := rfl

theorem heckeScalarHom_val (a : Bˣ) :
    (heckeScalarHom χ ι a).val = χ.hecke.component v a :=
  rationalComponent_root χ.hecke v a

theorem brauerScalarHom_eq_one_iff (a : Bˣ) :
    brauerScalarHom χ ι a = 1 ↔ heckeScalarHom χ ι a = 1 := by
  have hB : brauerScalarHom χ ι a = 1 ↔ pointedCyclicScalarValue χ ι a = 0 := by
    change rootMul (Multiplicative.ofAdd (pointedCyclicScalarValue χ ι a)) = 1 ↔ _
    rw [← map_one rootMul,rootMul_injective.eq_iff]
    rfl
  have hH : heckeScalarHom χ ι a = 1 ↔ χ.hecke.component v a = 1 :=
    ⟨fun h₁ => (heckeScalarHom_val χ ι a).symm.trans (congrArg Units.val h₁),
      fun h₁ => Units.ext ((heckeScalarHom_val χ ι a).trans h₁)⟩
  exact hB.trans ((pointedCyclicScalarValue_zero_iff_matched χ ι a).trans hH.symm)

def pointedCyclicDegree : ℕ :=
  let aBT := (Place.mapAlgebra (inc χ.le_H) h).toAlgebra
  Nat.card Gal(T/B)

theorem pointedCyclicDegree_pos : 0 < pointedCyclicDegree χ ι := by
  let aBT := (Place.mapAlgebra (inc χ.le_H) h).toAlgebra
  let fBT := Place.mapAlgebra_finite (inc χ.le_H) h
  let gBT := Place.mapAlgebra_isGalois h
  exact Nat.card_pos

theorem brauerScalarHom_pow_degree (a : Bˣ) :
    (brauerScalarHom χ ι a).val ^ pointedCyclicDegree χ ι = 1 := by
  let aBT := (Place.mapAlgebra (inc χ.le_H) h).toAlgebra
  let fBT := Place.mapAlgebra_finite (inc χ.le_H) h
  let gBT := Place.mapAlgebra_isGalois h
  let f := rootMul.comp ((pointedCompletionInvariant ι χ.le_H).toMultiplicative.comp
    (scalarCyclicCharacterHom B T a))
  exact congrArg Units.val (eval_finiteChar_pow_card_one f (pointedCutoutCharacter χ ι))

#print axioms brauerScalarHom_eq_one_iff
#print axioms brauerScalarHom_pow_degree

end CasselsCyclicLocalScalarHomScratch
