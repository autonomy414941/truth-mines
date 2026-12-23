import CasselsCanonicalBrauerKernelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsScalarBocksteinBilinearityScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Transcendence
open CasselsCanonicalBrauerKernelScratch CasselsBrauerBocksteinScratch
open CasselsRelativeLocalCharacterScratch CasselsFiniteTateCharacterScratch
open CasselsFiniteCharacterBrauerScratch CasselsRationalRootNormalizationScratch
open CasselsRationalCircleTorsionScratch

section Abstract

variable (G : Type) [Group G]
variable (V : Rep ℤ G) (a b c : V)
variable (ha : ∀ g, V.ρ g a = a) (hb : ∀ g, V.ρ g b = b) (hc : ∀ g, V.ρ g c = c)

private theorem invariantScalar_add_of (h : c = a + b) :
    invariantScalar G V c hc = invariantScalar G V a ha + invariantScalar G V b hb := by
  subst c
  apply Rep.hom_ext
  apply DFunLike.ext
  intro z
  let n : ℤ := z
  change LinearMap.toSpanSingleton ℤ V (a+b) n =
    (LinearMap.toSpanSingleton ℤ V a + LinearMap.toSpanSingleton ℤ V b) n
  simp only [LinearMap.toSpanSingleton_apply,LinearMap.add_apply,smul_add]

/-- Bilinearity in fixed scalars of the actual finite-group
Bockstein class, with no cyclic or faithful hypothesis. -/
theorem characterBrauer_add_of (h : c = a + b)
    (ψ : G →* Multiplicative rationalModIntegers) :
    (characterBrauer G V c hc ψ).toAdd =
      (characterBrauer G V a ha ψ).toAdd + (characterBrauer G V b hb ψ).toAdd := by
  let H := cochainsFunctor ℤ G ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2
  let u := (characterBoundary G ψ).toAdd
  change H.map (invariantScalar G V c hc) u =
    H.map (invariantScalar G V a ha) u + H.map (invariantScalar G V b hb) u
  have hH : H.Additive := by
    unfold H
    infer_instance
  rw [invariantScalar_add_of G V a b c ha hb hc h,Functor.map_add]
  rfl

end Abstract

section Character

variable (G : Type) [Group G] [Finite G] [NeZero (Nat.card G)]

private def rootAsMul : Multiplicative rationalModIntegers →* qbarˣ where
  toFun x := (rationalRoot x.toAdd).toMul
  map_one' := congrArg Additive.toMul (map_zero rationalRoot)
  map_mul' x y := congrArg Additive.toMul (map_add rationalRoot x.toAdd y.toAdd)

private theorem rootAsMul_inj : Function.Injective rootAsMul :=
  fun _ _ h => Multiplicative.toAdd.injective (rationalRoot_injective (Additive.toMul.injective h))

/-- Rational positive-root coordinates preserve all products of
finite Galois characters, irrespective of their actual order. -/
def rationalFiniteCharHom :
    (G →* qbarˣ) →* (G →* Multiplicative rationalModIntegers) where
  toFun := finiteRationalCharacter
  map_one' := by
    apply MonoidHom.ext
    intro s
    apply rootAsMul_inj
    change rootAsMul (finiteRationalCharacter (1 : G →* qbarˣ) s) = rootAsMul 1
    rw [map_one]
    exact rationalCharacter_root _ _ _ _
  map_mul' χ θ := by
    apply MonoidHom.ext
    intro s
    apply rootAsMul_inj
    change rootAsMul (finiteRationalCharacter (χ*θ) s) =
      rootAsMul (finiteRationalCharacter χ s * finiteRationalCharacter θ s)
    rw [map_mul]
    exact (rationalCharacter_root _ _ _ _).trans
      (congrArg₂ (· * ·) (rationalCharacter_root _ _ _ _) (rationalCharacter_root _ _ _ _)).symm

end Character

section Field

variable (F T : Type) [Field F] [Field T] [Algebra F T]
variable [FiniteDimensional F T] [IsGalois F T]

local notation "G" => Gal(T/F)
local notation "V" => Rep.ofAlgebraAutOnUnits F T
local instance : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩

private abbrev u (a : Fˣ) : V := Additive.ofMul (Units.map (algebraMap F T).toMonoidHom a)

private theorem u_fixed (a : Fˣ) (g : G) : (V).ρ g (u F T a) = u F T a :=
  congrArg Additive.ofMul (Units.ext (g.commutes a.val))

theorem scalarCyclicClass_mul (χ : G →* qbarˣ) (a b : Fˣ) :
    scalarCyclicClass F T χ (a*b) =
      scalarCyclicClass F T χ a + scalarCyclicClass F T χ b :=
  characterBrauer_add_of G V (u F T a) (u F T b) (u F T (a*b))
    (u_fixed F T a) (u_fixed F T b) (u_fixed F T (a*b))
    (congrArg Additive.ofMul (map_mul (Units.map (algebraMap F T).toMonoidHom) a b))
    (finiteRationalCharacter χ)

def scalarCyclicCharacterHom (a : Fˣ) :
    (G →* qbarˣ) →* Multiplicative (relativeH2 F T) :=
  (characterBrauer G V (u F T a) (u_fixed F T a)).comp (rationalFiniteCharHom G)

def scalarCyclicScalarHom (χ : G →* qbarˣ) : Fˣ →* Multiplicative (relativeH2 F T) where
  toFun a := Multiplicative.ofAdd (scalarCyclicClass F T χ a)
  map_mul' a b := congrArg Multiplicative.ofAdd (scalarCyclicClass_mul F T χ a b)
  map_one' := by
    apply Multiplicative.toAdd.injective
    let c := scalarCyclicClass F T χ 1
    have h : c = c + c := by simpa only [one_mul] using scalarCyclicClass_mul F T χ 1 1
    exact add_left_cancel (h.symm.trans (add_zero c).symm)

end Field

#print axioms characterBrauer_add_of
#print axioms scalarCyclicCharacterHom
#print axioms scalarCyclicScalarHom

end CasselsScalarBocksteinBilinearityScratch
