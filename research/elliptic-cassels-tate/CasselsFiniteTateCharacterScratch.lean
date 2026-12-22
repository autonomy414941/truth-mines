import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import CasselsRationalRootNormalizationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteTateCharacterScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence
open CasselsRationalCircleTorsionScratch CasselsRationalRootNormalizationScratch
open MulAction

variable {G : Type} [Group G]

private def exponentValue (n : ℕ) [NeZero n] (χ : G →* qbarˣ)
    (hχ : ∀ g, (χ g).val ^ n = 1) (g : G) : ZMod n :=
  (exists_tateChar (hχ g)).choose

private theorem exponentValue_spec (n : ℕ) [NeZero n] (χ : G →* qbarˣ)
    (hχ : ∀ g, (χ g).val ^ n = 1) (g : G) :
    tateChar n (exponentValue n χ hχ g) = (χ g).val :=
  (exists_tateChar (hχ g)).choose_spec

/-- Finite characters in Core's algebraic closure expressed in the
canonical positive-root coordinate, not a chosen abstract cyclic
group isomorphism. -/
def rootExponent (n : ℕ) [NeZero n] (χ : G →* qbarˣ)
    (hχ : ∀ g, (χ g).val ^ n = 1) : G →* Multiplicative (ZMod n) where
  toFun g := Multiplicative.ofAdd (exponentValue n χ hχ g)
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply injective_tateChar n
    change tateChar n (exponentValue n χ hχ 1) = tateChar n 0
    rw [exponentValue_spec,map_one,Units.val_one,AddChar.map_zero_eq_one]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply injective_tateChar n
    change tateChar n (exponentValue n χ hχ (g*h)) =
      tateChar n (exponentValue n χ hχ g + exponentValue n χ hχ h)
    rw [AddChar.map_add_eq_mul,exponentValue_spec,exponentValue_spec,exponentValue_spec,
      map_mul,Units.val_mul]

theorem rootExponent_spec (n : ℕ) [NeZero n] (χ : G →* qbarˣ)
    (hχ : ∀ g, (χ g).val ^ n = 1) (g : G) :
    tateChar n ((rootExponent n χ hχ g).toAdd) = (χ g).val :=
  exponentValue_spec n χ hχ g

theorem rootExponent_injective (n : ℕ) [NeZero n] (χ : G →* qbarˣ)
    (hχ : ∀ g, (χ g).val ^ n = 1) (hInj : Function.Injective χ) :
    Function.Injective (rootExponent n χ hχ) := by
  intro a b h
  apply hInj
  apply Units.ext
  simpa only [rootExponent_spec] using congrArg (fun z : Multiplicative (ZMod n) => tateChar n z.toAdd) h

theorem rootExponent_of_finite_order [Finite G] (χ : G →* qbarˣ)
    (hχ : ∀ g, (χ g).val ^ Nat.card G = 1)
    (hInj : Function.Injective χ) [NeZero (Nat.card G)] :
    Function.Bijective (rootExponent (Nat.card G) χ hχ) :=
  (rootExponent_injective _ χ hχ hInj).bijective_of_nat_card_le
    (by
      change Nat.card (ZMod (Nat.card G)) ≤ Nat.card G
      rw [Nat.card_zmod])

/-- The same finite character written as a character with values in
rational classes, using the actual positive complex-root normalization. -/
def rationalCharacter (n : ℕ) [NeZero n] (χ : G →* qbarˣ)
    (hχ : ∀ g, (χ g).val ^ n = 1) : G →* Multiplicative rationalModIntegers :=
  (finiteInvariantIntoRationalModIntegers n).toMultiplicative.comp (rootExponent n χ hχ)

theorem rationalCharacter_root (n : ℕ) [NeZero n] (χ : G →* qbarˣ)
    (hχ : ∀ g, (χ g).val ^ n = 1) (g : G) :
    (rationalRoot ((rationalCharacter n χ hχ g).toAdd)).toMul = χ g := by
  let c := (rootExponent n χ hχ g).toAdd
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective c
  apply Units.ext
  apply qbar.val.injective
  change ((rationalRoot (finiteInvariantIntoRationalModIntegers n c)).toMul.val : ℂ) = (χ g).val
  rw [← hk,rationalRoot_at_denominator,hk]
  exact congrArg qbar.val (rootExponent_spec n χ hχ g)

theorem rationalCharacter_restrict {H : Type} [Group H] (f : H →* G)
    (n m : ℕ) [NeZero n] [NeZero m] (χ : G →* qbarˣ)
    (hχ : ∀ g, (χ g).val ^ n = 1) (hχf : ∀ h, ((χ.comp f) h).val ^ m = 1) :
    rationalCharacter m (χ.comp f) hχf = (rationalCharacter n χ hχ).comp f := by
  ext h
  apply Multiplicative.toAdd.injective
  apply rationalRoot_injective
  apply Additive.toMul.injective
  change (rationalRoot ((rationalCharacter m (χ.comp f) hχf h).toAdd)).toMul =
     (rationalRoot ((rationalCharacter n χ hχ (f h)).toAdd)).toMul
  rw [rationalCharacter_root,rationalCharacter_root]
  rfl

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem exists_character_on_cutout (χ : GalChar K) :
    ∃ ψ : Gal(χ.H/K) →* qbarˣ, ∀ g : GK K, ψ (restrictRel χ.le_H g) = χ.toUnits g := by
  have hk : (restrictRel χ.le_H).ker ≤ χ.toUnits.ker := by
    rw [ker_restrictRel, χ.GKrel_H, Char.ker_toUnits]
  exact exists_hom_of_surjective (restrictRel χ.le_H) (restrictRel_surjective χ.le_H) χ.toUnits hk

/-- The given global character on the actual finite Galois group of
its own cut-out field. -/
def characterOnCutout (χ : GalChar K) : Gal(χ.H/K) →* qbarˣ :=
  (exists_character_on_cutout χ).choose

theorem characterOnCutout_apply (χ : GalChar K) (g : GK K) :
    characterOnCutout χ (restrictRel χ.le_H g) = χ.toUnits g :=
  (exists_character_on_cutout χ).choose_spec g

theorem characterOnCutout_injective (χ : GalChar K) :
    Function.Injective (characterOnCutout χ) := by
  apply (injective_iff_map_eq_one _).2
  intro s hs
  obtain ⟨g,rfl⟩ := (restrictRel_surjective χ.le_H) s
  change g ∈ (restrictRel χ.le_H).ker
  rw [ker_restrictRel,χ.GKrel_H,← Char.ker_toUnits]
  change χ.toUnits g = 1
  exact (characterOnCutout_apply χ g).symm.trans hs

/-- The original character on the actual completion-field Galois
group, faithful because the decomposition group is a subgroup of
the full cut-out Galois group. -/
def characterOnCompletion (χ : GalChar K) (w : Place χ.H) :
    let v := w.comap (algebraMap K χ.H)
    letI := Place.mapAlgebra (algebraMap K χ.H) (w := w) (v := v) rfl
    Gal(w.Completion/v.Completion) →* qbarˣ := by
  let v := w.comap (algebraMap K χ.H)
  letI := Place.mapAlgebra (algebraMap K χ.H) (w := w) (v := v) rfl
  let e := Place.stabilizerEquiv (K := K) (L := χ.H) (w := w) (v := v) rfl
  exact ((characterOnCutout χ).comp (stabilizer Gal(χ.H/K) w).subtype).comp
    e.symm.toMonoidHom

theorem characterOnCompletion_injective (χ : GalChar K) (w : Place χ.H) :
    let v := w.comap (algebraMap K χ.H)
    letI := Place.mapAlgebra (algebraMap K χ.H) (w := w) (v := v) rfl
    Function.Injective (characterOnCompletion χ w) := by
  let v := w.comap (algebraMap K χ.H)
  letI := Place.mapAlgebra (algebraMap K χ.H) (w := w) (v := v) rfl
  let e := Place.stabilizerEquiv (K := K) (L := χ.H) (w := w) (v := v) rfl
  exact (characterOnCutout_injective χ).comp (Subtype.val_injective.comp e.symm.injective)

#print axioms rootExponent_injective
#print axioms characterOnCutout_injective
#print axioms rationalCharacter_restrict
#print axioms characterOnCompletion_injective

end CasselsFiniteTateCharacterScratch
