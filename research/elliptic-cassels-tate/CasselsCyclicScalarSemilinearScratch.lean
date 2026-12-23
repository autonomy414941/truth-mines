import CasselsCanonicalBrauerKernelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCyclicScalarSemilinearScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Transcendence
open CasselsCanonicalBrauerKernelScratch CasselsRelativeBrauerSemilinearScratch
open CasselsFiniteTateCharacterScratch CasselsFiniteCharacterBrauerScratch
open CasselsBrauerBocksteinScratch CasselsRelativeLocalCharacterScratch

variable {B T B' T' : Type} [Field B] [Field T] [Field B'] [Field T']
variable [Algebra B T] [Algebra B' T']
variable (e : B ≃+* B') (E : T ≃+* T')
variable (he : ∀ a, E (algebraMap B T a) = algebraMap B' T' (e a))

local notation "G" => Gal(T/B)
local notation "G'" => Gal(T'/B')
local notation "A" => Rep.ofAlgebraAutOnUnits B T
local notation "A'" => Rep.ofAlgebraAutOnUnits B' T'

private def coefficient :
    res (semilinearAutEquiv e E he).symm.toMonoidHom A ⟶ A' := by
  refine Rep.ofHom ⟨(Units.map E.toRingHom.toMonoidHom).toAdditive.toIntLinearMap,fun s => ?_⟩
  apply LinearMap.ext
  intro a
  apply congrArg Additive.ofMul
  apply Units.ext
  change E (E.symm (s (E (show Additive Tˣ from a).toMul.val))) =
    s (E (show Additive Tˣ from a).toMul.val)
  exact E.apply_symm_apply _

private theorem semilinear_hom_eq :
    (relativeH2SemilinearIso e E he).hom =
      groupCohomology.map (semilinearAutEquiv e E he).symm.toMonoidHom (coefficient e E he) 2 := rfl

private theorem transport_finite_bockstein {H J : Type} [Group H] [Group J]
    [Finite H] [Finite J] [NeZero (Nat.card H)] [NeZero (Nat.card J)]
    (u : J →* H) {V : Rep ℤ H} {W : Rep ℤ J} (φ : res u V ⟶ W)
    (ψ : H →* qbarˣ) (x : V) (hx : ∀ s, V.ρ s x = x)
    (y : W) (hy : ∀ s, W.ρ s y = y) (hxy : φ.hom x = y) :
    groupCohomology.map u φ 2 (characterBrauer H V x hx (finiteRationalCharacter ψ)).toAdd =
      (characterBrauer J W y hy (finiteRationalCharacter (ψ.comp u))).toAdd := by
  subst y
  have hψ : finiteRationalCharacter (ψ.comp u) = (finiteRationalCharacter ψ).comp u :=
    rationalCharacter_restrict u (Nat.card H) (Nat.card J) ψ
      (finite_root_pow ψ) (finite_root_pow (ψ.comp u))
  rw [hψ]
  exact characterBrauer_restrict H u φ _ x hx hy

variable [FiniteDimensional B T] [IsGalois B T] [FiniteDimensional B' T'] [IsGalois B' T']

local instance : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
local instance : NeZero (Nat.card G') := ⟨Nat.card_pos.ne'⟩

/-- A genuine field-unit cyclic scalar class transports along the
actual field isomorphisms and the corresponding conjugate
character; the rational residue coordinate does not change. -/
theorem scalarCyclicClass_semilinear (ψ : G →* qbarˣ) (a : Bˣ) :
    (relativeH2SemilinearIso e E he).hom (scalarCyclicClass B T ψ a) =
      scalarCyclicClass B' T' (ψ.comp (semilinearAutEquiv e E he).symm.toMonoidHom)
        (Units.map e.toRingHom.toMonoidHom a) := by
  let j := (semilinearAutEquiv e E he).symm.toMonoidHom
  let c := coefficient e E he
  let x : A := Additive.ofMul (Units.map (algebraMap B T).toMonoidHom a)
  let y : A' := Additive.ofMul (Units.map (algebraMap B' T').toMonoidHom
    (Units.map e.toRingHom.toMonoidHom a))
  have hx (s : G) : (A).ρ s x = x :=
    congrArg Additive.ofMul (Units.ext (s.commutes a.val))
  have hxy : c.hom x = y := congrArg Additive.ofMul (Units.ext (he a.val))
  have hy (s : G') : (A').ρ s y = y :=
    congrArg Additive.ofMul (Units.ext (s.commutes (e a.val)))
  have hleft : scalarCyclicClass B T ψ a =
      (characterBrauer G A x hx (finiteRationalCharacter ψ)).toAdd := rfl
  have hright :
      scalarCyclicClass B' T' (ψ.comp j) (Units.map e.toRingHom.toMonoidHom a) =
        (characterBrauer G' A' y hy (finiteRationalCharacter (ψ.comp j))).toAdd := rfl
  rw [semilinear_hom_eq, hleft, hright]
  exact transport_finite_bockstein j c ψ x hx y hy hxy

#print axioms scalarCyclicClass_semilinear

end CasselsCyclicScalarSemilinearScratch
