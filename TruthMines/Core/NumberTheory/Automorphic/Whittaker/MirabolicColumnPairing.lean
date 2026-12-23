module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnJacquet
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicRowCut

/-!
# Arithmetic character pairing for the whole mirabolic column

The finite-place additive character pairs rows with complete-field
columns. Its restriction is exactly the existing scaled integral
character used in compact Whittaker cuts.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix NumberField Representation
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {m n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Ov" => Place.subring (Place.fin v)

/-- The arithmetic character indexed by a genuine row, on all columns. -/
def mirabolicRowColumnCharacter (x : Fin m → Fv) :
    Multiplicative (Fin m → Fv) →* ℂˣ where
  toFun b := Units.mk0 ((Place.fin v).psi (dotProduct x b.toAdd))
    ((Place.fin v).psi_ne_zero _)
  map_one' := by
    apply Units.ext
    change (Place.fin v).psi (dotProduct x 0) = 1
    simp
  map_mul' b c := by
    apply Units.ext
    change (Place.fin v).psi (dotProduct x (b.toAdd + c.toAdd)) =
      (Place.fin v).psi (dotProduct x b.toAdd) * (Place.fin v).psi (dotProduct x c.toAdd)
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

@[simp] theorem mirabolicRowColumnCharacter_apply (x : Fin m → Fv)
    (b : Multiplicative (Fin m → Fv)) :
    (mirabolicRowColumnCharacter v x b).val = (Place.fin v).psi (dotProduct x b.toAdd) :=
  rfl

/-- The arithmetic bicharacter as a homomorphism into the full column characters. -/
def mirabolicColumnPairing (m : ℕ) :
    Multiplicative (Fin m → Fv) →* (Multiplicative (Fin m → Fv) →* ℂˣ) where
  toFun x := mirabolicRowColumnCharacter v x.toAdd
  map_one' := by
    apply MonoidHom.ext
    intro b
    apply Units.ext
    change (Place.fin v).psi (dotProduct 0 b.toAdd) = 1
    simp
  map_mul' x y := by
    apply MonoidHom.ext
    intro b
    apply Units.ext
    change (Place.fin v).psi (dotProduct (x.toAdd + y.toAdd) b.toAdd) =
      (Place.fin v).psi (dotProduct x.toAdd b.toAdd) *
        (Place.fin v).psi (dotProduct y.toAdd b.toAdd)
    simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem mirabolicColumnPairing_comm
    (x b : Multiplicative (Fin m → Fv)) :
    mirabolicColumnPairing v m x b = mirabolicColumnPairing v m b x := by
  apply Units.ext
  change (Place.fin v).psi (dotProduct x.toAdd b.toAdd) =
    (Place.fin v).psi (dotProduct b.toAdd x.toAdd)
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem mirabolicRowColumnCharacter_restrict (c : Fv) (x : Fin m → Fv) :
    (mirabolicRowColumnCharacter v x).comp (scaledIntegerColumn v m c).toMultiplicative =
      integerColumnCharacter v c x := by
  apply MonoidHom.ext
  intro b
  apply Units.ext
  change (Place.fin v).psi (dotProduct x (scaledIntegerColumn v m c b.toAdd)) =
    (Place.fin v).psi (integerColumnPairing v c x b.toAdd)
  congr 1
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- The row annihilator of a subgroup of the genuine column group. -/
def mirabolicColumnAnnihilator (L : Subgroup (Multiplicative (Fin m → Fv))) :
    Subgroup (Multiplicative (Fin m → Fv)) where
  carrier := {r | ∀ b : L, mirabolicColumnPairing v m r b.val = 1}
  one_mem' b := by
    change (mirabolicColumnPairing v m 1) b.val = 1
    simp only [map_one, MonoidHom.one_apply]
  mul_mem' {r s} hr hs b := by
    rw [map_mul]
    change mirabolicColumnPairing v m r b.val * mirabolicColumnPairing v m s b.val = 1
    rw [hr b, hs b, mul_one]
  inv_mem' {r} hr b := by
    rw [map_inv]
    change (mirabolicColumnPairing v m r b.val)⁻¹ = 1
    rw [hr b, inv_one]

theorem mirabolicColumnAnnihilator_scaled_iff (c : Fv) (x : Fin m → Fv) :
    Multiplicative.ofAdd x ∈
      mirabolicColumnAnnihilator v (scaledIntegerColumn v m c).toMultiplicative.range ↔
      ∀ i, x i * c ∈ (Place.fin v).dualBall := by
  let s := (scaledIntegerColumn v m c).toMultiplicative
  have hzero : integerColumnCharacter v c (0 : Fin m → Fv) = 1 := by
    apply MonoidHom.ext
    intro b
    apply Units.ext
    change (Place.fin v).psi (integerColumnPairing v c 0 b.toAdd) = 1
    simp [integerColumnPairing]
  have hEq :
      (∀ b : s.range, mirabolicColumnPairing v m (Multiplicative.ofAdd x) b.val = 1) ↔
        (mirabolicRowColumnCharacter v x).comp s = 1 := by
    constructor
    · intro h
      apply MonoidHom.ext
      intro b
      exact h ⟨s b, ⟨b, rfl⟩⟩
    · intro h b
      obtain ⟨a, ha⟩ := b.prop
      have ha' := DFunLike.congr_fun h a
      change mirabolicRowColumnCharacter v x (s a) = 1 at ha'
      change mirabolicRowColumnCharacter v x b.val = 1
      rw [← ha]
      exact ha'
  change (∀ b : s.range, mirabolicColumnPairing v m (Multiplicative.ofAdd x) b.val = 1) ↔ _
  rw [hEq, mirabolicRowColumnCharacter_restrict, ← hzero]
  simpa only [Pi.zero_apply, sub_zero] using (integerColumnCharacter_eq_iff v c 0 x)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- After row evaluation, every column acts by the character of that row. -/
theorem mirabolicThetaEvaluation_column
    (ρ : Representation ℂ (mirabolicSubgroup (n + 2) Fv) V)
    (p : mirabolicSubgroup (n + 2) Fv)
    (b : Multiplicative (Fin (n + 1) → Fv)) (x : V) :
    Coinvariants.mk (mirabolicColumnThetaTwist v ρ)
      (ρ p (ρ (mirabolicColumn (n + 1) Fv b) x)) =
      (mirabolicRowColumnCharacter v (mirabolicColumnOrbitRow p) b).val •
        Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ p x) := by
  rw [mirabolicColumn_action_semiconj ρ p b x, mirabolicColumnThetaTwist_mk_column]
  congr 1
  simp only [mirabolicColumnTheta_apply, toAdd_ofAdd, mirabolicRowColumnCharacter_apply]
  rfl

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
