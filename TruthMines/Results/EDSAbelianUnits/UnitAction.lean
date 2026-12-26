module

public import TruthMines.Results.EDSAbelianUnits.Questions
public import TruthMines.Results.EDSStrongLogLinear.Coordinates

/-! A permutation subgroup of the transition monoid gives a total
permutation action on the irreducible block names. Its linear action
transports chart differences; no equivariant choice of anchors is needed. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.UnitAction

open TruthMines.Core.Automata
open TruthMines.EDS
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSStrongLogLinear
open TruthMines.Results.EDSStrongLogLinear.Coordinates

variable {Q A : Type*} (M : Automaton Q A) {G : Subgroup (Equiv.Perm Q)}
  (hG : ∀ g : G, ((fun x : Q => g.val x) : Function.End Q) ∈ transitionMonoid M)

def groupTransition : G →* transitionMonoid M where
  toFun g := ⟨_,hG g⟩
  map_one' := rfl
  map_mul' _ _ := rfl

section Names

variable {K V S T : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Monoid S] [Group T]
  {Δ : S →* Module.End K V} (D : IrreducibleBlockData Δ) (f : T →* S)

omit [FiniteDimensional K V] in
theorem exists_step (g : T) (i : D.I) : ∃ j, D.step (f g) i = some j := by
  cases hg : D.step (f g) i with
  | none =>
    have h := D.multiply (f g⁻¹) (f g) i
    rw [← map_mul, inv_mul_cancel, map_one, D.unit, hg] at h
    simp at h
  | some j => exact ⟨j,rfl⟩

noncomputable def entry (g : T) (i : D.I) : D.I :=
  Classical.choose (exists_step D f g i)

omit [FiniteDimensional K V] in
theorem entry_spec (g : T) (i : D.I) : D.step (f g) i = some (entry D f g i) :=
  Classical.choose_spec (exists_step D f g i)

omit [FiniteDimensional K V] in
theorem entry_one (i : D.I) : entry D f 1 i = i := by
  apply Option.some.inj
  simpa [map_one,D.unit] using (entry_spec D f 1 i).symm

omit [FiniteDimensional K V] in
theorem entry_mul (g h : T) (i : D.I) :
    entry D f (g*h) i = entry D f g (entry D f h i) := by
  apply Option.some.inj
  rw [← entry_spec D f (g*h) i, map_mul, D.multiply, entry_spec D f h i]
  exact entry_spec D f g (entry D f h i)

noncomputable def perm : T →* Equiv.Perm D.I where
  toFun g := {
    toFun := entry D f g
    invFun := entry D f g⁻¹
    left_inv := fun i => by
      rw [← entry_mul,inv_mul_cancel,entry_one]
    right_inv := fun i => by
      rw [← entry_mul,mul_inv_cancel,entry_one]
  }
  map_one' := Equiv.ext fun i => entry_one D f i
  map_mul' g h := Equiv.ext fun i => entry_mul D f g h i

omit [FiniteDimensional K V] in
theorem transport_coord (g : T) (i : D.I) (v : V) :
    coord D (perm D f g i) (Δ (f g) v) = Δ (f g) (coord D i v) := by
  have hi : back D (f g) (perm D f g i) = some i :=
    (back_some D _ _ _).2 (entry_spec D f g i)
  rw [transported_coord,hi]

end Names

end TruthMines.Results.EDSAbelianUnits.UnitAction
