module

public import TruthMines.EDSStrongLogLinear.Quotients
public import Mathlib.GroupTheory.Perm.Basic

/-! The reset target with a transitive Abelian permutation subgroup.
The permutation witnesses are words, not new letters. -/

@[expose] public section

namespace TruthMines.EDSAbelianUnits

open TruthMines.Core.Automata
open TruthMines.EDSFixedAlphabet
open TruthMines.EDSFixedAlphabet.DFAConclusion
open TruthMines.EDSStrongLogLinear.Quotients

universe u v
variable {Q : Type u} {α : Type v}

def HasAbelianTransitiveUnits (M : Automaton Q α) : Prop :=
  ∃ G : Subgroup (Equiv.Perm Q),
    (∀ g h : G, g * h = h * g) ∧
    (∀ g : G, ((fun x : Q => g.val x) : Function.End Q) ∈ transitionMonoid M) ∧
    (∀ x y : Q, ∃ g : G, g.val x = y)

def AbelianUnitsEDSResetBound : Prop :=
  ∀ (Q : Type u) (α : Type v) [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype α]
    (M : Automaton Q α),
    IsEDS ↥(transitionMonoid M) → HasAbelianTransitiveUnits M → M.IsSynchronizing →
      M.resetThreshold ≤ 2 * Fintype.card Q - 3

theorem HasAbelianTransitiveUnits.stronglyConnected {M : Automaton Q α}
    (H : HasAbelianTransitiveUnits M) : M.IsStronglyConnected := by
  intro x y
  obtain ⟨G,_,hM,hT⟩ := H
  obtain ⟨g,hg⟩ := hT x y
  let t : transitionMonoid M := ⟨((fun x : Q => g.val x) : Function.End Q), hM g⟩
  obtain ⟨w,hw⟩ := wordValue_surj M t
  refine ⟨w,?_⟩
  simpa [t,hg] using congrArg (fun z : transitionMonoid M => z.val x) hw

/-- Descending the faithful subgroup action need not be faithful;
its image as a permutation group is the needed subgroup. -/
def quotientPerm {M : Automaton Q α} {R : Setoid Q} (hR : Stable (R := R) M)
    {G : Subgroup (Equiv.Perm Q)}
    (hM : ∀ g : G, ((fun x : Q => g.val x) : Function.End Q) ∈ transitionMonoid M) :
    G →* Equiv.Perm (Quotient R) where
  toFun g := {
    toFun := liftValue M hR ⟨_, hM g⟩
    invFun := liftValue M hR ⟨_, hM g⁻¹⟩
    left_inv := by
      intro x
      refine Quotient.inductionOn x ?_
      intro q
      change Quotient.mk R ((g⁻¹ : G).val (g.val q)) = Quotient.mk R q
      exact congrArg (Quotient.mk R) (g.val.symm_apply_apply q)
    right_inv := by
      intro x
      refine Quotient.inductionOn x ?_
      intro q
      change Quotient.mk R (g.val ((g⁻¹ : G).val q)) = Quotient.mk R q
      exact congrArg (Quotient.mk R) (g.val.apply_symm_apply q)
  }
  map_one' := by
    ext x
    exact Quotient.inductionOn x (fun _ => rfl)
  map_mul' g k := by
    ext x
    exact Quotient.inductionOn x (fun _ => rfl)

theorem HasAbelianTransitiveUnits.quotient {M : Automaton Q α} {R : Setoid Q}
    (H : HasAbelianTransitiveUnits M) (hR : Stable (R := R) M) :
    HasAbelianTransitiveUnits (TruthMines.EDSStrongLogLinear.Quotients.quotient M hR) := by
  obtain ⟨G,hC,hM,hT⟩ := H
  let ψ := quotientPerm hR hM
  refine ⟨ψ.range,?_,?_,?_⟩
  · rintro ⟨_,g,rfl⟩ ⟨_,k,rfl⟩
    apply Subtype.ext
    change ψ g * ψ k = ψ k * ψ g
    rw [← map_mul, ← map_mul, hC g k]
  · rintro ⟨_,g,rfl⟩
    exact lift_mem M hR ⟨_,hM g⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q
    obtain ⟨g,hg⟩ := hT p q
    refine ⟨⟨ψ g,g,rfl⟩,?_⟩
    exact congrArg (Quotient.mk R) hg

end TruthMines.EDSAbelianUnits
