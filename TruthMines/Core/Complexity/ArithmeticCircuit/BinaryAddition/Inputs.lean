module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Combine

/-!
# Preparing the supplied input digits on one shared gate array

Each given pair of input bits uses one XOR and one AND in the first
physical layer. The XOR is saved separately for its final sum output;
at digit zero the grouped propagate is absent, not a newly built zero.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition
open Brent

variable {n m : ℕ}

def parity (i : Fin n) : Meaning n := fun x y => x.getLsbD i.val ^^ y.getLsbD i.val

theorem oneDigit (D : ADag n m) (hn : 0<n) (i : Fin n) :
    ∃ E : Expansion D 2 1, Nonempty (Signal E.dag (parity i) 1 × Packet E.dag ⟨0,hn⟩ [i] 1) := by
  let a := Signal.input D false i
  let b := Signal.input D true i
  obtain ⟨F,⟨g⟩⟩ := andGate a b
  obtain ⟨G,⟨p⟩⟩ := xorGate (a.keep F.toBuilder) (b.keep F.toBuilder)
  let E := (F.follow G).relax (w':=2) le_rfl (t':=1) le_rfl
  have gen : Signal G.dag (fun x y => (group x y [i]).g) 1 :=
    (g.keep G.toBuilder).relabel (by intro x y; rw [group_single]; rfl)
  have orig : Signal G.dag (parity i) 1 := p
  refine ⟨E,⟨orig,?_⟩⟩
  by_cases hi : i.val=0
  · have he : (⟨0,hn⟩ : Fin n)=i := Fin.ext hi.symm
    exact ⟨gen,none,by simp [he]⟩
  · have he : (⟨0,hn⟩ : Fin n)≠i := by intro e; exact hi (congrArg Fin.val e).symm
    have val : Signal G.dag (fun x y => (group x y [i]).p) 1 :=
      orig.relabel (by intro x y; simp [group_single,digit,hi,parity])
    exact ⟨gen,some val,by simp [he,Option.isSome]⟩

structure Prepared (D : ADag n m) (hn : 0<n) (k : ℕ) where
  ext : Expansion D (2*k) 1
  raw : ∀ (i : Fin n), i.val<k → Signal ext.dag (parity i) 1
  packet : ∀ (i : Fin n), i.val<k → Packet ext.dag ⟨0,hn⟩ [i] 1

theorem prepare (D : ADag n m) (hn : 0<n) (k : ℕ) (hk : k≤n) :
    Nonempty (Prepared D hn k) := by
  induction k with
  | zero =>
    exact ⟨⟨(Expansion.ident D).relax le_rfl (by decide),fun i hi => False.elim (by omega),
      fun i hi => False.elim (by omega)⟩⟩
  | succ k ih =>
    obtain ⟨P⟩ := ih (by omega)
    let j : Fin n := ⟨k,by omega⟩
    obtain ⟨F,⟨v,p⟩⟩ := oneDigit P.ext.dag hn j
    let E := (P.ext.follow F).relax (w':=2*(k+1)) (by omega) (t':=1) (by decide)
    refine ⟨⟨E,?_,?_⟩⟩
    · intro i hi
      by_cases h : i.val<k
      · exact (P.raw i h).keep F.toBuilder
      · have eq : i=j := Fin.ext (by dsimp [j]; omega)
        subst i; exact v
    · intro i hi
      by_cases h : i.val<k
      · exact (P.packet i h).keep F.toBuilder
      · have eq : i=j := Fin.ext (by dsimp [j]; omega)
        subst i; exact p

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
