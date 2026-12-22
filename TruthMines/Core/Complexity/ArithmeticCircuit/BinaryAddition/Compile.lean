module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Inputs

/-!
# Translating the actual ordered product gates into carry groups

Each previous source gate maps to one certified pair of target ports. A
shared source result is lifted, not re-created, when another gate reads
it. The size budget counts indices in the source array and the physical
horizon follows its largest original path rather than its declaration order.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition
open Brent Prefix

variable {K : Type*} {n m k : ℕ}

structure Built (D : ADag n m) (hn : 0<n) (S : CircuitDag K (Fin n) k) where
  ext : Expansion D (totalWork ⟨0,hn⟩ S) (2*horizon S+1)
  gates (i : Fin k) : Packet ext.dag ⟨0,hn⟩ (word S (.inr (.inr i)))
    (2*arrival S (.inr (.inr i))+1)

variable {D : ADag n m} {hn : 0<n} {S : CircuitDag K (Fin n) k}

def Built.get (r : Built D hn S) (orig : ∀ i : Fin n, Packet D ⟨0,hn⟩ [i] 1)
    (w : WireRef K (Fin n) k) (hw : atomOrGate w) :
    Packet r.ext.dag ⟨0,hn⟩ (word S w) (2*arrival S w+1) := by
  rcases w with i | (c | j)
  · exact (orig i).keep r.ext.toBuilder
  · exact False.elim hw
  · exact r.gates j

theorem compileGroups (D : ADag n m) (hn : 0<n) (orig : ∀ i : Fin n, Packet D ⟨0,hn⟩ [i] 1)
    (S : CircuitDag K (Fin n) k) (hp : ProductOnly S) (ha : atomicGates S) :
    Nonempty (Built D hn S) := by
  induction S with
  | nil =>
    refine ⟨⟨(Expansion.ident D).relax (by simp [totalWork]) (by simp [horizon]),fun i => i.elim0⟩⟩
  | @snoc k S op l r ih =>
    obtain ⟨hp,rfl⟩ := hp
    obtain ⟨ha,hl,hr⟩ := ha
    obtain ⟨P⟩ := ih hp ha
    let t := 2*max (arrival S l) (arrival S r)+1
    let a := (P.get orig l hl).later (u:=t) (by dsimp [t]; omega)
    let b := (P.get orig r hr).later (u:=t) (by dsimp [t]; omega)
    obtain ⟨G,⟨v⟩⟩ := joinPackets hn a b
    let E := (P.ext.follow G).relax (w':=totalWork ⟨0,hn⟩ (.snoc S .mul l r))
        (by rw [total_step]) (t':=2*horizon (.snoc S .mul l r)+1)
        (by rw [horizon]; dsimp [t]; omega)
    refine ⟨⟨E,?_⟩⟩
    intro i
    induction i using Fin.lastCases with
    | last =>
      change Packet G.dag _ (word (.snoc S .mul l r) (.inr (.inr (Fin.last k))))
        (2*arrival (.snoc S .mul l r) (.inr (.inr (Fin.last k)))+1)
      rw [word_last,arrival_last]
      have eq : 2*(max (arrival S l) (arrival S r)+1)+1=t+2 := by dsimp [t]; omega
      rw [eq]; exact v
    | cast j =>
      change Packet G.dag _ (word (.snoc S .mul l r) (WireRef.weaken (.inr (.inr j))))
        (2*arrival (.snoc S .mul l r) (WireRef.weaken (.inr (.inr j)))+1)
      rw [word_weaken,arrival_weaken]
      exact (P.gates j).keep G.toBuilder

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
