module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Reconstruction

/-!
# The two all-width Ladner--Fischer prefix constructions

The construction is uniform in the gate array that already supplies its
input ports: even a folded odd input can have any physical arrival time
up to the input deadline. Only strictly smaller widths are used.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Prefix
open Brent

variable {K V : Type*} [CommRing K]

/-- Simultaneously realize every ordered prefix using a tight network and
a one-tick-relaxed network whose *final* port stays tight. -/
theorem networks (n : ℕ) (hn : 0<n) : ∀ {m : ℕ} (D : CircuitDag K V m)
    (X : List (LiveWire D)) (U : ℕ), X.length=n → By (tick D) X U →
    Nonempty (Run D X (counts n).1 (U+Nat.clog 2 n) (U+Nat.clog 2 n)) ∧
    Nonempty (Run D X (counts n).2 (U+Nat.clog 2 n+1) (U+Nat.clog 2 n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m D X U hlen hX
    by_cases hn1 : n=1
    · rw [hn1] at hlen ⊢
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen
      subst X
      obtain ⟨one⟩ := single x U (hX x (by simp))
      have c : counts 1=(0,0) := by rw [counts]; decide
      rw [c]
      have log1 : Nat.clog 2 1=0 := by decide
      simpa only [log1,Nat.add_zero] using
        (show Nonempty (Run D [x] 0 U U) ∧ Nonempty (Run D [x] 0 (U+1) U) from
          ⟨⟨one⟩,⟨one.relax le_rfl (Nat.le_succ _) le_rfl⟩⟩)
    · have hN : 2≤n := by omega
      let a := (n+1)/2
      let b := n/2
      let L := X.take a
      let R := X.drop a
      have ha : 0<a := by dsimp [a]; omega
      have hb : 0<b := by dsimp [b]; omega
      have al : a<n := by dsimp [a]; omega
      have bl : b<n := by dsimp [b]; omega
      have la : L.length=a := by simp [L,hlen,min_eq_left (Nat.le_of_lt al)]
      have rb : R.length=b := by simp [R,hlen,a,b]; omega
      have lpos : L≠[] := by intro h; rw [h] at la; simp at la; omega
      have splitEq : L++R=X := List.take_append_drop ..
      have hL : By (tick D) L U := fun z hz => hX z (List.mem_of_mem_take hz)
      have hR : By (tick D) R U := fun z hz => hX z (List.mem_of_mem_drop hz)
      obtain ⟨_,⟨left⟩⟩ := ih a al ha D L U la hL
      obtain ⟨⟨right⟩,_⟩ := ih b bl hb left.ext.dag (R.map left.ext.keep) U
        (by simpa using rb) (By.keep left.ext hR)
      have ⟨ah,bh⟩ := half_clocks hN
      change Nat.clog 2 a+1=Nat.clog 2 n at ah
      change Nat.clog 2 b+1≤Nat.clog 2 n at bh
      obtain ⟨tight⟩ := tightJoin left lpos right (by omega)
      obtain ⟨P⟩ := makeLayer (pairRequests X) (U+1) (pair_clock _ _ _ hX)
      have pl : P.out.length=a := by
        simpa only [List.length_map,pair_length,hlen] using congrArg List.length P.words
      obtain ⟨⟨scanned⟩,_⟩ := ih a al ha P.ext.dag P.out (U+1) pl P.ready
      obtain ⟨relaxed⟩ := relaxedJoin (by omega) hX
        (Nat.le_add_right (U+1) (Nat.clog 2 a)) P scanned
      have cs := counts_step hN
      change counts n = ((counts a).2 + (counts b).1 + b,(counts a).1 + pairWork n) at cs
      rw [cs]
      constructor
      · rw [← splitEq]
        exact ⟨tight.relax (by simp [rb]) (by omega) (by omega)⟩
      · exact ⟨relaxed.relax (by simp [hlen]) (by omega) (by omega)⟩

end TruthMines.Core.Complexity.DivisionFree.Prefix
