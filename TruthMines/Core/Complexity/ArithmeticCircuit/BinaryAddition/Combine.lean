module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Signal
public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Budget

/-!
# Physically omitting a zero propagate at an addition gate

An absent right propagate needs no gate at all. A present right
propagate needs one AND and one XOR for the generate coordinate; a
third AND exists only when both propagate wires are present. The
optional wire is a property of input *positions*, never of their values.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition
open Brent

variable {n m T : ℕ} {D : ADag n m} {z : Fin n} {L R : List (Fin n)}

private theorem genPair (a : Packet D z L T) (b : Packet D z R T)
    (pr : Signal D (fun x y => (group x y R).p) T) :
    ∃ E : Expansion D 2 (T+2), Nonempty (Signal E.dag (fun x y => (group x y (L++R)).g) (T+2)) := by
  obtain ⟨F,⟨m⟩⟩ := andGate pr a.gen
  obtain ⟨G,⟨sum⟩⟩ := xorGate (b.gen.keep F.toBuilder) m
  let E := (F.follow G).relax (w':=2) le_rfl (t':=T+2) (by omega)
  refine ⟨E,⟨?_⟩⟩
  change Signal G.dag _ (T+2)
  exact (sum.later (by omega)).relabel (by intro x y; rw [group_append]; rfl)

private theorem mem_of_absent (a : Packet D z L T) (h : a.prop=none) : z∈L := by
  by_contra e
  have ha := a.absent
  simp [h,e] at ha

private theorem not_mem_of_present (a : Packet D z L T) {p} (h : a.prop=some p) : z∉L := by
  intro e
  have ha := a.absent
  simp [h,e] at ha

/-- Compile exactly the needed coordinates at the real physical clocks.
There is no hidden zero wire or operation supplied by a semantic identity. -/
theorem joinPackets (hn : 0<n) (a : Packet D ⟨0,hn⟩ L T) (b : Packet D ⟨0,hn⟩ R T) :
    ∃ E : Expansion D (gateWork ⟨0,hn⟩ (L++R)) (T+2),
      Nonempty (Packet E.dag ⟨0,hn⟩ (L++R) (T+2)) := by
  cases hb : b.prop with
  | none =>
    have hR := mem_of_absent b hb
    let E := (Expansion.ident D).relax (w':=gateWork ⟨0,hn⟩ (L++R)) (Nat.zero_le _)
      (t':=T+2) (Nat.zero_le _)
    refine ⟨E,⟨⟨?_,none,?_⟩⟩⟩
    · change Signal D _ (T+2)
      apply (b.gen.later (by omega : T≤T+2)).relabel
      intro x y
      simp [group_append,GP.join,zero_propagate hn x y R hR]
    · simp [hR]
  | some pr =>
    obtain ⟨E,⟨g⟩⟩ := genPair a b pr
    have hR := not_mem_of_present b hb
    cases ha : a.prop with
    | none =>
      have hL := mem_of_absent a ha
      let F := E.relax (w':=gateWork ⟨0,hn⟩ (L++R)) (by simp [gateWork,hL]) (t':=T+2) le_rfl
      exact ⟨F,⟨⟨g,none,by simp [hL]⟩⟩⟩
    | some pl =>
      have hL := not_mem_of_present a ha
      obtain ⟨G,⟨p⟩⟩ := andGate (pl.keep E.toBuilder) (pr.keep E.toBuilder)
      let F := (E.follow G).relax (w':=gateWork ⟨0,hn⟩ (L++R))
        (by simp [gateWork,hL,hR]) (t':=T+2) (by omega)
      refine ⟨F,⟨⟨g.keep G.toBuilder,some ?_,?_⟩⟩⟩
      · change Signal G.dag _ (T+2)
        exact (p.later (by omega)).relabel (by intro x y; rw [group_append]; rfl)
      · simp [hL,hR]

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
