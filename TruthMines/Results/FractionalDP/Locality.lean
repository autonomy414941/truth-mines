module

public import TruthMines.Results.FractionalDP.Valid

/-!
# Only vertices within distance two can change value
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

variable {t d : ℕ} {S : Scheme V t d} {A : Rates t d}
    {w : V → ℝ} {P I : Finset V} {x y : V}

variable [Fintype V]

namespace Scheme

def closed (S : Scheme V t d) (x : V) := insert x (univ.filter (S.G.Adj x))

def zone (S : Scheme V t d) (x : V) := (S.closed x).biUnion S.closed

theorem reach (h : x = y ∨ S.G.Adj x y) : y ∈ S.closed x := by
  simpa [closed, eq_comm] using h

theorem two {z} (h : x = z ∨ S.G.Adj x z) (l : z = y ∨ S.G.Adj z y) :
    y ∈ S.zone x :=
  mem_biUnion.mpr ⟨z, reach h, reach l⟩

theorem zone_card {m : ℕ} (limit : ∀ i, #(S.closed i) ≤ m) (x : V) :
    #(S.zone x) ≤ m^2 := by
  apply card_biUnion_le.trans
  rw [sq]
  apply (sum_le_card_nsmul (S.closed x) (fun i => #(S.closed i)) m
    (fun i _ => limit i)).trans
  simpa using Nat.mul_le_mul_right m (limit x)

end Scheme

namespace Rates

omit [Fintype V] in
private theorem score_fixed {B : Finset V} {u : V → ℝ} (h : x ∉ B) (hy : u y = w y)
    (eq : ∀ j ∈ B, u j = w j) {G : SimpleGraph V} :
    A.score G B (insert x P) u y = A.score G B P w y := by
  have he : B ∩ insert x P = B ∩ P := by
    ext z
    simp only [mem_inter, mem_insert]
    grind
  have hc : credit G B (insert x P) u = credit G B P w := by
    unfold credit
    rw [he]
    refine sum_congr rfl fun i hi => ?_
    rw [eq i (mem_inter.mp hi).1]
    exact congrArg (w i * ·) (sum_congr rfl fun j hj => eq j (mem_filter.mp hj).1)
  unfold score balance
  have ee : ∑ i ∈ B, u i = ∑ i ∈ B, w i := sum_congr rfl eq
  rw [hc, hy, ee]

end Rates

theorem State.fixed (U : State V) (b : Bool) (far : y ∉ S.zone x) :
    (U.next A S x b).value A S y = U.value A S y := by
  have ne : y ≠ x := fun e => far (Scheme.two (Or.inl rfl) (Or.inl e.symm))
  have no : ¬S.G.Adj x y := fun e => far (Scheme.two (Or.inl rfl) (Or.inr e))
  have eq : A.score S.G (S.pred y) (insert x U.past) (A.play S.G U.past U.w x b) y =
      A.score S.G (S.pred y) U.past U.w y := by
    refine Rates.score_fixed (fun e => no (S.mem.mp e).1) (Rates.play_far no b) ?_
    intro j hj
    exact Rates.play_far (fun he => far (Scheme.two (Or.inr he) (Or.inr (S.mem.mp hj).1))) b
  cases b <;> simp only [State.value, State.next, mem_insert, ne, false_or, eq, ite_true,
    Bool.false_eq_true, ite_false]

end TruthMines.Results.FractionalDP
