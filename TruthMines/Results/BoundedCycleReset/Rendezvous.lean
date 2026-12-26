module

public import TruthMines.Results.BoundedCycleReset.Scale
public import TruthMines.Results.BoundedCycleReset.Fibers

/-!
# Rendezvous on any specified cycle

Construct the process for an arbitrary system of cycles. At the
chosen scale this gives a word whose fiber has large density even
when tested on one designated cycle.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Results.TwoCycleReset

namespace TruthMines.Results.BoundedCycleReset

variable {Q α ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [Nonempty ι]
    {A : Automaton Q α} {c : α} {X : ι → Finset Q} {R k N : ℕ}

theorem Decomposition.rendezvous (H : Decomposition A c X) (hc : A.IsStronglyConnected)
    (hs : A.IsSynchronizing) (h : Scale R k N)
    (hr : Fintype.card ι ≤ R) (hn : Fintype.card Q ≤ N)
    (hk : k^2 < Fintype.card Q) (j : ι) :
    ∃ (w : List α) (y : Q), w.length ≤ width Q ι * (N/k+N/k) ∧
      k^2 * #(X j) < Fintype.card Q * #(X j ∩ A.preimage {y} w) := by
  obtain ⟨m,u,S⟩ := spanning A c X
  obtain ⟨U,G⟩ := H.grid
  let B := R^2*N
  let D := total A c X u
  have hp (i l) : 0 < D i l := S.positive H hc i l
  have hm : 0 < m := by
    have hpos : 0 < ∑ l, D j l := sum_pos (fun l _ => hp _ _) univ_nonempty
    rw [show ∑ l, D j l = m * #(X j) from H.total_sum u j] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  have hb : 0 < B := Nat.mul_pos (Nat.pow_pos h.rpos) (h.pos.trans_le h.le)
  have hl (i) : m * #(X i) ≤ B :=
    Nat.mul_le_mul (S.size.trans (Nat.pow_le_pow_left hr _)) ((card_le_univ _).trans hn)
  have hd (i) : ∑ l, D i l ≤ B := (H.total_sum u i).trans_le (hl i)
  obtain ⟨z,hz,hbal⟩ := balance D hb hp hd
  let Z := ∑ i, z i * #(X i)
  have hZ : 0 < Z := sum_pos (fun i _ => Nat.mul_pos (hz i).1 (H.length_pos i)) univ_nonempty
  have hZ' : Z ≤ Fintype.card ι * (B^(4^Fintype.card ι)*Fintype.card Q) := by
    have hu := sum_le_sum (s := univ) (fun i _ => Nat.mul_le_mul (hz i).2 (card_le_univ (X i)))
    simpa only [Z,sum_const,card_univ,smul_eq_mul] using hu
  let p := fun i => (z i:ℚ) * #(X i) / Z
  have C : Chain (trans A c X u) p B :=
    make_chain hm H.length_pos (fun i => (hz i).1) hp (H.total_sum u) hl hb hbal rfl hZ
  have P := H.process G S hm C hZ (z := z) (fun _ => rfl) hs
  obtain ⟨x,⟨w,y,hw,rfl⟩,hx⟩ := h.grow hn hr hk hZ' P j
  refine ⟨w,y,hw,?_⟩
  have hj : (0:ℚ) < #(X j) := by exact_mod_cast H.length_pos j
  rw [scaled,lt_div_iff₀ hj] at hx
  unfold counts at hx
  exact_mod_cast hx

end TruthMines.Results.BoundedCycleReset
