module

public import TruthMines.Results.FourRendezvous.Balance
public import TruthMines.Core.Automata.ReachablePairs.Scales

/-!
# Uniform choices for the error terms

First fix the packing and degree parameters from the triple rendezvous
bound. Use a much finer precision for the rank estimate to absorb all
losses from the translated rectangles.
-/

@[expose] public section

open TruthMines.Core.Automata TruthMines.Core.Automata.ReachablePairs

namespace TruthMines.Results.FourRendezvous

private lemma precision {M n q : ℕ} (hM : 0 < M) (hq : 32*M ≤ q) (hn : q ≤ n) :
    8*(n/q+1) + n/steps q ≤ n/M := by
  have hp : 0 < q := by omega
  have h₁ := (Nat.mul_le_mul_right (n/q) hq).trans (Nat.mul_div_le n q)
  have h₂ : n/steps q ≤ n/q :=
    (loss_le hp (Nat.mul_div_le n (steps q))).trans
      (Nat.div_le_div_left (Nat.le_self_pow (by decide) _) hp)
  apply (Nat.le_div_iff_mul_le hM).mpr
  linarith only [h₁,Nat.mul_le_mul_right M h₂,hq,hn,Nat.zero_le n]

/-- Uniform finite bound on the time before four states meet in the
strongly connected case, above a fixed threshold. -/
lemma noFour_bound (k : ℕ) (hk : 0 < k) :
    ∃ N C : ℕ, 4 ≤ N ∧ ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), A.IsSynchronizing → A.IsStronglyConnected →
      N ≤ Fintype.card Q → ∀ T, NoFour A T →
      18*k*T ≤ (4*k+5)*Fintype.card Q^2 + C*Fintype.card Q := by
  obtain ⟨D, hp⟩ := exists_uniform_scale_parameters k hk
  let q := 32*(D+1)
  let Z := steps q
  let C := 200*k + k*(300 + 72*Z)*6^Z*D
  have hq : 4 ≤ q := by unfold q; omega
  refine ⟨q,C,hq,?_⟩
  intro Q α _ _ _ A hsync hsc hn T hT
  let n := Fintype.card Q
  change q ≤ n at hn
  have hn' : 0 < n := by omega
  obtain ⟨b,h,M,P,hM,hb,herr,hsmall,hsep,hP,hscale,hcost⟩ := hp n hn'
  have hMD : M ≤ D := by
    have hu : 3^M*n ≤ D*n := (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans hscale
    exact (Nat.lt_pow_self (by decide : 1 < 3)).le.trans (Nat.le_of_mul_le_mul_right hu hn')
  have hr := precision hM (show 32*M ≤ q by unfold q; omega) hn
  have hZ : 0 < Z := steps_pos (by omega)
  obtain ⟨L,hL,hu,hslow⟩ := slow_growth_at A (2*P+n) (by decide : 0 < 6) hZ
  have hs : 2*P+n ≤ D*n :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^M)).trans hscale
  have hD : L ≤ 6^Z*D*n := hu.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hs)
  have ht := noFour_at_scale hsync hsc (hq.trans hn) hT hL hslow (by omega : 0 < q)
    (Nat.mul_div_le n Z) hr hb herr hsmall hsep hP
  change 18*T ≤ 4*n^2 + 18*(12*(n/M)+4*h+b^b*(6*(n/M))+6)*n + (300+72*Z)*L at ht
  change 18*k*T ≤ (4*k+5)*n^2 + C*n
  unfold C
  linarith only [Nat.mul_le_mul_left k ht,Nat.mul_le_mul_right n hcost,
    Nat.mul_le_mul_left (k*(300+72*Z)) hD,Nat.zero_le (k*n),Nat.zero_le (n^2)]

end TruthMines.Results.FourRendezvous
