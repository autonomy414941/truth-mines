module

public import TruthMines.Results.SubcubicSynchronization.Rigidity
public import TruthMines.Core.Automata.MassBalance.Balanced

/-!
# No positive quadratic charge per loss in the transitive case

The balance estimate and the placement estimate both use a constant
fraction of the quadratic scale. Choose the fraction after fixing
the required accuracy, then take n beyond the placement cutoff.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement

open TruthMines.Core.Automata.MassBalance

namespace TruthMines.Results.SubcubicSynchronization

def width (k : ℕ) := 10*k+1

def period (k : ℕ) := 4 * (scale (width k)^2 + 4) * variationBound k

def onset (k : ℕ) :=
  50*k + width k + period k + cut (width k) (scale (width k)*height k) (period k)

private lemma time {k n : ℕ} (hk : 0 < k) (hn : period k ≤ n) :
    0 < period k ∧
    4 * variationBound k * (n + n^2/period k + 1) ≤ n^2 ∧
    scale (width k)^2 * variationBound k * (n + n^2/period k + 1) ≤ n^2 := by
  have hp : 0 < period k := by unfold period variationBound; positivity
  have hh : period k * (n + n^2/period k + 1) ≤ 3*n^2 := by
    have hu := Nat.div_mul_le_self (n^2) (period k)
    have hl := Nat.mul_le_mul_right n hn
    have he : n ≤ n*n := Nat.le_mul_of_pos_left _ (hp.trans_le hn)
    linarith only [hu,hl,he,hn]
  refine ⟨hp,?_⟩
  generalize n + n^2/period k + 1 = t at hh ⊢
  unfold period at hh
  have hz : 0 ≤ scale (width k)^2 * variationBound k * t := Nat.zero_le _
  have hx : 0 ≤ variationBound k * t := Nat.zero_le _
  constructor <;> linarith only [hh,hz,hx]

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {S J : Finset Q} {p : Q → ℝ} {w : List α} {k : ℕ}

theorem no_charge (h : Transitive A) (hs : A.IsSynchronizing)
    (hk : 0 < k) (hn : onset k ≤ Fintype.card Q)
    (hd : Fintype.card Q ≤ k*#S) : ¬ Slow A k S := by
  intro H
  let n := Fintype.card Q
  have hn' : 0 < n := Fintype.card_pos
  unfold onset at hn
  obtain ⟨hq,hl,ht⟩ := time (n := n) hk (by unfold n; omega)
  obtain ⟨p,w,J,T,_⟩ := H.balanced hk (by omega) hd hl
  obtain ⟨j,hj⟩ := T.nonempty
  have hb : Stable A (A.preimage {j} w) p (A.pushMap w p j) (width k) (period k) := by
    intro v hv
    have ha := accuracy hn' hv ht (T.variation _ hj v hv)
    rwa [push_preimage] at ha
  have hz : A.pushMap w p j + 1 ≤ (height k:ℝ) := by
    unfold height
    push_cast
    linarith only [(T.load j hj).2]
  exact hb.impossible h hs hq (by unfold height; omega) (by omega) T.nonneg hz
    (T.load j hj).1 (Nat.lt_succ_iff.mpr (T.small j hj)) (by omega)

end TruthMines.Results.SubcubicSynchronization
