module

public import TruthMines.Results.SubcubicSynchronization.Rigidity

/-!
# No positive quadratic charge per loss in the transitive case

The balance estimate and the placement estimate both use a constant
fraction of the quadratic scale. Choose the fraction after fixing
the required accuracy, then take n beyond the placement cutoff.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement

namespace TruthMines.Results.SubcubicSynchronization

def width (k : ℕ) := 10*k+1

def height (k : ℕ) := 1000*k+2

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

lemma accuracy {n D v L V : ℕ} {a b : ℝ} (hn : 0 < n) (hv : v ≤ L)
    (ht : D^2 * V * (L+1) ≤ n^2)
    (hh : (n:ℝ)^2 * (a-b)^2 ≤ V * ((v:ℝ)+1)) :
    (D:ℝ)*b-1 ≤ D*a ∧ (D:ℝ)*a ≤ D*b+1 := by
  have hl : (D:ℝ)^2 * V * ((v:ℝ)+1) ≤ (n:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left (D^2*V) (Nat.succ_le_succ hv)).trans ht
  have he : ((D:ℝ)*a-D*b)^2 ≤ (1:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^2 by positivity)
    linarith only [hl,mul_le_mul_of_nonneg_left hh (sq_nonneg (D:ℝ))]
  obtain ⟨hl,hu⟩ := abs_le_of_sq_le_sq' he zero_le_one
  constructor <;> linarith only [hl,hu]

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {S J : Finset Q} {p : Q → ℝ} {w : List α} {k : ℕ}

omit [Nonempty Q] in
lemma push_preimage (A : Automaton Q α) (p : Q → ℝ) (v w : List α) (j : Q) :
    push A p (v++w) j = ∑ x ∈ A.preimage (A.preimage {j} w) v, p x := by
  have he : A.preimage (A.preimage {j} w) v =
      univ.filter (fun x => A.eval x (v++w) = j) := by ext; simp
  rw [he,sum_filter]
  rfl

theorem no_charge (h : Transitive A) (hs : A.IsSynchronizing)
    (hk : 0 < k) (hn : onset k ≤ Fintype.card Q)
    (hd : Fintype.card Q ≤ k*#S) : ¬ Slow A k S := by
  intro H
  let n := Fintype.card Q
  have hn' : 0 < n := Fintype.card_pos
  unfold onset at hn
  obtain ⟨hq,hl,ht⟩ := time (n := n) hk (by unfold n; omega)
  obtain ⟨p,w,J,T,_⟩ := H.balanced hk (by omega) hd hl
  have he : J.Nonempty := by
    have hh := T.many
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero] at hh
    exact hn'.not_ge hh
  obtain ⟨j,hj⟩ := he
  have hb : Stable A (A.preimage {j} w) p (push A p w j) (width k) (period k) := by
    intro v hv
    have ha := accuracy hn' hv ht (T.variation _ hj v hv)
    rwa [push_preimage] at ha
  have hz : push A p w j + 1 ≤ (height k:ℝ) := by
    unfold height
    push_cast
    linarith only [(T.load j hj).2]
  exact hb.impossible h hs hq (by unfold height; omega) (by omega) T.nonneg hz
    (T.load j hj).1 (Nat.lt_succ_iff.mpr (T.small j hj)) (by omega)

end TruthMines.Results.SubcubicSynchronization
