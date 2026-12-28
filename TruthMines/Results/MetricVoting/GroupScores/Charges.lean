module

public import TruthMines.Results.MetricVoting.GroupScores.Uncrossing
import TruthMines.Results.MetricVoting.GroupScores.Packing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted excess over the common baseline

These inequalities apply to individual groups on one ballot. For the
distinguished groups we retain a residual integral until they are summed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {C : Type} [Fintype C] {P : C → ℕ} {f : Tables} {S : Finset C}

def Tables.excess (f : Tables) (p : C → ℝ) (P : C → ℕ) (S : Finset C) (w : ℝ) : ℝ :=
  w * f.score p P S - value (-f.J) p P S

theorem small_pos {s : ℝ} (hs : 0 < s) : 0 < smallWeight s := by
  unfold smallWeight
  positivity

theorem small_cap {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 1/4) : smallWeight s ≤ cap := by
  unfold smallWeight cap
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem net_value (f : Tables) (P : C → ℕ) (p : C → ℝ) (S : Finset C) (K : ℝ) :
    value (f.net K) p P S = value (-f.J) p P S - K * value f.Q p P S := by
  unfold value
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [inc, Tables.net, Pi.neg_apply]
  ring

private theorem excess_eq (p : Lottery C) (hP : Function.Injective P)
    (f : Tables) (S : Finset C) (w K : ℝ) :
    f.excess p.prob P S w =
      w * (f.A (left p.prob P S) + f.L - f.T (right p.prob P S) - f.Q (right p.prob P S))
      + f.J 1 - f.J (right p.prob P S)
      + (w - K) * value f.Q p.prob P (rest P S)
      - value (f.net K) p.prob P (rest P S) := by
  rw [Tables.excess, Tables.score, rest_value p hP f.Q S, rest_value p hP (-f.J) S,
    net_value]
  simp only [Pi.neg_apply]
  ring

theorem small_excess (p : Lottery C) (hP : Function.Injective P)
    (hf : f.Checks) (hs : 0 < mass p.prob S) (hle : mass p.prob S ≤ 1/4) :
    f.excess p.prob P S (smallWeight (mass p.prob S)) ≤
      if right p.prob P S = 1 then 0 else f.h (mass p.prob S) := by
  let w := smallWeight (mass p.prob S)
  have hc := hf.partition.small _ _ _ hs.le hle (left_nonneg p P S) (left_le p P S)
    (le_right p P S) (right_le_one p P S)
  have h := rest_lower p hP (hf.partition.inc_net w (small_pos hs).le (small_cap hs.le hle)) S
  rw [excess_eq p hP f S _ w]
  unfold inc Tables.net at h
  unfold Tables.packed at hc
  rw [show left p.prob P S + right p.prob P S - (1 - mass p.prob S) =
    left p.prob P S + (mass p.prob S + right p.prob P S - 1) by ring] at hc
  unfold Tables.net
  dsimp only [w] at *
  linarith only [h, hc]

theorem large_excess (p : Lottery C) (hP : Function.Injective P) (hf : f.Checks)
    (hs : 4/5 ≤ mass p.prob S) :
    f.excess p.prob P S cap ≤ f.J 1 - cap * f.T (right p.prob P S) := by
  have hsub : below P S ⊆ Sᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp below_disjoint hi)
  have hout : value (f.net cap) p.prob P Sᶜ ≤ value (f.net cap) p.prob P (below P S) := by
    have hneg : value (f.net cap) p.prob P (Sᶜ \ below P S) ≤ 0 :=
      sum_nonpos fun i _ => hf.partition.net_sign _ _ (rank_nonneg p P i) (p.nonneg i)
        (rank_add_le p P i)
    unfold value at *
    exact (sum_sdiff hsub).symm.trans_le (add_le_of_nonpos_left hneg)
  rw [initial_value hP _ _ below_initial] at hout
  have ht := value_compl hP (f.net cap) p S
  rw [net_value f P p.prob S] at ht
  have hl := hf.partition.large _ (left_nonneg p P S) (by linarith [left_le p P S])
  unfold Tables.excess Tables.score left at *
  simp only [Tables.net, hf.partition.J0, hf.Q0] at hout ht
  linarith only [hl, ht, hout]

/-- Comparison with (12) before combining the residual integrals. -/
private theorem correction_aux (p : Lottery C) (hP : Function.Injective P) (hf : f.Checks)
    (S : Finset C) (x : ℝ) {w K : ℝ} (hw : w ≤ K) :
    let l := mass p.prob S + right p.prob P S - 1
    f.excess p.prob P S w + value (f.net K) p.prob P (rest P S) ≤
      f.correction K w (left p.prob P S) (right p.prob P S) x l +
        inc (f.net K) (max (left p.prob P S) x) l := by
  have h := mul_le_mul_of_nonneg_left (rest_lower p hP hf.inc_Q S) (sub_nonneg.mpr hw)
  dsimp only
  rw [excess_eq p hP f S w K]
  unfold inc at h
  unfold Tables.correction
  linarith only [h]

theorem distinguished_excess (p : Lottery C) (hP : Function.Injective P) (hf : f.Checks)
    (I : Finset (Finset C)) (hne : ∀ S ∈ I, S.Nonempty)
    (hd : (I : Set (Finset C)).PairwiseDisjoint id)
    {K : ℝ} (hk : 0 ≤ K) (hk' : K ≤ cap) (w : Finset C → ℝ)
    (hw : ∀ S ∈ I, w S ≤ K) :
    let l := fun S => mass p.prob S + right p.prob P S - 1
    ∑ S ∈ I, f.excess p.prob P S (w S) ≤
      ∑ S ∈ I, f.correction K (w S) (left p.prob P S) (right p.prob P S)
        (offset l (keyOf P) I S) (l S) := by
  intro l
  have hd' : (I : Set (Finset C)).PairwiseDisjoint (rest P) :=
    fun _ hi _ hj hij => (hd hi hj hij).mono sdiff_subset sdiff_subset
  have hpack := pack_groups p hP (hf.partition.inc_net K hk hk') (rest P) l
    (left p.prob P) (keyOf P) I hd' (fun S _ => (rest_mass p P S).symm)
    (key_inj hP hne hd) (fun _ hs _ _ => key_order p (hne _ hs))
    (fun S _ => ⟨left_nonneg p P S, mass_le_one p _⟩)
    (fun _ _ _ hi => left_le_rank p P (mem_sdiff.mp hi).1)
  have hsum := sum_le_sum (s := I) fun S hS =>
    correction_aux p hP hf S (offset l (keyOf P) I S) (hw S hS)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  exact le_of_add_le_add_right
    (hsum.trans (add_le_add_right hpack _))

end TruthMines.MetricVoting.GroupScores
