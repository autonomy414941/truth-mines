module

public import TruthMines.Results.SparseSeries.Statement
public import TruthMines.Results.SparseSeries.Clocks

/-!
# Selecting quotients

The list of shifts at one precision has exponents of total degree
between two fixed multiples of the scale. On the sampling filter
this makes each quotient constant. The lower cutoff ensures that
at least one quotient can pay back the common scaling.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)
open scoped Classical Topology

variable {I J : Type} [Fintype I] [Fintype J] {L p : ℕ}

theorem le_weight (v : I → ℕ) (i : I) : v i ≤ weight v :=
  single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)

def cutoff (I : Type) [Fintype I] (L p : ℕ) := (Fintype.card I + 1) * (p * L)

theorem cutoff_pos (I : Type) [Fintype I] (hL : 0 < L) (hp : 0 < p) :
    0 < cutoff I L p := by unfold cutoff; positivity

variable [Sampling] {u : ℕ → J → I → ℕ}

def Band (A : ℕ) (u : ℕ → J → I → ℕ) : Prop :=
  ∃ W : ℕ, ∀ᶠ n in along, ∀ j, A * n ≤ weight (u n j) ∧ weight (u n j) ≤ W * n

theorem Band.select (hu : Band (cutoff I L p) u) (hL : 0 < L) (hp : 0 < p)
    (a : J → ℕ) (j : J) : ∃ q : I → ℕ, (∃ i, p ≤ q i) ∧
      ∀ᶠ n in along, carry (u n) (L*n) a j = q := by
  obtain ⟨W,hW⟩ := hu
  have he : ∃ q : I → Fin (W+1), ∀ᶠ n in along,
      carry (u n) (L*n) a j = fun i => (q i).val := by
    apply Ultrafilter.eventually_exists_iff.mp
    filter_upwards [hW, (eventually_gt_atTop 0).filter_mono along_le] with n hn hn'
    have hD := Nat.mul_pos hL hn'
    refine ⟨fun i => ⟨_, ?_⟩, rfl⟩
    rw [Nat.div_lt_iff_lt_mul hD, Nat.succ_mul, add_comm _ (L*n)]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mod_lt _ hD) (((le_weight _ _).trans (hn j).2).trans
      (Nat.mul_le_mul_left W (Nat.le_mul_of_pos_left n hL)))
  obtain ⟨q,hq⟩ := he
  refine ⟨fun i => (q i).val, ?_, hq⟩
  obtain ⟨n,he',hn,hn'⟩ :=
    (hq.and (hW.and ((eventually_gt_atTop 0).filter_mono along_le))).exists
  rw [← he']
  by_contra! h
  have hD := Nat.mul_pos hL hn'
  have hb (i : I) : u n j i ≤ p * (L*n) :=
    (Nat.le_add_left _ _).trans ((Nat.div_lt_iff_lt_mul hD).mp (h i)).le
  have ht := sum_le_card_nsmul univ (u n j) _ (fun i _ => hb i)
  rw [card_univ, smul_eq_mul] at ht
  have hc := (hn j).1.trans ht
  unfold cutoff at hc
  rw [mul_assoc, mul_assoc, Nat.succ_mul] at hc
  exact (Nat.lt_add_of_pos_right (Nat.mul_pos hp hD)).not_ge hc

end TruthMines.SparseSeries
