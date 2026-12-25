module

public import TruthMines.Results.GraphReconstruction.Reconstruction
public import Mathlib.Tactic.LinearCombination

/-!
# Sampling a distinguishing set

Sample coordinates with replacement. A block of twice the integer part of
n/d coordinates misses a prescribed set of at least d coordinates in at most
half the lists. Just over twice the number of binary digits of n such blocks
suffice to hit all large neighbourhood differences simultaneously.
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

private theorem miss_one {n d : ℕ} (hd : 0 < d) (hle : d ≤ n) :
    2 * (n - d) ^ (2 * (n / d)) ≤ n ^ (2 * (n / d)) := by
  have hn := lt_of_lt_of_le hd hle
  have hb (t : ℕ) : (n - d) ^ t * (n + t * d) ≤ n ^ t * n := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h : (n - d) * (n + (t + 1) * d) ≤ (n + t * d) * n := by
        have h1 := Nat.sub_add_cancel hle
        calc
          _ ≤ (n - d) * (n + (t + 1) * d) + d * d * (t + 1) := Nat.le_add_right _ _
          _ = (n + t * d) * n := by
            linear_combination (n + (t + 1) * d) * h1
      rw [pow_succ, pow_succ n, mul_assoc]
      refine (Nat.mul_le_mul_left _ h).trans ?_
      simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_right n ih
  let t := 2 * (n / d)
  have ht : n ≤ t * d := by
    have hu := Nat.lt_div_mul_add (a := n) hd
    have hv := Nat.mul_le_mul_right d ((Nat.le_div_iff_mul_le hd).mpr
      (show 1 * d ≤ n by simpa using hle))
    unfold t
    rw [mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = (n - d) ^ t * (n + n) := by unfold t; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.add_le_add_left ht n)).trans
      (by rw [mul_comm n]; exact hb t)

private theorem miss_pairs {n d : ℕ} (hd : 0 < d) (hle : d ≤ n) :
    n ^ 2 * (n - d) ^ (2 * (n / d) * (2 * bits n + 1)) <
      n ^ (2 * (n / d) * (2 * bits n + 1)) := by
  have he : n ^ 2 < 2 ^ (2 * bits n + 1) := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (le_two_pow_bits n) 2)
    rw [← pow_mul, Nat.mul_comm (bits n)]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  rw [pow_mul (n - d), pow_mul n]
  by_cases hz : n - d = 0
  · have hq : 0 < n / d := Nat.div_pos hle hd
    rw [hz, zero_pow (by positivity), zero_pow (by positivity), mul_zero]
    exact Nat.pow_pos (Nat.pow_pos (hd.trans_le hle))
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right he (by positivity))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (miss_one hd hle) _

variable {V : Type*} [Fintype V]

/-- Positions where the two open neighbourhoods differ, including the
endpoints themselves when they are adjacent. -/
def differences (G : SimpleGraph V) (x y : V) : Finset V :=
  univ.filter fun z => ¬(G.Adj z x ↔ G.Adj z y)

theorem mem_differences {G : SimpleGraph V} {x y z : V} :
    z ∈ differences G x y ↔ ¬(G.Adj z x ↔ G.Adj z y) := by
  simp only [differences, mem_filter, mem_univ, true_and]

/-- A short list hits every neighbourhood difference of cardinality at least d. -/
theorem sample (G : SimpleGraph V) {d : ℕ} (hd : 0 < d) :
    ∃ A : Finset V, A.card ≤ 2 * (Fintype.card V / d) * (2 * bits (Fintype.card V) + 1) ∧
      ∀ x y, signature G A x = signature G A y → (differences G x y).card < d := by
  let n := Fintype.card V
  by_cases hle : d ≤ n
  case neg => exact ⟨∅, Nat.zero_le _, fun x y _ => lt_of_le_of_lt (card_le_univ _) (lt_of_not_ge hle)⟩
  let k := 2 * (n / d) * (2 * bits n + 1)
  let P := (univ : Finset (V × V)).filter fun p => d ≤ (differences G p.1 p.2).card
  let miss (p : V × V) : Finset (Fin k → V) :=
    univ.image (fun (t : Fin k → ↥(differences G p.1 p.2)ᶜ) i => (t i).val)
  have hm (p : V × V) (hp : p ∈ P) : (miss p).card ≤ (n - d) ^ k := by
    have h := (mem_filter.mp hp).2
    refine le_trans card_image_le ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_compl]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left h n) k
  have hcard : (P.biUnion miss).card < (univ : Finset (Fin k → V)).card := by
    calc
      _ ≤ ∑ p ∈ P, (miss p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ P, (n - d) ^ k := sum_le_sum hm
      _ = P.card * (n - d) ^ k := by rw [sum_const, smul_eq_mul]
      _ ≤ n ^ 2 * (n - d) ^ k := by
        apply Nat.mul_le_mul_right
        exact (card_filter_le _ _).trans (by simp [n, pow_two])
      _ < n ^ k := miss_pairs hd hle
      _ = _ := by simp [n]
  obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨univ.image t, card_image_le.trans (by simp [k, n]), ?_⟩
  intro x y heq
  by_contra! h
  have havoid (i : Fin k) : t i ∈ (differences G x y)ᶜ :=
    mem_compl.mpr (fun hm => mem_differences.mp hm
      (signature_eq_iff.mp heq _ (mem_image_of_mem t (mem_univ i))))
  apply ht
  refine mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
  exact mem_image.mpr ⟨fun i => ⟨t i, havoid i⟩, mem_univ _, rfl⟩

/-- An explicit distance cutoff at which the coordinate budget in the
reconstruction theorem suffices. -/
theorem small_sample (G : SimpleGraph V) :
    ∃ A : Finset V, 1024 * (A.card * bits (Fintype.card V)) ≤ Fintype.card V ∧
      ∀ x y, signature G A x = signature G A y →
        (differences G x y).card < 8192 * bits (Fintype.card V) ^ 2 := by
  let n := Fintype.card V
  let L := bits n
  let d := 8192 * L ^ 2
  have hl : 0 < L := bits_pos _
  obtain ⟨A, ha, he⟩ := sample G (d := d) (by unfold d; positivity)
  refine ⟨A, ?_, he⟩
  calc
    _ ≤ 1024 * ((2 * (n / d) * (3 * L)) * L) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (ha.trans (Nat.mul_le_mul_left _ (show 2 * L + 1 ≤ 3 * L by omega))))
    _ = n / d * (6144 * L ^ 2) := by ring
    _ ≤ n / d * d := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 6144 ≤ 8192))
    _ ≤ _ := Nat.div_mul_le_self _ _

end TruthMines.Results.GraphReconstruction
