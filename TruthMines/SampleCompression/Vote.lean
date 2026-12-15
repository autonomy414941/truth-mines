module

public import TruthMines.SampleCompression.Encoding
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A finite test for converting pools to compression schemes

Given a pool of at most `2^k` predictors, it is enough to beat each multiset
of `8*k` sample records with some predictor in the pool. The predictor may
depend on the multiset. The pool must be determined by the landmarks alone.

We double a correct predictor's weight on each mistake of the aggregate vote.
This is the integer form of the multiplicative updates in the reconstruction
argument of Cai et al. (arXiv:2611.25011) and Huang and Lu (Zenodo 25174014).
Only the final weights matter, hence updates commute.
-/

@[expose] public section

namespace TruthMines.SampleCompression

open Finset

variable {X : Type*}

/-- Repeated records contribute with their full multiplicity. -/
def hits (h : X → Bool) (B : Multiset (X × Bool)) : ℕ :=
  (B.filter fun z => h z.1 = z.2).card

/-- Only one test length is needed. -/
def Passes (k : ℕ) (S : Sample X) (P : Finset (X → Bool)) : Prop :=
  ∀ B : Multiset (X × Bool), (∀ z ∈ B, z ∈ S) → B.card = 8 * k →
    ∃ h ∈ P, 6 * k ≤ hits h B

private def weight (P : Finset (X → Bool)) (B : Multiset (X × Bool)) : ℕ :=
  ∑ h ∈ P, 2 ^ hits h B

/-- The extra weight for a proposed label is the weight voting for it. -/
private def vote (P : Finset (X → Bool)) (B : Multiset (X × Bool)) (x : X) : Bool :=
  decide (weight P ((x, false) ::ₘ B) < weight P ((x, true) ::ₘ B))

private theorem weight_sum (P : Finset (X → Bool)) (B : Multiset (X × Bool)) (x : X) :
    weight P ((x, false) ::ₘ B) + weight P ((x, true) ::ₘ B) = 3 * weight P B := by
  unfold weight
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro h _
  cases hx : h x <;> simp [hits, hx, pow_succ] <;> ring

private theorem mistake (P : Finset (X → Bool)) (B : Multiset (X × Bool)) (z : X × Bool)
    (h : vote P B z.1 ≠ z.2) : 2 * weight P (z ::ₘ B) ≤ 3 * weight P B := by
  obtain ⟨x, y⟩ := z
  have he := weight_sum P B x
  cases y <;> simp [vote] at h <;> omega

/-- If no short multiset suffices, iteratively add an example the vote gets
wrong. On this path the total weight grows by a factor at most 3/2 per step. -/
private theorem mistakes {S : Sample X} {P : Finset (X → Bool)} {t : ℕ}
    (fail : ∀ B : Multiset (X × Bool), (∀ z ∈ B, z ∈ S) → B.card ≤ t →
      ¬ Fits (vote P B) S) :
    ∃ B : Multiset (X × Bool), (∀ z ∈ B, z ∈ S) ∧ B.card = t ∧
      2 ^ t * weight P B ≤ 3 ^ t * P.card := by
  induction t with
  | zero => exact ⟨0, by simp, rfl, by simp [weight, hits]⟩
  | succ t ih =>
    obtain ⟨B, hB, hlen, bound⟩ := ih fun B hB le => fail B hB (Nat.le_succ_of_le le)
    have bad := fail B hB (by omega)
    simp only [Fits, not_forall] at bad
    obtain ⟨z, hzS, wrong⟩ := bad
    refine ⟨z ::ₘ B, ?_, by simp [hlen], ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hzS
      · exact hB a ha
    calc
      2 ^ (t + 1) * weight P (z ::ₘ B) = 2 ^ t * (2 * weight P (z ::ₘ B)) := by ring
      _ ≤ 2 ^ t * (3 * weight P B) := Nat.mul_le_mul_left _ (mistake P B z wrong)
      _ = 3 * (2 ^ t * weight P B) := by ring
      _ ≤ 3 * (3 ^ t * P.card) := Nat.mul_le_mul_left _ bound
      _ = 3 ^ (t + 1) * P.card := by ring

private theorem Passes.exists_vote {k : ℕ} (hk : 0 < k) {S : Sample X}
    {P : Finset (X → Bool)} (hcard : P.card ≤ 2 ^ k) (pass : Passes k S P) :
    ∃ B : Multiset (X × Bool), (∀ z ∈ B, z ∈ S) ∧ B.card ≤ 8 * k ∧ Fits (vote P B) S := by
  by_contra h
  have fail : ∀ B : Multiset (X × Bool), (∀ z ∈ B, z ∈ S) → B.card ≤ 8 * k →
      ¬ Fits (vote P B) S := fun B hB le fit => h ⟨B, hB, le, fit⟩
  obtain ⟨B, hB, heq, bound⟩ := mistakes fail
  obtain ⟨f, hf, hh⟩ := pass B hB heq
  have le : 2 ^ (6 * k) ≤ weight P B :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
      (single_le_sum (f := fun g => 2 ^ hits g B) (fun _ _ => Nat.zero_le _) hf)
  apply (Nat.not_lt.mpr ((Nat.mul_le_mul_left _ le).trans
    (bound.trans (Nat.mul_le_mul_left _ hcard))))
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_lt_pow_left (by decide) hk.ne'

/-- The pool is fixed as a function of its retained landmarks, before the
sample and the challenge multiset are quantified. -/
def HasPools (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ pool : Sample X → Finset (X → Bool),
    ∀ S, Realizable H S → ∃ U : Sample X, U ⊆ S ∧ U.card ≤ k ∧
      (pool U).card ≤ 2 ^ k ∧ Passes k S (pool U)

theorem HasPools.scheme {H : Set (X → Bool)} {k : ℕ} (h : HasPools H k) (hk : 0 < k) :
    HasScheme H (9 * k) (26 * k) := by
  obtain ⟨pool, hpool⟩ := h
  rw [show 9 * k = k + 8 * k by omega, show 26 * k = 2 * (k + 8 * k) + 8 * k by omega]
  apply encode_feedback (fun U => vote (pool U))
  intro S hS
  obtain ⟨U, hU, hsize, hcard, pass⟩ := hpool S hS
  exact ⟨U, hU, hsize, Passes.exists_vote hk hcard pass⟩

end TruthMines.SampleCompression
