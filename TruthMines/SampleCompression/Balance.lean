module

public import TruthMines.SampleCompression.Finite
import TruthMines.SampleCompression.Separation
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Balanced multisets of residual samples

A balanced multiset of labeled sets of size `t` covers each vertex of
the Boolean cube equally, exactly once per `2^t` members counted with
multiplicity. Each member covers the vertices that extend its labels.

Assign each realizable sample a small subset of its own records as a color.
For each color, consider the size-`t` subsets left over by *all* samples of
this color. We show that excluding nonempty balanced multisets among them
is equivalent, up to constants, to the full compression conjecture.

The reverse implication uses signed weights. Each mistake preserves a
nonpositive score, while separation forces the score to be positive after
`t` distinct mistakes. Only the set of mistakes needs to be transmitted.
-/

@[expose] public section

namespace TruthMines.SampleCompression

open Finset
open scoped Classical

variable {X : Type*} {H : Set (X → Bool)} {k b t : ℕ}

/-- Center the indicator of a subcube by subtracting its uniform mean
and scale by the reciprocal of that mean. We use this for realizable sets. -/
noncomputable def centered (B : Sample X) (h : X → Bool) : ℤ :=
  (if Fits h B then 2 ^ B.card else 0) - 1

/-- On size-`t` sets, the sum is `2^t` times the coverage count minus
the total multiplicity. We test every vertex, including those outside H. -/
def Balanced (M : Multiset (Sample X)) : Prop :=
  ∀ h : X → Bool, (M.map fun B => centered B h).sum = 0

/-- The challenges for color `U` can come from different samples. -/
def Challenge (H : Set (X → Bool)) (color : Sample X → Sample X)
    (U : Sample X) (t : ℕ) (B : Sample X) : Prop :=
  B.card = t ∧ ∃ S, Realizable H S ∧ color S = U ∧ B ⊆ S \ U

/-- A coloring by at most `k` records in which no color admits a nonempty
balanced multiset of residual size-`t` challenges. -/
def AvoidsBalance (H : Set (X → Bool)) (k t : ℕ) : Prop :=
  ∃ color : Sample X → Sample X,
    (∀ S, Realizable H S → color S ⊆ S ∧ (color S).card ≤ k) ∧
    ∀ U, ∀ M : Multiset (Sample X), M ≠ 0 →
      (∀ B ∈ M, Challenge H color U t B) → ¬ Balanced M

private theorem list_pos (run : (Fin b → Bool) → X → Bool)
    (B : Sample X) (hs : b < B.card) (h : ∃ s, Fits (run s) B) :
    0 < ∑ s, centered B (run s) := by
  obtain ⟨s, hs'⟩ := h
  let val (a) : ℤ := if Fits (run a) B then 2 ^ B.card else 0
  have bound : (2 : ℤ) ^ B.card ≤ ∑ a, val a := by
    have := single_le_sum (f := val) (fun a _ => by
      unfold val
      split
      · exact pow_nonneg (by decide) _
      · exact le_rfl) (mem_univ s)
    simpa only [val, ite_eq_left hs'] using this
  change 0 < ∑ a, (val a - 1)
  rw [sum_sub_distrib, sub_pos]
  refine lt_of_lt_of_le ?_ bound
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hs

/-- Side strings provide fewer than `2^t` possible completions per color
when `b < t`. Together they must fit each challenge at least once. -/
theorem HasScheme.avoidsBalance (h : HasScheme H k b) {u : ℕ} (hk : k ≤ u) (ht : b < t) :
    AvoidsBalance H u t := by
  obtain ⟨compress, decode, ok⟩ := h
  refine ⟨fun S => (compress S).1, fun S hS =>
    ⟨(ok S hS).1, (ok S hS).2.1.trans hk⟩, ?_⟩
  intro U M ne hM bal
  let run (s) := decode (U, s)
  have pos (B) (hb : B ∈ M) : 0 < ∑ s, centered B (run s) := by
    obtain ⟨len, S, hS, hU, sub⟩ := hM B hb
    apply list_pos run B (len ▸ ht)
    subst U
    exact ⟨(compress S).2, fun z hz => (ok S hS).2.2 z (mem_sdiff.mp (sub hz)).1⟩
  have gt := Multiset.sum_lt_sum_of_nonempty (f := fun _ => (0 : ℤ)) ne pos
  rw [Multiset.sum_map_sum] at gt
  unfold Balanced at bal
  simp [bal] at gt

section Finite

variable [Fintype X]

private noncomputable def score (w : (X → Bool) → ℤ) (B : Sample X) : ℤ :=
  ∑ h, w h * centered B h

private theorem empty_score (w : (X → Bool) → ℤ) : score w ∅ = 0 := by
  simp [score, centered, Fits]

private theorem split_score (w : (X → Bool) → ℤ) (B : Sample X) (x : X)
    (fresh : ∀ y, (x, y) ∉ B) :
    score w (insert (x, false) B) + score w (insert (x, true) B) = 2 * score w B := by
  unfold score
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro h _
  have fit (y) : Fits h (insert (x, y) B) ↔ h x = y ∧ Fits h B := by
    simp [Fits]
  cases hx : h x <;> by_cases ok : Fits h B <;>
    simp [centered, fit, hx, ok, card_insert_of_notMem (fresh _), pow_succ] <;> ring

private noncomputable def predict (w : (X → Bool) → ℤ) (U B : Sample X) (x : X) : Bool :=
  if (x, true) ∈ U ∪ B then true
  else if (x, false) ∈ U ∪ B then false
  else decide (score w (insert (x, false) B) < score w (insert (x, true) B))

private theorem mistake_step {S U B : Sample X} (hs : Realizable H S)
    (hu : U ⊆ S) (hb : B ⊆ S \ U) (w : (X → Bool) → ℤ)
    (le : score w B ≤ 0) (bad : ¬ Fits (predict w U B) S) :
    ∃ B' : Sample X, B' ⊆ S \ U ∧ B'.card = B.card + 1 ∧ score w B' ≤ 0 := by
  obtain ⟨f, _, fit⟩ := hs
  simp only [Fits, not_forall] at bad
  obtain ⟨⟨x, y⟩, hz, wrong⟩ := bad
  change predict w U B x ≠ y at wrong
  have agree (a) (ha : (x, a) ∈ U ∪ B) : y = a :=
    (fit _ hz).symm.trans (fit _ (union_subset hu (hb.trans sdiff_subset) ha))
  have ht : (x, true) ∉ U ∪ B := fun h =>
    wrong (by simp [predict, h, agree true h])
  have hf : (x, false) ∉ U ∪ B := fun h =>
    wrong (by simp [predict, ht, h, agree false h])
  have fresh (a) : (x, a) ∉ U ∪ B := by cases a <;> assumption
  have nb (a) : (x, a) ∉ B := fun h => fresh a (mem_union_right _ h)
  have nu : (x, y) ∉ U := fun h => fresh y (mem_union_left _ h)
  refine ⟨insert (x, y) B, insert_subset (mem_sdiff.mpr ⟨hz, nu⟩) hb,
    card_insert_of_notMem (nb _), ?_⟩
  have := split_score w B x nb
  cases y <;> simp [predict, ht, hf] at wrong <;> omega

private theorem reconstruct {S U : Sample X} (hs : Realizable H S)
    (hu : U ⊆ S) (w : (X → Bool) → ℤ)
    (pos : ∀ B : Sample X, B ⊆ S \ U → B.card = b + 1 → 0 < score w B) :
    ∃ B : Sample X, B ⊆ S \ U ∧ B.card ≤ b ∧ Fits (predict w U B) S := by
  by_contra fail
  have path (n : ℕ) (bound : n ≤ b + 1) :
      ∃ B : Sample X, B ⊆ S \ U ∧ B.card = n ∧ score w B ≤ 0 := by
    induction n with
    | zero => exact ⟨∅, empty_subset _, rfl, (empty_score w).le⟩
    | succ n ih =>
      obtain ⟨B, hb, len, le⟩ := ih (by omega)
      rw [← len]
      exact mistake_step hs hu hb w le fun fit => fail ⟨B, hb, by omega, fit⟩
  obtain ⟨B, hb, len, le⟩ := path (b + 1) le_rfl
  exact (pos B hb len).not_ge le

/-- Strict separation supplies a fixed signed vote per color. The decoder
can reconstruct from the color and at most `b` further records. -/
theorem AvoidsBalance.scheme (h : AvoidsBalance H k (b + 1)) :
    HasScheme H (k + b) (k + b) := by
  obtain ⟨color, valid, nob⟩ := h
  have sep (U : Sample X) : ∃ w, ∀ B, Challenge H color U (b + 1) B → 0 < score w B := by
    let D := univ.filter (Challenge H color U (b + 1))
    have no (M : Multiset (Sample X)) (hne : M ≠ 0) (hm : ∀ B ∈ M, B ∈ D) :
        ∃ f ∈ (univ : Finset (X → Bool)), (M.map fun B => centered B f).sum ≠ 0 := by
      have h := nob U M hne fun B hB => (mem_filter.mp (hm B hB)).2
      unfold Balanced at h
      obtain ⟨f, hf⟩ := not_forall.mp h
      exact ⟨f, mem_univ _, hf⟩
    obtain ⟨w, hw⟩ := separate_rows univ D centered no
    exact ⟨w, fun B hb => hw B (mem_filter.mpr ⟨mem_univ _, hb⟩)⟩
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice sep
  apply encode_split fun U => predict (w U) U
  intro S hs
  obtain ⟨hu, len⟩ := valid S hs
  exact ⟨color S, hu, len, reconstruct hs hu (w (color S)) fun B hb hlen =>
    hw _ _ ⟨hlen, S, hs, rfl, hb⟩⟩

end Finite

/-- A finite coloring problem with no decoder in the statement. -/
def FiniteColoring (A : ℕ) : Prop :=
  ∀ n : ℕ, ∀ F : Set (Fin n → Bool), ∀ d : ℕ,
    F.Nonempty → 1 ≤ d → VC F d → AvoidsBalance F (A * d) (A * d + 1)

theorem FiniteColoring.linear {A : ℕ} (h : FiniteColoring A) (ha : 1 ≤ A) :
    LinearCompression := by
  refine ⟨4 * A, by omega, ?_⟩
  intro X H d hn hd hv
  refine ⟨A * d + A * d, A * d + A * d, by rw [Nat.mul_assoc]; omega, ?_⟩
  exact of_finite_schemes hn hv fun n F hF vF => (h n F d hF hd vF).scheme

/-- Equivalence for the universe of the finite tables. The sufficient
direction above works for arbitrary universes. -/
theorem linear_iff_finite_coloring :
    LinearCompression.{0} ↔ ∃ A : ℕ, 1 ≤ A ∧ FiniteColoring A := by
  constructor
  · rintro ⟨C, hC, compression⟩
    refine ⟨C, hC, ?_⟩
    intro n F d hn hd hv
    obtain ⟨k, b, bound, scheme⟩ := compression _ F d hn hd hv
    exact scheme.avoidsBalance (by omega) (by omega)
  · rintro ⟨A, hA, h⟩
    exact h.linear hA

end TruthMines.SampleCompression
