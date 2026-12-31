module

public import TruthMines.Results.MixedTensor.Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact finite positive-weight expectations and fourth-power coincidence

At zero tolerance (`η = 0`), a finite positive-weight distribution satisfying the
companion upper bounds forces pointwise equality in each Rankin–Selberg pairing
and excludes `twoQuarticCoincident`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Finset

/-- Exact finite positive-weight expectation satisfying all companion upper bounds
at zero tolerance together with `E(targetTrace) ≤ -1`. -/
structure ExactAvg (k : MixedKind) (α : Type) [Fintype α] where
  eq4 : Fin k.arity → Fin k.arity → Bool
  w : α → ℝ
  x : Fin k.arity → α → ℝ
  t : α → ℝ
  hw : ∀ p, 0 < w p
  hx : ∀ i p, 0 ≤ x i p
  ht : ∀ p, t p ^ 2 ≤ k.boundTrace x p
  h1 : (∑ p, w p) ≤ 1
  hadj : ∀ i, (∑ p, w p * adj (x i) p) ≤ 0
  hfourth : ∀ i, (∑ p, w p * fourth (x i) p) ≤ 0
  hfourthSq : ∀ i, (∑ p, w p * (fourth (x i) p * fourth (x i) p)) ≤ 1
  hquot : ∀ i, (∑ p, w p * ((adj (x i) p - 1) * fourth (x i) p)) ≤ 0
  hadjFourth : ∀ i q, (∑ p, w p * (adj (x i) p * fourth (x q) p)) ≤ 0
  hadjAdj : ∀ i q, i < q → (∑ p, w p * (adj (x i) p * adj (x q) p)) ≤ 0
  hfourthPair : ∀ i q, i < q → eq4 i q = false →
    (∑ p, w p * (fourth (x i) p * fourth (x q) p)) ≤ 0
  hcoinc : ∀ i q, i < q → eq4 i q = true → CoincidentPair (x i) (x q)
  hextra :
    match k with
    | .twoQuarticCoincident => CoincidentPair (x 0) (x 1)
    | .tripleCubic _ => (∑ p, w p * t p) ≤ 0
    | .tripleQuartic _ =>
        (∑ p, w p * t p) ≤ 0 ∧ (∑ p, w p * (adj (x 2) p * t p)) ≤ 0
    | .fourMixed _ => True
  htarget : (∑ p, w p * k.targetTrace x t p) ≤ -1

/-- Weighted finite expectation `∑ p, w p * Y p`. -/
def ExactAvg.E {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) (Y : α → ℝ) : ℝ :=
  ∑ p : α, M.w p * Y p

lemma ExactAvg.E_one_le {k : MixedKind} {α : Type} [Fintype α] (M : ExactAvg k α) :
    M.E (fun _ => 1) ≤ 1 := by simpa [ExactAvg.E] using M.h1

lemma ExactAvg.E_adj_le {k : MixedKind} {α : Type} [Fintype α] (M : ExactAvg k α)
    (i : Fin k.arity) : M.E (adj (M.x i)) ≤ 0 := M.hadj i

lemma ExactAvg.E_fourth_le {k : MixedKind} {α : Type} [Fintype α] (M : ExactAvg k α)
    (i : Fin k.arity) : M.E (fourth (M.x i)) ≤ 0 := M.hfourth i

lemma ExactAvg.E_fourthSq_le {k : MixedKind} {α : Type} [Fintype α] (M : ExactAvg k α)
    (i : Fin k.arity) : M.E (fun p => fourth (M.x i) p * fourth (M.x i) p) ≤ 1 :=
  M.hfourthSq i

lemma ExactAvg.E_quot_le {k : MixedKind} {α : Type} [Fintype α] (M : ExactAvg k α)
    (i : Fin k.arity) : M.E (fun p => (adj (M.x i) p - 1) * fourth (M.x i) p) ≤ 0 :=
  M.hquot i

lemma ExactAvg.E_adjFourth_le {k : MixedKind} {α : Type} [Fintype α] (M : ExactAvg k α)
    (i q : Fin k.arity) : M.E (fun p => adj (M.x i) p * fourth (M.x q) p) ≤ 0 :=
  M.hadjFourth i q

lemma ExactAvg.E_adjAdj_le {k : MixedKind} {α : Type} [Fintype α] (M : ExactAvg k α)
    {i q : Fin k.arity} (h : i < q) : M.E (fun p => adj (M.x i) p * adj (M.x q) p) ≤ 0 :=
  M.hadjAdj i q h

lemma ExactAvg.E_fourthPair_le {k : MixedKind} {α : Type} [Fintype α] (M : ExactAvg k α)
    {i q : Fin k.arity} (h : i < q) (heq : M.eq4 i q = false) :
    M.E (fun p => fourth (M.x i) p * fourth (M.x q) p) ≤ 0 :=
  M.hfourthPair i q h heq

lemma ExactAvg.E_add {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) (Y₁ Y₂ : α → ℝ) :
    M.E (fun p => Y₁ p + Y₂ p) = M.E Y₁ + M.E Y₂ := by
  simp only [ExactAvg.E, mul_add, Finset.sum_add_distrib]

lemma ExactAvg.E_sub {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) (Y₁ Y₂ : α → ℝ) :
    M.E (fun p => Y₁ p - Y₂ p) = M.E Y₁ - M.E Y₂ := by
  simp only [ExactAvg.E, mul_sub, Finset.sum_sub_distrib]

lemma ExactAvg.E_smul {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) (c : ℝ) (Y : α → ℝ) :
    M.E (fun p => c * Y p) = c * M.E Y := by
  simp only [ExactAvg.E, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma ExactAvg.E_nonneg {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) {Y : α → ℝ} (hY : ∀ p, 0 ≤ Y p) :
    0 ≤ M.E Y :=
  Finset.sum_nonneg (fun p _ => mul_nonneg (M.hw p).le (hY p))

lemma ExactAvg.eq_zero_of_nonneg {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) {Y : α → ℝ} (hY : ∀ p, 0 ≤ Y p) (hE : M.E Y ≤ 0) :
    ∀ p, Y p = 0 := by
  have hsum : (∑ p : α, M.w p * Y p) = 0 :=
    le_antisymm hE (M.E_nonneg hY)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p _ => mul_nonneg (M.hw p).le (hY p))).mp hsum
  intro p
  exact (mul_eq_zero.mp (hall p (Finset.mem_univ p))).resolve_left (M.hw p).ne'

/-- Pointwise dichotomy from two-power fourth-symmetric-power equality. -/
lemma coincident_dichotomy {ι : Type} {u v : ι → ℝ}
    (hc : CoincidentPair u v) (p : ι) :
    u p = v p ∨
    (adj u p + adj v p = 1 ∧ adj u p * adj v p = -1 ∧
     fourth u p = 0 ∧ fourth v p = 0 ∧ u p * v p = 1) := by
  by_cases heq : u p = v p
  · exact Or.inl heq
  · right
    have h1 := congrFun hc.1 p
    have h2 := congrFun hc.2 p
    unfold fourth doubled adj at *
    have hsum : u p + v p = 3 := by
      have hfac : (u p - v p) * (u p + v p - 3) = 0 := by linarith
      have hne : u p - v p ≠ 0 := sub_ne_zero.mpr heq
      linarith [(mul_eq_zero.mp hfac).resolve_left hne]
    have hne2 : (u p - 2) ^ 2 ≠ (v p - 2) ^ 2 := by
      intro he2
      have hfac2 : (u p - v p) * (u p + v p - 4) = 0 := by linarith
      exact heq (sub_eq_zero.mp ((mul_eq_zero.mp hfac2).resolve_right (by linarith)))
    have hsum2 : (u p - 2) ^ 2 + (v p - 2) ^ 2 = 3 := by
      have hfac : ((u p - 2) ^ 2 - (v p - 2) ^ 2) *
          ((u p - 2) ^ 2 + (v p - 2) ^ 2 - 3) = 0 := by linarith
      have hne : (u p - 2) ^ 2 - (v p - 2) ^ 2 ≠ 0 := sub_ne_zero.mpr hne2
      linarith [(mul_eq_zero.mp hfac).resolve_left hne]
    have hprod : u p * v p = 1 := by
      nlinarith [sq_nonneg (u p + v p - 3)]
    refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith, hprod⟩

/-- Equation (7): equality and unit expectation in any tightly paired product. -/
lemma ExactAvg.pairing_eq {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) {P Q Z : α → ℝ}
    (hP : ∀ p, 0 ≤ P p) (hQ : ∀ p, 0 ≤ Q p) (hZ : ∀ p, Z p ^ 2 ≤ P p * Q p)
    (hEP : M.E P ≤ 1) (hEQ : M.E Q ≤ 1) (hEZ : M.E Z ≤ -1) :
    (∀ p, P p = Q p ∧ Q p = -Z p) ∧ M.E P = 1 ∧ M.E Q = 1 := by
  have hnn : ∀ p, 0 ≤ P p + Q p + 2 * Z p := by
    intro p
    by_contra! hneg
    have hpos : 0 < P p + Q p - 2 * Z p := by linarith [hP p, hQ p]
    have hmul := mul_neg_of_neg_of_pos hneg hpos
    nlinarith [hmul, hZ p, sq_nonneg (P p - Q p)]
  have hE0 : M.E P + M.E Q + 2 * M.E Z = 0 := by
    have hle : M.E (fun p => P p + Q p + 2 * Z p) ≤ 0 := by
      rw [M.E_add, M.E_add, M.E_smul]; linarith
    have heq0 := le_antisymm hle (M.E_nonneg hnn)
    rw [M.E_add, M.E_add, M.E_smul] at heq0
    exact heq0
  have hzero : ∀ p, P p + Q p + 2 * Z p = 0 :=
    M.eq_zero_of_nonneg hnn (by rw [M.E_add, M.E_add, M.E_smul]; linarith)
  refine ⟨fun p => ?_, by linarith, by linarith⟩
  have hz := hzero p
  have hid : (P p - Q p) ^ 2 = (P p + Q p + 2 * Z p) * (P p + Q p - 2 * Z p) + 4 * (Z p ^ 2 - P p * Q p) := by ring
  have hdiff : (P p - Q p) ^ 2 ≤ 0 := by rw [hid, hz]; linarith [hZ p]
  have hpq : P p = Q p :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff (sq_nonneg _)))
  exact ⟨hpq, by linarith⟩

/-- Equation (8a): a trace of unit mean on a unit-mass distribution cannot equal `1` everywhere. -/
lemma ExactAvg.exists_ne_one {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) (h1 : M.E (fun _ => 1) = 1) (i : Fin k.arity) :
    ∃ p : α, M.x i p ≠ 1 := by
  by_contra! hall
  have hq := M.E_quot_le i
  have heq : (fun p => (adj (M.x i) p - 1) * fourth (M.x i) p) = fun _ => 1 := by
    ext p; unfold adj fourth; rw [hall p]; ring
  rw [heq] at hq
  linarith

/-- Equation (8b): distinct indices of unit mean cannot coincide everywhere. -/
lemma ExactAvg.exists_ne_pair {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) (h1 : M.E (fun _ => 1) = 1)
    {i q : Fin k.arity} (hiq : i < q) :
    ∃ p : α, M.x i p ≠ M.x q p := by
  by_contra! hall
  have haa := M.E_adjAdj_le hiq
  have hsq : M.E (fun p => adj (M.x i) p ^ 2) ≤ 0 := by
    have heq : (fun p => adj (M.x i) p ^ 2) =
        fun p => adj (M.x i) p * adj (M.x q) p := by
      ext p; unfold adj; rw [hall p, sq]
    rw [heq]; exact haa
  have hzero := M.eq_zero_of_nonneg (fun p => sq_nonneg (adj (M.x i) p)) hsq
  obtain ⟨p, hp⟩ := M.exists_ne_one h1 i
  apply hp
  have h0 := sq_eq_zero_iff.mp (hzero p)
  unfold adj at h0
  linarith

/-- Contradiction for `twoQuarticCoincident` (`(D₀(2), D₁(4))` under `0 ∼₄ 1`). -/
lemma ExactAvg.not_twoQuartic {α : Type} [Fintype α]
    (M : ExactAvg .twoQuarticCoincident α) : False := by
  have hP1 : M.E (fun p => adj (M.x 0) p ^ 2) ≤ 1 := by
    have h : (fun p => adj (M.x 0) p ^ 2) =
        fun p => 1 + adj (M.x 0) p + fourth (M.x 0) p := by
      ext p; unfold adj fourth; ring
    rw [h, M.E_add, M.E_add]
    linarith [M.E_one_le, M.E_adj_le 0, M.E_fourth_le 0]
  have hQ1 : M.E (fun p => fourth (M.x 1) p ^ 2) ≤ 1 := by
    have h : (fun p => fourth (M.x 1) p ^ 2) =
        fun p => fourth (M.x 1) p * fourth (M.x 1) p := by ext p; ring
    rw [h]; exact M.E_fourthSq_le 1
  obtain ⟨heq, hEP, _⟩ := M.pairing_eq (fun p => sq_nonneg _)
    (fun p => sq_nonneg _) M.ht hP1 hQ1 M.htarget
  have hsame : ∀ p, adj (M.x 0) p = adj (M.x 1) p := by
    intro p
    rcases coincident_dichotomy M.hextra p with h | ⟨_, hprod, _, hB1, _⟩
    · unfold adj; rw [h]
    · have hp := (heq p).1
      rw [hB1, zero_pow (by decide)] at hp
      have ha0 : adj (M.x 0) p = 0 := sq_eq_zero_iff.mp hp
      rw [ha0, zero_mul] at hprod
      norm_num at hprod
  have haa := M.E_adjAdj_le (i := 0) (q := 1) (by decide)
  have heqE : (fun p => adj (M.x 0) p ^ 2) =
      fun p => adj (M.x 0) p * adj (M.x 1) p := by
    ext p; rw [sq, ← hsame p]
  rw [← heqE] at haa
  linarith

end TruthMines.Results.MixedTensor
