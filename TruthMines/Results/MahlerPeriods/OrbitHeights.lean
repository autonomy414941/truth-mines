module

public import TruthMines.Results.MahlerPeriods.Stages
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Height bounds along a Mahler orbit

Keep two estimates separate. The absolute logarithmic heights grow at
most as the exponents in the orbit, and a single number field contains
the complete sequence. Merely bounding the degrees of the individual
terms would not suffice for rationalization by the trace.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (along)

open Filter Core.NumberTheory.Arith Core.NumberTheory.Transcendence
open Polynomial

/-- Arithmetic control on a sequence indexed by the iteration number. -/
structure OrbitBound (q : ℕ) (u : ℕ → qbar) : Prop where
  bound : ∃ H : ℝ, 0 ≤ H ∧ ∀ k, height (u k) ≤ H * (q : ℝ) ^ k
  field : ∃ S : Set qbar, S.Finite ∧ ∀ k, u k ∈ IntermediateField.adjoin ℚ S

namespace OrbitBound

variable {q : ℕ} {u v : ℕ → qbar}

theorem orbit (q : ℕ) (a : qbar) : OrbitBound q (fun k => a ^ (q ^ k)) := by
  refine ⟨⟨height a, height_nonneg _, fun k => ?_⟩,
    ⟨{a}, Set.finite_singleton _, fun k => pow_mem
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)) _⟩⟩
  rw [height_pow, Nat.cast_pow, mul_comm]

theorem const (hq : 1 < q) (a : qbar) : OrbitBound q (fun _ => a) := by
  refine ⟨⟨height a, height_nonneg _, fun k => ?_⟩,
    ⟨{a}, Set.finite_singleton _, fun _ =>
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)⟩⟩
  exact le_mul_of_one_le_right (height_nonneg _) (one_le_pow₀ (by exact_mod_cast hq.le))

theorem pow (h : OrbitBound q u) (n : ℕ) : OrbitBound q (fun k => u k ^ n) := by
  obtain ⟨H, hH, hu⟩ := h.bound
  obtain ⟨S, hS, hm⟩ := h.field
  refine ⟨⟨n * H, by positivity, fun k => ?_⟩, ⟨S, hS, fun k => pow_mem (hm k) n⟩⟩
  rw [height_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu k) (Nat.cast_nonneg _)

private theorem pair (h : OrbitBound q u) (g : OrbitBound q v) :
    ∃ S : Set qbar, S.Finite ∧
      ∀ k, u k ∈ IntermediateField.adjoin ℚ S ∧ v k ∈ IntermediateField.adjoin ℚ S := by
  obtain ⟨S, hS, hs⟩ := h.field
  obtain ⟨T, hT, ht⟩ := g.field
  exact ⟨S ∪ T, hS.union hT, fun k =>
    ⟨IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left (hs k),
      IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_right (ht k)⟩⟩

theorem add (h : OrbitBound q u) (g : OrbitBound q v) (hq : 1 < q) :
    OrbitBound q (fun k => u k + v k) := by
  obtain ⟨A, hA, hu⟩ := h.bound
  obtain ⟨B, hB, hv⟩ := g.bound
  obtain ⟨S, hS, hm⟩ := h.pair g
  have hc : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨⟨Real.log 2 + (A + B), by positivity, fun k => ?_⟩,
    ⟨S, hS, fun k => add_mem (hm k).1 (hm k).2⟩⟩
  rw [add_mul, add_mul]
  exact (height_add_le _ _).trans (add_le_add
    (le_mul_of_one_le_right hc (one_le_pow₀ (by exact_mod_cast hq.le))) (add_le_add (hu k) (hv k)))

theorem mul (h : OrbitBound q u) (g : OrbitBound q v) :
    OrbitBound q (fun k => u k * v k) := by
  obtain ⟨A, hA, hu⟩ := h.bound
  obtain ⟨B, hB, hv⟩ := g.bound
  obtain ⟨S, hS, hm⟩ := h.pair g
  refine ⟨⟨A + B, by positivity, fun k => ?_⟩, ⟨S, hS, fun k => mul_mem (hm k).1 (hm k).2⟩⟩
  rw [add_mul]
  exact (height_mul_le _ _).trans (add_le_add (hu k) (hv k))

theorem div (h : OrbitBound q u) (g : OrbitBound q v) :
    OrbitBound q (fun k => u k / v k) := by
  obtain ⟨A, hA, hu⟩ := h.bound
  obtain ⟨B, hB, hv⟩ := g.bound
  obtain ⟨S, hS, hm⟩ := h.pair g
  refine ⟨⟨A + B, by positivity, fun k => ?_⟩, ⟨S, hS, fun k => div_mem (hm k).1 (hm k).2⟩⟩
  rw [add_mul]
  exact (height_div_le _ _).trans (add_le_add (hu k) (hv k))

theorem eval (h : OrbitBound q u) (hq : 1 < q) (P : Polynomial qbar) :
    OrbitBound q (fun k => P.eval (u k)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq' => simp only [eval_add]; exact hp.add hq' hq
  | monomial n a => simp only [eval_monomial]; exact (const hq a).mul (h.pow n)

theorem generated (h : OrbitBound q u) {s : ℕ → ℕ} {L : ℝ}
    (hL : 0 ≤ L) (hs : ∀ᶠ n in atTop, (q : ℝ) ^ s n ≤ L * n) :
    Generated (fun n => (u (s n) : ℂ)) := by
  obtain ⟨S, hS, hm⟩ := h.field
  let K := IntermediateField.adjoin ℚ S
  have hK : NumberField K := by
    have := numberField_jointField (x := fun a : S => a.val)
      (by rw [Subtype.range_coe]; exact hS)
    rw [jointField, Subtype.range_coe] at this
    exact this
  let v : ℕ → K := fun n => ⟨u (s n), hm _⟩
  have hv : LinearHeight v := by
    obtain ⟨H, hH, hu⟩ := h.bound
    refine ⟨H * L, by positivity, ?_⟩
    filter_upwards [hs] with n hn
    rw [← height_map K.val, mul_assoc]
    exact (hu _).trans (mul_le_mul_of_nonneg_left hn hH)
  exact generated_of_linearHeight hv (qbar.val.comp K.val)

end OrbitBound

end TruthMines.MahlerPeriods
