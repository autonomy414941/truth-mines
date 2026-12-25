module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation.MarkedEquation

/-! # The finite-N SU(N) Makeenko–Migdal master loop equation

H. Shen, S. A. Smith and R. Zhu, *A new derivation of the finite N master
loop equation for lattice Yang–Mills*, Electron. J. Probab. (2024),
DOI 10.1214/24-EJP1090, Theorem 1.1, equation (1.6).
See also J. Jafarov, *Wilson loop expectations in SU(N) lattice gauge
theory*, arXiv:1610.03821, Theorem 4.2.

Here the native Wilson density uses the action
β ∑ₚ (1 - Re Tr Uₚ / N), so β = N² β_source.
The product expectations are those of the **same** Wilson law, rather
than products of expectations. The signed occurrence convention is
equivalent to ordered positive/negative splits, merges, deformations,
and expansions, with the length correction from the squared signed
edge charges. No continuum or large-N limit is asserted.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation

variable {N : ℕ} {L : Fin 4 → ℕ}

private theorem markFold_add (s : LoopFamily L)
    (f g : LinkOccurrence L → LoopFamily L → ℂ) :
    markFold s (fun c r => f c r + g c r) = markFold s f + markFold s g := by
  simp only [markFold, List.sum_map_add]

private theorem list_sum_sub {A : Type*} (l : List A) (f g : A → ℂ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem markFold_sub (s : LoopFamily L)
    (f g : LinkOccurrence L → LoopFamily L → ℂ) :
    markFold s (fun c r => f c r - g c r) = markFold s f - markFold s g := by
  simp only [markFold, list_sum_sub]

private theorem markFold_mul_left (s : LoopFamily L)
    (f : LinkOccurrence L → LoopFamily L → ℂ) (z : ℂ) :
    markFold s (fun c r => z * f c r) = z * markFold s f := by
  simp only [markFold, List.sum_map_mul_left]

private theorem markFold_mul_right (s : LoopFamily L)
    (f : LinkOccurrence L → LoopFamily L → ℂ) (z : ℂ) :
    markFold s (fun c r => f c r * z) = markFold s f * z := by
  simp only [markFold, List.sum_map_mul_right]

private theorem markFold_finsetSum {A : Type*} (s : LoopFamily L) (I : Finset A)
    (f : A → LinkOccurrence L → LoopFamily L → ℂ) :
    markFold s (fun c r => ∑ i ∈ I, f i c r) = ∑ i ∈ I, markFold s (f i) := by
  unfold markFold
  simp_rw [← sum_list_swap]

private theorem occurrences_length {A : Type*} (s : List A) :
    (occurrences s).length = s.length := by
  simpa only [List.length_map] using congrArg List.length (occurrences_letters s)

private theorem list_sum_constant {A : Type*} (l : List A) (z : ℂ) :
    (l.map (fun _ => z)).sum = (l.length : ℂ) * z := by
  induction l <;> simp [*, Nat.cast_add, add_mul, add_comm]

private theorem markFold_constant (s : LoopFamily L) (z : ℂ) :
    markFold s (fun _ _ => z) = (familyLength s : ℂ) * z := by
  have hlen : ((occurrences s).map (fun q => (q.letter.length : ℂ))).sum =
      (familyLength s : ℂ) := by
    calc
      _ = (s.map fun w => (w.length : ℂ)).sum := by
        simpa only [List.map_map, Function.comp_def] using congrArg
          (fun l : LoopFamily L => (l.map fun w => (w.length : ℂ)).sum) (occurrences_letters s)
      _ = _ := by
        unfold familyLength
        induction s <;> simp [*]
  simp only [markFold, list_sum_constant, occurrences_length, List.sum_map_mul_right, hlen]

private theorem markFold_charge (s : LoopFamily L) (e : Link4D L) :
    markFold s (fun c _ => (charge e c.letter : ℂ)) = (familyCharge e s : ℂ) := by
  simp only [markFold, cast_wordCharge_occurrences, cast_familyCharge_occurrences]

private theorem signedMarkFold_add (s : LoopFamily L)
    (f g : LinkOccurrence L → LoopFamily L → ℂ) :
    signedMarkFold s (fun c r => f c r + g c r) =
      signedMarkFold s f + signedMarkFold s g := by
  simp only [signedMarkFold, mul_add, markFold_add]

private theorem signedMarkFold_sub (s : LoopFamily L)
    (f g : LinkOccurrence L → LoopFamily L → ℂ) :
    signedMarkFold s (fun c r => f c r - g c r) =
      signedMarkFold s f - signedMarkFold s g := by
  simp only [signedMarkFold, mul_sub, markFold_sub]

private theorem signedMarkFold_mul_left (s : LoopFamily L)
    (f : LinkOccurrence L → LoopFamily L → ℂ) (z : ℂ) :
    signedMarkFold s (fun c r => z * f c r) = z * signedMarkFold s f := by
  simp only [signedMarkFold, mul_left_comm _ z, markFold_mul_left]

private theorem signedMarkFold_mul_right (s : LoopFamily L)
    (f : LinkOccurrence L → LoopFamily L → ℂ) (z : ℂ) :
    signedMarkFold s (fun c r => f c r * z) = signedMarkFold s f * z := by
  simp only [signedMarkFold, ← mul_assoc, markFold_mul_right]

variable [∀ μ, NeZero (L μ)]

/-- Summing the distinguished signs times the total signed charge at their
links gives exactly the squared signed-charge coefficient. -/
theorem signedMarkFold_charge_square (s : LoopFamily L) :
    signedMarkFold s (fun c _ => (familyCharge c.letter.1 s : ℂ)) =
      (squaredCharge s : ℂ) := by
  have h (c : LinkOccurrence L) :
      (orientation c.letter.2 : ℂ) * (familyCharge c.letter.1 s : ℂ) =
        ∑ e : Link4D L, (charge e c.letter : ℂ) * (familyCharge e s : ℂ) := by
    simp [charge, ite_mul, Finset.sum_ite_eq]
  unfold signedMarkFold
  simp_rw [h, markFold_finsetSum, markFold_mul_right, markFold_charge]
  simp only [squaredCharge, Int.cast_sum, pow_two, Int.cast_mul]

omit [∀ μ, NeZero (L μ)] in
private theorem familyCharge_remove (e : Link4D L) (q : Occurrence (Word L)) :
    familyCharge e (q.letter :: (q.pre ++ q.post)) = familyCharge e q.word := by
  simp [familyCharge, Occurrence.word, add_left_comm]

private theorem marked_as_original (hN : 0 < N) (β : ℝ) (s : LoopFamily L)
    (q : Occurrence (Word L)) (hq : q ∈ occurrences s)
    (c : LinkOccurrence L) (hc : c ∈ occurrences q.letter) :
    ((N : ℂ) - (orientation c.letter.2 : ℂ) * (familyCharge c.letter.1 s : ℂ) / (N : ℂ)) *
      moment N β s =
    (orientation c.letter.2 : ℂ) *
      (-(N : ℂ) * splitAt (moment N β) c (q.pre ++ q.post) -
        mergeAt (moment N β) c (q.pre ++ q.post) / (N : ℂ) +
        (β : ℂ) / (2 * (N : ℂ)) * interactionAt (moment N β) c (q.pre ++ q.post)) := by
  have hmoment : moment N β (c.word :: (q.pre ++ q.post)) = moment N β s := by
    unfold moment
    congr 1
    funext U
    rw [occurrence_word hc, familyCharacter_cons, ← familyCharacter_remove, occurrence_word hq]
  have hcharge : familyCharge c.letter.1 (c.word :: (q.pre ++ q.post)) = familyCharge c.letter.1 s := by
    rw [occurrence_word hc, familyCharge_remove, occurrence_word hq]
  have hmark := marked_loop_equation hN β c (q.pre ++ q.post)
  rw [hmoment,hcharge] at hmark
  have hs : (orientation c.letter.2 : ℂ) ^ 2 = 1 := by
    cases h : c.letter.2 <;> norm_num [orientation,h]
  linear_combination (orientation c.letter.2 : ℂ) * hmark - (N : ℂ) * moment N β s * hs

/-- **Finite-N special-unitary master loop equation (Makeenko–Migdal).**
For every finite signed word family on every positive-period 4D torus,
every N ≥ 2, and every real coupling, the genuine normalized Wilson
expectations satisfy the full signed split, merge, deformation, and
expansion identity, with the SU(N) signed-square correction.

The sums count ordered occurrences, not distinct edges or distinct
transformed loops. In the convention of Shen–Smith–Zhu Theorem 1.1,
the source coupling is β / N². The result also applies to words
that have not yet been cyclically reduced. -/
theorem master_loop_equation (hN : 2 ≤ N) (β : ℝ) (s : LoopFamily L) :
    ((N : ℂ) * (familyLength s : ℂ) - (squaredCharge s : ℂ) / (N : ℂ)) * moment N β s =
      -(N : ℂ) * signedMarkFold s (splitAt (moment N β)) -
      signedMarkFold s (mergeAt (moment N β)) / (N : ℂ) +
      (β : ℂ) / (2 * (N : ℂ)) * signedMarkFold s (interactionAt (moment N β)) := by
  have hh :
    markFold s (fun c _ => ((N : ℂ) - (orientation c.letter.2 : ℂ) *
      (familyCharge c.letter.1 s : ℂ) / (N : ℂ)) * moment N β s) =
    signedMarkFold s (fun c r =>
      -(N : ℂ) * splitAt (moment N β) c r - mergeAt (moment N β) c r / (N : ℂ) +
      (β : ℂ) / (2 * (N : ℂ)) * interactionAt (moment N β) c r) := by
    unfold markFold signedMarkFold
    congr 1
    apply List.map_congr_left
    intro q hq
    congr 1
    apply List.map_congr_left
    intro c hc
    exact marked_as_original (by omega) β s q hq c hc
  simp only [div_eq_mul_inv, markFold_mul_right, markFold_sub, markFold_constant] at hh
  rw [show markFold s (fun c _ => (orientation c.letter.2 : ℂ) * (familyCharge c.letter.1 s : ℂ)) =
    signedMarkFold s (fun c _ => (familyCharge c.letter.1 s : ℂ)) by rfl,
      signedMarkFold_charge_square, signedMarkFold_add, signedMarkFold_sub,
    signedMarkFold_mul_left, signedMarkFold_mul_right, signedMarkFold_mul_left] at hh
  simpa only [mul_comm (familyLength s : ℂ) (N : ℂ), div_eq_mul_inv] using hh

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation
