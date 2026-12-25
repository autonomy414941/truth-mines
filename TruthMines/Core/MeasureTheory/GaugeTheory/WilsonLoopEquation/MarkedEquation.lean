module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation.Contractions
public import TruthMines.Core.MeasureTheory.GaugeTheory.OSReflectionPositivity

/-! # The marked finite-N Makeenko–Migdal identity

Apply Haar integration by parts to the product of the generator-marked
trace and all the other Wilson traces. The three contractions give the
complete marked identity; no factorization of the random trace products
is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open _root_.MeasureTheory Matrix Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem expectation_list_sum {A : Type*} (β : ℝ) (l : List A)
    (f : A → GaugeConfig N L → ℂ) (hf : ∀ a, Continuous (f a)) :
    wilsonExpectationC N L β (fun U => (l.map fun a => f a U).sum) =
      (l.map fun a => wilsonExpectationC N L β (f a)).sum := by
  induction l with
  | nil => simp [wilsonExpectationC]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [wilsonExpectationC_add β (hf a) (continuous_list_sum l (fun b _ => hf b)), ih]

omit [∀ μ, NeZero (L μ)] in
private theorem continuous_splitAt (c : LinkOccurrence L) (r : LoopFamily L) :
    Continuous (fun U : GaugeConfig N L => splitAt (familyCharacter U) c r) := by
  unfold splitAt
  exact continuous_list_sum _ fun d _ => continuous_const.mul (continuous_familyCharacter (splitFamily d r))

private theorem expectation_splitAt (β : ℝ) (c : LinkOccurrence L) (r : LoopFamily L) :
    wilsonExpectationC N L β (fun U => splitAt (familyCharacter U) c r) = splitAt (moment N β) c r := by
  unfold splitAt
  rw [expectation_list_sum β _ (fun d U => (charge c.letter.1 d.letter : ℂ) *
    familyCharacter U (splitFamily d r)) (fun d => continuous_const.mul (continuous_familyCharacter (splitFamily d r)))]
  simp only [wilsonExpectationC_const_mul, moment]

omit [∀ μ, NeZero (L μ)] in
private theorem continuous_mergeAt (c : LinkOccurrence L) (r : LoopFamily L) :
    Continuous (fun U : GaugeConfig N L => mergeAt (familyCharacter U) c r) := by
  unfold mergeAt
  exact continuous_list_sum _ fun q _ => continuous_list_sum _ fun d _ =>
      continuous_const.mul (continuous_familyCharacter (mergeFamily c d q))

private theorem expectation_mergeAt (β : ℝ) (c : LinkOccurrence L) (r : LoopFamily L) :
    wilsonExpectationC N L β (fun U => mergeAt (familyCharacter U) c r) = mergeAt (moment N β) c r := by
  unfold mergeAt
  rw [expectation_list_sum β _ (fun q U => ((occurrences q.letter).map (fun d =>
    (charge c.letter.1 d.letter : ℂ) * familyCharacter U (mergeFamily c d q))).sum)
      (fun q => continuous_list_sum _ fun d _ =>
        continuous_const.mul (continuous_familyCharacter (mergeFamily c d q)))]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [expectation_list_sum β _ (fun d U => (charge c.letter.1 d.letter : ℂ) *
    familyCharacter U (mergeFamily c d q)) (fun d => continuous_const.mul (continuous_familyCharacter (mergeFamily c d q)))]
  simp only [wilsonExpectationC_const_mul, moment]

omit [∀ μ, NeZero (L μ)] in
private theorem continuous_interaction_term (c d : LinkOccurrence L) (r : LoopFamily L) :
    Continuous (fun U : GaugeConfig N L => (charge c.letter.1 d.letter : ℂ) *
      (familyCharacter U (deformFamily c (FreeGroup.invRev (rotate d)) r) -
        familyCharacter U (deformFamily c (rotate d) r) +
        familyCharacter U (expandFamily c (rotate d) r) -
        familyCharacter U (expandFamily c (FreeGroup.invRev (rotate d)) r))) :=
  continuous_const.mul ((((continuous_familyCharacter _).sub (continuous_familyCharacter _)).add
    (continuous_familyCharacter _)).sub (continuous_familyCharacter _))

private theorem continuous_interactionAt (c : LinkOccurrence L) (r : LoopFamily L) :
    Continuous (fun U : GaugeConfig N L => interactionAt (familyCharacter U) c r) := by
  unfold interactionAt
  exact continuous_finsetSum _ fun p _ => continuous_list_sum _ fun d _ => continuous_interaction_term c d r

private theorem expectation_interactionAt (β : ℝ) (c : LinkOccurrence L) (r : LoopFamily L) :
    wilsonExpectationC N L β (fun U => interactionAt (familyCharacter U) c r) =
      interactionAt (moment N β) c r := by
  unfold interactionAt
  rw [wilsonExpectationC_finsetSum _ β _ (fun p _ => continuous_list_sum _ fun d _ =>
    continuous_interaction_term c d r)]
  apply Finset.sum_congr rfl
  intro p _
  rw [expectation_list_sum β _ _ (fun d => continuous_interaction_term c d r)]
  congr 1
  apply List.map_congr_left
  intro d _
  let f1 := fun U : GaugeConfig N L => familyCharacter U (deformFamily c (FreeGroup.invRev (rotate d)) r)
  let f2 := fun U : GaugeConfig N L => familyCharacter U (deformFamily c (rotate d) r)
  let f3 := fun U : GaugeConfig N L => familyCharacter U (expandFamily c (rotate d) r)
  let f4 := fun U : GaugeConfig N L => familyCharacter U (expandFamily c (FreeGroup.invRev (rotate d)) r)
  have h1 : Continuous f1 := continuous_familyCharacter _
  have h2 : Continuous f2 := continuous_familyCharacter _
  have h3 : Continuous f3 := continuous_familyCharacter _
  have h4 : Continuous f4 := continuous_familyCharacter _
  change wilsonExpectationC N L β (fun U => (charge c.letter.1 d.letter : ℂ) *
    (f1 U - f2 U + f3 U - f4 U)) = _
  have h12 : Continuous (fun U => f1 U - f2 U) := h1.sub h2
  have h123 : Continuous (fun U => f1 U - f2 U + f3 U) := h12.add h3
  rw [wilsonExpectationC_const_mul, wilsonExpectationC_sub β h123 h4,
    wilsonExpectationC_add β h12 h3, wilsonExpectationC_sub β h1 h2]
  rfl

private def g (c : LinkOccurrence L) (r : LoopFamily L) (a : Fin N × Fin N)
    (U : GaugeConfig N L) : ℂ :=
  markedCharacter U (generator a) (rotate c) * familyCharacter U r

private def dg (c : LinkOccurrence L) (r : LoopFamily L) (a : Fin N × Fin N)
    (U : GaugeConfig N L) : ℂ :=
  (generator a * wordDerivative U c.letter.1 (generator a) (rotate c)).trace / (N : ℂ) *
    familyCharacter U r + markedCharacter U (generator a) (rotate c) *
      familyDerivative U c.letter.1 (generator a) r

omit [∀ μ, NeZero (L μ)] in
private theorem continuous_g (c : LinkOccurrence L) (r : LoopFamily L) (a : Fin N × Fin N) :
    Continuous (g c r a) := (continuous_markedCharacter _ _).mul (continuous_familyCharacter _)

omit [∀ μ, NeZero (L μ)] in
private theorem continuous_dg (c : LinkOccurrence L) (r : LoopFamily L) (a : Fin N × Fin N) :
    Continuous (dg c r a) :=
  (((continuous_const.matrix_mul (continuous_wordDerivative _ _ _)).matrix_trace).div_const _).mul
    (continuous_familyCharacter _) |>.add
    ((continuous_markedCharacter _ _).mul (continuous_familyDerivative _ _ _))

omit [∀ μ, NeZero (L μ)] in
private theorem derivative_g (hN : 0 < N) (c : LinkOccurrence L) (r : LoopFamily L)
    (a : Fin N × Fin N) (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt (fun s => g c r a (linkMotion hN c.letter.1 a s U))
      (dg c r a (linkMotion hN c.letter.1 a t U)) t :=
  (hasDerivAt_markedCharacter hN c.letter.1 a (generator a) U (rotate c) t).fun_mul
    (hasDerivAt_familyCharacter hN c.letter.1 a U r t)

omit [∀ μ, NeZero (L μ)] in
private theorem sum_dg (hN : 0 < N) (c : LinkOccurrence L) (r : LoopFamily L) (U : GaugeConfig N L) :
    (∑ a : Fin N × Fin N, dg c r a U) =
      (-(N : ℂ) * (orientation c.letter.2 : ℂ) +
        (familyCharge c.letter.1 (c.word :: r) : ℂ) / (N : ℂ)) *
        familyCharacter U (c.word :: r) -
      (N : ℂ) * splitAt (familyCharacter U) c r -
      mergeAt (familyCharacter U) c r / (N : ℂ) := by
  simp only [dg, Finset.sum_add_distrib, sum_same_derivative hN, sum_cross_derivative hN,
    familyCharge, List.map_cons, List.sum_cons, Int.cast_add]
  ring

/-- The exact marked finite-N equation, before summing over the first marks.
The charge includes the distinguished occurrence and every other occurrence
of the same link, with its sign. -/
theorem marked_loop_equation (hN : 0 < N) (β : ℝ)
    (c : LinkOccurrence L) (r : LoopFamily L) :
    ((N : ℂ) * (orientation c.letter.2 : ℂ) -
      (familyCharge c.letter.1 (c.word :: r) : ℂ) / (N : ℂ)) * moment N β (c.word :: r) =
      -(N : ℂ) * splitAt (moment N β) c r -
      mergeAt (moment N β) c r / (N : ℂ) +
      (β : ℂ) / (2 * (N : ℂ)) * interactionAt (moment N β) c r := by
  have hsum : (∑ a : Fin N × Fin N, wilsonExpectationC N L β (dg c r a)) =
      ∑ a : Fin N × Fin N, wilsonExpectationC N L β (fun U => g c r a U *
        (actionDerivative β U c.letter.1 (generator a) : ℂ)) :=
    Finset.sum_congr rfl fun a _ => wilson_integration_by_parts hN β c.letter.1 a
      (continuous_g c r a) (continuous_dg c r a) (derivative_g hN c r a)
  rw [← wilsonExpectationC_finsetSum _ β _ (fun a _ => continuous_dg c r a),
    ← wilsonExpectationC_finsetSum _ β (fun a U => g c r a U *
      (actionDerivative β U c.letter.1 (generator a) : ℂ))
      (fun a _ => (continuous_g c r a).mul
      (Complex.continuous_ofReal.comp (continuous_actionDerivative β _ _)))] at hsum
  simp_rw [sum_dg hN, g, sum_action_derivative hN] at hsum
  let K : ℂ := -(N : ℂ) * (orientation c.letter.2 : ℂ) +
      (familyCharge c.letter.1 (c.word :: r) : ℂ) / (N : ℂ)
  let f1 := fun U : GaugeConfig N L => K * familyCharacter U (c.word :: r)
  let f2 := fun U : GaugeConfig N L => (N : ℂ) * splitAt (familyCharacter U) c r
  let f3 := fun U : GaugeConfig N L => mergeAt (familyCharacter U) c r / (N : ℂ)
  let f4 := fun U : GaugeConfig N L => -(β : ℂ) / (2 * (N : ℂ)) *
    interactionAt (familyCharacter U) c r
  change wilsonExpectationC N L β (fun U => f1 U - f2 U - f3 U) =
    wilsonExpectationC N L β f4 at hsum
  have h1 : Continuous f1 := continuous_const.mul (continuous_familyCharacter _)
  have h2 : Continuous f2 := continuous_const.mul (continuous_splitAt c r)
  have h3 : Continuous f3 := (continuous_mergeAt c r).div_const _
  have h12 : Continuous (fun U => f1 U - f2 U) := h1.sub h2
  rw [wilsonExpectationC_sub β h12 h3, wilsonExpectationC_sub β h1 h2] at hsum
  simp only [f1, f2, f3, f4, wilsonExpectationC_const_mul, div_eq_mul_inv] at hsum
  rw [show wilsonExpectationC N L β (fun U => mergeAt (familyCharacter U) c r * (N : ℂ)⁻¹) =
      (N : ℂ)⁻¹ * wilsonExpectationC N L β (fun U => mergeAt (familyCharacter U) c r) by
        simpa only [mul_comm] using wilsonExpectationC_const_mul (N := N) (L := L) β
          ((N : ℂ)⁻¹) (fun U => mergeAt (familyCharacter U) c r),
    expectation_splitAt, expectation_mergeAt, expectation_interactionAt, ← moment] at hsum
  dsimp [K] at hsum
  linear_combination -hsum

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation
