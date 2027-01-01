module

public import TruthMines.Results.BlackwellCorner.Moves

/-!
# Splitting the source by a flag

The conditional log-count identity cancels the cost of disclosures.
Only physical channel uses contribute to the three displayed rates
in a gain statement.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {Ω X Y J : Type} [Fintype Ω] {P : Point}
  {x : Ω → X} {y : Ω → Y} {f : Ω → J} {t r s : ℝ}

theorem portion_average [Fintype J] (f : Ω → J) (g : J → ℝ) :
    (∑ j, portion (fun w ↦ f w = j) * g j) = avg (g ∘ f) := by
  cases isEmpty_or_nonempty Ω with
  | inl he => simp [portion]
  | inr hn =>
    apply mul_left_cancel₀ (mass_pos Ω).ne'
    rw [mul_sum,Fintype.card_mul_expect,← Fintype.sum_fiberwise f (g ∘ f)]
    apply sum_congr rfl
    intro j _
    have h (w : {w // f w = j}) : f w.val = j := w.property
    simp only [← mul_assoc, mass_portion, Function.comp_apply,h,sum_const,card_univ,nsmul_eq_mul]

theorem Gain.inst {Δ U V : Type} {s₁ s₂ : Fintype Δ} {u : Δ → U} {v : Δ → V}
    (h : @Gain Δ U V s₁ P u v t r s) : @Gain Δ U V s₂ P u v t r s := by
  rwa [Subsingleton.elim s₂ s₁]

variable [Nonempty Ω]

private theorem balance [Fintype J] (x : Ω → X) (f : Ω → J) (g : J → ℝ) :
    (∑ j, portion (fun w ↦ f w = j) * (g j - avg (logCount (piece f j x)))) =
      (∑ j, portion (fun w ↦ f w = j) * g j) - avg (logCount x) + avg (surprise f x) := by
  have hh : (∑ j, portion (fun w ↦ f w = j) * avg (logCount (piece f j x))) =
      avg (logCount x) - avg (surprise f x) := by
    apply mul_left_cancel₀ (mass_pos Ω).ne'
    rw [mul_sum, mul_sub, Fintype.card_mul_expect, Fintype.card_mul_expect]
    simp_rw [← mul_assoc, mass_portion, Fintype.card_mul_expect]
    exact sum_logCount f x
  simp_rw [mul_sub, sum_sub_distrib, hh]
  ring

theorem split_gain [Fintype J] {u l m : J → ℝ}
    (h : Deal P (fun n ↦ block n x) (fun n ↦ block n y) (state x f) (state y f) t r s)
    (j : ∀ i, Nonempty {w // f w = i} → Gain P (piece f i x) (piece f i y)
      (u i) (l i) (m i)) :
    Gain P x y (t + ∑ i, portion (fun w ↦ f w = i) * u i)
      (r + avg (surprise f y) + ∑ i, portion (fun w ↦ f w = i) * l i)
      (s + avg (surprise f x) + ∑ i, portion (fun w ↦ f w = i) * m i) := by
  have hh := h.trans (follow f (u := u) (l := fun i ↦ l i - avg (logCount (piece f i y)))
    (m := fun i ↦ m i - avg (logCount (piece f i x))) j)
  rw [balance, balance] at hh
  exact hh.mono le_rfl (by linarith) (by linarith)

omit [Nonempty Ω] in
theorem local_zero (h : Local x f) : avg (surprise f x) = 0 := by
  rw [Fintype.expect_eq_sum_div_card, ← show info f x = ∑ w, surprise f x w from rfl, h.info_zero, zero_div]

theorem free [Fintype J] {u l m : J → ℝ} (hf : Local x f)
    (h : ∀ i, Nonempty {w // f w = i} → Gain P (piece f i x) (piece f i y)
      (u i) (l i) (m i)) :
    Gain P x y (∑ i, portion (fun w ↦ f w = i) * u i)
      (∑ i, portion (fun w ↦ f w = i) * l i)
      (∑ i, portion (fun w ↦ f w = i) * m i) := by
  simpa only [neg_add_cancel, local_zero hf, zero_add] using split_gain (disclose P hf y) h

theorem freeR [Fintype J] {u l m : J → ℝ} (hf : Local y f)
    (h : ∀ i, Nonempty {w // f w = i} → Gain P (piece f i x) (piece f i y)
      (u i) (l i) (m i)) :
    Gain P x y (∑ i, portion (fun w ↦ f w = i) * u i)
      (∑ i, portion (fun w ↦ f w = i) * l i)
      (∑ i, portion (fun w ↦ f w = i) * m i) := by
  simpa only [neg_add_cancel, local_zero hf, zero_add] using split_gain (discloseR P x hf) h

variable [Fintype X] [Fintype Y]

theorem ask_keep (h : Joint x y) (f : Ω → Bool)
    (u : X → Bool) (v : Y → Bool) (hf : ∀ w, (u (x w) && v (y w)) = f w)
    (b : Bool) (j : Gain P (piece f b x) (piece f b y) t r s) :
    Gain P x y (1 + portion (fun w ↦ f w = b) * t)
      (avg (surprise f y) + portion (fun w ↦ f w = b) * r)
      (avg (surprise f x) + portion (fun w ↦ f w = b) * s) := by
  let atB (a : ℝ) (i : Bool) := if i = b then a else 0
  have hh := split_gain (u := atB t) (l := atB r) (m := atB s) (paid P x y f u v hf)
    (by
      intro i hi
      by_cases he : i = b
      · subst i; simp only [atB, ↓reduceIte]; exact Gain.inst j
      · simp only [atB,he,↓reduceIte]; exact Gain.inst (finish_direct P (h.on_piece f i)))
  simpa [atB, mul_ite] using hh

theorem ask (P : Point) (h : Joint x y) (f : Ω → Bool)
    (u : X → Bool) (v : Y → Bool) (hf : ∀ w, (u (x w) && v (y w)) = f w) :
    Gain P x y 1 (avg (surprise f y)) (avg (surprise f x)) := by
  simpa only [mul_zero, sum_const_zero, zero_add, add_zero] using
    split_gain (u := fun _ ↦ 0) (l := fun _ ↦ 0) (m := fun _ ↦ 0) (paid P x y f u v hf)
      (fun i _ ↦ Gain.inst (finish_direct P (h.on_piece f i)))

end TruthMines.BMC.Corner
