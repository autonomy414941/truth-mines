module

public import TruthMines.Results.BlackwellSharp.Coins

/-!
# Entropy cost of a forced response

The unforced coin still contributes its whole entropy conditional on the
index. This gives a linear cost in the bin probability with a quadratic
remainder uniform across all posterior distributions.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {R D J I : Type} [Fintype R] [Nonempty R]

theorem H.const (j : R → J) (h : ∀ a b, j a = j b) : H j = 0 := by
  have hh : logCount j = fun _ ↦ log (mass R) := by
    funext w
    have hv : (fun a ↦ j a = j w) = fun _ ↦ True := by ext a; exact iff_true_intro (h a w)
    simp [logCount,count,hv,mass]
  rw [H,hh,avg_const,sub_self]

theorem H.bool (f : R → Bool) : H f = binEntropy (prob f) := by
  let g (b : Bool) := -log (portion (fun w ↦ f w = b))
  have hg : g ∘ f = fun w ↦ log (mass R) - logCount f w := by
    funext w
    simp only [Function.comp_apply,g,portion_count,
      log_div (count_pos f w).ne' (mass_pos R).ne',logCount]
    ring
  have hh := portion_average f g
  rw [hg,avg_sub (fun _ ↦ log (mass R)) (logCount f),avg_const,Fintype.sum_bool] at hh
  rw [H,← hh,entropy_formula]
  simp only [g,prob_false,prob]
  ring

variable [Fintype D] [Nonempty D]

omit [Nonempty D] [Nonempty R] in
private theorem unforced (j : R → J) (E : J → Prop) (c : D → Bool)
    (r : R) (d : D) (h : ¬ E (j r)) :
    surprise (flipOn (E ∘ j) c) (forget D j) (r,d) = log (mass D) - logCount c d := by
  have h₁ : logCount (forget D j) = logCount (Prod.map j (fun _ : D ↦ ())) := by
    apply logCount_equiv
    intro w v
    simp [forget,Prod.map]
  have h₂ : logCount (both (flipOn (E ∘ j) c) (forget D j)) (r,d) =
      logCount (Prod.map j c) (r,d) := by
    unfold logCount count
    congr 3
    ext ⟨s,a⟩
    by_cases e : j s = j r <;> simp [both,forget,flipOn,Prod.map,e,h]
  rw [surprise,h₁,h₂,logCount_product,logCount_product]
  have hc : logCount (fun _ : D ↦ ()) d = log (mass D) := by simp [logCount,count,mass]
  simp [hc]

theorem hidden_coin (j : R → J) (E : J → Prop) (c : D → Bool) :
    (1-portion (E ∘ j)) * binEntropy (prob c) ≤
      avg (surprise (flipOn (E ∘ j) c) (forget D j)) := by
  rw [← H.bool,← portion_compl, mul_comm,portion,← avg_const_mul,avg_prod]
  apply avg_mono
  intro r
  by_cases h : E (j r)
  · simp [h]
    exact avg_nonneg fun d : D ↦ surprise_nonneg _ _ (r,d)
  · simp only [Function.comp_apply,ind_true h,mul_one,unforced j E c r _ h]
    rw [avg_sub (fun _ ↦ log (mass D)) (logCount c),avg_const,H]

theorem loss_fair_coin {x : ℝ} (h : 0 < x) (h' : x < 1) :
    log 2 - binEntropy x ≤ (2*x-1)^2 := by
  have hy : 0 < 1-x := sub_pos.mpr h'
  have ha := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < 2*x by positivity)) h.le
  have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < 2*(1-x) by positivity)) hy.le
  rw [log_mul (by norm_num) h.ne'] at ha
  rw [log_mul (by norm_num) hy.ne'] at hb
  rw [entropy_formula]
  linarith

theorem cost_bound {z q : ℝ} (hz : 0 ≤ z) (hu : z ≤ q+q^2)
    (hq : 0 < q) (hl : q ≤ 1/8) :
    log 2 - (1-z)*binEntropy (bias z) ≤ q * log 2 + 9*q^2 := by
  have hz' : z ≤ 2*q := by nlinarith
  have hp : 0 < 1-z := by linarith
  have h₁ := loss_fair_coin (show 0 < bias z from
    div_pos (by linarith) hp) (by unfold bias; rw [div_lt_one hp]; linarith)
  have he : (1-z)*(2*bias z-1)^2 = z^2/(1-z) := by
    unfold bias
    field_simp
    ring
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  rw [he] at h₂
  have h₃ : z^2/(1-z) ≤ 8*q^2 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-z by linarith) (sq_nonneg q)]
  have h₄ := mul_le_mul_of_nonneg_right hu (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h₅ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show (0:ℝ) < 2 by norm_num)) (sq_nonneg q)
  linarith

theorem cost_forced (j : R → J) (E : J → Prop) (c : D → Bool) {q : ℝ}
    (hu : portion (E ∘ j) ≤ q+q^2) (hq : 0 < q) (hl : q ≤ 1/8)
    (hc : prob c = bias (portion (E ∘ j))) :
    H j - (q * log 2 + 9*q^2) ≤
    avg (posterior (forget D j) (flipOn (E ∘ j) c) ∘ flipOn (E ∘ j) c) := by
  have hr := hidden_coin j E c
  rw [hc] at hr
  have ht := H.loss (forget D j) (flipOn (E ∘ j) c)
  rw [H.extra, show mass Bool = 2 by simp [mass]] at ht
  linarith [cost_bound (portion_nonneg _) hu hq hl]

end TruthMines.BMC.Corner.Sharp
