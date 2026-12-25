module

public import TruthMines.Results.ProgressionColors.CentreProbability
public import Mathlib.Tactic
public import Mathlib.Order.Interval.Finset.Fin

/-! # Sampling unequal lists with centered tests

Both sides use this lemma with independent choices of the sample size.
The number of strict passes to tolerate is set by the other side.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors.Selector

open Finset Real Centres
open scoped Classical

variable {α X : Type} [Fintype α] [Fintype X]

def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  w _ := (Fintype.card α : ℝ)⁻¹
  pos _ := by positivity
  total := by
    have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    simp [hc.ne']

lemma uniform_pr [Nonempty α] (A : α → Prop) :
    (uniform α).pr A = (#{i | A i} : ℝ) / Fintype.card α := by
  simp only [Law.pr, uniform, ← mul_sum, sum_boole, div_eq_mul_inv, mul_comm]

lemma uniform_reindex {β : Type} [Fintype β] [Nonempty β] [Nonempty α]
    (e : α ≃ β) (A : β → Prop) :
    (uniform α).pr (fun x => A (e x)) = (uniform β).pr A := by
  unfold Law.pr
  simp only [uniform, Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma uniform_tensor [Nonempty α] (n : ℕ) :
    uniform (Fin n → α) = (uniform α).tensor n := by
  unfold Law.tensor uniform
  congr 1
  funext f
  simp

def trials (d s : ℕ) : ℕ := 2^d * 2^(4*s)

def allTest {d : ℕ} (T : α → Prop) (l : Fin d → α) := ∀ j, T (l j)

lemma few_passes {s d : ℕ} (p : Law α) (test : α → Prop)
    (ht : p.pr test = 1/2) (hs : 1 ≤ s) :
    let N := trials d s
    let passes := allTest (d := d) test
    ((p.tensor d).tensor N).pr (fun f => #{i | passes (f i)} < 4^s) ≤ exp (-((2:ℝ)^s)) := by
  intro N passes
  have he : (p.tensor d).pr passes = (1/2:ℝ)^d := by
    have h := p.pr_all (fun _ : Fin d => test)
    simp only [prod_const, card_univ, Fintype.card_fin] at h
    exact h.trans (by rw [ht])
  refine ((p.tensor d).pr_moment (fun _ : Fin N => passes) (z := -1)
    (y := -((4:ℝ)^s)) (b := -(1/2)*(1/2)^d) (fun i => ?_) _ ?_).trans ?_
  · rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
    linarith
  · intro f hf
    have : (#{i | passes (f i)} : ℝ) ≤ 4^s := by exact_mod_cast hf.le
    rw [neg_one_mul, neg_le_neg_iff]
    exact this
  · apply exp_le_exp.mpr
    have heq : (N:ℝ) * (-(1/2)*(1/2)^d) = -((4:ℝ)^s)^2 / 2 := by
      unfold N trials
      push_cast
      rw [pow_mul, show (2:ℝ)^4 = 4^2 by norm_num, ← pow_mul, mul_comm 2 s, pow_mul]
      rw [div_pow,one_pow]
      field_simp
    rw [heq]
    have h4 : (4:ℝ) ≤ 4^s := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hs
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) s
    nlinarith

lemma many_strict {s u d : ℕ} (p : Law α) (test : α → Prop)
    (ht : (p.pr test)^d ≤ (1/2:ℝ)^d * exp (-(16:ℝ)*s))
    (hs : 1 ≤ s) (hu : 1 ≤ u) :
    let N := trials d s
    let strict := allTest (d := d) test
    ((p.tensor d).tensor N).pr (fun f => u ≤ #{i | strict (f i)}) ≤ exp (-(s:ℝ)*u) := by
  intro N strict
  have he : (p.tensor d).pr strict = (p.pr test)^d := by
    have h := p.pr_all (fun _ : Fin d => test)
    simp only [prod_const, card_univ, Fintype.card_fin] at h
    exact h
  refine ((p.tensor d).pr_tail (fun _ : Fin N => strict) (z := 2*s) (y := u)
    (fun _ => he.le.trans ht) (by positivity) _ (fun f hf => Nat.cast_le.mpr hf)).trans ?_
  apply exp_le_exp.mpr
  have hN : (N:ℝ) * (1/2)^d ≤ exp (4*s) := by
    unfold N trials
    push_cast
    rw [mul_right_comm, ← mul_pow, show (2:ℝ)*(1/2)=1 by norm_num, one_pow, one_mul]
    have h := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) (4*s)
    rw [← exp_nat_mul,mul_one] at h
    simpa using h
  have hb : (N:ℝ) * ((exp (2*s) - 1) * ((1/2)^d * exp (-16*s))) ≤ 1 := by
    rw [show (N:ℝ) * ((exp (2*s) - 1) * ((1/2)^d * exp (-16*s))) =
          ((N:ℝ)*(1/2)^d) * ((exp (2*s)-1)*exp (-16*s)) by ring]
    refine le_trans (mul_le_mul hN
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr (one_le_exp (by positivity))) (exp_pos _).le) (by positivity)) ?_
    rw [← exp_add, ← exp_add]
    exact exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) s])
  have hsu : (1:ℝ) ≤ (s:ℝ)*u := by exact_mod_cast one_le_mul_of_one_le_of_one_le hs hu
  linarith

/-- A fixed table works for every input, including those chosen after seeing it. -/
theorem table {s u d : ℕ} (p : Law α) (weak strong : X → α → Prop)
    (hw : ∀ x, p.pr (weak x) = 1/2)
    (hb : ∀ x, (p.pr (strong x))^d ≤ (1/2:ℝ)^d * exp (-16*s))
    (hs : 1 ≤ s) (hu : 1 ≤ u)
    (hc : (Fintype.card X : ℝ) * (exp (-((2:ℝ)^s)) + exp (-(s:ℝ)*u)) < 1) :
    ∃ f : Fin (trials d s) → Fin d → α,
      (∀ x, 4^s ≤ #{i | allTest (weak x) (f i)}) ∧
      (∀ x, #{i | allTest (strong x) (f i)} < u) := by
  let P := (p.tensor d).tensor (trials d s)
  let bad (x : X) (f : Fin (trials d s) → Fin d → α) :=
    #{i | allTest (weak x) (f i)} < 4^s ∨ u ≤ #{i | allTest (strong x) (f i)}
  have h (x) : P.pr (bad x) ≤ exp (-((2:ℝ)^s)) + exp (-(s:ℝ)*u) :=
    (P.pr_or _ _).trans (add_le_add (few_passes p _ (hw x) hs) (many_strict p _ (hb x) hs hu))
  have hl : P.pr (fun f => ∃ x, bad x f) < 1 := by
    refine (P.pr_exists_le bad).trans_lt ((sum_le_sum (fun x _ => h x)).trans_lt ?_)
    simpa [mul_add] using hc
  obtain ⟨f,hf⟩ := P.exists_avoiding hl
  exact ⟨f,fun x => le_of_not_gt (fun e => hf ⟨x,Or.inl e⟩),
    fun x => lt_of_not_ge (fun e => hf ⟨x,Or.inr e⟩)⟩

end TruthMines.Results.ProgressionColors.Selector
