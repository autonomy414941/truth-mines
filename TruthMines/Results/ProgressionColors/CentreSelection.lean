/-
Adapted from Danil Pokulevskii, E160Upper/CentreSelection.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import TruthMines.Results.ProgressionColors.CentreProbability
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Select the entire array of centres at once.  At the innermost level there
are Q samples in a block; a test uses m blocks; the menu has L independent
tests.  The estimates for dangerous tests and local multiplicity use the
exponential moment bound, avoiding rounding a fractional number of blocks.
-/

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real
namespace TruthMines.Results.ProgressionColors.Centres

variable {α X : Type} [Fintype α] [Fintype X] {m Q L T B : ℕ}

def block (Q : ℕ) (mid small : α → Prop) (s : Fin Q → α) : Prop :=
  (∃ i, mid (s i)) ∧ ∀ i, ¬ small (s i)

def whole (Q : ℕ) (mid small : Fin m → α → Prop) (f : Fin m → Fin Q → α) : Prop :=
  ∀ j, block Q (mid j) (small j) (f j)

def danger (Q : ℕ) (small : Fin m → α → Prop) (f : Fin m → Fin Q → α) : Prop :=
  m ≤ 32 * #{j | ∃ i, small j (f j i)}

def crowd (Q B : ℕ) (big : α → Prop) (s : Fin Q → α) : Prop :=
  B ≤ #{i | big (s i)}

lemma block_error :
    exp (-1000) + 1001 * exp (-2500) ≤ exp (-500) := by
  have ha : exp (-1000) ≤ exp (-500) / 2 := by
    rw [show (-1000:ℝ) = -500 - 500 by norm_num, exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num)
      (by linarith [add_one_le_exp 500])
  have hb : 1001 * exp (-2500) ≤ exp (-500) / 2 := by
    rw [show (-2500:ℝ) = -500 - 2000 by norm_num, exp_sub, ← mul_div_assoc,
      div_le_div_iff₀ (exp_pos _) (by norm_num)]
    have hi : 2002 ≤ exp 2000 := by
      rw [show (2000:ℝ) = 1000+1000 by norm_num, exp_add]
      have h := add_one_le_exp 1000
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hi (exp_pos (-500)).le]
  linarith

lemma block_prob (p : Law α) (mid small : α → Prop)
    (hmid : 1000 ≤ Q * p.pr mid) (hsmall : Q * p.pr small ≤ 1001 * exp (-2500)) :
    exp (-(1:ℝ)/2) ≤ (p.tensor Q).pr (block Q mid small) := by
  have ha : (p.tensor Q).pr (fun f => ¬∃ i, mid (f i)) ≤ exp (-1000) := by
    apply (p.pr_none (fun _ : Fin Q => mid) (b := p.pr mid) (fun _ => le_rfl)).trans
    apply exp_le_exp.mpr
    linarith
  have hb : (p.tensor Q).pr (fun f => ∃ i, small (f i)) ≤ 1001 * exp (-2500) := by
    apply le_trans _ hsmall
    exact (p.tensor Q).pr_exists_bound (fun i f => small (f i)) (fun i => (p.pr_one _ i).le)
  have hc : (p.tensor Q).pr (fun f => ¬ block Q mid small f) ≤ exp (-500) := by
    apply le_trans _ block_error
    apply le_trans _ (add_le_add ha hb)
    apply le_trans _ ((p.tensor Q).pr_or _ _)
    apply Law.pr_mono
    intro f h
    by_cases h' : ∃ i, mid (f i)
    · exact Or.inr (by by_contra! h''; exact h ⟨h',h''⟩)
    · exact Or.inl h'
  rw [Law.pr_neg] at hc
  have h1 : exp (-(1:ℝ)/2) ≤ 2/3 := by
    rw [neg_div,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1/2)]
  have h2 : exp (-500) ≤ 1/3 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 500]
  linarith

lemma danger_prob (p : Law α) (small : Fin m → α → Prop)
    (hsmall : ∀ j, Q * p.pr (small j) ≤ 1001 * exp (-2500)) :
    ((p.tensor Q).tensor m).pr (danger Q small) ≤ exp (-14*(m:ℝ)) := by
  have hu (j : Fin m) : (p.tensor Q).pr (fun f => ∃ i, small j (f i)) ≤ exp (-500) := by
    apply le_trans _ ((hsmall j).trans (le_trans _ block_error))
    · exact (p.tensor Q).pr_exists_bound (fun i f => small j (f i)) (fun i => (p.pr_one _ i).le)
    · exact le_add_of_nonneg_left (exp_pos _).le
  apply ((p.tensor Q).pr_tail (fun j f => ∃ i, small j (f i)) hu
    (z := 480) (y := (m:ℝ)/32) (by norm_num) (danger Q small) ?_).trans
  · have hi : (exp 480 - 1) * exp (-500) ≤ 1 := by
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ (zero_le_one' ℝ)) (exp_pos _).le)
      rw [← exp_add]
      exact exp_le_one_iff.mpr (by norm_num)
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) m)]
  · intro f hf
    unfold danger at hf
    have hc : (m:ℝ) ≤ 32 * (#{j | ∃ i, small j (f j i)}:ℝ) := by exact_mod_cast hf
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    convert! hc using 1; congr!

lemma crowd_prob (p : Law α) (big : α → Prop) (hbig : Q * p.pr big ≤ B/8) :
    (p.tensor Q).pr (crowd Q B big) ≤ exp (-(B:ℝ)/2) := by
  apply (p.pr_tail (fun _ : Fin Q => big) (b := p.pr big) (fun _ => le_rfl)
    (z := 1) (y := B) zero_le_one (crowd Q B big)
    (fun f hf => by unfold crowd at hf; exact_mod_cast hf)).trans
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (show exp 1 - 1 ≤ 2 by linarith [exp_one_lt_three])
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) (p.pr_nonneg big))
  linarith [Nat.cast_nonneg (α:=ℝ) B]

lemma no_test_prob (p : Law α) (mid small : Fin m → α → Prop)
    (hmid : ∀ j, 1000 ≤ Q * p.pr (mid j)) (hsmall : ∀ j, Q * p.pr (small j) ≤ 1001 * exp (-2500))
    (hL : exp m ≤ L) :
    (((p.tensor Q).tensor m).tensor L).pr (fun a => ¬ ∃ t, whole Q mid small (a t))
      ≤ exp (-exp ((m:ℝ)/2)) := by
  have hp : exp (-(m:ℝ)/2) ≤ ((p.tensor Q).tensor m).pr (whole Q mid small) := by
    unfold whole
    rw [Law.pr_all _ (fun j => block Q (mid j) (small j))]
    calc
      _ = ∏ _j : Fin m, exp (-(1:ℝ)/2) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
        congr 1; ring
      _ ≤ _ := prod_le_prod₀ (fun j _ => (exp_pos _).le)
        (fun j _ => block_prob p _ _ (hmid j) (hsmall j))
  apply (((p.tensor Q).tensor m).pr_none
    (fun _ : Fin L => whole Q mid small) (fun _ => hp)).trans
  apply exp_le_exp.mpr
  have hi := mul_le_mul_of_nonneg_right hL (exp_pos (-(m:ℝ)/2)).le
  rw [← exp_add, show (m:ℝ) + -m/2 = m/2 by ring] at hi
  linarith

lemma many_danger_prob (p : Law α) (small : Fin m → α → Prop)
    (hsmall : ∀ j, Q * p.pr (small j) ≤ 1001 * exp (-2500))
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hL' : (L:ℝ) ≤ exp (2*m)) :
    (((p.tensor Q).tensor m).tensor L).pr (fun a => T ≤ #{t | danger Q small (a t)})
      ≤ exp (-(10:ℝ)*m*T) := by
  apply (((p.tensor Q).tensor m).pr_tail (fun _ : Fin L => danger Q small)
    (fun _ => danger_prob p small hsmall) (z := 11*m) (y := T) (by positivity)
    _ (fun a ha => by exact_mod_cast ha)).trans
  have hi : (L:ℝ) * ((exp (11*m) - 1) * exp (-14*m)) ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_right
      (sub_le_self (exp (11*m)) zero_le_one) (exp_pos (-14*m)).le
    apply le_trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) L))
    apply le_trans (mul_le_mul_of_nonneg_right hL' (by positivity))
    rw [← exp_add, ← exp_add]
    apply exp_le_one_iff.mpr
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  apply exp_le_exp.mpr
  have hp : 1 ≤ (m:ℝ)*T := by exact_mod_cast one_le_mul_of_one_le_of_one_le hm hT
  linarith

lemma exists_patterns (p : Law α) (mid small big : X → Fin m → α → Prop)
    (hmid : ∀ x j, 1000 ≤ Q * p.pr (mid x j))
    (hsmall : ∀ x j, Q * p.pr (small x j) ≤ 1001 * exp (-2500))
    (hbig : ∀ x j, Q * p.pr (big x j) ≤ B/8)
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hL : exp m ≤ L) (hL' : (L:ℝ) ≤ exp (2*m))
    (herror : (Fintype.card X : ℝ) * (exp (-exp ((m:ℝ)/2)) + exp (-(10:ℝ)*m*T)
       + L*(m:ℝ)*exp (- (B:ℝ)/2)) < 1) :
    ∃ a : Fin L → Fin m → Fin Q → α,
      (∀ x, ∃ t, whole Q (mid x) (small x) (a t)) ∧
      (∀ x, #{t | danger Q (small x) (a t)} < T) ∧
      (∀ x t j, #{i | big x j (a t j i)} < B) := by
  let P := ((p.tensor Q).tensor m).tensor L
  let bad (x : X) (a : Fin L → Fin m → Fin Q → α) :=
    ((¬∃ t, whole Q (mid x) (small x) (a t)) ∨ T ≤ #{t | danger Q (small x) (a t)}) ∨
      ∃ t j, crowd Q B (big x j) (a t j)
  have he (x : X) : P.pr (bad x) ≤ exp (-exp ((m:ℝ)/2)) + exp (-(10:ℝ)*m*T)
       + L*(m:ℝ)*exp (- (B:ℝ)/2) := by
    unfold bad
    apply le_trans (P.pr_or _ _)
    apply add_le_add
    · apply le_trans (P.pr_or _ _)
      exact add_le_add (no_test_prob p _ _ (hmid x) (hsmall x) hL)
        (many_danger_prob p _ (hsmall x) hm hT hL')
    · rw [mul_assoc]
      apply P.pr_exists_bound
      intro t
      apply P.pr_exists_bound
      intro j
      unfold P
      rw [((p.tensor Q).tensor m).pr_one (fun f => crowd Q B (big x j) (f j)) t,
          Law.pr_one _ (crowd Q B (big x j)) j]
      exact crowd_prob p _ (hbig x j)
  have hs : P.pr (fun a => ∃ x, bad x a) < 1 := by
    apply lt_of_le_of_lt (P.pr_exists_le bad)
    apply lt_of_le_of_lt _ herror
    simpa only [sum_const, card_univ,nsmul_eq_mul] using sum_le_sum (s := (univ : Finset X)) (fun x _ => he x)
  obtain ⟨a,ha⟩ := P.exists_avoiding hs
  refine ⟨a,fun x => ?_,fun x => ?_,fun x t j => ?_⟩
  · by_contra hn
    exact ha ⟨x,Or.inl (Or.inl hn)⟩
  · exact lt_of_not_ge (fun h => ha ⟨x,Or.inl (Or.inr h)⟩)
  · exact lt_of_not_ge (fun h => ha ⟨x,Or.inr ⟨t,j,h⟩⟩)

end TruthMines.Results.ProgressionColors.Centres
