module

public import TruthMines.Results.ProgressionColors.ListSampling

/-! # Simultaneous choices by orienting the two tables -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors.Selector

open Finset Real Centres
open scoped Classical

variable {m n s u a b : ℕ} {X α β : Type} [Fintype X] [Fintype α] [Fintype β]

private lemma prescription (B : Finset (Fin n)) (c : Bool) :
    (uniform (Fin n → Bool)).pr (fun f => ∀ j ∈ B, f j = c) = (1/2:ℝ)^B.card := by
  have he : (uniform Bool).pr (fun y => y = c) = 1/2 := by
    rw [uniform_pr]
    cases c <;> norm_num [card_filter, Fintype.sum_bool]
  rw [uniform_tensor, Law.pr_all _ (fun j y => j ∈ B → y = c)]
  have h (j : Fin n) : (uniform Bool).pr (fun y => j ∈ B → y = c) =
      if j ∈ B then (1/2:ℝ) else 1 := by
    by_cases hj : j ∈ B
    · simpa [hj] using he
    · norm_num [hj, Law.pr, uniform]
  simp_rw [h]
  rw [← prod_filter]
  simp

private def fails (A : Finset (Fin m)) (B : Finset (Fin n)) (c : Bool)
    (f : Fin m → Fin n → Bool) : Prop :=
  ¬∃ i ∈ A, ∀ j ∈ B, f i j = c

private lemma fail_bound (A : Finset (Fin m)) (B : Finset (Fin n)) (c : Bool)
    (hA : 4^s ≤ A.card) (hB : B.card < s) :
    (uniform (Fin m → Fin n → Bool)).pr (fails A B c) ≤ exp (-((2:ℝ)^s)) := by
  let P := uniform (Fin n → Bool)
  let hit (i : Fin m) (g : Fin n → Bool) := i ∈ A ∧ ∀ j ∈ B, g j = c
  have hh (i : Fin m) : P.pr (fun g => ¬hit i g) =
      if i ∈ A then 1 - (1/2:ℝ)^B.card else 1 := by
    by_cases hi : i ∈ A
    · rw [P.pr_neg]
      simp only [hit, hi, true_and, ite_true, P, prescription]
    · simp [hi, hit, Law.pr, P.total]
  have hf : fails A B c = (fun f => ∀ i, ¬hit i (f i)) := by
    ext f; simp [fails, hit]
  rw [uniform_tensor, hf, Law.pr_all P (fun i g => ¬hit i g)]
  simp_rw [hh]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  have h1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=B.card)
  refine (pow_le_pow_left₀ (sub_nonneg.mpr h1)
    (show 1-(1/2:ℝ)^B.card ≤ exp (-((1/2:ℝ)^B.card)) by
      linarith [add_one_le_exp (-((1/2:ℝ)^B.card))]) A.card).trans ?_
  rw [← exp_nat_mul, exp_le_exp, mul_neg,neg_le_neg_iff]
  calc
    _ = (4:ℝ)^s*(1/2)^s := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul (by exact_mod_cast hA)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hB.le) (by positivity) (by positivity)

private def swap : (Fin m → Fin n → Bool) ≃ (Fin n → Fin m → Bool) :=
  ⟨Function.swap,Function.swap,fun _ => rfl,fun _ => rfl⟩

theorem orient (L L' : X → Finset (Fin m)) (R R' : X → Finset (Fin n))
    (hl : ∀ x, 4^s ≤ (L x).card) (hl' : ∀ x, (L' x).card < u)
    (hr : ∀ x, 4^u ≤ (R x).card) (hr' : ∀ x, (R' x).card < s)
    (hc : (Fintype.card X : ℝ) * (exp (-((2:ℝ)^s)) + exp (-((2:ℝ)^u))) < 1) :
    ∃ (l : X → Fin m) (r : X → Fin n), (∀ x, l x ∈ L x) ∧ (∀ x, r x ∈ R x) ∧
      ∀ x y, l x ∈ L' y → r y ∈ R' x → False := by
  let P := uniform (Fin m → Fin n → Bool)
  let bad (x : X) (f : Fin m → Fin n → Bool) :=
    fails (L x) (R' x) true f ∨ fails (R x) (L' x) false (swap f)
  have he (x) : P.pr (bad x) ≤ exp (-((2:ℝ)^s)) + exp (-((2:ℝ)^u)) := by
    apply (P.pr_or _ _).trans
    apply add_le_add (fail_bound _ _ _ (hl x) (hr' x))
    exact (uniform_reindex swap _).le.trans (fail_bound _ _ _ (hr x) (hl' x))
  have hloss : P.pr (fun f => ∃ x, bad x f) < 1 := by
    refine (P.pr_exists_le bad).trans_lt ((sum_le_sum (fun x _ => he x)).trans_lt ?_)
    simpa [mul_add] using hc
  obtain ⟨f,hf⟩ := P.exists_avoiding hloss
  have h1 : ∀ x, ∃ i ∈ L x, ∀ j ∈ R' x, f i j = true :=
    fun x => by_contra fun h => hf ⟨x,Or.inl h⟩
  have h2 : ∀ y, ∃ j ∈ R y, ∀ i ∈ L' y, f i j = false :=
    fun y => by_contra fun h => hf ⟨y,Or.inr h⟩
  choose l lp la using h1
  choose r rp ra using h2
  exact ⟨l,r,lp,rp,fun x y hx hy => Bool.noConfusion ((la x _ hy).symm.trans (ra y _ hx))⟩

theorem paired_lists (p : Law α) (q : Law β)
    (L L' : X → α → Prop) (R R' : X → β → Prop)
    (hl : ∀ x, p.pr (L x) = 1/2)
    (hl' : ∀ x, (p.pr (L' x))^a ≤ (1/2:ℝ)^a * exp (-16*s))
    (hr : ∀ x, q.pr (R x) = 1/2)
    (hr' : ∀ x, (q.pr (R' x))^b ≤ (1/2:ℝ)^b * exp (-16*u))
    (hs : 1 ≤ s) (hu : 1 ≤ u)
    (hc : (Fintype.card X : ℝ) *
      (exp (-((2:ℝ)^s)) + exp (-((2:ℝ)^u)) + exp (-(s:ℝ)*u)) < 1) :
    ∃ (l : X → Fin a → α) (r : X → Fin b → β),
      (∀ x i, L x (l x i)) ∧ (∀ y j, R y (r y j)) ∧
      ∀ x y, (∀ i, L' y (l x i)) → (∀ j, R' x (r y j)) → False := by
  obtain ⟨f,hf,hf'⟩ := table p L L' hl hl' hs hu (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith [exp_pos (-((2:ℝ)^u))]) (by positivity)) hc)
  obtain ⟨g,hg,hg'⟩ := table q R R' hr hr' hu hs (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by rw [neg_mul, mul_comm (u:ℝ), ← neg_mul]; linarith [exp_pos (-((2:ℝ)^s))])
      (by positivity)) hc)
  obtain ⟨l,r,lp,rp,h⟩ := orient
    (fun x => {i | allTest (L x) (f i)}) (fun x => {i | allTest (L' x) (f i)})
    (fun x => {i | allTest (R x) (g i)}) (fun x => {i | allTest (R' x) (g i)})
    hf hf' hg hg' (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (exp_pos _).le) (by positivity)) hc)
  exact ⟨fun x => f (l x), fun y => g (r y),fun x => (mem_filter.mp (lp x)).2,
    fun y => (mem_filter.mp (rp y)).2,fun x y hx hy =>
      h x y (mem_filter.mpr ⟨mem_univ _,hx⟩) (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

end TruthMines.Results.ProgressionColors.Selector
