module

public import TruthMines.LargeAlphabetDeletion.Converse

/-!
# Finite experiments and logarithmic scores
-/

@[expose] public section

namespace TruthMines.RepeatChannel

noncomputable section

open Finset Real LargeAlphabetDeletion

/-- A finitely supported expectation, including its action on arbitrary tests. -/
structure Experiment (α : Type) where
  E : (α → ℝ) → ℝ
  const (c : ℝ) : E (fun _ => c) = c
  mono {f g : α → ℝ} : (∀ x, f x ≤ g x) → E f ≤ E g
  add (f g : α → ℝ) : E (fun a => f a + g a) = E f + E g
  mul (c : ℝ) (f : α → ℝ) : E (fun a => c * f a) = c * E f
  finite : ∃ s : Finset α, ∀ f g : α → ℝ, (∀ a ∈ s, f a = g a) → E f = E g

namespace Experiment

variable {α β : Type} (P : Experiment α) {f g : α → ℝ}

@[simp] lemma point_const (c : ℝ) : P.E (fun _ => c) = c := P.const c

def point (x : α) : Experiment α where
  E f := f x
  const _ := rfl
  mono h := h x
  add _ _ := rfl
  mul _ _ := rfl
  finite := ⟨{x}, fun _ _ h => h x (by simp)⟩

@[simp] lemma point_eval (x : α) (h : α → ℝ) : (point x).E h = h x := rfl

def bind (F : α → Experiment β) : Experiment β where
  E h := P.E fun a => (F a).E h
  const _ := by simp
  mono h := P.mono fun a => (F a).mono h
  add _ _ := by simp only [add]
  mul _ _ := by simp only [mul]
  finite := by
    classical
    obtain ⟨s,hs⟩ := P.finite
    choose t ht using (fun a => (F a).finite)
    exact ⟨s.biUnion t, fun f g h => hs _ _ fun a ha =>
      ht a f g fun b hb => h b (mem_biUnion.mpr ⟨a,ha,hb⟩)⟩

lemma bind_eval (F : α → Experiment β) (h : β → ℝ) :
    (P.bind F).E h = P.E (fun a => (F a).E h) := rfl

lemma sub (f g : α → ℝ) :
    P.E (fun a => f a - g a) = P.E f - P.E g := by
  simp_rw [sub_eq_add_neg, ← neg_one_mul (g _)]
  rw [P.add, P.mul, neg_one_mul]

lemma sum (s : Finset β) (h : α → β → ℝ) :
    P.E (fun a => ∑ b ∈ s, h a b) = ∑ b ∈ s, P.E (fun a => h a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp only [sum_insert hb, P.add, ih]

lemma nonneg (h : ∀ a, 0 ≤ f a) : 0 ≤ P.E f := by
  simpa only [point_const] using P.mono (f := fun _ => 0) h

lemma upper {c : ℝ} (h : ∀ a, f a ≤ c) : P.E f ≤ c := by
  simpa only [point_const] using P.mono (g := fun _ => c) h

lemma lower {c : ℝ} (h : ∀ a, c ≤ f a) : c ≤ P.E f := by
  simpa only [point_const] using P.mono (f := fun _ => c) h

open scoped Classical in
def mass (a : α) : ℝ := P.E fun b => if a = b then 1 else 0

open scoped Classical in
lemma mass_nonneg (a : α) : 0 ≤ P.mass a :=
  P.nonneg fun _ => ite_nonneg zero_le_one le_rfl

lemma expand : ∃ s : Finset α, ∀ f : α → ℝ, P.E f = ∑ a ∈ s, P.mass a * f a := by
  classical
  obtain ⟨s,hs⟩ := P.finite
  refine ⟨s, fun f => ?_⟩
  have t := P.sum s (fun b a => f a * (if a = b then 1 else 0))
  simp only [P.mul] at t
  simp_rw [mul_comm (P.mass _) (f _)]
  apply Eq.trans _ t
  apply hs
  intro b hb
  simp [mul_ite, hb]

lemma expand_on {s t : Finset α} (hs : ∀ f : α → ℝ,
    P.E f = ∑ a ∈ s, P.mass a * f a) (hst : s ⊆ t) (f : α → ℝ) :
    P.E f = ∑ a ∈ t, P.mass a * f a := by
  classical
  rw [hs]
  apply sum_subset hst
  intro a _ ha
  have h : P.mass a = 0 := by
    unfold mass
    rw [hs]
    simp [mul_ite, ha]
  rw [h, zero_mul]

lemma mono_mass (h : ∀ a, 0 < P.mass a → f a ≤ g a) : P.E f ≤ P.E g := by
  obtain ⟨s,hs⟩ := P.expand
  rw [hs, hs]
  apply sum_le_sum
  intro a _
  rcases (P.mass_nonneg a).eq_or_lt with he|hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h a hp) hp.le

lemma pos (h : ∀ a, 0 < f a) : 0 < P.E f := by
  obtain ⟨s,hs⟩ := P.expand
  have he := hs (fun _ => 1)
  simp only [point_const, mul_one] at he
  obtain ⟨a,ha,hm⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ a ∈ s, P.mass a ≠ 0 by linarith)
  rw [hs]
  exact sum_pos' (fun a _ => mul_nonneg (P.mass_nonneg a) (h a).le)
    ⟨a,ha,mul_pos (lt_of_le_of_ne (P.mass_nonneg a) hm.symm) (h a)⟩

lemma log_bound (f : α → ℝ) : P.E f ≤ log (P.E fun a => exp (f a)) := by
  set z := P.E fun a => exp (f a)
  have hz : 0 < z := P.pos fun a => exp_pos _
  have h : ∀ a, f a - log z ≤ z⁻¹ * exp (f a) - 1 := by
    intro a
    have hu := log_le_sub_one_of_pos (div_pos (exp_pos (f a)) hz)
    rw [log_div (exp_pos _).ne' hz.ne', log_exp, div_eq_inv_mul] at hu
    exact hu
  have hu := P.mono h
  rw [P.sub, P.sub, P.const, P.const, P.mul, inv_mul_cancel₀ hz.ne'] at hu
  linarith

end Experiment

end

end TruthMines.RepeatChannel
