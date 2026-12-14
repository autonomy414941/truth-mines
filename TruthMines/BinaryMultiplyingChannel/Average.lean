module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Finite uniform averages and concentration

All sources of randomness in the coding argument are uniform on finite types.
The one-sided weak law below uses the exponential moment at a single small
positive argument, selected before taking the block length to infinity.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real Topology

variable {α β : Type} [Fintype α] [Fintype β]

def avg (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

@[simp] theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]

@[simp] theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num

theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h i) (by positivity)

theorem avg_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun i _ ↦ h i) (by positivity)

theorem avg_add (f g : α → ℝ) :
    avg (fun i ↦ f i + g i) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (f g : α → ℝ) :
    avg (fun i ↦ f i - g i) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    avg (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, sum_div]
  rw [sum_comm]

theorem avg_const_mul (c : ℝ) (f : α → ℝ) :
    avg (fun i ↦ c * f i) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_prod (f : α × β → ℝ) :
    avg f = avg (fun x ↦ avg (fun y ↦ f (x, y))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← sum_div]
  rw [div_div, mul_comm]

theorem avg_comm (f : α → β → ℝ) :
    avg (fun x ↦ avg (f x)) = avg (fun y ↦ avg (fun x ↦ f x y)) := by
  simp only [avg, ← sum_div, div_div]
  rw [sum_comm, mul_comm]

theorem avg_equiv (e : α ≃ β) (f : α → ℝ) (g : β → ℝ) (h : ∀ i, f i = g (e i)) :
    avg f = avg g := by
  rw [avg, avg, Fintype.card_congr e, Fintype.sum_equiv e f g h]

theorem avg_pi (f : α → ℝ) (n : ℕ) :
    avg (fun w : Fin n → α ↦ ∏ i, f (w i)) = avg f ^ n := by
  have h := Fintype.prod_sum (κ := fun _ : Fin n ↦ α) (fun _ x ↦ f x)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  simp only [avg, div_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, h]

theorem avg_ind_eq (p : α → Prop) [DecidablePred p] :
    avg (fun a ↦ ind (p a)) = (#{a | p a} : ℝ) / Fintype.card α := by
  unfold avg
  congr 1
  rw [← sum_boole]
  exact sum_congr rfl fun i _ ↦ by by_cases h : p i <;> simp [h]

@[simp] theorem avg_const [Nonempty α] (x : ℝ) : avg (fun _ : α ↦ x) = x := by
  have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem exists_le_avg [Nonempty α] (f : α → ℝ) : ∃ a, f a ≤ avg f := by
  by_contra! h
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have : avg (fun _ : α ↦ avg f) < avg f :=
    (div_lt_div_of_pos_right (sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ h i)) hn)
  simp at this

private theorem exp_moment [Nonempty α] (f : α → ℝ) (h : avg f < 0) :
    ∃ t : ℝ, 0 < t ∧ avg (fun a ↦ exp (t * f a)) < 1 := by
  let g (t : ℝ) := avg (fun a ↦ exp (t * f a))
  have hd : HasDerivAt g (avg f) 0 := by
    have d : HasDerivAt (∑ i, fun t : ℝ ↦ exp (t * f i)) (∑ i, f i) 0 := by
      apply HasDerivAt.sum
      intro i _
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (f i)).exp
    simpa [g, avg, Finset.sum_apply] using d.div_const (Fintype.card α : ℝ)
  have he := (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (gt_mem_nhds h)
  obtain ⟨t, ht, he⟩ := (Filter.Eventually.and (eventually_mem_nhdsWithin) he).exists
  have ht' : 0 < t := ht
  have hg : g 0 = 1 := by simp [g]
  simp only [zero_add, hg, smul_eq_mul] at he
  refine ⟨t, ht', ?_⟩
  change g t < 1
  by_contra! hh
  exact he.not_ge (mul_nonneg (by positivity) (sub_nonneg.mpr hh))

/-- Uniform iid words have small upper-tail probability for any bounded score. -/
theorem typical [Nonempty α] (f : α → ℝ) {b ε : ℝ} (hb : avg f < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, avg (fun w : Fin n → α ↦
      ind ((n : ℝ) * b < ∑ i, f (w i))) < ε := by
  obtain ⟨t, ht, hm⟩ := exp_moment (fun x ↦ f x - b)
    (by rw [avg_sub f (fun _ ↦ b), avg_const]; linarith)
  have hn := avg_nonneg (fun a ↦ (exp_pos (t * (f a - b))).le)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hn hm).eventually
    (gt_mem_nhds hε)] with n h
  refine lt_of_le_of_lt ?_ h
  rw [← avg_pi]
  apply avg_mono
  intro w
  rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold ind
  split
  · exact Real.one_le_exp_iff.mpr (mul_nonneg ht.le (by linarith))
  · exact (Real.exp_pos _).le

end TruthMines.BMC
