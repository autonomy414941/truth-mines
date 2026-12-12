import TruthMines.IrvingNumbers.Sparsity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Averaging over the rank at which to switch

For a cut t, use lower ranks up to t and upper ranks above it. A flexible
vertex whose lower rank is exactly t goes into both buckets. Averaged over
all cuts it therefore gets at least (a+1)/a copies. This pays for increasing
its charge by one without losing any total weight.
-/

namespace TruthMines.IrvingNumbers
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {χ : ℕ → ι} {N a p : ℕ} {c : ι} {S B : Finset ℕ}
  {C : Finset ι} {d : ℕ → ℕ} {x : ℕ}

def weight (a n : ℕ) : ℝ := 1 / (1 + 1 / (a : ℝ)) ^ n

def mass (a : ℕ) (d : ℕ → ℕ) (S : Finset ℕ) : ℝ := ∑ x ∈ S, weight a (d x)

theorem weight_nonneg (a n : ℕ) : 0 ≤ weight a n := by unfold weight; positivity

theorem weight_le (a n : ℕ) : weight a n ≤ 1 := by
  unfold weight
  simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by simp : (1:ℝ) ≤ 1 + 1 / (a:ℝ)) (n := n))

theorem weight_step (ha : 1 ≤ a) (n : ℕ) :
    (a : ℝ) * weight a n = (a+1 : ℝ) * weight a (n+1) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  unfold weight
  rw [pow_succ]
  field_simp

theorem weight_tail (ha : 1 ≤ a) {f n : ℕ} (hn : a*f ≤ n) :
    weight a n ≤ 1 / (2:ℝ)^f := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have h : (2:ℝ) ≤ (1+1/(a:ℝ))^a := by
    refine le_trans ?_ (one_add_mul_le_pow (a := 1/(a:ℝ)) (by linarith [one_div_pos.mpr hp]) a)
    rw [mul_one_div, div_self hp.ne']
    norm_num
  apply one_div_le_one_div_of_le (by positivity)
  refine (pow_le_pow_left₀ (by norm_num) h f).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by simp) hn

theorem mass_mono {T : Finset ℕ} (h : S ⊆ T) :
    mass a d S ≤ mass a d T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => weight_nonneg _ _)

theorem mass_union (a : ℕ) (d : ℕ → ℕ) (S T : Finset ℕ) :
    mass a d (S ∪ T) ≤ mass a d S + mass a d T := by
  have h : 0 ≤ mass a d (S ∩ T) := sum_nonneg (fun _ _ => weight_nonneg _ _)
  exact (le_add_of_nonneg_right h).trans_eq (sum_union_inter (f := fun x => weight a (d x)))

theorem mass_le_card (a : ℕ) (d : ℕ → ℕ) (S : Finset ℕ) : mass a d S ≤ S.card := by
  simpa [mass] using (sum_le_sum (s := S) (fun x _ => weight_le a (d x)))

def bucket (l h t j : ℕ) : Prop := if j ≤ t then l = j else h = j ∧ t ≤ l

private theorem copies {l h t : ℕ} (hl : 1 ≤ l) (hlh : l ≤ h) (hh : h ≤ a)
    {w : ℝ} (hw : 0 ≤ w) :
    w + (if l < h ∧ t = l then w else 0) ≤
      ∑ j ∈ Icc 1 a, if bucket l h t j then w else 0 := by
  let v := fun j => if bucket l h t j then w else (0 : ℝ)
  have vn : ∀ j, 0 ≤ v j := by intro j; unfold v; split <;> simp [hw]
  split
  next e =>
    obtain ⟨hlh', heq⟩ := e
    subst t
    have sub : ({l,h} : Finset ℕ) ⊆ Icc 1 a := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_Icc]; omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := v) sub (fun i _ _ => vn i))
    rw [sum_pair hlh'.ne]
    simp [v, bucket, not_le.mpr hlh']
  next =>
    rw [add_zero]
    by_cases hlt : l ≤ t
    · have hmem : l ∈ Icc 1 a := mem_Icc.mpr ⟨hl, by omega⟩
      simpa [v,bucket,hlt] using
        (single_le_sum (f := v) (fun j _ => vn j) hmem)
    · have hmem : h ∈ Icc 1 a := mem_Icc.mpr ⟨by omega,hh⟩
      have hth : ¬ h ≤ t := by omega
      have htl : t ≤ l := by omega
      simpa [v,bucket,hth,htl] using
        (single_le_sum (f := v) (fun j _ => vn j) hmem)

private theorem paid {l h : ℕ} (hl : 1 ≤ l) (hlh : l ≤ h) (hh : h ≤ a) (n : ℕ) :
    (a:ℝ) * weight a n ≤
      ∑ t ∈ Icc 1 a, ∑ j ∈ Icc 1 a, if bucket l h t j then
        weight a (n + if l = h then 0 else 1) else 0 := by
  let w := weight a (n + if l = h then 0 else 1)
  refine le_trans ?_ (sum_le_sum (s := Icc 1 a) (fun t _ =>
    copies (t := t) hl hlh hh (show 0 ≤ w from weight_nonneg _ _)))
  have hcard : (Icc 1 a).card = a := by simp
  rw [sum_add_distrib, sum_const, hcard, nsmul_eq_mul]
  rcases hlh.eq_or_lt with e|e
  · simp [e]
  · have hlm : l ∈ Icc 1 a := mem_Icc.mpr ⟨hl,by omega⟩
    simp only [e, e.ne, ↓reduceIte, true_and, sum_ite_eq', hlm]
    rw [weight_step (by omega : 1 ≤ a)]
    exact le_of_eq (by ring)

/-- Extra room at the cutoff makes the relative error uniform in the arity. -/
def padding (a : ℕ) := 3 * Nat.clog 2 a + 11

/-- Weighted induction statement with `f` colours still available. -/
def Bound (χ : ℕ → ι) (N a f : ℕ) (K : ℝ) : Prop :=
  ∀ (S : Finset ℕ) (C : Finset ι) (d : ℕ → ℕ), C.card = f → (∀ x ∈ S, x ≤ N) →
    Sparse χ a S C d → (∀ x ∈ S, d x ≤ a*(f+padding a)) → mass a d S ≤ K

variable [DecidableEq ι] {K : ℝ} {f : ℕ}

theorem Fan.estimate (b : Fan χ N p c B) (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (ih : Bound χ N a f K) (s : Sparse χ a S C d)
    (hs : B ⊆ S) (hp : p ∈ S) (hc : c ∈ C) (hC : C.card = f+1)
    (hd : ∀ x ∈ B, d x < a*(f+padding a)) : mass a d B ≤ a*K := by
  let L := fun x => low χ a c (x-p)
  let H := fun x => high χ a c (x-p)
  let D := fun x => d x + flex χ a p c x
  let A := fun t j => B.filter (fun x => bucket (L x) (H x) t j)
  have he : ∀ t j, mass a D (A t j) ≤ K := by
    intro t j
    have hab : A t j ⊆ B := filter_subset _ _
    have hb : Fan χ N p c (A t j) :=
      ⟨fun x hx => b.valid x (hab hx)⟩
    refine ih _ (C.erase c) _ (by rw [card_erase_of_mem hc,hC]; omega)
      (fun x hx => (hb.valid x hx).2.1)
      (s.child hb av ha (hab.trans hs) hp (m := j) ?_) ?_
    · by_cases ej : j ≤ t
      · exact .inl fun x hx => by
          simpa only [bucket,L,ite_eq_left ej] using (mem_filter.mp hx).2
      · exact .inr fun x hx => by
          have h : bucket (L x) (H x) t j := (mem_filter.mp hx).2
          rw [bucket, ite_eq_right ej] at h
          exact h.1
    · intro x hx
      have := hd x (hab hx)
      unfold D flex
      split <;> omega
  have hp' : (0:ℝ) < a := by exact_mod_cast ha
  apply le_of_mul_le_mul_left _ hp'
  calc
    (a:ℝ) * mass a d B ≤ ∑ x ∈ B, ∑ t ∈ Icc 1 a, ∑ j ∈ Icc 1 a,
        if bucket (L x) (H x) t j then weight a (D x) else 0 := by
      unfold mass
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨h₁,h₂,h₃⟩ := b.bounds ha hx
      exact paid h₁ h₂ h₃ (d x)
    _ = ∑ t ∈ Icc 1 a, ∑ j ∈ Icc 1 a, mass a D (A t j) := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      simp only [A, mass, sum_filter]
    _ ≤ ∑ _t ∈ Icc 1 a, ∑ _j ∈ Icc 1 a, K :=
      sum_le_sum fun t _ => sum_le_sum fun j _ => he t j
    _ = (a:ℝ) * (a*K) := by simp [nsmul_eq_mul]

/-- Retain all successors in available colours whose charges are below
the next cutoff. The discarded mass is estimated separately. -/
theorem pivot_estimate (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (ih : Bound χ N a f K) (s : Sparse χ a S C d)
    (hn : ∀ x ∈ S, x ≤ N) (hp : p ∈ S) (hC : C.card = f+1)
    (hs : B ⊆ S) (hb : ∀ x ∈ B, p < x ∧ χ (x-p) ∈ C ∧ d x < a*(f+padding a)) :
    mass a d B ≤ ((f:ℝ)+1) * (a*K) := by
  let g := fun x => χ (x-p)
  have hmap : ∀ x ∈ B, g x ∈ C := fun x hx => (hb x hx).2.1
  unfold mass
  rw [← sum_fiberwise_of_maps_to hmap]
  have h : ∀ c ∈ C, mass a d (B.filter fun x => g x = c) ≤ a*K := by
    intro c hc
    have hsub : (B.filter fun x => g x = c) ⊆ S := (filter_subset _ _).trans hs
    have fan : Fan χ N p c (B.filter fun x => g x = c) := by
      constructor
      intro x hx
      exact ⟨(hb x (mem_filter.mp hx).1).1, hn x (hsub hx), (mem_filter.mp hx).2⟩
    exact fan.estimate av ha ih s hsub hp hc hC (fun x hx => (hb x (mem_filter.mp hx).1).2.2)
  exact (sum_le_sum h).trans_eq (by simp [hC,nsmul_eq_mul])

end
end TruthMines.IrvingNumbers
