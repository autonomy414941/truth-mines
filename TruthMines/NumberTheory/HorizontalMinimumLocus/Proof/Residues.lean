module

public import TruthMines.NumberTheory.HorizontalMinimumLocus.Statement
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Ultrametric estimates for finite sums and Frobenius powers
-/

@[expose] public section

noncomputable section

namespace TruthMines.NumberTheory.HorizontalMinimumLocus

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem scalar_norm (x : ℤ_[p]) : ‖scalars p x‖ = ‖x‖ :=
  PadicComplex.norm_extends' p (x : ℚ_[p])

theorem prime_small (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p]
  exact (PadicComplex.norm_extends' p _).trans_lt Padic.norm_p_lt_one

theorem prime_pos (p : ℕ) [Fact p.Prime] : 0 < ‖(p : ℂ_[p])‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem bound_add {x y : ℂ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem bound_sub {x y : ℂ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact bound_add hx (by rwa [norm_neg])

theorem small_add {x y : ℂ_[p]} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem small_sub {x y : ℂ_[p]} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact small_add hx (by rwa [norm_neg])

theorem small_sum {ι : Type*} {s : Finset ι} {r : ℝ} (hr : 0 < r)
    {f : ι → ℂ_[p]} (hf : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact small_add (hf _ (mem_insert_self _ _)) (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)))

theorem bound_sum {ι : Type*} {s : Finset ι} {r : ℝ} (hr : 0 ≤ r)
    {f : ι → ℂ_[p]} (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hr
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty hs hf

/-- The residue of an integral argument is represented by the second entry. -/
def Red (x y : ℂ_[p]) : Prop := ‖y‖ ≤ 1 ∧ ‖x - y‖ < 1

namespace Red

variable {x y u v : ℂ_[p]}

theorem bound (h : Red x y) : ‖x‖ ≤ 1 := by
  simpa using bound_add h.2.le h.1

theorem refl (h : ‖x‖ ≤ 1) : Red x x := ⟨h, by simp⟩

theorem zero : Red (0 : ℂ_[p]) 0 := refl (by simp)

theorem one : Red (1 : ℂ_[p]) 1 := refl (by simp)

theorem add (h : Red x y) (g : Red u v) : Red (x + u) (y + v) := by
  refine ⟨bound_add h.1 g.1, ?_⟩
  rw [add_sub_add_comm]
  exact small_add h.2 g.2

theorem trans (h : Red x y) (g : Red y v) : Red x v := by
  refine ⟨g.1, ?_⟩
  simpa using small_add h.2 g.2

theorem mul (h : Red x y) (g : Red u v) : Red (x * u) (y * v) := by
  refine ⟨by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h.1).trans g.1, ?_⟩
  rw [show x * u - y * v = (x-y) * u + y * (u-v) by ring]
  apply small_add
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) g.bound).trans_lt h.2
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.1).trans_lt g.2

theorem pow (h : Red x y) (n : ℕ) : Red (x^n) (y^n) := by
  induction n with
  | zero => simpa using (one (p := p))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem prod {ι : Type*} {s : Finset ι} {f g : ι → ℂ_[p]}
    (h : ∀ i ∈ s, Red (f i) (g i)) : Red (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (p := p))
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h _ (mem_insert_self _ _)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℂ_[p]}
    (h : ∀ i ∈ s, Red (f i) (g i)) : Red (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (p := p))
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h _ (mem_insert_self _ _)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

end Red

private theorem middle (x y : ℂ_[p]) (n : ℕ) (hn : n ≠ 0) :
    (x + y)^n - (x^n + y^n) =
      ∑ k ∈ (range n).erase 0, x^k * y^(n-k) * (n.choose k : ℂ_[p]) := by
  rw [add_pow, sum_range_succ,
    ← sum_erase_add (range n) _ (mem_range.mpr (Nat.pos_of_ne_zero hn))]
  simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self,
    Nat.cast_one, mul_one, one_mul]
  ring

private theorem binom_bound (n : ℕ) {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {k : ℕ} (hk : k ∈ (range (p^n)).erase 0) :
    ‖x^k * y^(p^n-k) * ((p^n).choose k : ℂ_[p])‖ ≤ ‖x‖ * ‖(p : ℂ_[p])‖ := by
  obtain ⟨hne, hlt⟩ := mem_erase.mp hk
  obtain ⟨b, hb⟩ := (Fact.out : p.Prime).dvd_choose_pow hne (mem_range.mp hlt).ne
  rw [hb, Nat.cast_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul]
  apply mul_le_mul _ _ (by positivity) (norm_nonneg _)
  · refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hy)).trans ?_
    simpa using pow_le_pow_of_le_one (norm_nonneg _) hx (show 1 ≤ k from Nat.one_le_iff_ne_zero.mpr hne)
  · exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

/-- A strict version of Frobenius additivity when one summand is small. -/
theorem frob_small (n : ℕ) {x y : ℂ_[p]} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    ‖(x+y)^(p^n) - (x^(p^n) + y^(p^n))‖ < ‖(p : ℂ_[p])‖ := by
  rw [middle _ _ _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  apply small_sum (prime_pos p)
  exact fun _ hk ↦ (binom_bound n hx.le hy hk).trans_lt
    (mul_lt_of_lt_one_left (prime_pos p) hx)

theorem pow_integral {x : ℂ_[p]} {n : ℕ} (hn : n ≠ 0) (h : ‖x^n‖ ≤ 1) :
    ‖x‖ ≤ 1 := by
  rw [norm_pow] at h
  exact le_of_pow_le_pow_left₀ hn zero_le_one (by simpa using h)

/-- Reduction to 1 can be detected after taking any p-power. -/
theorem one_of_pow {x : ℂ_[p]} {n : ℕ} (h : Red (x^(p^n)) 1) : Red x 1 := by
  have hn := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  have hx := pow_integral hn h.bound
  have hy := bound_sub hx (show ‖(1 : ℂ_[p])‖ ≤ 1 by simp)
  have hb : ‖((x-1)+1)^(p^n) - ((x-1)^(p^n) + 1^(p^n))‖ ≤ ‖(p : ℂ_[p])‖ := by
    rw [middle _ _ _ hn]
    apply bound_sum (norm_nonneg _)
    intro k hk
    exact (binom_bound n hy (by simp) hk).trans (mul_le_of_le_one_left (norm_nonneg _) hy)
  simp only [sub_add_cancel, one_pow] at hb
  have hh := small_sub h.2 (hb.trans_lt (prime_small p))
  rw [show x^(p^n) - 1 - (x^(p^n) - ((x-1)^(p^n) + 1)) = (x-1)^(p^n) by ring,
    norm_pow] at hh
  exact ⟨by simp, lt_of_pow_lt_pow_left₀ (p^n) zero_le_one (by simpa using hh)⟩

theorem red_of_pow {x y : ℂ_[p]} (n : ℕ) (hy : y = 0 ∨ y = 1)
    (h : Red (x^(p^n)) y) : Red x y := by
  rcases hy with rfl | rfl
  · have hh := h.2
    rw [sub_zero, norm_pow] at hh
    refine ⟨by simp, ?_⟩
    rw [sub_zero]
    exact lt_of_pow_lt_pow_left₀ (p^n) zero_le_one (by simpa using hh)
  · exact one_of_pow h


private theorem frob_sum (n : ℕ) {ι : Type*} {s : Finset ι} {f : ι → ℂ_[p]}
    (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖(∑ i ∈ s, f i) ^ (p^n) - ∑ i ∈ s, f i ^ (p^n)‖ < ‖(p : ℂ_[p])‖ := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)] using prime_pos p
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ < 1 := fun i hi ↦ h i (mem_insert_of_mem hi)
    have hx := frob_small n (h a (mem_insert_self _ _)) (small_sum zero_lt_one hs).le
    rw [sum_insert ha, sum_insert ha]
    refine lt_of_eq_of_lt ?_ (small_add hx (ih hs))
    congr 1
    ring

/-- This integral polynomial is zero at 1. Its p^k-th power detects
a primitive p^(k+1)-st root after dividing by p. -/
def detector {R : Type*} [CommRing R] (p : ℕ) (x : R) : R :=
  ∑ j ∈ range p, (1 - x^j)

@[simp] theorem detector_one {R : Type*} [CommRing R] (p : ℕ) :
    detector p (1 : R) = 0 := by simp [detector]

theorem map_detector {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : ℕ) (x : R) : f (detector p x) = detector p (f x) := by
  simp [detector]

private theorem frob_detector {x : ℂ_[p]} (h : Red x 1) (n : ℕ) :
    ‖detector p x ^ (p^n) - detector p (x ^ (p^n))‖ < ‖(p : ℂ_[p])‖ := by
  have hw (j : ℕ) : ‖1 - x^j‖ < 1 := by
    rw [norm_sub_rev]
    simpa using (h.pow j).2
  have h₁ := frob_sum n (s := range p) (f := fun j ↦ 1-x^j) (fun j _ ↦ hw j)
  have h₂ : ‖∑ j ∈ range p, ((1-x^j)^(p^n) - (1-(x^(p^n))^j))‖ < ‖(p : ℂ_[p])‖ := by
    apply small_sum (prime_pos p)
    intro j _
    have hj := frob_small n (hw j) (h.pow j).bound
    rw [sub_add_cancel, one_pow, ← pow_mul, Nat.mul_comm j, pow_mul] at hj
    rw [show (1-x^j)^(p^n) - (1-(x^(p^n))^j) =
      -(1-((1-x^j)^(p^n)+(x^(p^n))^j)) by ring, norm_neg]
    exact hj
  rw [sum_sub_distrib] at h₂
  simpa only [detector, sub_add_sub_cancel] using small_add h₁ h₂

theorem detector_red {x : ℂ_[p]} {n : ℕ} (hx : x ^ (p^(n+1)) = 1) :
    Red (detector p x ^ (p^n) / (p : ℂ_[p])) (if x^(p^n) = 1 then 0 else 1) := by
  have h := frob_detector (one_of_pow (n := n+1) (x := x) (by rw [hx]; exact Red.one)) n
  have hd : detector p (x^(p^n)) = (p : ℂ_[p]) * (if x^(p^n) = 1 then 0 else 1) := by
    split
    next he => simp [he]
    next he =>
      have hs : ∑ j ∈ range p, (x^(p^n))^j = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr he)
        rw [geom_sum_mul, ← pow_mul, ← pow_succ, hx, sub_self]
      simp [detector, sum_sub_distrib, hs]
  rw [hd] at h
  refine ⟨by split <;> simp, ?_⟩
  rw [div_sub' (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), norm_div,
    div_lt_one (prime_pos p)]
  exact h

/-- The dual estimate used in recovering the coefficient of a subset. -/
theorem geom_bound {x : ℂ_[p]} {n : ℕ} (hx : x ^ (p^(n+1)) = 1) :
    ‖∑ j ∈ range p, x^j‖ ^ (p^n) ≤ ‖(p : ℂ_[p])‖ := by
  have h := (detector_red hx).bound
  rw [norm_div, div_le_one (prime_pos p)] at h
  rw [show ∑ j ∈ range p, x^j = (p : ℂ_[p]) - detector p x by
    simp [detector, sum_sub_distrib]]
  rw [norm_pow] at h
  have ht : ‖(p : ℂ_[p])‖ ^ (p^n) ≤ ‖(p : ℂ_[p])‖ := by
    simpa using pow_le_pow_of_le_one (norm_nonneg _) (prime_small p).le
      (show 1 ≤ p^n from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  by_cases hh : ‖(p : ℂ_[p])‖ ≤ ‖detector p x‖
  · exact (pow_le_pow_left₀ (norm_nonneg _) (bound_sub hh le_rfl) _).trans h
  · exact (pow_le_pow_left₀ (norm_nonneg _) (bound_sub le_rfl (not_le.mp hh).le) _).trans ht
end TruthMines.NumberTheory.HorizontalMinimumLocus
