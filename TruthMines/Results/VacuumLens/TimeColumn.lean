module

public import TruthMines.Results.VacuumLens.ChainFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The signed time moment, including a possibly null central component
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Chain

variable {A B : Chain} {h : ℝ}

@[expose] noncomputable def timed (A : Chain) (h i : ℝ) :=
  i*A.time i + if i=h then A.lead.t else 0

@[expose] noncomputable def energyOn (A : Chain) (s : Finset ℝ) :=
  (∑ i ∈ s, i*A.time i^2) + A.lead.t^2

theorem timed_pair (A : Chain) {s : Finset ℝ} (hs : h ∈ s) (k : ℝ → ℝ) (k₀ : ℝ) :
    (∑ i ∈ s, A.timed h i*k i) - A.lead.t*k₀ =
      (∑ i ∈ s, i*A.time i*k i) + A.lead.t*(k h-k₀) := by
  simp only [timed,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',ite_true,hs]
  ring

theorem Moments.lead (p : A.Moments h B) : h*A.lead.t=0 := by
  have he := p.pole
  unfold central at he
  rw [he]
  split <;> simp_all only [zero_mul,mul_zero]

theorem Moments.timed_time (p : A.Moments h B) {s : Finset ℝ} (hs : h ∈ s) :
    (∑ i ∈ s, A.timed h i*A.time i) - A.lead.t*B.jump = A.energyOn s := by
  rw [timed_pair _ hs]
  have hl := p.pole
  unfold central at hl
  unfold energyOn
  simp only [sq,mul_assoc,hl]
  split <;> simp

theorem Moments.timed_spin (p : A.Moments h B) :
    (∑ i ∈ A.sites, A.timed h i*A.axis i) - A.lead.t*B.oppAxis h = A.spin := by
  rw [timed_pair _ p.horizon_mem]
  have hl := p.pole
  unfold central at hl
  unfold spin
  rw [hl]
  split <;> simp

theorem Moments.timed_bound (p : A.Moments h B) (hh : 0 ≤ h)
    {s : Finset ℝ} (hs : h ∈ s) (hi : s ⊆ A.sites) {t : ℝ} (ht : ∀ i ∈ s, i ≤ t) :
    (∑ i ∈ s, A.timed h i^2)-A.lead.t^2 ≤ t*A.energyOn s := by
  have h₀ : (∑ i ∈ s, A.timed h i^2) =
      (∑ i ∈ s, (i*A.time i)^2)+A.lead.t^2 := by
    simp only [timed,add_sq,sum_add_distrib,ite_pow,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_ite,mul_zero,sum_ite_eq',hs,ite_true]
    linarith only [congrArg (fun u => u*A.time h) p.lead]
  rw [h₀,add_sub_cancel_right]
  have h₁ : (∑ i ∈ s, (i*A.time i)^2) ≤ t*(∑ i ∈ s, i*A.time i^2) := by
    rw [mul_sum]
    refine sum_le_sum fun i hm => ?_
    have hi' := hh.trans (p.bounds _ (hi hm)).1
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ht i hm) hi') (sq_nonneg (A.time i))]
  exact h₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (hh.trans (ht _ hs)))

theorem Moments.bounded (p : A.Moments h B) (hh : 0 ≤ h) :
    (∑ i ∈ A.sites, A.timed h i^2)-A.lead.t^2 ≤ A.tip*A.energy :=
  p.timed_bound hh p.horizon_mem (Subset.refl _) fun i hi => (p.bounds i hi).2

end Chain

end TruthMines.Results.VacuumLens
