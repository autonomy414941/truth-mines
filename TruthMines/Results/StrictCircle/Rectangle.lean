module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Charge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extract a rectangle of comparisons from a threshold relation.
Split the pooled multiset of scores at a median. In the two recursive
calls both scores lie strictly on the same side of the median. The
sum of the r-th powers of their weights contracts when r > 1. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon Real
namespace TruthMines.Results.StrictCircle

variable {n : ℕ} {r : ℝ} {s t : Finset (Vec n)} {f g : Vec n → ℝ}

def above (s t : Finset (Vec n)) (f g : Vec n → ℝ) :=
  law fun x y => event s t x y * flag (g y ≤ f x)

theorem above_le (s t : Finset (Vec n)) (f g : Vec n → ℝ) : above s t f g ≤ joint s t :=
  law_le fun _ _ => mul_le_of_le_one_right (event_nonneg _ _ _ _) (flag_le_one _)

private theorem split_above (s t : Finset (Vec n)) (f g : Vec n → ℝ) (c : ℝ) :
    above s t f g ≤
      above (s.filter fun x => f x < c) (t.filter fun y => g y < c) f g +
      above (s.filter fun x => c < f x) (t.filter fun y => c < g y) f g +
      joint (s.filter fun x => c ≤ f x) (t.filter fun y => g y ≤ c) := by
  unfold above joint
  rw [← law_add,← law_add]
  apply law_le
  intro x y
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ t
    · simp only [event,bit,mem_filter,hx,hy,true_and,flag]
      split_ifs <;> first | norm_num1; done | linarith
    simp [event,bit,hy]
  simp [event,bit,hx]

theorem pool_mono {u v : Finset (Vec n)} (hs : u ⊆ s) (ht : v ⊆ t) : pool u v ≤ pool s t := by
  unfold pool mass
  gcongr

theorem pool_card (s t : Finset (Vec n)) :
    pool s t = (↑(#s + #t : ℕ) : ℝ) / (2 * Fintype.card (Vec n)) := by
  unfold pool mass
  rw [Nat.cast_add,← add_div]
  ring

private theorem pool_lt {u v : Finset (Vec n)} (p : 0 < pool s t) (h : pool u v ≤ pool s t / 2) :
    #u + #v < #s + #t := by
  have t' : pool u v < pool s t := by linarith
  rw [pool_card,pool_card] at t'
  have pp : (0 : ℝ) < Fintype.card (Vec n) := Nat.cast_pos.mpr Fintype.card_pos
  exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * (Fintype.card (Vec n) : ℝ))).mp t'

def gain (r : ℝ) := 1 - 2 * (1/2 : ℝ)^r

theorem gain_pos (hr : 1 < r) : 0 < gain r := by
  have h := rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hr
  rw [rpow_one] at h
  unfold gain
  linarith

private theorem half_power (hr : 1 < r) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y/2) :
    x^r ≤ (1/2 : ℝ)^r * y^r := by
  rw [← mul_rpow (by norm_num) hy]
  exact rpow_le_rpow hx (by linarith) (by linarith)

def Covers (s t : Finset (Vec n)) (f g : Vec n → ℝ) (r M : ℝ) : Prop :=
  ∀ u ⊆ s, ∀ v ⊆ t, (∀ x ∈ u, ∀ y ∈ v, g y ≤ f x) → joint u v ≤ M * pool u v ^ r

private theorem cover_bound {s t : Finset (Vec n)} {M : ℝ} (hr : 1 < r) (hm : 0 ≤ M) (h : Covers s t f g r M) :
    gain r * above s t f g ≤ M * pool s t ^ r := by
  by_cases hp : 0 < pool s t
  · obtain ⟨c,hl,hr'⟩ := median_pool s t f g
    have recurse (u v : Finset (Vec n)) (hu : u ⊆ s) (hv : v ⊆ t)
        (hp' : pool u v ≤ pool s t / 2) :
        gain r * above u v f g ≤ M * ((1/2 : ℝ)^r * pool s t ^ r) := by
      have q := pool_lt hp hp'
      have b : Covers u v f g r M :=
        fun x hx y hy => h x (hx.trans hu) y (hy.trans hv)
      exact (cover_bound hr hm b).trans (mul_le_mul_of_nonneg_left
        (half_power hr (pool_nonneg _ _) (pool_nonneg _ _) hp') hm)
    have l := recurse _ _ (filter_subset _ _) (filter_subset _ _) hl
    have u := recurse _ _ (filter_subset _ _) (filter_subset _ _) hr'
    have m := h _ (filter_subset (fun x => c ≤ f x) s) _ (filter_subset (fun y => g y ≤ c) t)
      fun _ hx _ hy => (mem_filter.mp hy).2.trans (mem_filter.mp hx).2
    have w := m.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (pool_nonneg _ _) (pool_mono (filter_subset _ _) (filter_subset _ _))
        (by linarith : 0 ≤ r)) hm)
    have b := mul_le_mul_of_nonneg_left (split_above s t f g c) (gain_pos hr).le
    have d := mul_le_mul_of_nonneg_left w (gain_pos hr).le
    unfold gain at *
    linarith only [l,u,b,d]
  · have a := (above_le s t f g).trans ((joint_pool _ _).trans (le_of_not_gt hp))
    exact (mul_nonpos_of_nonneg_of_nonpos (gain_pos hr).le a).trans
      (mul_nonneg hm (rpow_nonneg (pool_nonneg _ _) _))
termination_by #s + #t
decreasing_by exact q

theorem rectangle (hr : 1 < r) (p : 0 < above s t f g) :
    ∃ u ⊆ s, ∃ v ⊆ t, (∀ x ∈ u, ∀ y ∈ v, g y ≤ f x) ∧ 0 < joint u v ∧
      gain r / 2 * (above s t f g / pool s t ^ r) ≤ joint u v / pool u v ^ r := by
  let M := gain r / 2 * (above s t f g / pool s t ^ r)
  have w := p.trans_le ((above_le s t f g).trans (joint_pool _ _))
  have g' := gain_pos hr
  have hm : 0 < M := by unfold M; positivity
  have nh : ¬Covers s t f g r M := by
    intro h
    have q := cover_bound hr hm.le h
    unfold M at q
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity : pool s t ^ r ≠ 0)] at q
    linarith only [q,mul_pos g' p]
  unfold Covers at nh
  push Not at nh
  obtain ⟨u,hu,v,hv,h,k⟩ := nh
  have hp := (mul_nonneg hm.le (rpow_nonneg (pool_nonneg _ _) _)).trans_lt k
  have wp := hp.trans_le (joint_pool _ _)
  exact ⟨u,hu,v,hv,h,hp,(le_div_iff₀ (by positivity)).mpr k.le⟩

end TruthMines.Results.StrictCircle
