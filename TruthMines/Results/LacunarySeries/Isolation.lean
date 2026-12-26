module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Nat

/-!
# Isolated sums in a set with multiplicative gaps

The positive limits of the exponents divided by a moving scale form a set
with multiplicative gaps. We need sums with a unique representation even
among sums of fewer terms. If zero is an accumulation point, an isolated
sum of order `d` extends to one of order `d+1` by adjoining *any* sufficiently
small element of the set. This freedom will separate the derivatives.
-/

public section
noncomputable section

namespace TruthMines.LacunarySeries

open Real
open scoped Classical

structure Gaps (E : Set ℝ) (ρ : ℝ) : Prop where
  gt : 1 < ρ
  pos : ∀ x ∈ E, 0 < x
  step : ∀ x ∈ E, ∀ y ∈ E, x < y → ρ * x ≤ y

variable {E : Set ℝ} {ρ : ℝ}

namespace Gaps

theorem window (g : Gaps E ρ) {a b : ℝ} (ha : 0 < a) :
    (E ∩ Set.Icc a b).Finite ∧
      (E ∩ Set.Icc a b).ncard ≤ ⌊(log b - log a) / log ρ⌋₊ + 1 := by
  let f (x : ℝ) := ⌊(log x - log a) / log ρ⌋₊
  have hp := log_pos g.gt
  have hm : Set.MapsTo f (E ∩ Set.Icc a b) (Set.Iic (f b)) := by
    intro x hx
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (log_le_log (g.pos x hx.1) hx.2.2) _) hp.le)
  have hi : StrictMonoOn f (E ∩ Set.Icc a b) := by
    intro x hx y hy hxy
    have h := log_le_log (mul_pos (zero_lt_one.trans g.gt) (g.pos x hx.1))
      (g.step x hx.1 y hy.1 hxy)
    rw [log_mul (zero_lt_one.trans g.gt).ne' (g.pos x hx.1).ne'] at h
    have h' : (log x - log a) / log ρ + 1 ≤ (log y - log a) / log ρ := by
      rw [← le_sub_iff_add_le', ← sub_div, one_le_div hp]
      linarith
    have h₀ := div_nonneg (sub_nonneg.mpr (log_le_log ha hx.2.1)) hp.le
    have h₁ := Nat.floor_mono h'
    rw [Nat.floor_add_one h₀] at h₁
    exact h₁
  refine ⟨Set.Finite.of_injOn hm hi.injOn (Set.finite_Iic _), ?_⟩
  have h := Set.ncard_le_ncard_of_injOn f hm hi.injOn (Set.finite_Iic _)
  simpa [f] using h

theorem isolated (g : Gaps E ρ) {x : ℝ} (hx : x ∈ E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ E, |y - x| < ε → y = x := by
  have hp := g.pos x hx
  have hr := g.gt
  have hr' : 0 < ρ := zero_lt_one.trans hr
  refine ⟨min (x - x / ρ) (ρ * x - x), lt_min
    (sub_pos.mpr (div_lt_self hp hr)) (sub_pos.mpr (lt_mul_of_one_lt_left hp hr)), ?_⟩
  intro y hy he
  rcases lt_trichotomy y x with h | h | h
  · have hh := (le_div_iff₀' hr').mpr (g.step y hy x hx h)
    linarith [(abs_lt.mp (lt_min_iff.mp he).1).1]
  · exact h
  · linarith [g.step x hx y hy h, (abs_lt.mp (lt_min_iff.mp he).2).2]

end Gaps

/-- Only representations with at most `d` nonzero entries count. -/
structure Isolated (E : Set ℝ) (d : ℕ) (B : Multiset ℝ) : Prop where
  mem : ∀ x ∈ B, x ∈ E
  card : B.card ≤ d
  nodup : B.Nodup
  unique : ∃ ε : ℝ, 0 < ε ∧ ∀ D : Multiset ℝ, (∀ x ∈ D, x ∈ E) →
    D.card ≤ d → |D.sum - B.sum| < ε → D = B

theorem isolated_zero (E : Set ℝ) : Isolated E 0 0 := by
  refine ⟨by simp, by simp, by simp, 1, zero_lt_one, ?_⟩
  intro D _ hd _
  exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)

private theorem sums_finite {T : Set ℝ} (ht : T.Finite) (d : ℕ) :
    {y | ∃ D : Multiset ℝ, (∀ x ∈ D, x ∈ T) ∧ D.card ≤ d ∧ D.sum = y}.Finite := by
  induction d with
  | zero =>
    refine (Set.finite_singleton 0).subset ?_
    rintro y ⟨D, _, hd, rfl⟩
    simp [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)]
  | succ d ih =>
    refine ((ht.image2 (· + ·) ih).insert 0).subset ?_
    rintro y ⟨D, hm, hd, rfl⟩
    induction D using Multiset.induction_on with
    | empty => simp
    | cons a D _ =>
      rw [Multiset.card_cons] at hd
      rw [Multiset.sum_cons]
      exact Or.inr ⟨a, hm a (by simp), D.sum, ⟨D, fun x hx => hm x (by simp [hx]),
        Nat.le_of_succ_le_succ hd, rfl⟩, rfl⟩

private theorem finite_avoid_above {T : Set ℝ} (ht : T.Finite) (x : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ T, x < y → x + ε ≤ y := by
  by_cases hn : (T ∩ Set.Ioi x).Nonempty
  · obtain ⟨y, hy, h⟩ := Set.exists_min_image _ id (ht.inter_of_left _) hn
    refine ⟨y - x, sub_pos.mpr hy.2, fun z hz hx => ?_⟩
    rw [add_sub_cancel]
    exact h z ⟨hz,hx⟩
  · exact ⟨1, zero_lt_one, fun y hy h => (hn ⟨y,hy,h⟩).elim⟩

/-- The properties of a profile preserved by finite unions. -/
structure DiscreteProfile (E : Set ℝ) : Prop where
  pos : ∀ x ∈ E, 0 < x
  window : ∀ {a b : ℝ}, 0 < a → (E ∩ Set.Icc a b).Finite

theorem Gaps.discrete (g : Gaps E ρ) : DiscreteProfile E :=
  ⟨g.pos, fun h => (g.window h).1⟩

namespace DiscreteProfile

theorem isolated (g : DiscreteProfile E) {x : ℝ} (hx : x ∈ E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ E, |y - x| < ε → y = x := by
  have hp := g.pos x hx
  have ht := g.window (b := 2 * x) (half_pos hp)
  obtain ⟨ε,hε,he⟩ := finite_avoid_above (ht.image (fun y => |y - x|)) 0
  refine ⟨min ε (x / 2), by positivity, ?_⟩
  intro y hy h
  obtain ⟨hε', h'⟩ := lt_min_iff.mp h
  have hw : y ∈ Set.Icc (x / 2) (2 * x) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h'
    constructor <;> linarith
  by_contra hn
  linarith [he _ ⟨y, ⟨hy,hw⟩, rfl⟩ (abs_pos.mpr (sub_ne_zero.mpr hn))]

theorem elem_le_sum (g : DiscreteProfile E) {D : Multiset ℝ} (hd : ∀ x ∈ D, x ∈ E)
    {x : ℝ} (hx : x ∈ D) : x ≤ D.sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.sum_cons]
  exact le_add_of_nonneg_right (Multiset.sum_nonneg fun y hy => (g.pos y (hd _ (by simp [hy]))).le)

/-- At fixed order, sums cannot approach a given point from below.
All summands in an exact representation are bounded away from zero. -/
theorem below (g : DiscreteProfile E) (x : ℝ) (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : Multiset ℝ, (∀ r ∈ D, r ∈ E) → D.card ≤ d →
      x - ε < D.sum → D.sum ≤ x → D.sum = x ∧ ∀ r ∈ D, ε ≤ r := by
  induction d with
  | zero =>
    refine ⟨if 0 < x then x else 1, by split <;> positivity, ?_⟩
    intro D _ hd h₁ h₂
    obtain rfl := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    simp only [Multiset.sum_zero] at h₁ h₂
    refine ⟨?_, by simp⟩
    rw [Multiset.sum_zero]
    split at h₁ <;> linarith
  | succ d ih =>
    obtain ⟨δ,hδ,hi⟩ := ih
    have ht := sums_finite (g.window (b := x) (half_pos hδ)) (d+1)
    obtain ⟨ε,hε,he⟩ := finite_avoid_above (ht.image (fun y => x - y)) 0
    refine ⟨min ε (δ / 2), by positivity, ?_⟩
    intro D hm hd hl hu
    have hl' : x - δ / 2 < D.sum := by linarith [min_le_right ε (δ/2)]
    have hb (r : ℝ) (hr : r ∈ D) : δ / 2 ≤ r := by
      by_contra! h
      have hp := g.pos _ (hm r hr)
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hr
      rw [Multiset.card_cons] at hd
      rw [Multiset.sum_cons] at hl' hu
      have := (hi T (fun y hy => hm _ (Multiset.mem_cons_of_mem hy))
        (Nat.le_of_succ_le_succ hd) (by linarith) (by linarith)).1
      linarith
    refine ⟨hu.eq_or_lt.resolve_right fun h => ?_, fun r hr => (min_le_right _ _).trans (hb r hr)⟩
    have hmem : ∀ r ∈ D, r ∈ E ∩ Set.Icc (δ/2) x :=
      fun r hr => ⟨hm r hr, hb r hr, (g.elem_le_sum hm hr).trans hu⟩
    have := he _ ⟨D.sum, ⟨D,hmem,hd,rfl⟩, rfl⟩ (sub_pos.mpr h)
    linarith [min_le_left ε (δ/2)]

end DiscreteProfile

/-- A sufficiently small extra entry is forced in every near representation.
The smallness bound is chosen before the entry. -/
theorem Isolated.extend_of_discrete {d : ℕ} {B : Multiset ℝ} (hb : Isolated E d B)
    (g : DiscreteProfile E) :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ E, r < η → Isolated E (d + 1) (r ::ₘ B) := by
  obtain ⟨a, ha, hu⟩ := hb.unique
  have ht := g.window (b := B.sum + 1) (show 0 < a / 3 by positivity)
  obtain ⟨b, hb', hfree⟩ := finite_avoid_above (sums_finite ht (d + 1)) B.sum
  obtain ⟨c, hc, hnew⟩ := finite_avoid_above (Finset.finite_toSet B.toFinset) 0
  let η := min (min (a / 4) (b / 3)) (min c (1 / 3))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η, hη, fun r hr hsmall => ?_⟩
  have hr' := g.pos r hr
  have hnot : r ∉ B := by
    intro hin
    have := hnew r (by simpa using hin) hr'
    exact (not_lt.mpr (by simpa using this)) ((lt_min_iff.mp (lt_min_iff.mp hsmall).2).1)
  obtain ⟨ε, hε, his⟩ := g.isolated hr
  refine ⟨?_, by simpa using hb.card, hb.nodup.cons hnot, min ε (min η r), by positivity, ?_⟩
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact hr
    · exact hb.mem _ hx
  intro D hd hd' he
  rw [Multiset.sum_cons] at he
  have h₁ := (abs_lt.mp (lt_min_iff.mp (lt_min_iff.mp he).2).1)
  have h₂ := (abs_lt.mp (lt_min_iff.mp (lt_min_iff.mp he).2).2)
  have h₃ : η ≤ a / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have h₄ : η ≤ b / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have h₅ : η ≤ 1 / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall' : ∃ x ∈ D, x < a / 3 := by
    by_contra! h
    have hm : D.sum ∈ {y | ∃ D' : Multiset ℝ, (∀ x ∈ D', x ∈ E ∩ Set.Icc (a/3) (B.sum + 1)) ∧
        D'.card ≤ d + 1 ∧ D'.sum = y} :=
      ⟨D, fun x hx => ⟨hd x hx, h x hx, (g.elem_le_sum hd hx).trans (by linarith)⟩, hd', rfl⟩
    linarith [hfree D.sum hm (by linarith)]
  obtain ⟨x, hx, hx'⟩ := hsmall'
  have hex := hd x hx
  obtain ⟨D, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.card_cons] at hd'
  rw [Multiset.sum_cons] at h₁ h₂ he
  have heq : D = B := hu D (fun y hy => hd _ (by simp [hy])) (Nat.le_of_succ_le_succ hd')
    (abs_lt.mpr (by constructor <;> linarith [g.pos x hex]))
  subst D
  rw [his x hex (by simpa using (lt_min_iff.mp he).1)]

theorem Isolated.extend {d : ℕ} {B : Multiset ℝ} (hb : Isolated E d B) (g : Gaps E ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ E, r < η → Isolated E (d + 1) (r ::ₘ B) :=
  hb.extend_of_discrete g.discrete

theorem Isolated.infinite_extensions {d : ℕ} {B : Multiset ℝ} (hb : Isolated E d B)
    (g : Gaps E ρ) (hacc : ∀ ε : ℝ, 0 < ε → ∃ r ∈ E, r < ε) :
    {r | Isolated E (d + 1) (r ::ₘ B)}.Infinite := by
  obtain ⟨η,hη,h⟩ := hb.extend g
  intro hf
  obtain ⟨a,ha,ha'⟩ := finite_avoid_above hf 0
  obtain ⟨r, hr, hη', hr'⟩ := show ∃ r ∈ E, r < η ∧ r < a by
    simpa only [lt_min_iff] using hacc _ (lt_min hη ha)
  linarith [ha' r (h r hr hη') (g.pos r hr)]

theorem isolated_least (g : Gaps E ρ) {r : ℝ} (h : r ∈ E) (hmin : ∀ x ∈ E, r ≤ x)
    {d : ℕ} (hd : 0 < d) : Isolated E d {r} := by
  obtain ⟨ε,hε,he⟩ := g.isolated h
  have hr := g.pos r h
  refine ⟨by simpa, by simpa using (show 1 ≤ d from hd), by simp, min ε r, by positivity, ?_⟩
  intro D hm _ ha
  have hh := abs_lt.mp (lt_min_iff.mp ha).2
  rw [Multiset.sum_singleton] at hh
  induction D using Multiset.induction_on with
  | empty => simp at hh
  | cons x D _ =>
    have hx := hm x (by simp)
    rw [Multiset.sum_cons] at hh
    have hD : D = 0 := by
      by_contra hne
      obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero hne
      have hm' : ∀ z ∈ D, z ∈ E := fun z hz => hm _ (by simp [hz])
      linarith [g.discrete.elem_le_sum hm' hy, hmin x hx, hmin y (hm' y hy)]
    subst D
    have heq := he x hx (by simpa using (lt_min_iff.mp ha).1)
    simp [heq]

theorem Gaps.least_or_accumulates (g : Gaps E ρ) (hne : E.Nonempty) :
    (∃ r ∈ E, ∀ x ∈ E, r ≤ x) ∨ ∀ ε : ℝ, 0 < ε → ∃ r ∈ E, r < ε := by
  by_cases h : ∀ ε : ℝ, 0 < ε → ∃ r ∈ E, r < ε
  · exact Or.inr h
  push Not at h
  obtain ⟨a, ha, hl⟩ := h
  obtain ⟨b,hb⟩ := hne
  obtain ⟨r, hr, hmin⟩ := Set.exists_min_image _ id (g.window (b := b) ha).1
    ⟨b,hb,hl b hb,le_rfl⟩
  refine Or.inl ⟨r, hr.1, fun x hx => ?_⟩
  rcases le_total b x with ht | ht
  · exact hr.2.2.trans ht
  · exact hmin x ⟨hx, hl _ hx, ht⟩

end TruthMines.LacunarySeries
