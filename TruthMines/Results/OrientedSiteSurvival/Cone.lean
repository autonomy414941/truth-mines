module

public import TruthMines.Results.OrientedSiteSurvival.Tables

/-!
# The invariant cone of weighted initial intervals
-/

@[expose] public section

namespace TruthMines.Results.OrientedSiteSurvival

noncomputable section

open Finset

inductive Cone : Col → Prop
  | zero : Cone 0
  | ray (i : ℕ) : Cone (ray i)
  | add {x y : Col} : Cone x → Cone y → Cone (x + y)
  | scale {x : Col} (c : ℝ) : 0 ≤ c → Cone x → Cone (c • x)

lemma Cone.origin : Cone (e 0) := .ray 0

lemma interval_cone (k : ℕ) : Cone (interval k) := by
  cases k with
  | zero => exact .zero
  | succ k => exact .ray (k + 1)

lemma Cone.nonneg {x : Col} (h : Cone x) : 0 ≤ mass x := by
  induction h with
  | zero => simp
  | ray i =>
    have hv (k : ℕ) : 0 ≤ mass (interval k) := by
      induction k with
      | zero => simp [interval]
      | succ k ih =>
        simp [interval, weight]
        linarith [Nat.cast_nonneg (α := ℝ) k]
    cases i with
    | zero => simp [OrientedSiteSurvival.ray]
    | succ k => exact hv (k + 1)
  | add _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  | scale c hc _ hx => rw [map_smul, smul_eq_mul]; exact mul_nonneg hc hx

lemma Small.cone {x : Col} (h : Small x) : Cone x := by
  obtain ⟨c, hc, rfl⟩ := h
  suffices ∀ n : ℕ, n ≤ 10 → Cone (∑ i ∈ range n, c i • ray i) from this 10 le_rfl
  intro n
  induction n with
  | zero => simp [Cone.zero]
  | succ n ih =>
    intro hn
    rw [sum_range_succ]
    exact .add (ih (by omega)) (.scale _ (hc _ hn) (.ray _))

namespace Table

variable (d : Table)

variable {d}

lemma bottom_succ (b : Bool) {k : ℕ} (hk : 8 ≤ k) :
    d.bottom b (k + 1) = d.bottom b k := by
  unfold bottom
  rw [interval, map_add, map_smul, d.T_tail _ (by omega : 7 ≤ k + 1)]
  simp only [stencil, Nat.add_sub_cancel, weight, Nat.cast_add, Nat.cast_one]
  module

lemma bottom_cone (h : d.ConeTest) (b : Bool) {k : ℕ} (hk : 8 ≤ k) :
    Cone (d.bottom b k) := by
  induction k, hk using Nat.le_induction with
  | base => exact (h.base b).cone
  | succ k hk ih => rw [bottom_succ _ hk]; exact ih

private lemma middle_nonneg (h : d.ConeTest) {k : ℕ} (hk : 8 ≤ k) :
    0 ≤ 1 - d.step * weight (k+1) / weight k - d.step * weight k / weight (k+1) := by
  have he : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : 7 ≤ weight k := by unfold weight; linarith
  have hw' : weight (k+1) = weight k + 1 := by simp [weight]; ring
  rw [hw']
  have hp : 0 < weight k := by linarith
  have ht := h.limit
  have hs := h.step
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ weight k * (weight k + 1) by positivity),
    mul_nonneg (sub_nonneg.mpr ht) hp.le]

lemma long_cone (h : d.ConeTest) (b : Bool) {k : ℕ} (hk : 8 ≤ k) :
    Cone (d.T b (interval k)) := by
  have he : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : 0 < weight k := by unfold weight; linarith
  have hw' : 0 < weight (k+1) := by simp [weight]; linarith
  have hs := h.step
  let a := d.step * weight (k+1) / weight k
  let c := d.step * weight k / weight (k+1)
  have heq : d.T b (interval k) = d.bottom b k +
      (a • interval (k - 1) + (1 - a - c) • interval k + c • interval (k + 1)) := by
    have hu : interval (k - 1) = interval k - weight k • e k := by
      cases k with
      | zero => omega
      | succ k => simp [interval]
    rw [hu, show interval (k + 1) = interval k + weight (k + 1) • e (k + 1) from rfl,
      smul_sub, smul_add, smul_smul, smul_smul,
      show a * weight k = d.step * weight (k+1) from div_mul_cancel₀ _ hw.ne',
      show c * weight (k+1) = d.step * weight k from div_mul_cancel₀ _ hw'.ne']
    unfold bottom
    module
  rw [heq]
  exact .add (bottom_cone h _ hk) (.add (.add
    (.scale _ (by dsimp [a]; positivity) (interval_cone _))
    (.scale _ (middle_nonneg h hk) (interval_cone _)))
    (.scale _ (by dsimp [c]; positivity) (interval_cone _)))

lemma preserves (h : d.ConeTest) (b : Bool) {x : Col} (hx : Cone x) :
    Cone (d.T b x) := by
  induction hx with
  | zero => simp [Cone.zero]
  | ray k =>
    by_cases hk : k ≤ 7
    · exact (h.short b k hk).cone
    cases k with
    | zero => omega
    | succ k => exact long_cone h b (by omega : 8 ≤ k + 1)
  | add _ _ ih ih' => rw [map_add]; exact .add ih ih'
  | scale c hc _ ih => rw [map_smul]; exact .scale _ hc ih

end Table

end

end TruthMines.Results.OrientedSiteSurvival
