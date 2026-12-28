module

public import TruthMines.Results.FewDistances.ThreeDistance64.MetricReduction

/-! # Two levels of strict clusters and the unit-component alternative -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E]

theorem norm_triangle_on_points (x y z : E) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  rw [show x - z = (x - y) + (y - z) by abel]
  exact norm_add_le _ _

/-- A strict gap at both positive levels makes the metric ultrametric. -/
theorem strict_palette_on_set {S : Set E} {b c : ℝ}
    (hb : 2 < b) (hc : 2 * b < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c ‖x - y‖)
    {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ :=
  strict_palette_triangle hb hc (hp x hx z hz) (hp x hx y hy) (hp y hy z hz)
    (norm_triangle_on_points x y z)

theorem same_site_length {b c d : ℝ} (hb : 2 < b) (hc : 2 * b < c)
    (hp : InPalette b c d) (hne : 0 < d) (hs : d ≤ 1) : d = 1 := by
  rcases hp with rfl | rfl | rfl | rfl <;> linarith

theorem different_sites_same_group_length {b c d : ℝ} (hb : 2 < b) (hc : 2 * b < c)
    (hp : InPalette b c d) (hs : 1 < d) (hg : d ≤ b) : d = b := by
  rcases hp with rfl | rfl | rfl | rfl <;> linarith

theorem different_groups_length {b c d : ℝ} (hb : 1 ≤ b)
    (hp : InPalette b c d) (hg : b < d) : d = c := by
  rcases hp with rfl | rfl | rfl | rfl <;> linarith

/-- Connectedness through steps of norm at most one, staying in the parent set. -/
inductive UnitChain (S : Set E) : E → E → Prop
  | base {x : E} : x ∈ S → UnitChain S x x
  | step {x y z : E} : UnitChain S x y → z ∈ S → ‖y - z‖ ≤ 1 → UnitChain S x z

theorem UnitChain.first_mem {S : Set E} {x y : E} (h : UnitChain S x y) : x ∈ S := by
  induction h with
  | base hx => exact hx
  | step _ _ _ ih => exact ih

theorem UnitChain.last_mem {S : Set E} {x y : E} (h : UnitChain S x y) : y ∈ S := by
  cases h with
  | base hx => exact hx
  | step _ hy _ => exact hy

theorem UnitChain.trans {S : Set E} {x y z : E} (h : UnitChain S x y) (g : UnitChain S y z) :
    UnitChain S x z := by
  induction g with
  | base _ => exact h
  | step _ hz hd ih => exact .step ih hz hd

theorem UnitChain.symm {S : Set E} {x y : E} (h : UnitChain S x y) : UnitChain S y x := by
  induction h with
  | base hx => exact .base hx
  | step _ hz hd ih =>
    have hzy : UnitChain S _ _ :=
      UnitChain.step (UnitChain.base hz) ih.first_mem (by simpa only [norm_sub_rev] using hd)
    exact hzy.trans ih

theorem UnitChain.diameter_le_middle {S : Set E} {b c : ℝ}
    (hb : 1 ≤ b) (hgap : b + 1 < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c ‖x - y‖)
    {x y : E} (h : UnitChain S x y) : ‖x - y‖ ≤ b := by
  induction h with
  | base _ => simp; linarith
  | @step y z h hz hd ih =>
    apply short_step_stays_below_middle hb hgap ih (hp x h.first_mem z hz)
    exact (norm_triangle_on_points x y z).trans (add_le_add (le_refl _) hd)

theorem UnitChain.diameter_le_one {S : Set E} {b c : ℝ}
    (hb : 2 < b) (hc : b < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c ‖x - y‖)
    {x y : E} (h : UnitChain S x y) : ‖x - y‖ ≤ 1 := by
  induction h with
  | base _ => simp
  | @step y z h hz hd ih =>
    have hxz : ‖x - z‖ ≤ 2 :=
      (norm_triangle_on_points x y z).trans (by linarith)
    rcases hp x h.first_mem z hz with g | g | g | g <;> linarith

/-- Distances from a different unit component keep the same long label
throughout a chain even when the triangle inequality permits a \(b,b,c\) triangle. -/
theorem UnitChain.external_label_constant {S : Set E} {b c : ℝ}
    (hgap : b + 1 < c)
    (hp : ∀ x ∈ S, ∀ y ∈ S, InPalette b c ‖x - y‖)
    {x y u : E} (h : UnitChain S x y) (hu : u ∈ S) (hout : ¬ UnitChain S x u) :
    ‖x - u‖ = ‖y - u‖ := by
  have hlabel (z : E) (hz : UnitChain S x z) : ‖z - u‖ = b ∨ ‖z - u‖ = c := by
    have h1 : ¬ ‖z - u‖ ≤ 1 := fun h => hout (.step hz hu h)
    rcases hp z hz.last_mem u hu with h0 | h0 | h0 | h0
    · exact (h1 (by rw [h0]; norm_num)).elim
    · exact (h1 (by rw [h0])).elim
    · exact Or.inl h0
    · exact Or.inr h0
  induction h with
  | base _ => rfl
  | @step y z h hz hd ih =>
    refine ih.trans (long_label_constant_along_short_step hgap (hlabel y h)
      (hlabel z (.step h hz hd)) ?_)
    rw [abs_le]
    have H₁ := norm_triangle_on_points y z u
    have H₂ := norm_triangle_on_points z y u
    rw [show ‖z - y‖ = ‖y - z‖ by rw [norm_sub_rev]] at H₂
    exact ⟨by linarith [H₂], by linarith [H₁]⟩

end TruthMines.FewDistances.ThreeDistance64
