module

public import TruthMines.MetricVoting.GroupScores.Cells
public import TruthMines.MetricVoting.GroupScores.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shape tests for piecewise linear densities and their primitives

An adjacent difference check propagates along the whole mesh. For a
nondecreasing density, bound any integral by endpoint rectangles. To
compare two overlapping intervals, cancel their common part first.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores.Mesh

variable (m : Mesh) (F : ℝ → ℝ)

/-- The convention on the exterior knots of the table. -/
def ConstantEnds : Prop :=
  ∀ x, m.knot x → (x ≤ 0 → F x = F 0) ∧ (1 ≤ x → F x = F 1)

/-- The only comparisons needed are between successive knots in `[0,1]`. -/
def Steps : Prop := ∀ x, m.knot x → 0 ≤ x → x+m.step ≤ 1 → F x ≤ F (x+m.step)

variable {m F} {X Y : ℝ → ℝ} {a x y : ℝ}

theorem LinearOn.sub_mul (hx : m.LinearOn X) (k : ℝ) (hy : m.LinearOn Y) :
    m.LinearOn (fun x => X x - k*Y x) := by
  intro x
  obtain ⟨d,h⟩ := hx x
  obtain ⟨e,g⟩ := hy x
  refine ⟨d-k*e,fun y hxy => ?_⟩
  simp only [h _ hxy,g _ hxy]
  ring

theorem ConstantEnds.sub_mul (hx : m.ConstantEnds X) (k : ℝ) (hy : m.ConstantEnds Y) :
    m.ConstantEnds (fun x => X x - k*Y x) :=
  fun x h => ⟨fun h0 => by simp only [(hx x h).1 h0,(hy x h).1 h0],
    fun h1 => by simp only [(hx x h).2 h1,(hy x h).2 h1]⟩

theorem LinearOn.monotone (hF : m.LinearOn F) (he : m.ConstantEnds F) (hs : m.Steps F) :
    Monotone F := by
  intro x y hxy
  refine m.along (fun x y => F x ≤ F y) (fun _ _ _ _ _ h g => h.trans g) ?_ hxy
  intro a ha x y hl hxy hr
  have hh : F a ≤ F (a+m.step) := by
    rcases lt_or_ge a 0 with h|h
    · have h' := ha.gap m.zero h
      rw [(he a ha).1 h.le,(he _ ha.next).1 h']
    rcases lt_or_ge a 1 with h1|h1
    · exact hs a ha h (ha.gap m.one h1)
    rw [(he a ha).2 h1,(he _ ha.next).2 (h1.trans (le_add_of_nonneg_right m.pos.le))]
  have hn : 0 ≤ m.slope F a := div_nonneg (sub_nonneg.mpr hh) m.pos.le
  rw [hF.line ha hl (hxy.trans hr), hF.line ha (hl.trans hxy) hr]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ((sub_le_sub_iff_right a).mpr hxy) hn) _

/-- Squeeze a finite increment of the primitive by the two rectangles. -/
theorem Primitive.rectangles (h : m.Primitive F X) (hx : m.LinearOn X) (hm : Monotone X)
    (hxy : x ≤ y) :
    (y-x)*X x ≤ F y - F x ∧ F y - F x ≤ (y-x)*X y := by
  refine m.along (fun x y => (y-x)*X x ≤ F y - F x ∧ F y - F x ≤ (y-x)*X y) ?_ ?_ hxy
  · intro x y z hxy hyz h₁ h₂
    exact ⟨by linarith only [h₁.1,h₂.1,mul_le_mul_of_nonneg_left (hm hxy) (sub_nonneg.mpr hyz)],
      by linarith only [h₁.2,h₂.2,mul_le_mul_of_nonneg_left (hm hyz) (sub_nonneg.mpr hxy)]⟩
  intro a ha x y hl hxy hr
  have he : F y - F x = (y-x)*(X y + X x)/2 := by
    rw [h.from_left hx ha (hl.trans hxy) hr, h.from_left hx ha hl (hxy.trans hr),
      hx.line ha hl (hxy.trans hr), hx.line ha (hl.trans hxy) hr]
    ring
  rw [he]
  have hi := mul_le_mul_of_nonneg_left (hm hxy) (sub_nonneg.mpr hxy)
  constructor <;> linarith only [hi]

theorem Primitive.increasing (h : m.Primitive F X) (hx : m.LinearOn X) (hm : Monotone X) :
    IncreasingInc F := by
  intro x y t _ hxy ht _
  unfold inc
  rcases le_total (x+t) y with hd|hd
  · have h₁ := (h.rectangles hx hm (le_add_of_nonneg_right (a := x) ht)).2
    have h₂ := (h.rectangles hx hm (le_add_of_nonneg_right (a := y) ht)).1
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (hm hd) ht]
  · have h₁ := (h.rectangles hx hm hxy).2
    have h₂ := (h.rectangles hx hm (add_le_add_left hxy t)).1
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (hm hd) (sub_nonneg.mpr hxy)]

end TruthMines.MetricVoting.GroupScores.Mesh
