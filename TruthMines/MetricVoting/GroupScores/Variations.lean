module

public import TruthMines.MetricVoting.GroupScores.Slot
public import TruthMines.MetricVoting.GroupScores.Certificate
import Mathlib.Tactic.Linarith

/-!
# Vertex-dependent bounds for the covariance term

The bound must hold for differences between *any* two vertices of a cell,
even when evaluated at a third vertex. At a possible leader use concavity
to separate the terms depending on `q` and `z`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

namespace Mesh

variable (m : Mesh) (F : ℝ → ℝ)

def variation (x : ℝ) :=
  max |F x - F (max 0 (x-m.step))| |F x - F (min 1 (x+m.step))|

def back (x : ℝ) := F x - F (x-m.step)

/-- Decreasing backward differences on grid points. -/
def Concave : Prop :=
  ∀ x y, m.knot x → m.knot y → m.step ≤ x → x ≤ y → y ≤ 1 →
    m.back F y ≤ m.back F x

def rise (x : ℝ) := max 0 (m.back F (max m.step x))
def fall (x : ℝ) := max 0 (-m.back F (min 1 (x+m.step)))

variable {m} {x y z : ℝ}

theorem Edge.next (h : m.Edge x y) (hlt : x < y) : x + m.step = y :=
  le_antisymm (h.left.gap h.right hlt)
    (by linarith only [h.forward])

theorem Edge.symm (h : m.Edge x y) : m.Edge y x :=
  ⟨h.right0,h.right1,h.right,h.left0,h.left1,h.left,
    h.forward,h.backward⟩

private theorem Edge.bound (h : m.Edge x y) : |F x - F y| ≤ m.variation F x := by
  unfold variation
  rcases lt_trichotomy x y with hlt | rfl | hlt
  · rw [h.next hlt, min_eq_right h.right1]
    exact le_max_right _ _
  · rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans (le_max_left _ _)
  · rw [show x-m.step = y by linarith only [h.symm.next hlt], max_eq_right h.right0]
    exact le_max_left _ _

private theorem Edge.two (hx : m.Edge x y) (hz : m.Edge x z) (hy : m.Edge y z) :
    x = y ∨ x = z ∨ y = z := by
  by_contra! h
  have one {a b : ℝ} (hab : m.Edge a b) (hne : a ≠ b) :
      a + m.step = b ∨ b + m.step = a :=
    (lt_or_gt_of_ne hne).imp hab.next hab.symm.next
  rcases one hx h.1 with h₁ | h₁ <;> rcases one hz h.2.1 with h₂ | h₂ <;>
    rcases one hy h.2.2 with h₃ | h₃ <;> linarith only [h₁,h₂,h₃,m.pos]

theorem Edge.difference (hx : m.Edge x y) (hz : m.Edge x z) (hy : m.Edge y z) :
    F y - F z ≤ m.variation F x := by
  rcases hx.two hz hy with rfl | rfl | rfl
  · exact (le_abs_self _).trans (hz.bound F)
  · rw [← neg_sub]
    exact (neg_le_abs _).trans (hx.bound F)
  · rw [sub_self]
    exact (abs_nonneg _).trans (hx.bound F)

variable {F}

theorem Concave.difference (h : m.Concave F) {q t : ℝ} (hq : m.Edge q q) (ht : m.Edge t t)
    (hqx : q ≤ x) (hxt : x ≤ t)
    (hx : m.Edge x y) (hz : m.Edge x z) (hy : m.Edge y z) :
    F y - F z ≤ m.rise F q + m.fall F t := by
  have hk : m.knot (max m.step q) := by
    rcases le_total m.step q with h|h
    · rw [max_eq_right h]
      exact hq.left
    rw [max_eq_left h]
    exact ⟨1,by simp⟩
  have hj : m.knot (min 1 (t+m.step)) := by
    rcases le_total 1 (t+m.step) with h|h
    · rw [min_eq_left h]
      exact m.one
    rw [min_eq_right h]
    exact ht.left.next
  have hr : 0 ≤ m.rise F q := le_max_left _ _
  have hf : 0 ≤ m.fall F t := le_max_left _ _
  rcases lt_trichotomy z y with hlt|rfl|hlt
  · have he := hy.symm.next hlt
    have hu : max m.step q ≤ y := by
      apply max_le <;> linarith only [hqx,he,hz.backward,hz.right0]
    have hb := h _ _ hk hy.left (le_max_left _ _) hu hy.left1
    have hr' : m.back F y ≤ m.rise F q := hb.trans (le_max_right _ _)
    rw [back, show y-m.step = z by linarith] at hr'
    exact hr'.trans (le_add_of_nonneg_right hf)
  · rw [sub_self]
    exact add_nonneg hr hf
  · have he := hy.next hlt
    have hu : z ≤ min 1 (t+m.step) :=
      le_min hz.right1 (by linarith only [hxt,hz.forward])
    have hb := h _ _ hz.right hj (by linarith only [he,hy.left0]) hu (min_le_left _ _)
    have hf' : -m.back F z ≤ m.fall F t := (neg_le_neg hb).trans (le_max_right _ _)
    rw [back, show z-m.step = y by linarith, neg_sub] at hf'
    exact hf'.trans (le_add_of_nonneg_left hr)

end Mesh
end TruthMines.MetricVoting.GroupScores
