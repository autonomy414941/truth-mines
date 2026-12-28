module

public import TruthMines.Results.MetricVoting.GroupScores.Interpolation
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Going along the mesh

Recover a common affine formula on each closed cell from the interpolation
identities. This gives continuity across the knots, and lets us propagate
one-step inequalities along arbitrary intervals.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores.Mesh

open Set

variable {m : Mesh} {F X : ℝ → ℝ} {a x y : ℝ}

theorem along (m : Mesh) (R : ℝ → ℝ → Prop)
    (ht : ∀ x y z, x ≤ y → y ≤ z → R x y → R y z → R x z)
    (hc : ∀ a, m.knot a → ∀ x y, a ≤ x → x ≤ y → y ≤ a+m.step → R x y)
    (hxy : x ≤ y) : R x y := by
  obtain ⟨a,ha,hx,hx'⟩ := m.floor x
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-a)/m.step)
  have hy : y ≤ a + m.step + n*m.step := by
    linarith only [(div_lt_iff₀ m.pos).mp hn,m.pos]
  clear hn
  induction n generalizing a x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hy
    exact hc a ha _ _ hx hxy hy
  | succ n ih =>
    by_cases h : y ≤ a+m.step
    · exact hc a ha _ _ hx hxy h
    refine ht x (a+m.step) y hx'.le (not_le.mp h).le (hc a ha _ _ hx hx'.le le_rfl) ?_
    apply ih (not_le.mp h).le _ ha.next le_rfl (lt_add_of_pos_right _ m.pos)
    rw [Nat.cast_succ, add_mul, one_mul] at hy
    linarith only [hy]

private theorem continuous_of_cells (m : Mesh)
    (hc : ∀ a, m.knot a → ContinuousOn F (Icc a (a+m.step))) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a,ha,hx,hx'⟩ := m.floor x
  rcases hx.eq_or_lt with rfl|h
  · have hs : m.knot m.step := ⟨1,by simp⟩
    have hl := hc _ (ha.sub hs)
    rw [sub_add_cancel] at hl
    have hh := hl.union_of_isClosed (hc _ ha) isClosed_Icc isClosed_Icc
    have hlt := sub_lt_self a m.pos
    rw [Icc_union_Icc_eq_Icc hlt.le hx'.le] at hh
    exact hh.continuousAt (Icc_mem_nhds hlt hx')
  · exact (hc _ ha).continuousAt (Icc_mem_nhds h hx')

def slope (m : Mesh) (F : ℝ → ℝ) (a : ℝ) := (F (a+m.step) - F a)/m.step

theorem LinearOn.line (hF : m.LinearOn F) (ha : m.knot a) (hl : a ≤ x)
    (hr : x ≤ a+m.step) : F x = F a + m.slope F a * (x-a) := by
  rcases hl.eq_or_lt with rfl|hl
  · simp
  rcases hr.eq_or_lt with rfl|hr
  · simp only [slope, add_sub_cancel_left, div_mul_cancel₀ _ m.pos.ne',add_sub_cancel]
  obtain ⟨d,h⟩ := hF x
  have he := h a ⟨ha,by linarith, by linarith only [hl,m.pos]⟩
  have he' := h _ ⟨ha.next,by linarith only [hr,m.pos],by linarith only [hl]⟩
  have hd : m.slope F a = d := by
    rw [slope, div_eq_iff m.pos.ne']
    linarith only [he,he']
  rw [hd,he]
  ring

theorem LinearOn.continuous (hF : m.LinearOn F) : Continuous F := by
  apply continuous_of_cells m
  intro a ha
  have hc : Continuous (fun x => F a + m.slope F a * (x-a)) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  exact hc.continuousOn.congr fun x hx => hF.line ha hx.1 hx.2

theorem Primitive.from_left (h : m.Primitive F X) (hX : m.LinearOn X)
    (ha : m.knot a) (hl : a ≤ x) (hr : x ≤ a+m.step) :
    F x = F a + (x-a)*(X x + X a)/2 := by
  rcases hr.eq_or_lt with hx|hr
  · subst x
    let u := a + m.step/2
    have hu : a < u := by unfold u; linarith only [m.pos]
    have hv : u < a + m.step := by unfold u; linarith only [m.pos]
    have h₁ := h u a ⟨ha,by linarith, by linarith⟩
    have h₂ := h u _ ⟨ha.next,by linarith, by linarith⟩
    rw [hX.line ha hu.le hv.le] at h₁ h₂
    have h₃ := hX.line ha (le_add_of_nonneg_right m.pos.le) le_rfl
    rw [h₃] at h₂ ⊢
    unfold u at h₁ h₂
    linarith only [h₁,h₂]
  have he := h x a ⟨ha,by linarith only [hr], by linarith only [hl,m.pos]⟩
  linarith only [he]

theorem Primitive.continuous (h : m.Primitive F X) (hX : m.LinearOn X) : Continuous F := by
  apply continuous_of_cells m
  intro a ha
  have hp : Continuous (fun x => F a + (x-a)*(X x + X a)/2) :=
    continuous_const.add (((continuous_id.sub continuous_const).mul
      (hX.continuous.add continuous_const)).div_const _)
  exact hp.continuousOn.congr fun x hx => h.from_left hX ha hx.1 hx.2

end TruthMines.MetricVoting.GroupScores.Mesh
