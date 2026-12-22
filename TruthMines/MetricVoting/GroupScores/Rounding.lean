module

public import TruthMines.MetricVoting.GroupScores.Averages
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared rounding

Round a finite list of real numbers with the same shift. Every difference
lands on the grid, within one step of its original value, and has the
correct mean. This gives a convex decomposition without enumerating the
vertices of a polytope.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

structure Mesh where
  step : ℝ
  pos : 0 < step
  unit : ∃ n : ℤ, 1 = n * step

namespace Mesh

variable (m : Mesh)

def knot (x : ℝ) : Prop := ∃ i : ℤ, x = i * m.step

theorem zero : m.knot 0 := ⟨0, by simp⟩
theorem one : m.knot 1 := m.unit

variable {m} {x y a b : ℝ}

theorem knot.sub (hx : m.knot x) (hy : m.knot y) : m.knot (x-y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i-j, by rw [Int.cast_sub, sub_mul]⟩

theorem knot.next (ha : m.knot a) : m.knot (a+m.step) := by
  obtain ⟨i,rfl⟩ := ha
  exact ⟨i+1,by rw [Int.cast_add,Int.cast_one,add_mul,one_mul]⟩

theorem floor (m : Mesh) (x : ℝ) :
    ∃ a, m.knot a ∧ a ≤ x ∧ x < a+m.step :=
  ⟨⌊x/m.step⌋ * m.step, ⟨_,rfl⟩, (le_div_iff₀ m.pos).mp (Int.floor_le _), by
    simpa only [add_mul, one_mul] using
      (div_lt_iff₀ m.pos).mp (Int.lt_floor_add_one (x/m.step))⟩

theorem knot.gap (hx : m.knot x) (hy : m.knot y) (h : x < y) : x + m.step ≤ y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i < j := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ m.pos).mp h)
  have he := mul_le_mul_of_nonneg_right
    (Int.cast_le (R := ℝ) |>.mpr (Int.add_one_le_of_lt hij)) m.pos.le
  simpa only [Int.cast_add, Int.cast_one, add_mul, one_mul] using he

/-- A grid value in the same closed elementary interval as `x`, fixed
whenever `x` itself is a grid point. -/
def near (m : Mesh) (x a : ℝ) : Prop := m.knot a ∧ x - m.step < a ∧ a < x + m.step

theorem near.lower (ha : m.near x a) (hy : m.knot y) (h : y ≤ x) : y ≤ a := by
  by_contra! h'
  linarith only [ha.2.1, h, ha.1.gap hy h']

theorem near.upper (ha : m.near x a) (hy : m.knot y) (h : x ≤ y) : a ≤ y := by
  by_contra! h'
  linarith only [ha.2.2, h, hy.gap ha.1 h']

theorem near.eq (ha : m.near x a) (hx : m.knot x) : a = x :=
  le_antisymm (ha.upper hx le_rfl) (ha.lower hx le_rfl)

theorem near.adj (ha : m.near x a) (hb : m.near x b) : a-b ≤ m.step := by
  exact sub_le_iff_le_add'.mpr (ha.upper hb.1.next (by linarith only [hb.2.1]))

theorem near.compl (ha : m.near x a) : m.near (1-x) (1-a) :=
  ⟨m.one.sub ha.1, by linarith only [ha.2.2], by linarith only [ha.2.1]⟩

variable (m)

/-- A finite convex combination of neighboring grid values. -/
structure Rounded (E : Mean) (x : ℝ) (f : Shift → ℝ) : Prop where
  atShift : ∀ t, m.near x (f t)
  mean : E.avg f = x

def rnd (x : ℝ) (t : Shift) : ℝ := ⌈x / m.step - t.val⌉ * m.step

theorem rnd_zero (t : Shift) : m.rnd 0 t = 0 := by
  have h : ⌈(0:ℝ) / m.step - t.val⌉ = 0 := by
    rw [Int.ceil_eq_iff, Int.cast_zero, zero_div]
    constructor <;> linarith [t.property.1, t.property.2]
  rw [rnd, h, Int.cast_zero, zero_mul]

theorem near_diff (x y : ℝ) (t : Shift) :
    m.near (x-y) (m.rnd x t - m.rnd y t) := by
  have ha (u : ℝ) :
      u - t.val*m.step ≤ m.rnd u t ∧ m.rnd u t < u - t.val*m.step + m.step := by
    constructor
    · simpa only [rnd, sub_mul, div_mul_cancel₀ _ m.pos.ne'] using
        mul_le_mul_of_nonneg_right (Int.le_ceil (u/m.step - t.val)) m.pos.le
    · simpa only [rnd, add_mul, one_mul, sub_mul, div_mul_cancel₀ _ m.pos.ne'] using
        mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (u/m.step - t.val)) m.pos
  exact ⟨knot.sub (m := m) (x := m.rnd x t) (y := m.rnd y t) ⟨_, rfl⟩ ⟨_, rfl⟩,
    by linarith only [(ha x).1, (ha y).2], by linarith only [(ha x).2, (ha y).1]⟩

private theorem thresholds (S : Finset Shift) (b : ℝ) (hb : 0 ≤ b)
    (hS : ∀ s ∈ S, s.val ≤ b) :
    ∃ (I : Finset Shift) (w : Shift → ℝ),
      (∀ t ∈ I, t.val < b ∧ 0 ≤ w t) ∧ (∑ t ∈ I, w t = b) ∧
        ∀ s ∈ S, (∑ t ∈ I, w t * (if t.val < s.val then 1 else 0)) = s.val := by
  induction S using Finset.strongInduction generalizing b with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · by_cases hp : 0 < b
      · exact ⟨{⟨0, le_rfl, zero_lt_one⟩}, fun _ => b, by simp [hp, hb]⟩
      · exact ⟨∅, fun _ => 0, by simp [le_antisymm (not_lt.mp hp) hb]⟩
    obtain ⟨u, hu, hm⟩ := S.exists_max_image (fun z => z.val) hs
    obtain ⟨I, w, hi, hsum, hv⟩ := ih (S.erase u) (erase_ssubset hu) u.val u.property.1
      (fun z hz => hm z (mem_erase.mp hz).2)
    have hne : u ∉ I := fun h => (hi u h).1.false
    let W (t : Shift) := if t = u then b - u.val else w t
    have hu' : W u = b - u.val := ite_eq_left rfl
    have hw (t : Shift) (ht : t ∈ I) : W t = w t :=
      by simp [W, show t ≠ u from fun he => hne (he ▸ ht)]
    by_cases hub : u.val = b
    · refine ⟨I, w, hub ▸ hi, hsum.trans hub, ?_⟩
      intro s hs
      by_cases he : s = u
      · subst s
        refine Eq.trans (sum_congr rfl fun t ht => ?_) hsum
        rw [ite_eq_left (hi t ht).1, mul_one]
      · exact hv s (mem_erase.mpr ⟨he,hs⟩)
    have hub' := lt_of_le_of_ne (hS u hu) hub
    refine ⟨insert u I, W, ?_, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact ⟨hub', hu'.symm ▸ sub_nonneg.mpr hub'.le⟩
      · exact ⟨(hi _ h).1.trans hub', (hw t h).symm ▸ (hi _ h).2⟩
    · rw [sum_insert hne, hu', sum_congr (s₂ := I) rfl hw, hsum, sub_add_cancel]
    · intro s hs
      rw [sum_insert hne, ite_eq_right (not_lt.mpr (hm s hs)), mul_zero, zero_add]
      by_cases he : s = u
      · subst s
        refine Eq.trans (sum_congr rfl fun t ht => ?_) hsum
        rw [ite_eq_left (hi t ht).1, mul_one, hw t ht]
      · exact (sum_congr rfl fun t ht => congrArg (· * _) (hw t ht)).trans
          (hv s (mem_erase.mpr ⟨he,hs⟩))

private theorem shift_ceil (x : ℝ) (t : Shift) :
    (⌈x-t.val⌉ : ℝ) = ⌊x⌋ + if t.val < Int.fract x then (1:ℝ) else 0 := by
  have ha := Int.floor_add_fract x
  have hb := Int.fract_lt_one x
  have hc := t.property.2
  have hd := t.property.1
  split
  · have he : ⌈x - t.val⌉ = ⌊x⌋ + 1 := by
      rw [Int.ceil_eq_iff, Int.cast_add, Int.cast_one]
      constructor <;> linarith
    rw [he, Int.cast_add, Int.cast_one]
  · have he : ⌈x - t.val⌉ = ⌊x⌋ := by
      rw [Int.ceil_eq_iff]
      constructor <;> linarith [Int.fract_nonneg x]
    rw [he, add_zero]

theorem shifts (S : Finset ℝ) : ∃ E : Mean, ∀ x ∈ S, E.avg (m.rnd x) = x := by
  let f (x : ℝ) : Shift :=
    ⟨Int.fract (x / m.step), Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨I, w, hi, ht, hv⟩ := thresholds (S.image f) 1 zero_le_one
    (fun s _ => s.property.2.le)
  let E : Mean := ⟨I, w, fun t h => (hi t h).2, ht⟩
  refine ⟨E, fun x hx => ?_⟩
  have h : E.avg (fun t => if t.val < Int.fract (x/m.step) then 1 else 0) =
      Int.fract (x/m.step) := hv _ (mem_image_of_mem f hx)
  change E.avg (fun t => m.rnd x t) = x
  simp only [rnd, shift_ceil, E.mulRight, E.add, E.const, h, Int.floor_add_fract,
    div_mul_cancel₀ _ m.pos.ne']

theorem round_sub (E : Mean) (hx : E.avg (m.rnd x) = x) (hy : E.avg (m.rnd y) = y) :
    m.Rounded E (x-y) (fun t => m.rnd x t - m.rnd y t) :=
  ⟨m.near_diff x y, by rw [E.sub, hx, hy]⟩

theorem draw (x : ℝ) : ∃ E v, m.Rounded E x v := by
  obtain ⟨E,h⟩ := m.shifts {x}
  refine ⟨E,m.rnd x,fun t => ?_,h x (by simp)⟩
  simpa only [m.rnd_zero,sub_zero] using m.near_diff x 0 t

end Mesh
end TruthMines.MetricVoting.GroupScores
