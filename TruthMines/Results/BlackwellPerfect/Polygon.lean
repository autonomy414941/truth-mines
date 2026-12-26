module

public import TruthMines.Results.BlackwellPerfect.Geometry

/-!
# Integer checks for the amplitude polygon

Coordinates have the common denominator 10⁹. We keep the numerator
scale for the real interpolation as well. The score is bilinear,
so it suffices to check all ordered pairs of vertices.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Perfect

open Finset Filter Real
open scoped Classical

open Point

def scale : ℕ := 1000000000

def threshold : ℕ := 615200000000000000

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

structure Vertex where
  c : ℕ
  r : ℕ
  u : ℕ
  v : ℕ

namespace Vertex

def point (p : Vertex) : Point := ⟨p.c, p.r, p.u, p.v⟩

def good (p : Vertex) : Bool := decide (p.u^2 + p.v^2 ≤ p.r^2)

def test (p q : Vertex) : Bool :=
  decide (threshold ≤ p.c*q.c + p.u*q.c + p.c*q.u + p.v*q.v)

def side (p q : Vertex) : Bool :=
  let D := q.r - p.r
  let C := p.c - q.c
  let M := D * p.c + C * p.r
  decide (q.c < p.c ∧ p.r < q.r ∧ M^16 * (D^16 + C^16) ≤ (D * C * scale)^16)

def chain (p : Vertex) : List Vertex → Bool
  | [] => decide (p.c = 0)
  | q :: l => side p q && chain q l

def verify (p : Vertex) (l : List Vertex) : Bool :=
  let a := p :: l
  decide (p.r = 0) && chain p l && a.all good && a.all (fun s ↦ a.all (test s))

variable {p q : Vertex}

theorem good_sound (h : p.good = true) : p.point.Good := by
  simp only [good, decide_eq_true_eq] at h
  simp only [Good, point]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by exact_mod_cast h⟩

theorem test_sound (h : p.test q = true) : threshold ≤ pair p.point q.point := by
  simp only [test, decide_eq_true_eq] at h
  simp only [pair, point]
  exact_mod_cast h

theorem side_sound (h : p.side q = true) : p.point.Edge q.point scale := by
  simp only [side, decide_eq_true_eq] at h
  obtain ⟨hc,hr,ht⟩ := h
  have hc' : (q.c : ℝ) < p.c := by exact_mod_cast hc
  have hr' : (p.r : ℝ) < q.r := by exact_mod_cast hr
  refine ⟨hc',hr',?_⟩
  intro x hx hx'
  simp only [point]
  have hD := sub_pos.mpr hr'
  have hC := sub_pos.mpr hc'
  have hpc : 0 < (p.c : ℝ) := lt_of_le_of_lt (by positivity) hc'
  apply support hx hx' hD hC (by positivity) scale_pos
  rw [← Nat.cast_sub hr.le,← Nat.cast_sub hc.le]
  exact_mod_cast ht

/-- A point within both available masses, inheriting any successful
test against a fixed opposite point from all vertices in the list. -/
def Fits (l : List Vertex) (x : ℝ) (z : Point) : Prop :=
  z.Good ∧ z.c ≤ scale * mass (1-x) ∧ z.r ≤ scale * mass x ∧
  ∀ w : Point, (∀ a ∈ l, threshold ≤ pair a.point w) → threshold ≤ pair z w

private theorem covers_aux {l : List Vertex} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ht : chain p l = true) (hg : ∀ a ∈ p :: l, good a = true)
    (hc : scale * mass (1-x) < p.point.c) :
    ∃ z, Fits (p :: l) x z := by
  induction l generalizing p with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ht
    have hn := mul_nonneg scale_pos.le (mass_nonneg (sub_nonneg.mpr hx'))
    simp only [point, ht, Nat.cast_zero] at hc
    exact (hc.not_ge hn).elim
  | cons q l ih =>
    simp only [chain, Bool.and_eq_true] at ht
    by_cases h : q.point.c ≤ scale * mass (1-x)
    · obtain ⟨t,ht₀,ht₁,hc',hr'⟩ := (side_sound ht.1).interpolate hx hx' h hc.le
      refine ⟨mix p.point q.point t,mix_good (good_sound (hg p (by simp)))
        (good_sound (hg q (by simp))) ht₀ ht₁,hc',hr',?_⟩
      exact fun _ hh ↦ mix_pair (hh p (by simp)) (hh q (by simp)) ht₀ ht₁
    · obtain ⟨z,hz,hc',hr',hw⟩ := ih ht.2
        (fun a ha ↦ hg a (List.mem_cons_of_mem _ ha)) (lt_of_not_ge h)
      exact ⟨z,hz,hc',hr',fun w hh ↦ hw w (fun a ha ↦ hh a (List.mem_cons_of_mem _ ha))⟩

theorem covers {l : List Vertex} (h : verify p l = true) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ z, Fits (p :: l) x z := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hr,ht⟩,hg⟩,_⟩ := h
  by_cases hc : p.point.c ≤ scale * mass (1-x)
  · refine ⟨p.point,good_sound (hg p (by simp)),hc,?_,fun _ hh ↦ hh p (by simp)⟩
    simpa [point,hr] using mul_nonneg scale_pos.le (mass_nonneg hx)
  · exact covers_aux hx hx' ht hg (lt_of_not_ge hc)

theorem fits_pair {l : List Vertex} (h : verify p l = true)
    {x y : ℝ} {a b : Point} (ha : Fits (p :: l) x a) (hb : Fits (p :: l) y b) :
    threshold ≤ pair a b := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true] at h
  apply ha.2.2.2
  intro q hq
  rw [Point.symm]
  apply hb.2.2.2
  exact fun r hr ↦ test_sound (h.2 r hr q hq)

end Vertex


end TruthMines.BMC.Perfect
