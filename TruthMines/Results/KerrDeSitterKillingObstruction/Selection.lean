module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Crossing
public import TruthMines.Results.KerrDeSitterKillingObstruction.Equator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choosing the correct side of a negative orbit also keeps the transverse
factor nonzero. This covers zeros of E right on either horizon. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

/-- At a zero of N the angular derivative of the Pfaffian is proportional
to E H. Only one of the two sides can contain a root of H. -/
def H (b : Parameters) (ω r : ℝ) :=
  b.a*(1-b.a*ω)*b.M + (2*b.a*(b.Λ/3) - b.Ξ*ω)*r^3

private def G (b : Parameters) (ω r : ℝ) := b.a*(1-b.a*ω)*b.H ω r

variable {b : Parameters} {l u t r ω : ℝ}

private theorem horizon (h : b.Exterior l u) (p : 0 < r) (root : b.Δ r = 0)
    (nw : 1-b.a*ω ≠ 0) (z : b.electric ω r = 0) :
    ∃ c : ℝ, 0 < c ∧ b.G ω r = -c * deriv b.Δ r := by
  have d : 0 < 1 - b.Λ/3*r^2 := by
    have ma : 0 < b.A r*(1-b.Λ/3*r^2) := by
      rw [Δ,sub_eq_zero] at root
      rw [root]
      have := h.1
      positivity
    exact pos_of_mul_pos_right ma (by unfold A; positivity)
  have v : 0 < b.A r - b.Λ/3*b.a^2*r^2 := by
    unfold A
    nlinarith [sq_pos_of_pos p,mul_nonneg (sq_nonneg b.a) d.le]
  refine ⟨(1-b.a*ω)^2*(b.A r-b.Λ/3*b.a^2*r^2)/2,by positivity,?_⟩
  have id : 2*b.a*b.H ω r + (1-b.a*ω)*(b.A r-b.Λ/3*b.a^2*r^2)*deriv b.Δ r =
      2*r*(1-b.Λ/3*b.a^2)*((1-b.a*ω)*b.Δ r - r*b.electric ω r) := by
    rw [(b.dDelta r).deriv]
    unfold H Ξ Δ electric A
    ring
  rw [root,z] at id
  unfold G
  linear_combination (1-b.a*ω)/2 * id

private theorem compare_sides (b : Parameters) (ω : ℝ) (hr : 0 < r) (lt : r < t)
    (nw : 1-b.a*ω ≠ 0) (m : 0 < b.M) :
    r^3*b.G ω t ≤ t^3*b.G ω r ∧ (b.a ≠ 0 → r^3*b.G ω t < t^3*b.G ω r) := by
  have eq : t^3*b.G ω r - r^3*b.G ω t = (b.a*(1-b.a*ω))^2*b.M*(t^3-r^3) := by
    unfold G H
    ring
  have y : 0 < t^3-r^3 := sub_pos.mpr (pow_lt_pow_left₀ lt hr.le (by decide))
  constructor
  · rw [← sub_nonneg,eq]
    positivity
  · intro na
    rw [← sub_pos,eq]
    positivity

theorem select (h : b.Exterior l u) (w : ω ≠ 0) (nw : 1-b.a*ω ≠ 0)
    (ht : t ∈ Ioo l u) (neg : b.N ω t < 0) :
    ∃ r ∈ Ioo l u, b.N ω r = 0 ∧ Changes (b.N ω) r ∧ b.H ω r ≠ 0 := by
  have a := h.2.2.1
  have bpos := h.rad (Ioo_subset_Icc_self ht)
  have up := bpos.trans ht.2
  rcases le_or_gt 0 (b.G ω t) with pos | down
  · have endpos : 0 < b.N ω l := by
      rw [N,h.2.2.2.2.1,mul_zero,sub_zero]
      apply sq_pos_of_ne_zero
      intro z
      obtain ⟨c,p,e⟩ := horizon h a h.2.2.2.2.1 nw z
      have s := (compare_sides b ω a ht.1 nw h.1).1
      rw [e] at s
      have n := mul_neg_of_pos_of_neg (pow_pos bpos 3)
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr p) h.2.2.2.2.2.2.1)
      exact n.not_ge ((mul_nonneg (pow_pos a 3).le pos).trans s)
    obtain ⟨r,hr,z,q⟩ := crossing ht.1 (mul_neg_of_pos_of_neg endpos neg)
    refine ⟨r,⟨hr.1,hr.2.trans ht.2⟩,z,q,?_⟩
    have rp := a.trans hr.1
    by_cases na : b.a = 0
    · simpa [H,Ξ,na] using mul_ne_zero w (pow_ne_zero 3 rp.ne')
    intro v
    have c := (compare_sides b ω rp hr.2 nw h.1).2 na
    have gr : b.G ω r = 0 := by rw [G,v,mul_zero]
    rw [gr,mul_zero] at c
    exact c.not_ge (mul_nonneg (pow_pos rp 3).le pos)
  have nr (s : ℝ) (ts : t < s) : b.G ω s < 0 :=
    neg_of_mul_neg_right (lt_of_le_of_lt (compare_sides b ω bpos ts nw h.1).1
      (mul_neg_of_pos_of_neg (pow_pos (bpos.trans ts) _) down)) (pow_pos bpos 3).le
  have endpos : 0 < b.N ω u := by
    rw [N,h.2.2.2.2.2.1,mul_zero,sub_zero]
    apply sq_pos_of_ne_zero
    intro z
    obtain ⟨c,p,e⟩ := horizon h up h.2.2.2.2.2.1 nw z
    have n := nr u ht.2
    rw [e] at n
    exact n.not_ge (mul_pos_of_neg_of_neg (neg_lt_zero.mpr p) h.2.2.2.2.2.2.2.1).le
  obtain ⟨r,hr,z,q⟩ := crossing ht.2 (mul_neg_of_neg_of_pos neg endpos)
  refine ⟨r,⟨ht.1.trans hr.1,hr.2⟩,z,q,?_⟩
  intro v
  exact (nr r hr.1).ne (by rw [G,v,mul_zero])

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
