module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A nonpositive equatorial norm forces a zero of the Killing invariant
between a minimizing orbit and at least one of the two ends. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters
variable {b : Parameters} {l u ω r : ℝ}

-- Ξ² g(T,T) on the equator.
def eqNorm (b : Parameters) (ω r : ℝ) :=
  (1-b.a*ω)^2 * (2*b.M/r + b.Λ/3*b.A r) + ω^2*b.A r - 1

theorem eqNorm_mul (hr : 0 < r) :
    b.eqNorm ω r * r^2 = b.B ω r 0 := by
  rw [equator]
  unfold eqNorm U Δ A
  field_simp
  ring

private theorem eqNorm_rate (b : Parameters) (ω : ℝ) (hr : 0 < r) :
    HasDerivAt (b.eqNorm ω)
      (2*((1-b.a*ω)^2*(b.Λ/3*r^3-b.M)+ω^2*r^3)/r^2) r := by
  have h := ((hasDerivAt_id' r).pow 2).add_const (b.a^2)
  have m := (hasDerivAt_const r (2*b.M)).div (hasDerivAt_id' r) hr.ne'
  unfold eqNorm A
  convert (((m.add (h.const_mul (b.Λ/3))).const_mul ((1-b.a*ω)^2)).add
    (h.const_mul (ω^2))).sub_const 1 using 1
  field_simp
  ring

-- At a critical point, (1−aω) E = ω r U. The same factor occurs in
-- the squared Killing form, so the zero of its imaginary part suffices.
private theorem at_minimum (hr : 0 < r) (hm : IsLocalMin (b.eqNorm ω) r) :
    1-b.a*ω ≠ 0 ∧
    (1-b.a*ω)^2*b.N ω r = (ω*r)^2*(b.eqNorm ω r * r^2) := by
  have z := (eqNorm_rate b ω hr).deriv.symm.trans hm.deriv_eq_zero
  have crit : (1-b.a*ω)^2*(b.Λ/3*r^3-b.M) + ω^2*r^3 = 0 := by
    field_simp at z
    linarith
  have nw : 1-b.a*ω ≠ 0 := by
    intro e
    have w : ω ≠ 0 := by intro h; rw [h] at e; norm_num at e
    rw [e,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] at crit
    exact (show 0 < ω^2*r^3 from by positivity).ne' crit
  have eq : (1-b.a*ω)*b.electric ω r = ω*r*b.U ω r := by
    unfold electric U A
    linarith only [crit]
  have id : (1-b.a*ω)^2*b.N ω r = (ω*r)^2*b.B ω r 0 := by
    rw [equator,N,mul_sub,← mul_pow,eq]
    ring
  rw [← eqNorm_mul hr] at id
  exact ⟨nw,id⟩

private theorem one_end (h : b.Exterior l u) (ω : ℝ) :
    0 < b.N ω l ∨ 0 < b.N ω u := by
  obtain ⟨m,c,p,lt,zl,zu,_⟩ := h
  simp only [N,zl,zu,mul_zero,sub_zero]
  by_cases notzero : b.electric ω l ≠ 0
  · exact Or.inl (sq_pos_of_ne_zero notzero)
  right
  apply sq_pos_of_ne_zero
  intro e
  have eq : l*b.electric ω u - u*b.electric ω l =
      (1-b.a*ω) * ((u-l)*(b.Λ/3*l*u*(u+l) + b.M)) := by
    unfold electric
    ring
  have pu := p.trans lt
  have f : 0 < (u-l)*(b.Λ/3*l*u*(u+l) + b.M) :=
    mul_pos (sub_pos.mpr lt) (by positivity)
  rw [e,not_ne_iff.mp notzero,mul_zero,mul_zero,sub_zero] at eq
  have el := (mul_eq_zero.mp eq.symm).resolve_right f.ne'
  have v : b.a*ω = 1 := by linarith
  have z := not_ne_iff.mp notzero
  rw [electric,el,v,zero_mul,one_mul,zero_add] at z
  exact p.ne' z

private theorem invariant_pos (h : b.Exterior l u)
    (nz : ∀ t ∈ Ioo l u, b.N ω t ≠ 0) (hr : r ∈ Ioo l u) :
    0 < b.N ω r := by
  by_contra! le
  have neg := le.lt_of_ne (nz r hr)
  have f : Continuous (b.N ω) := by unfold N electric Δ A; fun_prop
  rcases one_end h ω with a | a
  · obtain ⟨t,ht,e⟩ := intermediate_value_Ioo' hr.1.le f.continuousOn
      (show (0 : ℝ) ∈ Ioo (b.N ω r) (b.N ω l) from ⟨neg,a⟩)
    exact nz _ ⟨ht.1,ht.2.trans hr.2⟩ e
  · obtain ⟨t,ht,e⟩ := intermediate_value_Ioo hr.2.le f.continuousOn
      (show (0 : ℝ) ∈ Ioo (b.N ω r) (b.N ω u) from ⟨neg,a⟩)
    exact nz _ ⟨hr.1.trans ht.1,ht.2⟩ e

private theorem minimum (h : b.Exterior l u) (hr : r ∈ Ioo l u)
    (le : b.eqNorm ω r ≤ 0) : ∃ t ∈ Ioo l u,
      b.eqNorm ω t ≤ b.eqNorm ω r ∧ IsLocalMin (b.eqNorm ω) t := by
  have ends (s) (p : 0 < s) (root : b.Δ s = 0) : 0 ≤ b.eqNorm ω s := by
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos p)
    rw [eqNorm_mul p,equator,root,zero_mul,sub_zero]
    exact sq_nonneg _
  have co : ContinuousOn (b.eqNorm ω) (Icc l u) :=
    fun s hs => (eqNorm_rate b ω (h.rad hs)).continuousAt.continuousWithinAt
  have lt := h.2.2.2.1
  obtain ⟨s,hs,mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lt.le) co
  have least : b.eqNorm ω s ≤ b.eqNorm ω r := mn (Ioo_subset_Icc_self hr)
  by_cases si : s ∈ Ioo l u
  · exact ⟨s,si,least,mn.isLocalMin (Icc_mem_nhds si.1 si.2)⟩
  have se : 0 ≤ b.eqNorm ω s := by
    rcases hs.1.eq_or_lt with e | lts
    · rw [← e]; exact ends l h.2.2.1 h.2.2.2.2.1
    have e := hs.2.eq_or_lt.resolve_right (fun st => si ⟨lts,st⟩)
    rw [e]; exact ends u (h.2.2.1.trans lt) h.2.2.2.2.2.1
  have mr : IsMinOn (b.eqNorm ω) (Icc l u) r := fun _ z => le.trans (se.trans (mn z))
  exact ⟨r,hr,le_rfl,mr.isLocalMin (Icc_mem_nhds hr.1 hr.2)⟩

theorem negative (h : b.Exterior l u) (hr : r ∈ Ioo l u) (w : ω ≠ 0)
    (timelike : pair (b.metric ![r,0,0,0]) (stationary ω) (stationary ω) < 0) :
    1-b.a*ω ≠ 0 ∧ ∃ t ∈ Ioo l u, b.N ω t < 0 := by
  have p := h.rad (Ioo_subset_Icc_self hr)
  rw [b.norm] at timelike
  have a : b.B ω r 0 < 0 := by
    have n := (div_lt_iff₀ (mul_pos (sq_pos_of_pos h.xi) (h.sig hr 0))).mp timelike
    rwa [zero_mul] at n
  rw [← eqNorm_mul p] at a
  have m := neg_of_mul_neg_left a (sq_nonneg _)
  obtain ⟨t,ht,least,loc⟩ := minimum h hr m.le
  have q := h.rad (Ioo_subset_Icc_self ht)
  obtain ⟨nw,eq⟩ := at_minimum q loc
  refine ⟨nw,t,ht,?_⟩
  apply neg_of_mul_neg_right _ (sq_nonneg (1-b.a*ω))
  rw [eq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (mul_ne_zero w q.ne'))
    (mul_neg_of_neg_of_pos (least.trans_lt m) (sq_pos_of_pos q))

theorem equator_positive (h : b.Exterior l u)
    (nz : ∀ t ∈ Ioo l u, b.N ω t ≠ 0) (hr : r ∈ Ioo l u) :
    0 < b.B ω r 0 := by
  have pos : 0 < b.eqNorm ω r := by
    by_contra! le
    obtain ⟨t,ht,least,loc⟩ := minimum h hr le
    obtain ⟨nw,eq⟩ := at_minimum (h.rad (Ioo_subset_Icc_self ht)) loc
    have a := mul_pos (sq_pos_of_ne_zero nw) (invariant_pos h nz ht)
    rw [eq] at a
    exact a.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (least.trans le) (sq_nonneg _)))
  rw [← eqNorm_mul (h.rad (Ioo_subset_Icc_self hr))]
  exact mul_pos pos (sq_pos_of_pos (h.rad (Ioo_subset_Icc_self hr)))

end Parameters
end TruthMines.Results.KerrDeSitterKillingObstruction
