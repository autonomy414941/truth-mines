module

public import TruthMines.Results.VacuumLens.AngularCofactor
public import TruthMines.Results.VacuumLens.ChainFacts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time and angular conditions at every corner
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Chain
open Test

variable {A B : Chain} {h jf ja kf ka : ℝ}

theorem EndConditions.lapse_eq (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) (hh : 0 ≤ h) {i : ℝ} (hi : i ∈ A.corners h) :
    (i-h)*(1/A.lapse i^2-1) = 1 + B.shifted h i := by
  have hi' := sub_pos.mpr (e.corner_lt hi)
  have h₁ : (∑ j ∈ A.sites, (B.entry h A clock clock).far j/(h-i-(h-j))) =
      A.jump^2/(i-h) := by
    rw [← add_sum_erase A.sites _ e.horizon_mem]
    have h₀ : (∑ j ∈ A.sites.erase h, (B.entry h A clock clock).far j/(h-i-(h-j))) = 0 :=
      sum_eq_zero fun j hj => by simp [entry,opp,clock,(mem_erase.mp hj).1]
    rw [h₀]
    simp [entry,opp,clock,sq]
    rw [show h-i = -(i-h) by ring,neg_div_neg_eq]
  have h₂ : (i-h)*(∑ j ∈ B.sites, (B.entry h A clock clock).near j/(h-i-j)) =
      (∑ j ∈ B.sites, j*B.time j^2/(j+(i-h))) - B.timeNorm := by
    unfold timeNorm
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := hh.trans (b.bounds j hj).1
    rw [show h-i-j = -(j+(i-h)) by ring]
    simp only [entry,own,clock,one_mul,zero_mul,add_zero]
    field_simp
    ring
  rw [← e.lapse _ hi]
  unfold form Entry.eval
  rw [h₁]
  have h₃ : (B.entry h A clock clock).slope=0 := by simp [entry,clock]
  have h₄ : (B.entry h A clock clock).base=1 := by simp [entry,clock]
  rw [h₃,h₄,zero_mul,zero_add]
  have h₅ : (i-h)*((B.entry h A clock clock).extra/((h-i)*(h-i-h))) = B.lead.t^2/i := by
    have hp := hh.trans_lt (e.corner_lt hi)
    rw [show h-i=-(i-h) by ring,show -(i-h)-h = -i by ring]
    simp only [entry,puncture,clock,zero_mul,add_zero,one_mul]
    field_simp
  unfold shifted
  linarith only [h₂,h₅,mul_div_cancel₀ (A.jump^2) hi'.ne', b.time_coeff e]

theorem EndConditions.moments (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) (hh : 0 ≤ h) :
    A.Moments h B := by
  refine ⟨e.pole,e.tip_mem,e.horizon_mem,e.bounds,e.positive,fun _ hi => e.lapse_eq b hh hi,
    ?_,e.time_coeff b,e.mixed_coeff b,e.angle_coeff b⟩
  intro i hi
  simpa using e.angular b hh hi 0 1

theorem EndConditions.regular (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) (hh : 0 ≤ h) (hx : h < A.tip) :
    A.Regular h B :=
  ⟨e.moments b hh,hx,e.outer_residue hx,e.time_tip hx,e.angle_tip hx,e.opposite_tip b hh hx⟩

end Chain

namespace Exterior
variable {e : Exterior} {j k : ℝ}

theorem Spectral.regular_left (p : e.Spectral j k) : e.A.Regular e.h e.B :=
  p.left.regular p.right p.length p.separated

theorem Spectral.regular_right (p : e.Spectral j k) : e.B.Moments e.h e.A :=
  p.right.moments p.left p.length

theorem Spectral.max_lapse (p : e.Spectral j k)
    {i : ℝ} (hi : i ∈ e.B.corners e.h) : e.B.lapse i ≤ e.A.r := by
  have h₁ := (p.right.corner_lt hi).trans_le (p.right.bounds _ (mem_erase.mp hi).2).2
  have h₂ := p.right.regular p.left p.length h₁
  exact (h₂.lapse_max p.regular_left.toMoments p.length hi).trans (p.orientation h₁).2

theorem Spectral.next_residues (p : e.Spectral j k) {t : ℝ} (hm : t ∈ e.A.inside)
    (ht : ∀ i ∈ e.A.inside, i ≤ t) (hx : e.h < t) (hn : e.n=0) :
    e.k t^2 = e.A.α/(e.A.δ*e.A.lapse t) ∧ e.z t^2 = e.A.α*e.A.lapse t/e.A.δ := by
  have hi : t ∈ e.A.corners e.h := mem_erase.mpr ⟨hx.ne',(mem_erase.mp hm).2⟩
  have h₁ := p.next_corner t hm ht hx
  rw [hn] at h₁
  simp only [Chain.own,Test.angular,Int.cast_zero,zero_mul,zero_add,add_zero,neg_one_mul] at h₁
  have h₂ := p.left.angular p.right p.length hi (-1) e.A.f
  simp only [neg_one_mul] at h₂
  have h₃ := sub_pos.mpr (p.regular_left.inner_lt hm)
  have h₄ := p.left.positive _ hi
  have h₅ : e.β t = 0 := by simp [β,hx.ne']
  simp only [Exterior.k,z,hx.ne',ite_false,add_zero,baseK,baseZ]
  rw [h₅,mul_zero,sub_zero,div_pow,div_pow]
  have ha := e.A.δ_pos
  have h₆ : (e.A.f*e.A.oppAxis t-e.A.oppFree t)^2 =
      e.A.α*e.A.lapse t*(e.A.tip-t)^2/e.A.δ := by
    rw [sub_eq_neg_add,h₂,h₁]
    field_simp
  rw [h₆,show e.A.free t-e.A.f*e.A.axis t = -(-e.A.free t+e.A.f*e.A.axis t) by ring,
    neg_sq,h₁]
  constructor <;> field_simp

end Exterior

end TruthMines.Results.VacuumLens
