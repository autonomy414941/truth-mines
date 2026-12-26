module

public import TruthMines.Results.VacuumLens.EntryInfinity
public import TruthMines.Results.VacuumLens.ExteriorIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End coefficients and the two independent determinations of each spin
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology
namespace Chain
open Test

variable {A B : Chain} {h jf ja kf ka : ℝ}

theorem EndConditions.first_time (e : A.EndConditions h B jf ja) :
    (A.entry h B clock clock).first A.sites B.sites = -1 := by
  have h₁ := (A.entry h B clock clock).leading A.sites B.sites h
    (by simp [entry,clock])
  rw [show (A.entry h B clock clock).base = 1 by simp [entry,clock]] at h₁
  exact tendsto_nhds_unique h₁ e.mass

theorem EndConditions.first_free (e : A.EndConditions h B jf ja) :
    (A.entry h B clock Test.free).first A.sites B.sites = jf :=
  tendsto_nhds_unique ((A.entry h B clock Test.free).zero_leading A.sites B.sites h
    (by simp [entry,clock]) (by simp [entry,clock,Test.free])) e.spin_free

theorem EndConditions.mixed (e : A.EndConditions h B jf ja) :
    (A.entry h B clock Test.axis).first A.sites B.sites = 0 ∧
      (A.entry h B clock Test.axis).second A.sites B.sites h = ja :=
  (A.entry h B clock Test.axis).from_quadratic _ _ _
    (by simp [entry,clock]) (by simp [entry,clock,Test.axis]) e.spin_axis

theorem EndConditions.first_axis (e : A.EndConditions h B jf ja) :
    (A.entry h B Test.axis Test.axis).first A.sites B.sites = 1 :=
  tendsto_nhds_unique ((A.entry h B Test.axis Test.axis).zero_leading A.sites B.sites h
    (by simp [entry,Test.axis]) (by simp [entry,Test.axis])) e.axis

theorem EndConditions.far_time (e : A.EndConditions h B jf ja) (P : Test) :
    (∑ j ∈ A.sites, (B.entry h A clock P).far j) = -A.jump*A.opp h P h := by
  rw [← add_sum_erase _ _ e.horizon_mem]
  have h₀ : (∑ j ∈ A.sites.erase h, (B.entry h A clock P).far j) = 0 :=
    sum_eq_zero fun j hj => by simp [entry,opp,clock,(mem_erase.mp hj).1]
  rw [h₀]
  simp [entry,clock,opp]

theorem second_time (A B : Chain) (h : ℝ) (P : Test) :
    (A.entry h B clock P).second A.sites B.sites h =
      (∑ i ∈ A.sites, i*A.time i*A.own P i) + A.lead.t*A.puncture P := by
  unfold Entry.second
  have h₀ : (∑ j ∈ B.sites, (h-j)*(A.entry h B clock P).far j) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j=h <;> simp [entry,opp,clock,hj]
  rw [h₀,add_zero]
  simp [entry,own,clock,puncture,mul_assoc]

theorem second_mass (A B : Chain) (h : ℝ) :
    (A.entry h B clock clock).second A.sites B.sites h = A.energy := by
  rw [second_time]
  simp [energy,own,puncture,clock,sq,mul_assoc]

theorem EndConditions.spin (e : A.EndConditions h B jf ja) : A.spin = ja := by
  have h₀ := e.mixed.2
  rw [second_time] at h₀
  simpa [Chain.spin,own,puncture,Test.axis] using h₀

theorem EndConditions.other_spin (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) :
    (∑ i ∈ A.sites, A.time i*A.free i) - B.jump*B.oppFree h = jf := by
  have hc := e.first_free
  unfold Entry.first at hc
  rw [b.far_time] at hc
  simpa [entry,own,opp,clock,Test.free,sub_eq_add_neg] using hc

theorem EndConditions.time_coeff (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) : B.jump^2 = 1 + A.timeNorm := by
  have hc := e.first_time
  unfold Entry.first at hc
  rw [b.far_time] at hc
  simp [entry,own,opp,clock,← sq] at hc
  unfold timeNorm
  linarith only [hc]

theorem EndConditions.mixed_coeff (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) : A.product = B.jump * B.oppAxis h := by
  have hc := e.mixed.1
  unfold Entry.first at hc
  rw [b.far_time] at hc
  simp [entry,own,opp,clock,Test.axis] at hc
  unfold product
  linarith only [hc]

theorem EndConditions.angle_coeff (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) :
    A.angleNorm + B.oppositeNorm h = 1 + B.oppAxis h^2 := by
  have hc := e.first_axis
  unfold Entry.first at hc
  rw [← add_sum_erase B.sites _ b.horizon_mem] at hc
  have h₁ : (∑ j ∈ B.sites.erase h, (A.entry h B Test.axis Test.axis).far j) =
      B.oppositeNorm h := by
    refine sum_congr rfl fun i hi => ?_
    simp [entry,opp,Test.axis,(mem_erase.mp hi).1,sq]
  rw [h₁] at hc
  simp [entry,own,opp,Test.axis,← sq] at hc
  unfold angleNorm
  linarith only [hc]

end Chain

end TruthMines.Results.VacuumLens
