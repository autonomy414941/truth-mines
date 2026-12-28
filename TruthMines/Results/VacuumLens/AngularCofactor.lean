module

public import TruthMines.Results.VacuumLens.EntryAtPole
public import TruthMines.Results.VacuumLens.EndADM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting the opposite angular residues at every axis corner
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology
namespace Chain
open Test

variable {A B : Chain} {h jf ja kf ka : ℝ} {i : ℝ}

theorem EndConditions.corner_lt (e : A.EndConditions h B jf ja)
    (hi : i ∈ A.corners h) : h < i :=
  lt_of_le_of_ne (e.bounds i (mem_erase.mp hi).2).1 (mem_erase.mp hi).1.symm

theorem EndConditions.tip_corner (e : A.EndConditions h B jf ja) (ht : h < A.tip) :
    A.tip ∈ A.corners h := mem_erase.mpr ⟨ht.ne',e.tip_mem⟩

theorem EndConditions.separation (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) (hh : 0 ≤ h)
    (hi : i ∈ A.corners h) : ∀ j ∈ B.sites, i ≠ h-j := by
  intro j hj
  linarith only [e.corner_lt hi,(b.bounds j hj).1,hh]

private theorem opposite_finite (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) (hh : 0 ≤ h)
    (hi : i ∈ A.corners h) (P : Test) :
    Tendsto (fun X => B.form h A clock P (h-X)) (𝓝[≠] i)
      (𝓝 (B.form h A clock P (h-i))) := by
  let u := B.entry h A clock P
  have hc : (u.flip h).near i = 0 := by
    simp [Entry.flip,u,entry,opp,clock,(mem_erase.mp hi).1]
  have hm := (u.flip h).finite (s := A.sites) hc (e.separation b hh hi) (corner_away hh (e.corner_lt hi))
  simp only [u.eval_flip] at hm
  exact hm.congr' (Eventually.of_forall fun X => by rw [u.eval_flip]; rfl)

private theorem opposite_pole (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) (hh : 0 ≤ h)
    (hi : i ∈ A.corners h) (P : Test) :
    Tendsto (fun X => (X-i)*B.form h A P P (h-X)) (𝓝[≠] i)
      (𝓝 (-(A.opp h P i)^2)) := by
  let u := B.entry h A P P
  have hn : (u.flip h).near i = -(A.opp h P i)^2 := by
    simp [Entry.flip,u,entry,(mem_erase.mp hi).1,sq]
  have hm := (u.flip h).near_residue (mem_erase.mp hi).2 (e.separation b hh hi) (corner_away hh (e.corner_lt hi))
  simp only [u.eval_flip,hn] at hm
  exact hm

theorem EndConditions.angular (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) (hh : 0 ≤ h)
    (hi : i ∈ A.corners h) (u v : ℝ) :
    (u*A.oppFree i+v*A.oppAxis i)^2 = A.lapse i^2*(u*A.free i+v*A.axis i)^2 := by
  let P := Test.angular u v
  have h₁ := (A.entry h B P P).near_residue (mem_erase.mp hi).2 (e.separation b hh hi) (corner_away hh (e.corner_lt hi))
  have h₂ := opposite_finite e b hh hi clock
  rw [e.lapse i hi] at h₂
  have h₃ := opposite_pole e b hh hi P
  have h₄ := opposite_finite e b hh hi P
  have h₅ : Tendsto (fun X => X-i) (𝓝[≠] i) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({i}ᶜ : Set ℝ)) ((tendsto_id (x := 𝓝 i)).sub_const i))
  have h₆ : Tendsto (fun X => (X-i)*A.form h B P P X) (𝓝[≠] i)
      (𝓝 ((1/A.lapse i^2)*A.opp h P i^2)) := by
    have hz := (h₂.neg.mul h₃).add (h₅.mul (h₄.pow 2))
    rw [neg_mul_neg,zero_mul,add_zero] at hz
    refine hz.congr' ?_
    filter_upwards [e.angular_inverse i hi u v] with X he
    unfold P
    rw [he]
    ring
  have h₇ := tendsto_nhds_unique h₁ h₆
  have := e.positive i hi
  simp only [entry,P,Test.angular,own,opp,zero_mul,zero_add,← sq] at h₇
  field_simp at h₇
  linarith only [h₇]

theorem EndConditions.time_tip (e : A.EndConditions h B jf ja) (hx : h < A.tip) :
    A.time A.tip = A.p*A.axis A.tip := by
  have ht := e.time_row hx
  simp only [own,rowT,neg_one_mul,zero_mul,add_zero] at ht
  linarith only [ht]

theorem EndConditions.angle_tip (e : A.EndConditions h B jf ja) (hx : h < A.tip) :
    A.free A.tip = A.f*A.axis A.tip := by
  have ht := e.angle_row hx
  simp only [own,rowF,neg_one_mul,zero_mul,zero_add] at ht
  linarith only [ht]

theorem EndConditions.opposite_tip (e : A.EndConditions h B jf ja)
    (b : B.EndConditions h A kf ka) (hh : 0 ≤ h) (hx : h < A.tip) :
    A.oppFree A.tip = A.f*A.oppAxis A.tip := by
  have ht := e.angular b hh (e.tip_corner hx) 1 (-A.f)
  rw [e.angle_tip hx] at ht
  nlinarith only [ht]

end Chain

end TruthMines.Results.VacuumLens
