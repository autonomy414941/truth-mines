module

public import TruthMines.Results.VacuumLens.EndADM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second time moment from the meromorphic inverse identity
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology Test
namespace Exterior
variable {e : Exterior} {j k : ℝ}

private theorem opposite_limit {A B : Chain} {h : ℝ} {P Q : Test}
    (hs : (B.entry h A P Q).slope = 0) (hb : (B.entry h A P Q).base = 0)
    {v : ℝ} (hc : (B.entry h A P Q).first B.sites A.sites = v) :
    Tendsto (fun X => X * B.form h A P Q (h-X)) atTop (𝓝 (-v)) := by
  let u := B.entry h A P Q
  have ht := (u.flip h).zero_leading A.sites B.sites h
    (by simp [Entry.flip,u,hs]) (by simp [Entry.flip,u,hs,hb])
  rw [u.flip_first B.sites A.sites h,show u.first B.sites A.sites = v from hc] at ht
  exact ht.congr' (Eventually.of_forall fun X => by rw [u.eval_flip]; rfl)

private theorem opposite_time (p : e.Spectral j k) :
    Tendsto (fun X => X*(e.B.form e.h e.A clock clock (e.h-X)-1)) atTop (𝓝 1) ∧
    Tendsto (fun X => X*(X*(e.B.form e.h e.A clock clock (e.h-X)-1)-1))
      atTop (𝓝 (e.B.energy+e.h)) := by
  let u := e.B.entry e.h e.A clock clock
  have hs : (u.flip e.h).slope = 0 := by simp [u,Entry.flip,Chain.entry,clock]
  have hb : (u.flip e.h).base = 1 := by simp [u,Entry.flip,Chain.entry,clock]
  have hf : (u.flip e.h).first e.A.sites e.B.sites = 1 := by
    rw [u.flip_first,show u.first _ _ = -1 from p.right.first_time,neg_neg]
  have hd : (u.flip e.h).second e.A.sites e.B.sites e.h = e.B.energy+e.h := by
    rw [u.flip_second,show u.first _ _ = -1 from p.right.first_time]
    unfold u
    rw [Chain.second_mass]
    ring
  have hl := (u.flip e.h).leading e.A.sites e.B.sites e.h hs
  have hn := (u.flip e.h).next e.A.sites e.B.sites e.h hs
  simp only [u.eval_flip,hb,hf,hd] at hl hn
  exact ⟨hl,hn⟩

theorem Spectral.time_product (p : e.Spectral j k) :
    e.h + e.A.energy + e.B.energy = 1 := by
  have h₁ := (e.A.entry e.h e.B clock clock).next e.A.sites e.B.sites e.h
    (by simp [Chain.entry,clock])
  rw [Chain.second_mass,p.left.first_time,show (e.A.entry e.h e.B clock clock).base=1
    by simp [Chain.entry,clock]] at h₁
  have h₂ := opposite_time p
  have h₃ := opposite_limit (by simp [Chain.entry,clock]) (by simp [Chain.entry,clock,axis])
    p.right.mixed.1
  have h₄ := opposite_limit (by simp [Chain.entry,clock]) (by simp [Chain.entry,clock,free])
    p.right.first_free
  have h₅ := (e.A.entry e.h e.B clock axis).zero_leading e.A.sites e.B.sites e.h
    (by simp [Chain.entry,clock]) (by simp [Chain.entry,clock,axis])
  rw [p.left.mixed.1] at h₅
  have h₆ := ((((h₁.add h₂.2).add (p.left.mass.mul h₂.1)).sub
    (p.left.spin_free.mul h₃)).add (h₅.mul h₄))
  have h₇ : Tendsto (fun _ : ℝ => (0:ℝ)) atTop
      (𝓝 (e.A.energy+(e.B.energy+e.h)+(-1)*1-j*(-0)+0*(-k))) := by
    refine h₆.congr' ?_
    filter_upwards [p.time_inverse] with X hx
    unfold Chain.form at hx ⊢
    linear_combination X^2*hx
  linarith only [tendsto_nhds_unique h₇ tendsto_const_nhds]

theorem Spectral.matched_spin (p : e.Spectral j k) :
    e.B.spin = e.B.jump*e.B.oppFree e.h - ∑ i ∈ e.A.sites, e.A.time i*e.A.free i := by
  linarith only [p.right.spin,p.left.other_spin p.right]

end Exterior

end TruthMines.Results.VacuumLens
