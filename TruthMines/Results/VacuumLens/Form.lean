module

public import TruthMines.Results.VacuumLens.ExteriorIdentities
import Mathlib.Tactic.Ring

/-!
# Testing the exterior matrices on arbitrary columns
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Chain
open Test

variable (A : Chain) (h : ℝ) (B : Chain) (P Q : Test) (X : ℝ)

theorem form_symm : A.form h B P Q X = A.form h B Q P X := by
  have he : A.entry h B P Q = A.entry h B Q P := by
    unfold entry
    congr 1
    · ring
    · ring
    · ring
    · funext i; ring
    · funext j; ring
  unfold form
  rw [he]

theorem form_left :
    A.form h B P Q X = P.t*A.form h B clock Q X +
      P.f*A.form h B Test.free Q X + P.a*A.form h B Test.axis Q X := by
  have hn : (∑ i ∈ A.sites, (A.entry h B P Q).near i/(X-i)) =
      P.t*(∑ i ∈ A.sites, (A.entry h B clock Q).near i/(X-i)) +
      P.f*(∑ i ∈ A.sites, (A.entry h B Test.free Q).near i/(X-i)) +
      P.a*(∑ i ∈ A.sites, (A.entry h B Test.axis Q).near i/(X-i)) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [entry,own,clock,Test.free,Test.axis]
    ring
  have hf : (∑ j ∈ B.sites, (A.entry h B P Q).far j/(X-(h-j))) =
      P.t*(∑ j ∈ B.sites, (A.entry h B clock Q).far j/(X-(h-j))) +
      P.f*(∑ j ∈ B.sites, (A.entry h B Test.free Q).far j/(X-(h-j))) +
      P.a*(∑ j ∈ B.sites, (A.entry h B Test.axis Q).far j/(X-(h-j))) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [entry,opp,clock,Test.free,Test.axis]
    ring
  unfold form Entry.eval
  rw [hn,hf]
  simp only [entry,puncture,clock,Test.free,Test.axis]
  ring

theorem form_right :
    A.form h B P Q X = Q.t*A.form h B P clock X +
      Q.f*A.form h B P Test.free X + Q.a*A.form h B P Test.axis X := by
  rw [form_symm, form_left, A.form_symm h B clock P,
    A.form_symm h B Test.free P, A.form_symm h B Test.axis P]

theorem form_basis :
    A.form h B P Q X = P.t*(Q.t*A.form h B clock clock X +
      Q.f*A.form h B clock Test.free X + Q.a*A.form h B clock Test.axis X) +
      P.f*(Q.t*A.form h B clock Test.free X +
      Q.f*A.form h B Test.free Test.free X + Q.a*A.form h B Test.free Test.axis X) +
      P.a*(Q.t*A.form h B clock Test.axis X +
      Q.f*A.form h B Test.free Test.axis X + Q.a*A.form h B Test.axis Test.axis X) := by
  rw [form_left, A.form_right h B clock Q, A.form_right h B Test.free Q,
    A.form_right h B Test.axis Q, A.form_symm h B Test.free clock,
    A.form_symm h B Test.axis clock, A.form_symm h B Test.axis Test.free]

theorem shift_axis (f s : ℝ) :
    A.form h B (angular (-1) (f+s)) (angular (-1) (f+s)) X =
      A.form h B (angular (-1) f) (angular (-1) f) X +
      2*s*A.form h B (angular (-1) f) Test.axis X +
      s^2*A.form h B Test.axis Test.axis X := by
  rw [form_basis, A.form_basis h B (angular (-1) f) (angular (-1) f),
    A.form_basis h B (angular (-1) f) Test.axis]
  simp only [angular,Test.axis]
  ring

end Chain

end TruthMines.Results.VacuumLens
