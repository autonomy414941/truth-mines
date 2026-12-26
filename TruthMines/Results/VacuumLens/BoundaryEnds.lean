module

public import TruthMines.Results.VacuumLens.Pair
public import TruthMines.Results.VacuumLens.EntryAtPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outer residues from finite metric values and the two matrix limits
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology Test

theorem gap_zero (i : ℝ) : Tendsto (fun X => X-i) (𝓝[≠] i) (𝓝 0) := by
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := ({i}ᶜ : Set ℝ)) ((tendsto_id (x := 𝓝 i)).sub_const i))

namespace Chain

variable {A B : Chain} {h j k j' k' : ℝ}

theorem Boundary.separated (b : B.Boundary h A j' k')
    (hh : 0 ≤ h) {i : ℝ} (hi : h < i) : ∀ t ∈ B.sites, i ≠ h-t := by
  intro t ht
  linarith only [hi,(b.bounds t ht).1,hh]

private theorem Boundary.row (a : A.Boundary h B j k) (b : B.Boundary h A j' k')
    (hh : 0 ≤ h) (ht : h < A.tip) {P : Test} {c : ℝ}
    (hp : Tendsto (A.form h B P P) (𝓝[≠] A.tip) (𝓝 c)) :
    A.own P A.tip = 0 := by
  have hl := (A.entry h B P P).near_residue a.tip_mem (b.separated hh ht) (corner_away hh ht)
  have hz := tendsto_nhds_unique hl ((gap_zero A.tip).mul hp)
  simpa [entry] using hz

theorem Boundary.endConditions (a : A.Boundary h B j k) (b : B.Boundary h A j' k')
    (hh : 0 ≤ h)
    (hi : ∀ i ∈ A.corners h, ∀ u v : ℝ, ∀ᶠ X in 𝓝[≠] i,
      A.form h B (angular u v) (angular u v) X =
        -B.form h A clock clock (h-X) * B.form h A (angular u v) (angular u v) (h-X) +
          B.form h A clock (angular u v) (h-X)^2) :
    A.EndConditions h B j k := by
  refine ⟨a.pole,a.tip_mem,a.horizon_mem,a.bounds,a.positive,a.lapse,hi,?_,
    fun ht => a.row b hh ht (a.time ht),fun ht => a.row b hh ht (a.angle ht),
    a.mass,a.spin_free,a.spin_axis,a.axis⟩
  intro ht
  have hl := (A.entry h B Test.axis Test.axis).near_residue
    a.tip_mem (b.separated hh ht) (corner_away hh ht)
  simpa [entry,own,Test.axis,sq] using tendsto_nhds_unique hl (a.period ht)

theorem regular_row {x : ℝ} {P Q : Test} (hp : A.own P x=0)
    (hx : ∀ i ∈ B.sites, x ≠ h-i) (hd : x*(x-h) ≠ 0) :
    DifferentiableAt ℝ (A.form h B P Q) x := by
  refine ((A.entry h B P Q).derivative (s := A.sites) hd ?_ ?_).differentiableAt
  · intro i _ hi; simp [entry,← hi,hp]
  · intro i hi he; exact (hx i hi he).elim

end Chain

namespace Exterior

variable {e : Exterior} {j k : ℝ}

theorem Source.ends (p : e.Source j k) : e.Ends j k := by
  refine ⟨p.length, p.left.endConditions p.right p.length ?_,
    p.right.endConditions p.left p.length ?_,p.orientation,?_⟩
  · intro i _ a b
    filter_upwards [p.near_left i] with X hx
    exact hx.left a b
  · intro i _ a b
    filter_upwards [p.near_right i] with Y hy
    simpa only [sub_sub_cancel] using hy.right a b
  · filter_upwards [p.high] with X hx
    exact hx.time

end Exterior

end TruthMines.Results.VacuumLens
