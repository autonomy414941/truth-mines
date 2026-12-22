/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge.PermutationGauge
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Centered signed block contours and the maximal-comb instance

Any choice of actual based block centers gives the canonical shortest signed
displacements on a periodic lattice. The ranked maximal comb already in Core
provides the single-root instance with no assumed endpoint equation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

variable {L : Fin 4 → ℕ}

/-- The signed integer displacement of the run. -/
def AxisRun.displacement (u : AxisRun) : ℤ :=
  if u.forward then (u.length : ℤ) else -(u.length : ℤ)

def AxisRun.ofInt : ℤ → AxisRun
  | .ofNat n => ⟨true, n⟩
  | .negSucc n => ⟨false, n + 1⟩

@[simp] theorem AxisRun.displacement_ofInt (d : ℤ) : (AxisRun.ofInt d).displacement = d := by
  cases d <;> rfl

@[simp] theorem AxisRun.length_ofInt (d : ℤ) : (AxisRun.ofInt d).length = d.natAbs := by
  cases d <;> rfl

theorem AxisRun.displacement_eq_zero_of_length_eq_zero (u : AxisRun) (h : u.length = 0) :
    u.displacement = 0 := by simp [AxisRun.displacement, h]

theorem runShift_apply (x : Site4D L) (i j : Fin 4) (u : AxisRun) :
    runShift x i u j = if j = i then x j + (u.displacement : ZMod (L j)) else x j := by
  rcases u with ⟨s, n⟩
  cases s <;> simp [runShift, AxisRun.displacement, shiftSiteInt, shiftSiteN_coord]

theorem contourEnd_coord_of_nodup (d : Fin 4 → AxisRun) (x : Site4D L)
    (l : List (Fin 4)) (hl : l.Nodup) (i : Fin 4) :
    contourEnd d x l i = x i + if i ∈ l then ((d i).displacement : ZMod (L i)) else 0 := by
  induction l generalizing x with
  | nil => simp [contourEnd]
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [contourEnd, ih (runShift x a (d a)) hl', runShift_apply]
    by_cases hi : i = a
    · subst a
      simp [ha]
    · simp [hi]

/-- Minimal signed coordinate displacements from the center to a site. -/
def centeredRuns (center x : Site4D L) (i : Fin 4) : AxisRun :=
  AxisRun.ofInt (x i - center i).valMinAbs

theorem centeredRuns_length_le (center x : Site4D L) (i : Fin 4) [NeZero (L i)] :
    (centeredRuns center x i).length ≤ L i / 2 := by
  simpa only [centeredRuns, AxisRun.length_ofInt] using ZMod.natAbs_valMinAbs_le (x i - center i)

theorem contourEnd_centeredRuns (center x : Site4D L) (σ : AxisOrder (centeredRuns center x)) :
    contourEnd (centeredRuns center x) center (contourOrder (centeredRuns center x) σ) = x := by
  funext i
  let d := centeredRuns center x
  change contourEnd d center (contourOrder d σ) i = x i
  rw [contourEnd_coord_of_nodup d center _ (contourOrder_nodup d σ)]
  have hdisp : ((d i).displacement : ZMod (L i)) = x i - center i := by
    simp only [d, centeredRuns, AxisRun.displacement_ofInt, ZMod.coe_valMinAbs]
  by_cases hm : i ∈ contourOrder d σ
  · rw [ite_eq_left hm, hdisp, add_comm, sub_add_cancel]
  · have hz : (d i).length = 0 := by
      by_contra h
      exact hm ((mem_contourOrder d σ i).mpr h)
    rw [AxisRun.displacement_eq_zero_of_length_eq_zero _ hz, Int.cast_zero] at hdisp
    rw [ite_eq_right hm, add_zero]
    exact (sub_eq_zero.mp hdisp.symm).symm

variable [∀ i, NeZero (L i)]

/-- The block data is obtained from actual based centers and the numerical
radius bounds, without assuming the contour endpoint or common chart. -/
noncomputable def BlockContourData.ofCenters {T : Finset (Link4D L)} {ρ ε : ℝ}
    (center : BasedSite T → Site4D L) (hcenter : ∀ x, ¬ (incomingForestLinks T (center x)).Nonempty)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδs : δ ≤ 1/128) (hbudget : (6 : ℝ) * δ ≤ ρ/2) (hε : 0 ≤ ε)
    (harea : ∀ i j : Fin 4, (((L i / 2) * (L j / 2) : ℕ) : ℝ) * ε ≤ δ/2) :
    BlockContourData T ρ ε where
  center := center
  center_root := hcenter
  runs x := centeredRuns (center x) x.val
  reaches x := contourEnd_centeredRuns (center x) x.val (Equiv.refl _)
  rectangleRadius := δ
  radius_nonneg := hδ
  radius_small := hδs
  six_rectangles := hbudget
  rectangle_area x i j := by
    have hn := Nat.mul_le_mul (centeredRuns_length_le (center x) x.val i)
      (centeredRuns_length_le (center x) x.val j)
    have hr : (((centeredRuns (center x) x.val i).length *
        (centeredRuns (center x) x.val j).length : ℕ) : ℝ) ≤
        (((L i / 2) * (L j / 2) : ℕ) : ℝ) := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_right hr hε).trans (harea i j)

/-- A concrete instance using the existing maximal axial comb rooted at the
origin. In particular the data is not restricted to identity endpoint loops. -/
noncomputable def maximalCombContourData {ρ ε : ℝ}
    (δ : ℝ) (hδ : 0 ≤ δ) (hδs : δ ≤ 1/128) (hbudget : (6 : ℝ) * δ ≤ ρ/2) (hε : 0 ≤ ε)
    (harea : ∀ i j : Fin 4, (((L i / 2) * (L j / 2) : ℕ) : ℝ) * ε ≤ δ/2) :
    BlockContourData (maximalAxialCombTree L) ρ ε :=
  BlockContourData.ofCenters (fun _ => 0) (fun _ => by
    rintro ⟨e, he⟩
    have ht := (Finset.mem_filter.mp he).2
    have hr := (isRankedForest_maximalAxialCombTree L).rank_lt e.val e.property
    rw [ht] at hr
    simp [axialSiteRank] at hr) δ hδ hδs hbudget hε harea

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
