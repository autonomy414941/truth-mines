module

public import TruthMines.Results.VacuumApparentHorizonPenrose.GraphBounds

/-!
# Smooth dependence on weighted powers of the slope

Each occurrence of v in the scalar equation carries a factor 1-u². This allows a
regularity gain even if the unweighted v has one fewer known derivative at a pole.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


namespace Pole

def weight (u : ℝ) : ℝ := 1 - u ^ 2
def weighted (v : ℝ → ℝ) (k : ℕ) (u : ℝ) : ℝ := weight u * v u ^ k

lemma tilt_regular (hc : AxisymmetricCoreBounds) {ρ u v : ℝ}
    (hr : ρ ∈ graphBand) (hu : u ∈ Icc (-9 / 8 : ℝ) (9 / 8)) (hv : v ∈ slopeBand) :
    0 < 1 + axTilt ρ u v := by
  have hcore : ρ ∈ Icc (-3 : ℝ) (7 / 2) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hmin := (hc.core_box ρ hcore).1
  have hr0 := (ax_admissible hc).pos ρ
  have hw : -(1 : ℝ) ≤ 1 - u ^ 2 := by nlinarith [hu.1,hu.2]
  have hv2 : v ^ 2 ≤ (1 / 250 : ℝ) ^ 2 := by
    have h0 : -(1 / 250 : ℝ) ≤ v := by simpa [neg_div] using hv.1
    nlinarith [hv.2]
  unfold axTilt
  rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ (sq_pos_of_pos hr0)]
  nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg v),
    pow_le_pow_left₀ (by norm_num) hmin 2]

lemma graph_weighted_eq (ρ u v : ℝ) :
    axGraphRhs ρ u v =
    let z := weight u * v ^ 2 / axR ρ ^ 2
    let s0 := axS ρ * axD ρ
    let c0 := (axQ0 ρ + s0) / 2
    let d0 := (axQ0 ρ - s0) / 2
    let c2 := (axD ρ - s0) / 2
    let t := (z * (axA0 (axD ρ) (axQ0 ρ) (axB ρ) (axS ρ) +
      axA2 (axB ρ) (axS ρ) * axD ρ * u ^ 2) -
      2 * u * (weight u * v ^ 1) * axB ρ * axD ρ / axR ρ + (c0 + c2 * u ^ 2)) / (1 + z) +
      (d0 + (c0 + c2 - d0) * u ^ 2)
    (2 + 3 * z) * axRp ρ * axR ρ + u * (weight u * v ^ 3) / axR ρ ^ 2 +
      axR ρ ^ 2 * Real.sqrt (1 + z) ^ 3 * t := by
  have ha : u * v * axTilt ρ u v = u * (weight u * v ^ 3) / axR ρ ^ 2 := by
    unfold axTilt weight
    ring
  have hb : 2 * (1 - u ^ 2) * u * v = 2 * u * (weight u * v ^ 1) := by
    unfold weight
    ring
  unfold axGraphRhs axGraphTrace
  dsimp only
  rw [ha, hb]
  rfl

theorem graph_smooth_of_weighted {n : ℕ} {f v : ℝ → ℝ} {x : ℝ}
    (hc : AxisymmetricCoreBounds) (hf : ContDiffAt ℝ n f x)
    (hw : ∀ i ∈ ({1,2,3} : Set ℕ), ContDiffAt ℝ n (weighted v i) x)
    (ht : 0 < 1 + axTilt (f x) x (v x)) :
    ContDiffAt ℝ n (fun u => axGraphRhs (f u) u (v u)) x := by
  have hn : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hr : ContDiffAt ℝ n (fun u => axR (f u)) x :=
    (contDiff_axR.of_le hn).comp_contDiffAt x hf
  have hp : ContDiffAt ℝ n (fun u => axRp (f u)) x :=
    (contDiff_axRp.of_le hn).comp_contDiffAt x hf
  have hd : ContDiffAt ℝ n (fun u => axD (f u)) x :=
    (contDiff_axD.of_le hn).comp_contDiffAt x hf
  have hq : ContDiffAt ℝ n (fun u => axQ0 (f u)) x :=
    (contDiff_axQ0.of_le hn).comp_contDiffAt x hf
  have hb : ContDiffAt ℝ n (fun u => axB (f u)) x :=
    (contDiff_axB.of_le hn).comp_contDiffAt x hf
  have hs : ContDiffAt ℝ n (fun u => axS (f u)) x :=
    (contDiff_axS.of_le hn).comp_contDiffAt x hf
  have hr0 : axR (f x) ≠ 0 := (ax_admissible hc).ne_zero _
  have hr2 : axR (f x) ^ 2 ≠ 0 := pow_ne_zero _ hr0
  have hw1 := hw 1 (by simp)
  have hw2 := hw 2 (by simp)
  have hw3 := hw 3 (by simp)
  let z := fun u => weighted v 2 u / axR (f u) ^ 2
  have hz : ContDiffAt ℝ n z x := hw2.div (hr.pow 2) hr2
  have hz0 : 1 + z x ≠ 0 := ht.ne'
  have ha2 : ContDiffAt ℝ n (fun u => axA2 (axB (f u)) (axS (f u))) x := by
    unfold axA2; fun_prop
  have ha0 : ContDiffAt ℝ n
      (fun u => axA0 (axD (f u)) (axQ0 (f u)) (axB (f u)) (axS (f u))) x := by
    unfold axA0; fun_prop
  have htr : ContDiffAt ℝ n (fun u =>
      let s0 := axS (f u) * axD (f u)
      let c0 := (axQ0 (f u) + s0) / 2
      let d0 := (axQ0 (f u) - s0) / 2
      let c2 := (axD (f u) - s0) / 2
      (z u * (axA0 (axD (f u)) (axQ0 (f u)) (axB (f u)) (axS (f u)) +
        axA2 (axB (f u)) (axS (f u)) * axD (f u) * u ^ 2) -
        2 * u * weighted v 1 u * axB (f u) * axD (f u) / axR (f u) +
        (c0 + c2 * u ^ 2)) / (1 + z u) + (d0 + (c0 + c2 - d0) * u ^ 2)) x := by
    dsimp only
    fun_prop (disch := assumption)
  have hsqrt : ContDiffAt ℝ n (fun u => Real.sqrt (1 + z u)) x :=
    (contDiffAt_const.add hz).sqrt hz0
  simp_rw [graph_weighted_eq]
  apply ContDiffAt.add
  · exact (((contDiffAt_const.add (contDiffAt_const.mul hz)).mul hp).mul hr).add
      ((contDiffAt_id.mul hw3).div (hr.pow 2) hr2)
  · exact ((hr.pow 2).mul (hsqrt.pow 3)).mul htr

end Pole

end TruthMines.VacuumApparentHorizonPenrose
