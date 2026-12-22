module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # Uniform strong holomorphy implies bounded-operator holomorphy

Two applications of the disk Schwarz lemma bound the vector Taylor remainder
uniformly on the unit ball of inputs. Strong differentiability alone is not
used as an operator-norm differentiability criterion.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open Set Metric Filter Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem dslope_bound {u : ℂ → F} {z : ℂ} {r C : ℝ} (hr : 0 < r)
    (hu : DifferentiableOn ℂ u (ball z r)) (hb : ∀ w ∈ ball z r, ‖u w‖ ≤ C)
    {w : ℂ} (hw : w ∈ ball z r) : ‖dslope u z w‖ ≤ 2*C/r := by
  apply Complex.norm_dslope_le_div_of_mapsTo_ball hu _ hw
  intro t ht
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hb t ht,hb z (mem_ball_self hr)])

private theorem vector_remainder {u : ℂ → F} {z : ℂ} {r C : ℝ} (hr : 0 < r)
    (hu : DifferentiableOn ℂ u (ball z r)) (hb : ∀ w ∈ ball z r, ‖u w‖ ≤ C)
    {w : ℂ} (hw : w ∈ ball z r) :
    ‖u w-u z-(w-z) • deriv u z‖ ≤ (4/r^2)*‖w-z‖^2*C := by
  let p := dslope u z
  have hp : DifferentiableOn ℂ p (ball z r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr hu
  have hb' (a) (ha : a ∈ ball z r) : ‖p a‖ ≤ 2*C/r := dslope_bound hr hu hb ha
  have hm : MapsTo p (ball z r) (closedBall (p z) (2*(2*C/r))) := by
    intro a ha
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb' a ha, hb' z (mem_ball_self hr)])
  have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball hp hm hw
  simp only [dist_eq_norm] at hdist
  calc
    _ = ‖(w-z) • (p w-p z)‖ := by simp only [p,smul_sub,sub_smul_dslope,dslope_same]
    _ = ‖w-z‖*‖p w-p z‖ := norm_smul _ _
    _ ≤ ‖w-z‖*((2*(2*C/r))/r*‖w-z‖) := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
    _ = _ := by ring

private def derivLinear (B : ℂ → E →L[ℂ] F) (z : ℂ)
    (h : ∀ x, DifferentiableAt ℂ (fun w => B w x) z) : E →ₗ[ℂ] F where
  toFun x := deriv (fun w => B w x) z
  map_add' x y := by
    simp only [map_add]
    exact deriv_add (h x) (h y)
  map_smul' c x := by
    simp only [map_smul]
    exact deriv_fun_const_smul c (h x)

/-- A uniformly contractive operator family on an open complex domain is
holomorphic in operator norm if every vector trajectory is holomorphic there. -/
theorem operator_holomorphic_of_strong {U : Set ℂ} (hU : IsOpen U)
    (B : ℂ → E →L[ℂ] F) (hB : ∀ w ∈ U, ‖B w‖ ≤ 1)
    (hv : ∀ x : E, DifferentiableOn ℂ (fun w => B w x) U) :
    DifferentiableOn ℂ B U := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU z hz
  have ha (x : E) := (hv x).differentiableAt (hU.mem_nhds hz)
  have hd (x : E) := (hv x).mono hball
  have hb (x : E) (a : ℂ) (ha : a ∈ ball z r) : ‖B a x‖ ≤ ‖x‖ :=
    ((B a).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hB a (hball ha)))
  have hbound (x : E) : ‖deriv (fun w => B w x) z‖ ≤ (2/r)*‖x‖ := by
    have q := dslope_bound hr (hd x) (hb x) (mem_ball_self hr)
    simpa only [dslope_same,div_mul_eq_mul_div] using q
  let A := (derivLinear B z ha).mkContinuous (2/r) hbound
  have hdA : HasDerivAt B A z := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine (IsBigO.of_bound (4/r^2) ?_).trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))
    filter_upwards [ball_mem_nhds (0:ℂ) hr] with h hh
    have hm : z+h ∈ ball z r := by simpa [mem_ball,dist_eq_norm] using hh
    rw [norm_pow]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have hp := vector_remainder hr (hd x) (hb x) hm
    change ‖B (z+h) x - B z x - h • deriv (fun w => B w x) z‖ ≤ _
    simpa only [add_sub_cancel_left] using hp
  exact hdA.differentiableAt

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
