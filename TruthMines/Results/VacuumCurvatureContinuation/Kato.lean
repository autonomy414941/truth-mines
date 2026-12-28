module

public import TruthMines.Results.VacuumCurvatureContinuation.Baseline
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Kato estimate using the time-parallel frame -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

def speed (g : Tensor) (E : Tetrad) (p v : V) :=
  Real.sqrt (lengthSq g E p (fun i => v i))

def connection (g : Tensor) (E : Tetrad) := Average.magnitude (gauge g E)

def kato (Λ : ℝ) (j : ℕ) := scale Λ * (1 + 2 * (j+4:ℝ) * loss Λ)

theorem kato_pos {Λ : ℝ} (h : 0 < Λ) (j : ℕ) : 0 < kato Λ j := by
  have := scale_pos h
  have := loss_pos h
  unfold kato
  positivity

theorem connection_nn (g : Tensor) (E : Tetrad) (p : V) : 0 ≤ connection g E p :=
  norm_nonneg (gauge g E p)

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem speed_le (h : Data g E R Λ) (hp : p ∈ cone R) (v : V) :
    speed g E p v ≤ scale Λ * ‖v‖ := by
  have hl := h.positive
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (scale_pos hl).le (norm_nonneg _),?_⟩
  refine (h.upper p hp (fun i => v i)).trans ?_
  rw [mul_pow,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold scale
  nlinarith [sq_nonneg (12*Λ^5 + 1/2)]

theorem directional (f : V → ℝ) (p v : V) :
    fderiv ℝ f p v = ∑ i, v i * pderivE4 i f p := by
  conv_lhs => rw [← decompose v,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul];rfl

theorem kato_raw (h : Data g E R Λ) (hp : p ∈ cone R) (j : ℕ) (v : V) :
    |fderiv ℝ (square g E j) p v| ≤
    2 * speed g E p v * amplitude g E (j+1) p * amplitude g E j p +
    4 * (j+4:ℝ) * speed g E p v * unitObserverDeformationNorm4 g (ref E) p *
      amplitude g E j p ^ 2 := by
  rw [directional,← Nat.cast_ofNat (R := ℝ) (n := 4),← Nat.cast_add]
  exact directional_pderiv_genObserverNormSq4_le h.reg.domain
    (fun i k => (h.reg.smooth i k).of_le (by simp)) h.reg.vacuum.lorentzian
    (u := ref E) (A := iteratedCovRiemannGen4 g j) (h.sub hp)
    (at_index (h.reference hp).smooth) (h.unit hp)
    (h.reg.diff_jet (h.sub hp) j) (fun i => v i)

theorem kato_estimate (h : Data g E R Λ) (hp : p ∈ cone R) (j : ℕ) (v : V) :
    |fderiv ℝ (square g E j) p v| ≤ 2 * amplitude g E j p *
      (kato Λ j * ‖v‖ * (amplitude g E (j+1) p + connection g E p * amplitude g E j p)) := by
  have ha := amp_nn g E j p
  have hb := amp_nn g E (j+1) p
  have hc := connection_nn g E p
  have hs : 0 ≤ speed g E p v := Real.sqrt_nonneg _
  have hv := speed_le h hp v
  have hk := scale_pos h.positive
  have hl := loss_pos h.positive
  have hd : unitObserverDeformationNorm4 g (ref E) p ≤ loss Λ * connection g E p :=
    (h.reference hp).deform h hp
  have h1 := mul_le_mul_of_nonneg_right hv (show 0 ≤ amplitude g E (j+1) p * amplitude g E j p
    by positivity)
  have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ (j+4:ℝ) * speed g E p v * amplitude g E j p^2
    by positivity)
  have h3 := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ (j+4:ℝ)*loss Λ*connection g E p*amplitude g E j p^2 by positivity)
  refine (kato_raw h hp j v).trans ?_
  unfold kato
  linarith only [h1,h2,h3,show 0 ≤ (j+4:ℝ)*loss Λ*scale Λ*‖v‖*amplitude g E (j+1) p*amplitude g E j p
    by positivity,show 0 ≤ scale Λ*‖v‖*connection g E p*amplitude g E j p^2 by positivity]

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
