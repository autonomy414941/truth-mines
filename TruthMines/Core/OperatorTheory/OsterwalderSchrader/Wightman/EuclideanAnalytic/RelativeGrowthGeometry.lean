module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalDensity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealRelativePacket
open scoped BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

private theorem increment_norm_le {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap) (i : Fin k) :
    ‖relativeIncrement t x i‖ ≤ |t i|+‖x i‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have h : ‖relativeIncrement t x i‖^2 = (t i)^2+‖x i‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
    simp [relativeIncrement,Real.norm_eq_abs,sq_abs]
  rw [h]
  rw [← sq_abs (t i)]
  nlinarith only [mul_nonneg (abs_nonneg (t i)) (norm_nonneg (x i))]

private theorem spaceTimeRadius {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap)
    (ht : ∀ i, 0 ≤ t i) (j : Fin (k+1)) :
    ‖positiveAbsoluteLift k (relativeIncrement t x) j‖ ≤ (∑ i, t i)+(k:ℝ)*‖x‖ := by
  change ‖Fin.partialSum (relativeIncrement t x) j‖ ≤ _
  rw [Fin.partialSum,List.sum_take_ofFn]
  apply (norm_sum_le _ _).trans
  have h1 : ∀ i : Fin k, ‖relativeIncrement t x i‖ ≤ t i + ‖x‖ := fun i => by
    have hi := increment_norm_le t x i
    rw [abs_of_nonneg (ht i)] at hi
    exact hi.trans (add_le_add (le_refl (t i)) (norm_le_pi_norm x i))
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (t i+‖x‖) :=
      Finset.sum_le_sum (fun i _ => h1 i)
    _ ≤ ∑ i : Fin k, (t i+‖x‖) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => add_nonneg (ht i) (norm_nonneg x))
    _ = _ := by simp [Finset.sum_add_distrib,nsmul_eq_mul]

def gapFloor {k : ℕ} (t : Fin k → ℝ) : ℝ := (1+∑ i, (t i)⁻¹)⁻¹

private theorem floor_le_gap {k : ℕ} (t : Fin k → ℝ) (ht : ∀ i,0<t i) (i : Fin k) :
    gapFloor t ≤ t i := by
  have h0 : 0 ≤ ∑ j, (t j)⁻¹ := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (ht j).le
  have h1 : (t i)⁻¹ ≤ ∑ j, (t j)⁻¹ :=
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (ht j).le) (Finset.mem_univ i)
  rw [gapFloor,← one_div]
  apply (div_le_iff₀ (by positivity)).2
  have hm := mul_le_mul_of_nonneg_left (h1.trans (by linarith : (∑ j, (t j)⁻¹) ≤ 1+∑ j, (t j)⁻¹)) (ht i).le
  simpa only [mul_inv_cancel₀ (ht i).ne'] using hm

/-- Actual chronological slots anchored at zero meet the calibrated
absolute real-density geometry with precisely the cumulative physical
radius and the harmonic inverse-gap scale used by equation (4.5). -/
theorem relative_actual_packet_geometry {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap)
    (ht : ∀ i, 0 < t i) :
    let R := (∑ i,t i) + (k:ℝ)*‖x‖
    let X : Tuples (k+1) := positiveAbsoluteLift k (relativeIncrement t x)
    let τ := gapFloor t
    0 < τ ∧ τ ≤ 1 ∧ 0 ≤ R ∧ (∀ i, ‖X i‖ ≤ R) ∧
    (∀ i j : Fin (k+1), i<j → τ ≤ X j 0-X i 0) ∧
    (1+R)/τ ≤ (k+1)*((1+‖x‖)*(1+∑ i,t i)*(1+∑ i,(t i)⁻¹)) := by
  dsimp only
  have hT : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => (ht i).le
  have hI : 0 ≤ ∑ i, (t i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (ht i).le
  have hI' : 0 < 1+∑ i, (t i)⁻¹ := by positivity
  refine ⟨inv_pos.mpr hI',inv_le_one_of_one_le₀ (by linarith),by positivity,
    spaceTimeRadius t x (fun i => (ht i).le),?_,?_⟩
  · intro i j hij
    let p : Fin k := ⟨i.val,by omega⟩
    have hp : p.castSucc = i := Fin.ext rfl
    have hpm : p.succ ≤ j := by
      change i.val + 1 ≤ j.val
      exact hij
    have hpositive : ∀ i, 0 < relativeIncrement t x i 0 := by
      intro i; simpa [relativeIncrement] using ht i
    have hs := (positiveAbsoluteLift_strict _ hpositive).monotone hpm
    have hD := congrArg (fun y : Euclidean4 => y 0) (positiveAbsoluteLift_succ (relativeIncrement t x) p)
    change positiveAbsoluteLift k (relativeIncrement t x) p.succ 0-positiveAbsoluteLift k (relativeIncrement t x) p.castSucc 0 = relativeIncrement t x p 0 at hD
    simp [relativeIncrement] at hD
    rw [hp] at hD
    linarith [floor_le_gap t ht p]
  · rw [gapFloor,div_inv_eq_mul]
    have h1 : 1+(∑ i,t i)+(k:ℝ)*‖x‖ ≤
        ((k:ℝ)+1)*(1+‖x‖)*(1+∑ i,t i) := by
      have hS := norm_nonneg x
      nlinarith [mul_nonneg hT hS,mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) hT,
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) hT) hS]
    simpa only [← mul_assoc,Nat.cast_add,Nat.cast_one,add_assoc] using
      mul_le_mul_of_nonneg_right h1 hI'.le

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealRelativePacket
