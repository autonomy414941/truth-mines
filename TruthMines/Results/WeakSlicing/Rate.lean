module

public import TruthMines.Results.WeakSlicing.Statement
public import TruthMines.Results.WeakSlicing.Oscillation

/-!
# The cost at one scale pays for its Lipschitz bound
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos scale_step scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual EvenSlicing.Slice

variable {d m : ℕ} {P : Gauge} (E : Envelope d m P)

lemma grow_factor {a : ℝ} (ha : 1 ≤ a) (P : Gauge) : a ≤ a^P.p := by
  simpa only [pow_one] using pow_le_pow_right₀ ha P.hp

lemma mid_abs (x : Space d) : |E.mid x| ≤ P.cost 12 := by
  have a := E.le_L x none
  have b := E.U_le x none
  have h := E.gap_nn x
  have he : Envelope.fee m x none P ≤ P.cost 12 := by
    apply P.mono (mul_nonneg (by norm_num) (Envelope.radius_nonneg x none))
    simp only [Envelope.radius]
    linarith [max_le (by norm_num : (0:ℝ) ≤ 3) (by linarith [norm_nonneg x] : 3 - ‖x‖ ≤ 3)]
  simp only [Envelope.upper,Envelope.lower,Envelope.left,Envelope.right] at a b
  unfold Envelope.gap at h
  change |(E.U x + E.L x)/2| ≤ _
  rw [abs_le]
  constructor <;> linarith

lemma mid_global (x y : Space d) :
    |E.mid x - E.mid y| ≤ P.slope 12 * dist x y := by
  rcases le_total (dist x y) 12 with h|h
  · exact (E.drift (by norm_num) (by norm_num; exact E.gap_ub x) h).2
  calc
    _ ≤ P.cost 12 + P.cost 12 := (abs_sub ..).trans (add_le_add (mid_abs E x) (mid_abs E y))
    _ = 2 * P.cost 12 := by ring
    _ ≤ 272^P.p * P.cost 12 :=
      mul_le_mul_of_nonneg_right ((show (2:ℝ) ≤ 272 by norm_num).trans
        (grow_factor (by norm_num) P)) (P.nonneg (by norm_num))
    _ = P.slope 12 * 12 := (P.normalize (by norm_num)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h (P.slope_pos (by norm_num)).le

lemma inflation_ge : 1 ≤ inflation := by unfold inflation; norm_num

lemma rate_ge : 1 ≤ rateConstant := by unfold rateConstant surcharge inflation; norm_num

lemma compare_slope (P : Gauge) {r R : ℝ} (hr : 0 < r) (ha : r ≤ R)
    (hb : R ≤ inflation * r) : P.slope R * r ≤ surcharge^P.p * P.cost r := by
  have hR := hr.trans_le ha
  have hc := (P.mono hR.le hb).trans (P.growth hr inflation_ge)
  rw [surcharge,mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left ha (P.slope_pos hR).le).trans
    ((P.normalize hR).trans_le (mul_le_mul_of_nonneg_left hc (by positivity)))

lemma rate_bound (P : Gauge) {i k : ℕ} (a : i ≤ k) (b : k ≤ i+1) :
    rate P k * scale (i+1) ≤ rateConstant^P.p * P.cost (scale (i+1)) := by
  have hi := scale_pos (i+1)
  have he : slope P k * scale (i+1) ≤ surcharge^P.p * P.cost (scale (i+1)) := by
    unfold slope width
    apply compare_slope P hi
    · linarith [scale_anti b]
    · unfold inflation
      linarith [scale_anti a,scale_step i]
  have hc : (272:ℝ)^P.p + 2 ≤ 816^P.p := by
    rw [show (816:ℝ) = 3*272 by norm_num,mul_pow]
    have h := mul_le_mul_of_nonneg_right (grow_factor (by norm_num : (1:ℝ) ≤ 3) P)
      (by positivity : 0 ≤ (272:ℝ)^P.p)
    linarith [one_le_pow₀ (n := P.p) (by norm_num : (1:ℝ) ≤ 272)]
  rw [rate,rateConstant,mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul hc he (mul_nonneg (slope_pos ..).le hi.le) (by positivity)

lemma coarse_bound (P : Gauge) :
    P.slope 12 * scale 1 ≤ rateConstant^P.p * P.cost (scale 1) := by
  have h : 0 < scale 1 := scale_pos _
  refine (compare_slope P h (by linarith [scale_unit 1]) ?_).trans ?_
  · norm_num [scale,inflation]
  apply mul_le_mul_of_nonneg_right _ (P.pos h).le
  apply pow_le_pow_left₀ <;> norm_num [rateConstant,surcharge,inflation]

end TruthMines.WeakSlicing
