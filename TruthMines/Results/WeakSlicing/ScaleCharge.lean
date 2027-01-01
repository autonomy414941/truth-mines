module

public import TruthMines.Results.WeakSlicing.OneScale
public import TruthMines.Results.WeakSlicing.Commutator
public import TruthMines.Results.WeakSlicing.Rate

/-!
# Cost of the individual terms after projected inversion
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual Finset

namespace Slab

variable {d n : ℕ} [NeZero d] (A : Slab d n)
  (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {P : Gauge} (E : Envelope d (2*n+1) P)

def scaleConstant := 64 * rateConstant

lemma scale_ge : 1 ≤ scaleConstant :=
  one_le_mul_of_one_le_of_one_le (by norm_num) rate_ge

def coefficient (P : Gauge) := scaleConstant^P.p * sliced μ ν A.V

def bill (P : Gauge) (i : ℕ) :=
  A.coefficient μ ν P * (P.cost (scale i) / scale i^(2*n+1+1))

omit [NeZero d] in
lemma coefficient_nn (P : Gauge) : 0 ≤ A.coefficient μ ν P :=
  mul_nonneg (pow_nonneg (zero_le_one.trans scale_ge) _) (sliced_nn ..)

private lemma pay (i : ℕ) {f : Test d} (hf : vanishes f 4)
    (hp : 2*n+1+1 ≤ P.p) {L : ℝ} (hL : 0 < L)
    (h : ∀ x y, |f x - f y| ≤ L * dist x y)
    (hl : L * scale i ≤ rateConstant^P.p * P.cost (scale i)) :
    |delta μ ν (A.smooth (scale i) f)| ≤ A.bill μ ν P i := by
  have hi := scale_pos i
  have hg := sliced_nn μ ν A.V
  rw [bill, coefficient, ← mul_div_assoc,le_div_iff₀ (by positivity),pow_succ (scale i)]
  calc
    _ = scale i^(2*n+1) * |delta μ ν (A.smooth (scale i) f)| * scale i := by ring
    _ ≤ 64^(2*n+1+1) * L * sliced μ ν A.V * scale i :=
      mul_le_mul_of_nonneg_right (A.one_scale μ ν i hf hL h) hi.le
    _ = 64^(2*n+1+1) * (L * scale i) * sliced μ ν A.V := by ring
    _ ≤ (64:ℝ)^P.p * (rateConstant^P.p * P.cost (scale i)) * sliced μ ν A.V :=
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ (by norm_num) hp) hl
        (by positivity) (by positivity)) hg
    _ = _ := by rw [scaleConstant,mul_pow]; ring

lemma pay_commutator (hp : 2*n+1+1 ≤ P.p) (N i : ℕ) {k : ℕ}
    (ha : i ≤ k) (hb : k ≤ i+1) {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hw : s ≤ width k) :
    |delta μ ν (A.smooth (scale (i+1)) (A.commutator E N k s))| ≤
      A.bill μ ν P (i+1) :=
  A.pay μ ν _ (A.commutator_vanishes E N k hs hu) hp (rate_pos ..)
    (A.convolver.commutator_lip E N k hs hw) (rate_bound P ha hb)

lemma pay_centered (hp : 2*n+1+1 ≤ P.p) (N i : ℕ) :
    delta μ ν (A.smooth (scale (i+1)) (A.centered E N i)) ≤
      2 * A.bill μ ν P (i+1) := by
  have a := A.pay_commutator μ ν E hp N i le_rfl (by omega) (scale_pos i)
    (scale_unit _) (by unfold width; linarith [scale_pos i])
  have b := A.pay_commutator μ ν E hp N i (by omega : i ≤ i+1) le_rfl (scale_pos (i+2))
    (scale_unit _) (by rw [width_succ]; exact scale_anti (by omega))
  rw [centered,Convolver.centered,map_sub,map_sub]
  linarith [(abs_le.mp a).2,(abs_le.mp b).1]

lemma pay_base (hp : 2*n+1+1 ≤ P.p) :
    delta μ ν (A.smooth (scale 1) (A.smooth (scale 0) E.mid)) ≤ A.bill μ ν P 1 := by
  have he : vanishes (A.smooth (scale 0) E.mid) 4 := by
    have h := A.smooth_vanishes (scale_pos 0) E.mid_vanishes
    norm_num [scale] at h ⊢
    exact h
  refine (le_abs_self _).trans (A.pay μ ν _ he hp (P.slope_pos (by norm_num)) ?_
    (coarse_bound P))
  intro x y
  rw [smooth_apply,smooth_apply]
  apply A.average_lip (by fun_prop) (by fun_prop)
  intro a
  simpa only [dist_add_right] using mid_global E (x+jump a) (y+jump a)

end Slab

end TruthMines.WeakSlicing
