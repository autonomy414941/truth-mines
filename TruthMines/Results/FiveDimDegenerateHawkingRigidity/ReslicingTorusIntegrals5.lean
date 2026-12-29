/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.UnadaptedTwistDrift5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CollingCalibration5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- A true normalized Haar box integral for two angular coordinates. -/
def boxAverage (f : ℝ→ℝ→ℝ) : ℝ :=
  ((2*Real.pi)^2)⁻¹ * (∫ a in (0:ℝ)..(2*Real.pi), ∫ b in (0:ℝ)..(2*Real.pi), f a b)

theorem boxAverage_const (c : ℝ) : boxAverage (fun _ _ => c)=c := by
  unfold boxAverage
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem contDiffOn_boxAverage {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {U : Set H} (hU : IsOpen U) {F : (H×ℝ)×ℝ→ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F ((U×ˢ univ)×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => boxAverage (fun a b => F ((x,a),b))) U := by
  let T := 2*Real.pi
  have hT : 0<T := mul_pos (by norm_num) Real.pi_pos
  have hInner : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H×ℝ => ∫ b in (0:ℝ)..T,F (p,b)) (U×ˢ univ) :=
    TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim (hU.prod isOpen_univ) hT.le (ε_s := 1) zero_lt_one
      (hF.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  have hOuter := TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim hU hT.le (ε_s := 1) zero_lt_one
    (hInner.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  exact contDiffOn_const.mul hOuter

/-- Differentiate the actual two-angle average in a physical parameter,
with no regularity assumptions at infinity. -/
theorem fderiv_boxAverage {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {U : Set H} (hU : IsOpen U) {F : (H×ℝ)×ℝ→ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F ((U×ˢ univ)×ˢ univ))
    {x : H} (hx : x∈U) (v : H) :
    fderiv ℝ (fun y => boxAverage (fun a b => F ((y,a),b))) x v =
      boxAverage (fun a b => fderiv ℝ F ((x,a),b) ((v,0),0)) := by
  let T := 2*Real.pi
  have hT : 0<T := mul_pos (by norm_num) Real.pi_pos
  let c := (T^2)⁻¹
  let I := fun p : H×ℝ => ∫ b in (0:ℝ)..T,F (p,b)
  have hInner : ContDiffOn ℝ (⊤ : ℕ∞) I (U×ˢ univ) :=
    TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim (hU.prod isOpen_univ) hT.le (ε_s := 1) zero_lt_one
      (hF.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  let O := fun x : H => ∫ a in (0:ℝ)..T,I (x,a)
  have hOuter : ContDiffOn ℝ (⊤ : ℕ∞) O U :=
    TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim hU hT.le (ε_s := 1) zero_lt_one
      (hInner.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  have hd := (hOuter.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ (fun y => c*O y) x v =
    c*(∫ a in (0:ℝ)..T,∫ b in (0:ℝ)..T,fderiv ℝ F ((x,a),b) ((v,0),0))
  rw [(hd.hasFDerivAt.const_mul c).fderiv]
  simp only [_root_.smul_apply,smul_eq_mul]
  congr 1
  rw [TruthMines.Core.Analysis.fderiv_intervalIntegral_eval hU hT.le (ε_s := 1) zero_lt_one
    (hInner.mono (Set.prod_mono subset_rfl (Set.subset_univ _))) hx v]
  apply intervalIntegral.integral_congr
  intro a _ha
  exact TruthMines.Core.Analysis.fderiv_intervalIntegral_eval (hU.prod isOpen_univ) hT.le (ε_s := 1) zero_lt_one
    (hF.mono (Set.prod_mono subset_rfl (Set.subset_univ _))) ⟨hx,mem_univ a⟩ (v,0)

theorem boxAverage_translate {f : ℝ→ℝ→ℝ}
    (h₁ : ∀ b, Function.Periodic (fun a => f a b) (2*Real.pi))
    (h₂ : ∀ a, Function.Periodic (f a) (2*Real.pi)) (a₀ b₀ : ℝ) :
    boxAverage (fun a b => f (a+a₀) (b+b₀))=boxAverage f := by
  unfold boxAverage
  congr 1
  have hinner (a : ℝ) :
      (∫ b in (0:ℝ)..(2*Real.pi), f (a+a₀) (b+b₀))=
        ∫ b in (0:ℝ)..(2*Real.pi), f (a+a₀) b := by
    rw [intervalIntegral.integral_comp_add_right,zero_add]
    simpa only [add_comm (2*Real.pi) b₀,zero_add] using (h₂ (a+a₀)).intervalIntegral_add_eq b₀ 0
  simp_rw [hinner]
  have hp : Function.Periodic (fun a => ∫ b in (0:ℝ)..(2*Real.pi), f a b) (2*Real.pi) := by
    intro a
    exact intervalIntegral.integral_congr fun b _ => h₁ b a
  let g := fun a : ℝ => ∫ b in (0:ℝ)..(2*Real.pi), f a b
  change (∫ a in (0:ℝ)..(2*Real.pi), g (a+a₀))=∫ a in (0:ℝ)..(2*Real.pi), g a
  rw [intervalIntegral.integral_comp_add_right,zero_add]
  simpa only [add_comm (2*Real.pi) a₀,zero_add] using hp.intervalIntegral_add_eq a₀ 0


end UnadaptedReslicing

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
