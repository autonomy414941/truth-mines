module

public import TruthMines.Results.VacuumCurvatureContinuation.Differentiation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Cartan homotopy with a moving base point -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Average

variable {X Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev Form (X Z : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] := X → X →L[ℝ] Z

def curl (A : Form X Z) (p v w : X) :=
  fderiv ℝ A p v w - fderiv ℝ A p w v

def path (L : X →L[ℝ] X) (s : ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X + s • (L - ContinuousLinearMap.id ℝ X)

theorem path_apply (L : X →L[ℝ] X) (s : ℝ) (x : X) :
    path L s x = x + s • (L x - x) := rfl

def part (L : X →L[ℝ] X) (A : Form X Z) (p : X) (s : ℝ) :=
  A (path L s p) (p - L p)

variable {A : Form X Z}

theorem diff_part (h : ContDiff ℝ 1 A) (L : X →L[ℝ] X) (p v : X) (s : ℝ) :
    fderiv ℝ (fun x => part L A x s) p v =
      fderiv ℝ A (path L s p) (path L s v) (p - L p) +
        A (path L s p) (v - L v) := by
  have hs := (((h.differentiable one_ne_zero) (path L s p)).hasFDerivAt.comp p
    (path L s).hasFDerivAt).clm_apply
    ((ContinuousLinearMap.id ℝ X - L).hasFDerivAt (x := p))
  exact (congrArg (fun f : X →L[ℝ] Z => f v) hs.fderiv).trans (add_comm _ _)

theorem diff_s (h : ContDiff ℝ 1 A) (L : X →L[ℝ] X) (p v : X) (s : ℝ) :
    HasDerivAt (fun t => A (path L t p) (path L t v))
      (curl A (path L s p) (path L s v) (p - L p) -
        fderiv ℝ (fun x => part L A x s) p v) s := by
  have hl (w : X) : HasDerivAt (fun t => path L t w) (L w - w) s := by
    simpa only [path_apply,one_smul] using
      ((hasDerivAt_id' s).smul_const (L w - w)).const_add w
  have hr := (((h.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
    (hl p)).clm_apply (hl v)
  apply hr.congr_deriv
  rw [curl,diff_part h,← neg_sub (p) (L p), ← neg_sub v (L v),map_neg,
    neg_apply,map_neg]
  abel

theorem cont_part (h : ContDiff ℝ 1 A) (L : X →L[ℝ] X) :
    ContDiff ℝ 1 (part L A).uncurry := by
  unfold Form at A
  unfold part Function.uncurry
  simp only [path_apply]
  fun_prop

def primitive (L : X →L[ℝ] X) (A : Form X Z) (p : X) :=
  ∫ s in Icc (0:ℝ) 1, part L A p s

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]

theorem diff_primitive (h : ContDiff ℝ 1 A) (L : X →L[ℝ] X) (p v : X) :
    fderiv ℝ (primitive L A) p v = A p v - A (L p) (L v) +
      ∫ s in Icc (0:ℝ) 1, curl A (path L s p) (path L s v) (p-L p) := by
  have hc : Continuous (fun s => curl A (path L s p) (path L s v) (p-L p)) := by
    unfold Form at A
    have hd := (contDiff_one_iff_fderiv.mp h).2
    simp only [curl,path_apply]
    fun_prop
  have hp : Continuous (fun s => fderiv ℝ (fun x => part L A x s) p v) :=
    ((partial_cont (cont_part h L)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => diff_s h L p v s) ((hc.sub hp).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_sub (hc.integrableOn_Icc) (hp.integrableOn_Icc)] at hf
  simp only [path_apply, zero_smul, one_smul, add_zero, add_sub_cancel] at hf
  unfold primitive
  rw [differentiate (f := part L A) isCompact_Icc (cont_part h L)]
  simp only [path_apply]
  rw [sub_eq_iff_eq_add.mp hf]
  abel

end Average

end TruthMines.Results.VacuumCurvatureContinuation
