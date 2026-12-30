/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportFormulas5

@[expose] public noncomputable section

open Finset Matrix Set
open scoped BigOperators ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5

/-- The six physical unknowns in the IK transport hierarchy. -/
inductive IKTransportEquation5 : ℕ → Type where
  | B : IKTransportEquation5 1
  | Bd : IKTransportEquation5 1
  | P : IKTransportEquation5 2
  | dB : IKTransportEquation5 2
  | dBd : IKTransportEquation5 2
  | dP : IKTransportEquation5 3

namespace IKTransportEquation5

def tag {n : ℕ} : IKTransportEquation5 n → IKTransportTag5 n
  | .B => .B
  | .Bd => .Bd
  | .P => .P
  | .dB => .dB
  | .dBd => .dBd
  | .dP => .dP

def core {n : ℕ} : IKTransportEquation5 n → IKTransportExpr5 n
  | .B => ikTrCoreB5
  | .Bd => ikTrCoreBd5
  | .P => ikTrCoreP5
  | .dB => ikTrCoredB5
  | .dBd => ikTrCoredBd5
  | .dP => ikTrCoredP5

/-- The degree of the actual unweighted formula is precisely the
unknown weight plus one. In particular the second derivative of L
is multiplied by r, not r², in the first-derivative P equation. -/
theorem core_grade {n : ℕ} (q : IKTransportEquation5 n) :
    grade q.core = some (ikTransportFieldWeight5 q.tag + 1) := by
  cases q <;> rfl

/-- Radially scaled source for ∇_(r L) of the six weighted fields.
The additional L(r) term occurs only for r Bdot and r ∇Bdot. -/
def rhs {n : ℕ} (rate : ℝ) (q : IKTransportEquation5 n) : IKTransportExpr5 n :=
  if ikTransportFieldWeight5 q.tag = 1 then .add (.smul rate (.fld q.tag)) q.core
  else q.core

/-- Exact radial rescaling, before taking the moving frame. -/
theorem rhs_rescale {n : ℕ} (q : IKTransportEquation5 n) (r rate : ℝ)
    (d : IKTransportData5) (k : Fin 5) (i : Fin n → Fin 5) :
    eval (scaleIKTransportData5 r d) (q.rhs rate) k i =
      r^(ikTransportFieldWeight5 q.tag+1) * eval d q.core k i +
      if ikTransportFieldWeight5 q.tag=1 then rate * r * d q.tag k i else 0 := by
  have h := eval_scale_of_grade r d q.core _ q.core_grade
  unfold rhs
  split
  · rename_i hq
    simp only [eval, h, scaleIKTransportData5, hq, pow_one]
    ring
  · rename_i hq
    simp [h]

/-- The exact same radial equation in any invertible moving frame:
all contractions and all radial weights are transported together. -/
theorem rhs_frame {n : ℕ} (q : IKTransportEquation5 n) (r rate : ℝ)
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (d : IKTransportData5) (k : Fin 5) (i : Fin n → Fin 5) :
    frameTensor F (fun s j =>
      r^(ikTransportFieldWeight5 q.tag+1) * eval d q.core s j +
      if ikTransportFieldWeight5 q.tag=1 then rate * r * d q.tag s j else 0) k i =
      eval (scaleIKTransportData5 r (transformIKTransportData5 F d)) (q.rhs rate) k i := by
  rw [rhs_rescale]
  rw [← eval_transform F hF]
  by_cases hq : ikTransportFieldWeight5 q.tag=1
  · simp only [hq, ite_true, frameTensor_add5, frameTensor_const_mul5,
      transformIKTransportData5]
  · simp only [ite_eq_right hq, add_zero, frameTensor_const_mul5]

/-- The six genuine radial sources are uniformly linear in the
deformation and W, ∇W component bound E when the weighted background
and L(r) are bounded by C ≥ 1. No inverse-radius coefficient appears. -/
theorem rhs_abs_le {n : ℕ} (q : IKTransportEquation5 n)
    (d : IKTransportData5) {C E rate : ℝ} (hC : 1 ≤ C) (hE : 0 ≤ E)
    (hrate : |rate| ≤ C)
    (hd : ∀ {m : ℕ} (t : IKTransportTag5 m) k i, |d t k i| ≤ fieldBound C E t)
    (k : Fin 5) (i : Fin n → Fin 5) :
    |eval d (q.rhs rate) k i| ≤ 100000 * C^3 * E := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have h1 : E ≤ C*E := by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hE]
  have h2 : C*E ≤ C^2*E := by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg hC0 hE)]
  have h3 : C^2*E ≤ C^3*E := by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg (sq_nonneg C) hE)]
  have h := eval_abs_le d hC0 hE hd (q.rhs rate) k i
  apply h.trans
  cases q with
  | B =>
    norm_num [rhs, tag, core, ikTransportFieldWeight5, ikTrCoreB5, bound, fieldBound]
    nlinarith only [h1,h2,h3,hE]
  | Bd =>
    norm_num [rhs, tag, core, ikTransportFieldWeight5, ikTrCoreBd5, ikTrEffR5, ikTrEndoR5, ikTrLayout1_5,
      ikTrLayout2_5, ikTrLayout3_5, ikTrLayout4_5, ikTrLayout18_5, ikTrLayout19_5, ikTrLayout20_5,
      bound, fieldBound]
    have ht := mul_le_mul_of_nonneg_right hrate hE
    nlinarith only [h1,h2,h3,ht,hE]
  | P =>
    norm_num [rhs, tag, core, ikTransportFieldWeight5, ikTrCoreP5, ikTrPR5, ikTrLayout3_5, ikTrLayout4_5,
      ikTrLayout21_5, ikTrLayout22_5, bound, fieldBound]
    nlinarith only [h1,h2,h3,hE]
  | dB =>
    norm_num [rhs, tag, core, ikTransportFieldWeight5, ikTrCoredB5, ikTrCommB5, ikTrLayout13_5,
      ikTrLayout14_5, ikTrLayout18_5, ikTrLayout23_5, bound, fieldBound]
    nlinarith only [h1,h2,h3,hE]
  | dBd =>
    norm_num [rhs, tag, core, ikTransportFieldWeight5, ikTrCoredBd5, ikTrEffR5, ikTrEndoR5, ikTrEffdR5,
      ikTrDEndoR5, ikTrEndoDR5, ikTrCommBd5, ikTrLayout1_5, ikTrLayout2_5, ikTrLayout3_5,
      ikTrLayout4_5, ikTrLayout5_5, ikTrLayout6_5, ikTrLayout7_5, ikTrLayout8_5, ikTrLayout9_5,
      ikTrLayout10_5, ikTrLayout11_5, ikTrLayout12_5, ikTrLayout13_5, ikTrLayout14_5, ikTrLayout18_5,
      ikTrLayout21_5, ikTrLayout22_5, ikTrLayout23_5, ikTrLayout24_5, ikTrLayout25_5, ikTrLayout26_5,
      bound, fieldBound]
    have ht := mul_le_mul_of_nonneg_right hrate hE
    nlinarith only [h1,h2,h3,ht,hE]
  | dP =>
    norm_num [rhs, tag, core, ikTransportFieldWeight5, ikTrCoredP5, ikTrPR5, ikTrDPR5, ikTrCommP5,
      ikTrLayout2_5, ikTrLayout3_5, ikTrLayout4_5, ikTrLayout7_5, ikTrLayout8_5, ikTrLayout11_5,
      ikTrLayout12_5, ikTrLayout15_5, ikTrLayout16_5, ikTrLayout17_5, ikTrLayout27_5, ikTrLayout28_5,
      ikTrLayout29_5, ikTrLayout30_5, bound, fieldBound]
    nlinarith only [h1,h2,h3,hE]

end IKTransportEquation5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
