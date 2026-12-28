/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationNariaiJets
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationMetric
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationODEJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
/-! Actual smooth Kerr–Nariai field and exact jets in the reflected
orbit rectangle, including spin zero. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai
open ScalarJet RawCircular

variable (Q : KerrNariaiParams) (C : AngleClock Q)

def kx : ℝ := (Real.sqrt (factorB Q))⁻¹
def uc : ℝ := ((xi Q)^2*(R Q)^2)⁻¹
def vc : ℝ := (R Q)^2/(xi Q)^2
def w : ℝ := 2*Q.s_p/(radiusSq Q*(1+spinSq Q)^2*Real.sqrt (factorB Q))
def uf (z : OrbitPlane) := u Q C z.2
def sf (z : OrbitPlane) := sig Q C z.2
def H (z : OrbitPlane) := (1-(uf Q C z)^2)*Δu Q C z.2
def H1 (z : OrbitPlane) := 2*uf Q C z*(polConst Q*spinSq Q-1-2*polConst Q*spinSq Q*(uf Q C z)^2)
def H2 (z : OrbitPlane) := 2*(polConst Q*spinSq Q-1)-12*polConst Q*spinSq Q*(uf Q C z)^2
def vy (z : OrbitPlane) := deriv (Polar.u C) z.2
def Uf (z : OrbitPlane) := uc Q*(Real.sin z.1^2*sf Q C z)
def Vf (z : OrbitPlane) := vc Q*H Q C z/sf Q C z
def Of (z : OrbitPlane) := w Q*Real.cos z.1
def QB (z : OrbitPlane) : OrbitMatrix :=
  sym2 (kx Q^2*sf Q C z) 0 (clockScale C^2*sf Q C z)
def GB (z : OrbitPlane) : OrbitMatrix :=
  sym2 (Vf Q C z) (-(Vf Q C z*Of Q z)) (Vf Q C z*(Of Q z)^2-Uf Q C z)

theorem kx_pos : 0<kx Q := inv_pos.mpr (Real.sqrt_pos.mpr (factorB_pos Q))
theorem uc_pos : 0<uc Q := inv_pos.mpr (mul_pos (sq_pos_of_pos (xi_pos Q)) (sq_pos_of_pos (R_pos Q)))
theorem vc_pos : 0<vc Q := div_pos (sq_pos_of_pos (R_pos Q)) (sq_pos_of_pos (xi_pos Q))
theorem kx_sq : (kx Q)^2=(factorB Q)⁻¹ := by
  unfold kx
  rw [inv_pow,Real.sq_sqrt (factorB_pos Q).le]

theorem Uf_eq (z : OrbitPlane) : Uf Q C z=U2 Q C z := by unfold Uf uc U2 sf; ring
theorem Vf_eq (z : OrbitPlane) : Vf Q C z=V2 Q C z := by unfold Vf vc H V2 uf sf; ring
theorem Of_eq (z : OrbitPlane) : Of Q z=drag Q z := rfl

theorem model_eq_blocks : modelMetric Q C=blockLift (QB Q C) (GB Q C) := by
  funext q
  rw [metric_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularMetricSqMat4,blockLift,slotIndex,QB,GB,Matrix.submatrix_apply,
      sym2,Uf_eq,Vf_eq,Of_eq,kx_sq,sf,div_eq_mul_inv] <;> ring

theorem uf_smooth : ContDiff ℝ ∞ (uf Q C) :=
  (Polar.u_smooth C (polConst_pos Q).le).comp contDiff_snd
theorem sf_smooth : ContDiff ℝ ∞ (sf Q C) := (sig_smooth Q C).comp contDiff_snd
theorem H_smooth : ContDiff ℝ ∞ (H Q C) :=
  (contDiff_const.sub ((uf_smooth Q C).pow 2)).mul ((Δu_smooth Q C).comp contDiff_snd)
theorem Uf_smooth : ContDiff ℝ ∞ (Uf Q C) :=
  contDiff_const.mul (((Real.contDiff_sin.comp contDiff_fst).pow 2).mul (sf_smooth Q C))
theorem Vf_smooth : ContDiff ℝ ∞ (Vf Q C) :=
  (contDiff_const.mul (H_smooth Q C)).div (sf_smooth Q C) (fun z=>(sig_pos Q C z.2).ne')
theorem Of_smooth : ContDiff ℝ ∞ (Of Q) :=
  contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)
theorem QB_smooth (i j : OrbitSlot) : ContDiff ℝ ∞ (fun z=>QB Q C z i j) := by
  fin_cases i <;> fin_cases j <;> simp [QB,sym2] <;>
    first | exact contDiff_const | exact contDiff_const.mul (sf_smooth Q C)
theorem GB_smooth (i j : OrbitSlot) : ContDiff ℝ ∞ (fun z=>GB Q C z i j) := by
  have hU := Uf_smooth Q C
  have hV := Vf_smooth Q C
  have hO := Of_smooth Q
  fin_cases i <;> fin_cases j <;> simp [GB,sym2] <;> fun_prop

theorem H_pos {z : OrbitPlane} (hz : z.2∈Set.Ioo 0 Real.pi) : 0<H Q C z :=
  mul_pos (axisFactor_pos Q C hz) (Δu_pos Q C z.2)
theorem Uf_pos {z : OrbitPlane} (hz : z.1∈Set.Ioo 0 Real.pi) : 0<Uf Q C z :=
  mul_pos (uc_pos Q) (mul_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2))
    (sig_pos Q C z.2))
theorem Vf_pos {z : OrbitPlane} (hz : z.2∈Set.Ioo 0 Real.pi) : 0<Vf Q C z :=
  div_pos (mul_pos (vc_pos Q) (H_pos Q C hz)) (sig_pos Q C z.2)

def rect : Set OrbitPlane := Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 Real.pi
theorem regular_blocks : RegularBlocks (QB Q C) (GB Q C) rect := by
  refine ⟨isOpen_Ioo.prod isOpen_Ioo,?_,?_,?_,?_⟩
  · intro z _
    rw [isUnit_iff_ne_zero]
    simp [QB,sym2,Matrix.det_fin_two]
    exact ⟨⟨(kx_pos Q).ne',(sig_pos Q C z.2).ne'⟩,(clockScale_pos C).ne',(sig_pos Q C z.2).ne'⟩
  · intro z hz
    rw [isUnit_iff_ne_zero]
    have E : (GB Q C z).det = -(Vf Q C z*Uf Q C z) := by
      simp [GB,sym2,Matrix.det_fin_two]; ring
    rw [E]
    exact neg_ne_zero.mpr (mul_ne_zero (Vf_pos Q C hz.2).ne' (Uf_pos Q C hz.1).ne')
  · intro z _ i j; exact (QB_smooth Q C i j).differentiable (by simp) z
  · intro z _ i j; exact (GB_smooth Q C i j).differentiable (by simp) z

theorem u_jet (z : OrbitPlane) (hz : z.2∈Set.Ioo 0 Real.pi) :
    actual (uf Q C) z=Carter.angularJet (uf Q C z) (vy Q C z) (clockScale C) (H1 Q C z) := by
  unfold uf vy u
  rw [actual_snd (Polar.u_smooth C (polConst_pos Q).le)]
  simp only [Carter.angularJet]
  congr 1
  funext i j
  rw [Polar.u_rate_second C (polConst_pos Q).le hz]
  simp only [H1,uf,u,Polar.δ,spinSq]
  split <;> ring

theorem s_jet (z : OrbitPlane) (hz : z.2∈Set.Ioo 0 Real.pi) :
    actual (sf Q C) z=nSigma (radiusSq Q) (spinSq Q) (uf Q C z) (H1 Q C z) (clockScale C) (vy Q C z) := by
  have hu := uf_smooth Q C
  change actual (fun p=>radiusSq Q*(1+spinSq Q*(uf Q C p)^2)) z=_
  rw [actual_mul contDiff_const (contDiff_const.add (contDiff_const.mul (hu.pow 2))),
    actual_add contDiff_const (contDiff_const.mul (hu.pow 2)),actual_mul contDiff_const (hu.pow 2),
    actual_sq hu,actual_const,actual_const,actual_const,u_jet Q C z hz]
  rfl

theorem H_jet (z : OrbitPlane) (hz : z.2∈Set.Ioo 0 Real.pi) :
    actual (H Q C) z=Carter.angPolyJet (H Q C z) (H1 Q C z) (H2 Q C z) (vy Q C z) (clockScale C) := by
  have hu := uf_smooth Q C
  change actual (fun p=>(1-(uf Q C p)^2)*(1+polConst Q*spinSq Q*(uf Q C p)^2)) z=_
  rw [actual_mul (contDiff_const.sub (hu.pow 2)) (contDiff_const.add (contDiff_const.mul (hu.pow 2))),
    actual_sub contDiff_const (hu.pow 2),actual_add contDiff_const (contDiff_const.mul (hu.pow 2)),
    actual_mul contDiff_const (hu.pow 2),actual_sq hu,actual_const,actual_const,u_jet Q C z hz]
  apply ScalarJet.ext
  · simp [Carter.angularJet,Carter.angPolyJet,ScalarJet.sub,ScalarJet.mul,ScalarJet.add,ScalarJet.sq,ScalarJet.const,
      H,Δu,Polar.δ,uf,u,pow_two]
  · funext i
    fin_cases i <;> simp [Carter.angularJet,Carter.angPolyJet,ScalarJet.sub,ScalarJet.mul,ScalarJet.add,
      ScalarJet.sq,ScalarJet.const,H1]; ring
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [Carter.angularJet,Carter.angPolyJet,ScalarJet.sub,
      ScalarJet.mul,ScalarJet.add,ScalarJet.sq,ScalarJet.const,H1,H2]; ring

theorem sin_jet (z : OrbitPlane) : actual (fun p : OrbitPlane=>Real.sin p.1) z=sinJet (Real.sin z.1) (Real.cos z.1) := by
  rw [actual_fst Real.contDiff_sin]
  simp [sinJet,Real.deriv_sin,Real.deriv_cos]
theorem cos_jet (z : OrbitPlane) : actual (fun p : OrbitPlane=>Real.cos p.1) z=cosJet (Real.sin z.1) (Real.cos z.1) := by
  rw [actual_fst Real.contDiff_cos]
  simp [cosJet,Real.deriv_sin,Real.deriv_cos]

theorem U_jet (z : OrbitPlane) (hz : z.2∈Set.Ioo 0 Real.pi) :
    actual (Uf Q C) z=nU (radiusSq Q) (spinSq Q) (uf Q C z) (H1 Q C z)
      (clockScale C) (vy Q C z) (Real.sin z.1) (Real.cos z.1) (uc Q) := by
  have hsin : ContDiff ℝ ∞ (fun p : OrbitPlane=>Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
  unfold Uf
  rw [actual_mul contDiff_const ((hsin.pow 2).mul (sf_smooth Q C)),
    actual_mul (hsin.pow 2) (sf_smooth Q C),actual_sq hsin,
    actual_const,sin_jet,s_jet Q C z hz]
  rfl
theorem V_jet (z : OrbitPlane) (hz : z.2∈Set.Ioo 0 Real.pi) :
    actual (Vf Q C) z=nV (radiusSq Q) (spinSq Q) (uf Q C z) (H Q C z) (H1 Q C z) (H2 Q C z)
      (clockScale C) (vy Q C z) (vc Q) := by
  unfold Vf
  rw [actual_div (contDiff_const.mul (H_smooth Q C)) (sf_smooth Q C) (fun p=>(sig_pos Q C p.2).ne'),
    actual_mul contDiff_const (H_smooth Q C),actual_const,H_jet Q C z hz,s_jet Q C z hz]
  rfl
theorem O_jet (z : OrbitPlane) :
    actual (Of Q) z=nOmega (Real.sin z.1) (Real.cos z.1) (w Q) := by
  have hcos : ContDiff ℝ ∞ (fun p : OrbitPlane=>Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  unfold Of
  rw [actual_mul contDiff_const hcos,actual_const,cos_jet]
  rfl

theorem base_jet (z : OrbitPlane) (i j : OrbitSlot) :
    actual (fun p=>QB Q C p i j) z=conformalQJet (actual (sf Q C) z) (kx Q) (clockScale C) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [QB,sym2,conformalQJet,jetSym,actual_const,actual_mul contDiff_const (sf_smooth Q C)]
theorem gram_jet (z : OrbitPlane) (i j : OrbitSlot) :
    actual (fun p=>GB Q C p i j) z=Triangular.gramJet (actual (Uf Q C) z)
      (actual (Vf Q C) z) (actual (Of Q) z) i j := by
  have hU := Uf_smooth Q C
  have hV := Vf_smooth Q C
  have hO := Of_smooth Q
  fin_cases i <;> fin_cases j <;>
    simp [GB,sym2,Triangular.gramJet,jetSym,actual_neg (hV.mul hO),actual_mul hV hO,
      actual_sub (hV.mul (hO.pow 2)) hU,actual_mul hV (hO.pow 2),actual_sq hO]

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai
