module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.CurvatureCoefficients
import Mathlib.Tactic

/-! # Explicit uniform positive minors from the quantitative curvature cone -/
@[expose] public noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

theorem physicalWirtinger_normSq (μ : ℝ) (a f : OrbitPlane → ℝ) (z : OrbitPlane) :
    Complex.normSq (physicalWirtinger μ a f z) =
      (1/4:ℝ)*(Real.exp (-2*a z)*conformalDot μ f f z) := by
  have E : Real.exp (-2*a z)=(Real.exp (-a z))^2 := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  simp only [physicalWirtinger,Complex.normSq_apply,conformalDot,E]
  ring

theorem physicalWirtingerTwist_normSq (μ : ℝ) (F : Fields) (z : OrbitPlane)
    (hv : F.axial z≠0) :
    Complex.normSq (physicalWirtingerTwist μ F z) =
      Real.exp (-2*F.conformal z)*(conformalDot μ F.twist F.twist z/(F.axial z)^4)/4 := by
  let w:=physicalWirtinger μ F.conformal F.twist z
  have h : Complex.normSq (physicalWirtingerTwist μ F z) =
      Complex.normSq w/(F.axial z)^4 := by
    dsimp only [physicalWirtingerTwist,w]
    simp only [Complex.normSq_apply]
    field_simp [hv]
    <;> ring
  rw [h,show w=physicalWirtinger μ F.conformal F.twist z by rfl,physicalWirtinger_normSq]
  ring

private theorem diag_lower {n : ℝ} {S j : ℂ} (hn:0<n)
    (hS:Complex.normSq S≤(91307/40000:ℝ)*n)
    (hj:Complex.normSq j≤(507/40000:ℝ)*n) :
    (6/5:ℝ)*n≤unboostedDiagonal n S j:=by
  have H : Complex.normSq (S+Complex.I*j)≤
      2*(Complex.normSq S+Complex.normSq j):=by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,zero_sub]
    nlinarith only [sq_nonneg (S.re+j.im),sq_nonneg (S.im-j.re)]
  unfold unboostedDiagonal
  linarith only [H,hS,hj,hn]

theorem unboosted_positive {n : ℝ} {L S j : ℂ} (hn:0<n)
    (hL:Complex.normSq L≤n)
    (hS:Complex.normSq S≤(227/100:ℝ)*n+Complex.normSq j)
    (hj:Complex.normSq j≤(507/40000:ℝ)*n) :
    (6/5:ℝ)*n≤unboostedDiagonal n S j ∧
    (6/5:ℝ)*n≤unboostedSecond n S j ∧
    n^2/4≤unboostedDiagonal n S j*unboostedSecond n S j-
      Complex.normSq (unboostedCross L S j):=by
  let L2:=Complex.normSq L
  let S2:=Complex.normSq S
  let J2:=Complex.normSq j
  have Hs:S2≤(91307/40000:ℝ)*n:=by dsimp only [S2,J2] at *;linarith only [hS,hj]
  have d1:=diag_lower hn Hs hj
  have sc:Complex.normSq (starRingEnd ℂ S)=S2:=by
    dsimp only [S2];simp only [Complex.normSq_apply,Complex.conj_re,Complex.conj_im];ring
  have jc:Complex.normSq (starRingEnd ℂ j)=J2:=by
    dsimp only [J2];simp only [Complex.normSq_apply,Complex.conj_re,Complex.conj_im];ring
  have d2:(6/5:ℝ)*n≤unboostedSecond n S j:=by
    unfold unboostedSecond
    exact diag_lower hn (sc.trans_le Hs) (jc.trans_le hj)
  let x:=L.re*S.re+L.im*S.im
  let y:=L.im*S.re-L.re*S.im
  have Id:(1/2:ℝ)*L2*S2+(1/8:ℝ)*J2^2-
        Complex.normSq (unboostedCross L S j)=
      (1/16:ℝ)*(2*x+J2)^2+(1/4:ℝ)*y^2:=by
    unfold unboostedCross
    dsimp only [L2,S2,J2,x,y]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
    norm_num
    <;> ring
  have O:Complex.normSq (unboostedCross L S j)≤
      (1/2:ℝ)*L2*S2+(1/8:ℝ)*J2^2:=by
    apply sub_nonneg.mp
    rw [Id];positivity
  have s0:0≤S2:=Complex.normSq_nonneg _
  have j0:0≤J2:=Complex.normSq_nonneg _
  have ls:L2*S2≤n*((91307/40000:ℝ)*n):=
    mul_le_mul hL Hs s0 hn.le
  have js:J2^2≤((507/40000:ℝ)*n)^2:=
    (sq_le_sq₀ j0 (by positivity)).2 hj
  have off:Complex.normSq (unboostedCross L S j)≤(23/20:ℝ)*n^2:=by
    nlinarith only [O,ls,js,sq_nonneg n]
  have d0:0≤(6/5:ℝ)*n:=by positivity
  have prod:((6/5:ℝ)*n)*((6/5:ℝ)*n)≤
      unboostedDiagonal n S j*unboostedSecond n S j:=
    mul_le_mul d1 d2 d0 (d0.trans d1)
  exact ⟨d1,d2,by nlinarith only [off,prod,sq_nonneg n]⟩

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
