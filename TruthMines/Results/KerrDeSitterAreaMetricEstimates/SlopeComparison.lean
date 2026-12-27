module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # A finite-radius lower endpoint slope without a geodesic convexity assumption

The function itself may fail to be convex. A monotone corrected derivative
controls its entire history; its value at the right endpoint is not silently
substituted for a supremum. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Interval
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

private theorem mono_of_slope {r : ℝ} {f g : ℝ→ℝ}
    (df : ∀x∈Icc 0 r, HasDerivAt f (g x) x) (hg : ∀x∈Icc 0 r, 0≤g x) :
    MonotoneOn f (Icc 0 r) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
    (fun x hx=>(df x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(df x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  simpa only [(df x (interior_subset hx)).deriv] using hg x (interior_subset hx)

/-- If a nonnegative function vanishes at the initial endpoint and satisfies the
one-sided Jacobi inequality y''+a y ≥ 0, its endpoint slope at any
r with a r²/2 ≤ 1 controls its endpoint height. -/
theorem endpoint_slope_from_hessian {a r : ℝ} (ha : 0≤a) (hr : 0≤r) (hsmall : a*r^2/2≤1)
    {y z b : ℝ→ℝ} (hc : Continuous y)
    (dy : ∀s∈Icc 0 r, HasDerivAt y (z s) s) (dz : ∀s∈Icc 0 r, HasDerivAt z (b s) s)
    (hy : ∀s∈Icc 0 r, 0≤y s) (h : ∀s∈Icc 0 r, 0≤b s+a*y s)
    (yz : y 0=0) :
    (1-a*r^2/2)*y r ≤ r*z r := by
  let P:=fun s:ℝ=>∫t in 0..s, y t
  let H:=fun s:ℝ=>z s+a*P s
  have hP (s:ℝ) : HasDerivAt P (y s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have P0 : P 0=0 := by simp [P]
  have pmono : MonotoneOn P (Icc 0 r) := mono_of_slope (fun s _=>hP s) hy
  have Hmono : MonotoneOn H (Icc 0 r) :=
    mono_of_slope (fun s hs=>(dz s hs).add ((hP s).const_mul a)) h
  have zero_mem : (0:ℝ)∈Icc 0 r := ⟨le_rfl,hr⟩
  have r_mem : r∈Icc 0 r := ⟨hr,le_rfl⟩
  have z_upper (s:ℝ) (hs:s∈Icc 0 r) : z s ≤ H r := by
    have t:=pmono zero_mem hs hs.1
    rw [P0] at t
    exact (le_add_of_nonneg_right (mul_nonneg ha t)).trans (Hmono hs r_mem hs.2)
  have Ymono : MonotoneOn (fun t:ℝ=>t*(H r)-y t) (Icc 0 r) := by
    apply mono_of_slope (g:=fun t=>1*(H r)-z t)
    · intro s hs; exact ((hasDerivAt_id s).mul_const _).sub (dy s hs)
    · intro s hs; linarith only [z_upper s hs]
  have yup (s:ℝ) (hs:s∈Icc 0 r) : y s≤s*(H r) := by
    have u:=Ymono zero_mem hs hs.1
    dsimp only at u; rw [yz,zero_mul] at u; linarith only [u]
  have Imono : MonotoneOn (fun t:ℝ=>t^2*(H r/2)-P t) (Icc 0 r) := by
    apply mono_of_slope (g:=fun t=>((2:ℝ)*t^(2-1))*(H r/2)-y t)
    · intro s _; exact ((hasDerivAt_pow 2 s).mul_const _).sub (hP s)
    · intro s hs; norm_num; linarith only [yup s hs]
  have bound:=Imono zero_mem r_mem hr
  dsimp only at bound
  rw [P0] at bound
  have pu : P r≤r^2*(H r)/2 := by linarith only [bound]
  have rem:=mul_le_mul_of_nonneg_left pu ha
  have yd:=mul_le_mul_of_nonneg_left (yup r r_mem) (sub_nonneg.mpr hsmall)
  have H_at : H r=z r+a*P r := rfl
  have lower : (1-a*r^2/2)*H r≤z r := by linarith only [rem,H_at]
  calc (1-a*r^2/2)*y r ≤ (1-a*r^2/2)*(r*H r) := yd
    _ = r*((1-a*r^2/2)*H r) := by ring
    _ ≤ r*z r := mul_le_mul_of_nonneg_left lower hr

/-- The ratio appearing in the curvature gap estimate. The result keeps
the factor 1−x unrounded until after multiplication by √(1−2θ). -/
theorem gap_constant_bound {θ : ℝ} (h0 : 0≤θ) (ht : θ≤1/100) :
    let x := (123/20:ℝ)*Real.pi^2*θ/(1-2*θ)
    Real.pi/((1-x)*Real.sqrt (1-2*θ)) < 8.34 := by
  dsimp only
  have ht' : (98/100:ℝ) ≤ 1-2*θ := by linarith
  have hn : 0<1-2*θ := by linarith
  have hπ : Real.pi < 3.1416 := Real.pi_lt_d4
  have hp2 : Real.pi^2 ≤ (3.1416:ℝ)^2 := by
    exact pow_le_pow_left₀ Real.pi_pos.le hπ.le _
  have hx0 := mul_le_mul_of_nonneg_right hp2 h0
  have hx1 := mul_le_mul_of_nonneg_left ht (sq_nonneg (3.1416:ℝ))
  have hx : 123/20*Real.pi^2*θ/(1-2*θ) ≤ (61938:ℝ)/100000 := by
    apply (div_le_iff₀ hn).2
    linarith only [hx0,hx1,ht']
  have hs : (9899:ℝ)/10000 ≤ Real.sqrt (1-2*θ) := by
    nlinarith only [Real.sq_sqrt hn.le,Real.sqrt_nonneg (1-2*θ),ht']
  have upperX : (1-61938/100000:ℝ)≤1-123/20*Real.pi^2*θ/(1-2*θ) := by linarith
  have hd := mul_le_mul upperX hs (by norm_num : (0:ℝ)≤9899/10000) (by linarith only [upperX])
  apply (div_lt_iff₀ (by linarith only [hd])).2
  linarith only [hd,hπ]

/-- Converting the field gradient estimate into the dimensionless gap
parameter by the sharp elementary maximum of y/(1+y²). -/
theorem gap_ratio_of_gradient {Λ G σ m : ℝ} (hΛ : 0<Λ)
     (hm : 0<m) (hg : m*σ≤G) :
     Λ*σ/(Λ+3/4*G^2) ≤ Real.sqrt Λ/(Real.sqrt 3*m) := by
  have ss := Real.sq_sqrt hΛ.le
  have sq3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have sΛ := Real.sqrt_pos.mpr hΛ
  have s3 := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  have dd : 0<Λ+3/4*G^2 := by positivity
  have quadratic := sq_nonneg (Real.sqrt Λ - Real.sqrt 3 * G/2)
  have bound : Real.sqrt Λ * Real.sqrt 3 * G ≤ Λ+3/4*G^2 := by
    nlinarith only [quadratic,ss,congrArg (fun x:ℝ=>x*G^2) sq3]
  apply (div_le_div_iff₀ dd (mul_pos s3 hm)).2
  calc Λ*σ*(Real.sqrt 3*m) = Real.sqrt Λ*(Real.sqrt Λ*Real.sqrt 3*(m*σ)) := by linear_combination -(σ*Real.sqrt 3*m)*ss
    _ ≤ Real.sqrt Λ*(Real.sqrt Λ*Real.sqrt 3*G) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (mul_pos sΛ s3).le) sΛ.le
    _ ≤ Real.sqrt Λ*(Λ+3/4*G^2) := mul_le_mul_of_nonneg_left bound sΛ.le

/-- The endpoint comparison and the Bakry--Émery radius give the stated
rational gap threshold, uniformly including θ = 0. -/
theorem numerical_gap_from_slope {θ Λ G σ : ℝ} (hθ : 0≤θ) (ht : θ≤1/100) (hΛ : 0<Λ)
    (hgrad : (1-123/20*Real.pi^2*θ/(1-2*θ))*σ ≤
      (Real.pi*Real.sqrt 3/(Real.sqrt Λ*Real.sqrt (1-2*θ)))*G) :
    Λ*σ/(Λ+3/4*G^2)<8.34 ∧ 4*θ*(1+Λ*σ/(Λ+3/4*G^2))<2/5 := by
  let x:=123/20*Real.pi^2*θ/(1-2*θ)
  let R:=Real.pi*Real.sqrt 3/(Real.sqrt Λ*Real.sqrt (1-2*θ))
  have d : 0<1-2*θ := by linarith
  have hpi := Real.pi_pos
  have sp := Real.sqrt_pos.mpr hΛ
  have st := Real.sqrt_pos.mpr d
  have s3 := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  have rr : 0<R := div_pos (mul_pos hpi s3) (mul_pos sp st)
  have hx : 0<1-x := by
    have sq : Real.pi^2 ≤ (3.1416:ℝ)^2 := pow_le_pow_left₀ hpi.le Real.pi_lt_d4.le _
    have z:=mul_le_mul_of_nonneg_right sq hθ
    have z':=mul_le_mul_of_nonneg_left ht (sq_nonneg (3.1416:ℝ))
    dsimp [x]; apply sub_pos.mpr; apply (div_lt_iff₀ d).2
    linarith only [z,z',ht]
  have grad : ((1-x)/R)*σ≤G := by
    rw [div_mul_eq_mul_div]; exact (div_le_iff₀ rr).2 (by linarith only [hgrad])
  have bound:=gap_ratio_of_gradient hΛ (div_pos hx rr) grad
  have alg : Real.sqrt Λ/(Real.sqrt 3*((1-x)/R)) = Real.pi/((1-x)*Real.sqrt (1-2*θ)) := by
    dsimp [R]; field_simp [hx.ne',sp.ne',st.ne',s3.ne',hpi.ne']
  rw [alg] at bound
  have final_lt := bound.trans_lt (gap_constant_bound hθ ht)
  refine ⟨final_lt,?_⟩
  have k:=mul_le_mul_of_nonneg_left (show 1+Λ*σ/(Λ+3/4*G^2)≤1+8.34 by linarith only [final_lt])
    (show 0≤4*θ by positivity)
  linarith only [k,ht]

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
