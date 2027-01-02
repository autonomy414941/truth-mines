module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothCompactIntegrals
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.HorizontalRicci
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Exact smooth division by a transverse coordinate

The vanishing factor of the signed axial radius and the fourth-order
vanishing of the twist are obtained from ordinary smooth functions,
not from totalized division at the axis. The canonical factors are
compact integral remainders with all derivatives justified. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def transverseFactor (n:ℕ) (G:Plane→ℝ) (q:Plane) :=
  ∫ t in (0:ℝ)..1,t^n*G (q.1,t*q.2)

theorem transverseFactor_smooth (n:ℕ) {G:Plane→ℝ} (hG:ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (transverseFactor n G) := by
  unfold transverseFactor
  apply compactIntegral_contDiff_infty (F:=fun z:Plane×ℝ=>z.2^n*G (z.1.1,z.2*z.1.2)) zero_le_one
  have hmap:ContDiff ℝ ∞ (fun z:Plane×ℝ=>(z.1.1,z.2*z.1.2)) :=
    (contDiff_fst.fst).prodMk (contDiff_snd.mul contDiff_fst.snd)
  exact (contDiff_snd.pow n).mul (hG.comp hmap)

/-- Integrating the true derivative of a scalar along the vertical
coordinate gives exact division by y^(n+1), including at y=0. -/
theorem transverse_factor_identity_along (n:ℕ) {f G:Plane→ℝ}
    (hf:ContDiff ℝ 1 f) (hG:Continuous G) (q:Plane)
    (equation:∀t∈Icc (0:ℝ) 1,orbitD 1 f (q.1,t*q.2)=(t*q.2)^n*G (q.1,t*q.2)):
    f q-f (q.1,0)=q.2^(n+1)*transverseFactor n G q := by
  let γ:=fun t:ℝ=>(q.1,t*q.2)
  let u:=fun t:ℝ=>f (γ t)
  have dγ(t:ℝ):HasDerivAt γ (0,q.2) t := by
    have H:HasDerivAt (fun t:ℝ=>t*q.2) q.2 t:=by simpa using (hasDerivAt_id t).mul_const q.2
    exact HasDerivAt.prodMk (hasDerivAt_const t q.1) H
  have du(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt u (q.2^(n+1)*(t^n*G (γ t))) t := by
    have H:=((hf.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (dγ t))
    change HasDerivAt u _ t at H
    convert H using 1
    have v:((0,q.2):Plane)=q.2•planarBasis 1:=by ext <;> simp [planarBasis]
    rw [v]
    rw [map_smul]
    change _=q.2*orbitD 1 f (γ t)
    change _=q.2*orbitD 1 f (q.1,t*q.2)
    rw [equation t ht,mul_pow]
    simp only [γ]
    ring
  have cont:Continuous (fun t:ℝ=>q.2^(n+1)*(t^n*G (γ t))) :=
    continuous_const.mul ((continuous_id.pow n).mul (hG.comp (continuous_const.prodMk (continuous_id.mul continuous_const))))
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>du t (by simpa only [uIcc_of_le zero_le_one] using ht)) (cont.intervalIntegrable (μ:=volume) 0 1)
  rw [intervalIntegral.integral_const_mul] at I
  change q.2^(n+1)*transverseFactor n G q=u 1-u 0 at I
  simpa [u,γ] using I.symm

theorem transverse_factor_identity (n:ℕ) {f G:Plane→ℝ}
    (hf:ContDiff ℝ 1 f) (hG:Continuous G)
    (equation:∀q:Plane,orbitD 1 f q=q.2^n*G q) (q:Plane) :
    f q-f (q.1,0)=q.2^(n+1)*transverseFactor n G q :=
  transverse_factor_identity_along n hf hG q (fun t _=>equation (q.1,t*q.2))

theorem transverseFactor_value_zero (n:ℕ) (G:Plane→ℝ) (x:ℝ):
    transverseFactor n G (x,0)=G (x,0)/(n+1) := by
  unfold transverseFactor
  simp only [mul_zero]
  rw [intervalIntegral.integral_mul_const,integral_pow]
  norm_num
  ring

/-- If the derivative factor is even, the exact smooth quotient is even
as well. This is the regularity appropriate to a signed odd radius
or a fourth-order axis twist potential. -/
theorem transverseFactor_even (n:ℕ) {G:Plane→ℝ}
    (evenG:∀x y:ℝ,G (x,-y)=G (x,y)) (q:Plane) :
    transverseFactor n G (q.1,-q.2)=transverseFactor n G q := by
  unfold transverseFactor
  apply intervalIntegral.integral_congr
  intro t ht
  change t^n*G (q.1,t*(-q.2))=t^n*G (q.1,t*q.2)
  rw [mul_neg,evenG]

theorem smooth_transverse_division {f:Plane→ℝ} (hf:ContDiff ℝ ∞ f)
    (vanish:∀x:ℝ,f (x,0)=0) :
    ∃G:Plane→ℝ, ContDiff ℝ ∞ G ∧ (∀q:Plane,f q=q.2*G q) ∧
      ∀x:ℝ,G (x,0)=orbitD 1 f (x,0) := by
  let G:=orbitD 1 f
  have Gs:ContDiff ℝ ∞ G := by
    exact (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  refine ⟨transverseFactor 0 G,transverseFactor_smooth 0 Gs,?_,?_⟩
  · intro q
    have H:=transverse_factor_identity 0 (hf.of_le (by simp)) Gs.continuous
      (fun q=>by simp [G]) q
    simpa only [vanish q.1,sub_zero,zero_add,pow_one] using H
  · intro x
    simpa [G] using transverseFactor_value_zero 0 G x

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
