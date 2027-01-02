module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisEndpointGraph
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisGraphMomentum
public import Mathlib.Data.Set.Function
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

/-! # Exact transverse graph coordinate of the area geodesic -/
@[expose] public noncomputable section
open Filter Set Metric Function
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- The inverse on the true image of a strictly monotone smooth
coordinate is smooth wherever its derivative is nonzero. The global
choice of inverse agrees locally with the actual inverse function. -/
theorem inverse_graph_on_image {t:ℝ} {y:ℝ→ℝ} {I:Set ℝ}
    (hI:IsOpen I) (ht:t∈I) (inj:InjOn y I)
    (hy:ContDiffAt ℝ ∞ y t) (nz:deriv y t≠0) :
    ContDiffAt ℝ ∞ (invFunOn y I) (y t) ∧
      HasDerivAt (invFunOn y I) (deriv y t)⁻¹ (y t) := by
  let g:=invFunOn y I
  have hstrict:HasStrictDerivAt y (deriv y t) t:=hy.hasStrictDerivAt (by simp)
  have ident:∀ᶠ s in 𝓝 t,g (y s)=s :=
    Filter.Eventually.mono (show ∀ᶠ s in 𝓝 t,s∈I from hI.mem_nhds ht) inj.leftInvOn_invFunOn
  have gd:=hstrict.to_local_left_inverse nz ident
  let d:=((hy.differentiableAt (by simp)).hasDerivAt).hasFDerivAt_equiv nz
  let h:=hy.localInverse d (by simp)
  have hs:ContDiffAt ℝ ∞ h (y t):=hy.to_localInverse d (by simp)
  have Linv:∀ᶠ s in 𝓝 t,h (y s)=s :=
    (hy.hasStrictFDerivAt' d (by simp)).eventually_left_inverse
  have E:g=ᶠ[𝓝 (y t)] h := by
    rw [←hstrict.map_nhds_eq nz]
    change ∀ᶠ s in 𝓝 t,g (y s)=h (y s)
    filter_upwards [ident,Linv] with s a b
    exact a.trans b.symm
  exact ⟨hs.congr_of_eventuallyEq E,gd.hasDerivAt⟩

/-- Unit-speed energy gives the actual transverse graph slope and
normalized momentum identity, without a division at the collapsed
axis. The derivative in y is obtained from the positive transverse
derivative of the genuine distance parametrization. -/
theorem actual_graph_slope {μ W dx dy:ℝ}
    (hm:0<μ) (W0:0<W) (dy0:0<dy)
    (unit:W^2*(μ^2*dx^2+dy^2)=1) :
    let u:=μ*W*dx
    |u|<1 ∧ Real.sqrt (1-u^2)=W*dy ∧ dx/dy=u/(μ*Real.sqrt (1-u^2)) := by
  dsimp only
  let u:=μ*W*dx
  have h:u^2+(W*dy)^2=1:=by dsimp only [u];linear_combination unit
  have p:0<W*dy:=mul_pos W0 dy0
  have F:Real.sqrt (1-u^2)=W*dy:=by
    rw [show 1-u^2=(W*dy)^2 by linarith only [h],Real.sqrt_sq p.le]
  have absU:|u|<1 := by
    apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).1
    rw [sq_abs]
    nlinarith only [h,sq_pos_of_pos p]
  refine ⟨absU,F,?_⟩
  rw [F]
  field_simp [hm.ne',W0.ne',dy0.ne']

/-- Reparametrizing the actual affine momentum derivative by the
transverse coordinate produces the exact singular graph equation. -/
theorem actual_graph_source {μ y H Hx W dx dy:ℝ}
    (hm:0<μ)(y0:0<y)(H0:0<H)(dy0:0<dy)(w:W=y*H)
    (unit:W^2*(μ^2*dx^2+dy^2)=1) :
    (Hx/H)/dy/μ = y*Hx/(μ*Real.sqrt (1-(μ*W*dx)^2)) := by
  have W0:0<W:=by rw [w];exact mul_pos y0 H0
  have S:=actual_graph_slope hm W0 dy0 unit
  dsimp only at S
  rw [S.2.1,w]
  field_simp [hm.ne',y0.ne',H0.ne',dy0.ne']

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
