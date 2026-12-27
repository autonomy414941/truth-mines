module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AxisGraphSmooth
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Integrated axis momentum and smooth meridian equation

The Euler–Lagrange equation of the weighted length in transverse graph
coordinates has a regular singular coefficient. This module integrates
that equation across zero and derives the regularized system used in
the smoothness bootstrap. -/
@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Triple" => (ℝ × ℝ × ℝ)

def graphSlope (μ:ℝ) (z:Triple):ℝ:=z.2.1/(μ*Real.sqrt (1-z.2.1^2))
def graphSource (μ:ℝ) (H:Plane→ℝ) (z:Triple):ℝ :=
  orbitD 0 H (z.1,z.2.2)/(μ*Real.sqrt (1-z.2.1^2))
def graphInverseFactor (H:Plane→ℝ) (z:Triple):ℝ:=(H (z.1,z.2.2))⁻¹
def graphMomentum (H:Plane→ℝ) (x u:ℝ→ℝ)(y:ℝ):ℝ :=y*H (x y,y)*u y
def graphRegularRate (μ:ℝ) (H:Plane→ℝ) (z:Triple):ℝ :=
  (graphSource μ H z-z.2.1*(orbitD 0 H (z.1,z.2.2)*graphSlope μ z+orbitD 1 H (z.1,z.2.2)))/
    H (z.1,z.2.2)

/-- Integrating the true graph momentum from its vanishing endpoint
gives an exact smooth quotient formula, not a prescribed value for
the singular expression u/y. -/
theorem integrated_axis_momentum {μ r:ℝ} (r0:0<r)
    {H:Plane→ℝ} {x u:ℝ→ℝ}
    (cx:ContinuousOn x (Ioo (-r) r)) (cu:ContinuousOn u (Ioo (-r) r))
    (ch:Continuous H) (pos:∀y∈Ioo (-r) r,0<H (x y,y))
    (cg:ContinuousOn (fun y=>graphSource μ H (axisGraphJet x u y)) (Ioo (-r) r))
    (mom:∀y∈Ioo (-r) r,y≠0→HasDerivAt (graphMomentum H x u)
      (y*graphSource μ H (axisGraphJet x u y)) y) :
    ∀y∈Ioo (-r) r,y≠0→u y/y=integratedGraphSource (graphSource μ H) x u y / H (x y,y) := by
  let P:=graphMomentum H x u
  let G:=fun y=>graphSource μ H (axisGraphJet x u y)
  have cP:ContinuousOn P (Ioo (-r) r):=
    (continuousOn_id.mul (ch.comp_continuousOn (cx.prodMk continuousOn_id))).mul cu
  have Gc:ContinuousOn (fun y=>y*G y) (Ioo (-r) r):=continuousOn_id.mul cg
  have dP:=fill_derivative_at_zero r0 cP Gc mom
  intro y hy yn
  have path:MapsTo (fun t:ℝ=>t*y) (Icc (0:ℝ) 1) (Ioo (-r) r):=by
    intro t ht
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (abs_lt.2 hy)
  have D(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt (fun t=>P (t*y)) (y^2*(t*G (t*y))) t :=by
    have h:HasDerivAt (fun t:ℝ=>t*y) y t:=by
      simpa using (hasDerivAt_id t).mul_const y
    have A:HasDerivAt (fun t=>P (t*y)) ((t*y*G (t*y))*y) t:=(dP _ (path ht)).scomp t h
    convert A using 1
    ring
  have E:ContinuousOn (fun t:ℝ=>y^2*(t*G (t*y))) (Icc 0 1):=
    continuousOn_const.mul (continuousOn_id.mul (cg.comp (continuous_id.mul continuous_const).continuousOn path))
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (cP.comp (continuous_id.mul continuous_const).continuousOn path) D (E.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul,one_mul,zero_mul] at I
  change y^2*integratedGraphSource (graphSource μ H) x u y=P y-P 0 at I
  change _ = y*H (x y,y)*u y-0*H (x 0,0)*u 0 at I
  have H0:0<H (x y,y):=pos y hy
  field_simp [yn,H0.ne']
  apply mul_left_cancel₀ yn
  dsimp [P,graphMomentum] at I
  nlinarith only [I]

/-- The actual graph momentum equation forces the smooth regularized
equation for u away from zero. Its integral quotient removes the
singularity, allowing smooth continuation by the previous module. -/
theorem regularized_axis_graph_rate {μ:ℝ} {H:Plane→ℝ} {x u:ℝ→ℝ} {y du:ℝ}
    (hn:y≠0) (hH:DifferentiableAt ℝ H (x y,y)) (H0:0<H (x y,y))
    (dx:HasDerivAt x (graphSlope μ (axisGraphJet x u y)) y)
    (dU:HasDerivAt u du y)
    (mom:HasDerivAt (graphMomentum H x u) (y*graphSource μ H (axisGraphJet x u y)) y)
    (quot:u y/y=integratedGraphSource (graphSource μ H) x u y / H (x y,y)) :
    HasDerivAt u
      (graphRegularRate μ H (axisGraphJet x u y)-
        graphInverseFactor H (axisGraphJet x u y)*integratedGraphSource (graphSource μ H) x u y) y := by
  let A:=graphSlope μ (axisGraphJet x u y)
  let Z:=H (x y,y)
  let G:=graphSource μ H (axisGraphJet x u y)
  let J:=integratedGraphSource (graphSource μ H) x u y
  let dH:=orbitD 0 H (x y,y)*A+orbitD 1 H (x y,y)
  have D:HasDerivAt (fun t=>H (x t,t)) dH y := by
    have C:=hH.hasFDerivAt.comp_hasDerivAt y (dx.prodMk (hasDerivAt_id y))
    change HasDerivAt (fun t=>H (x t,t)) _ y at C
    convert C using 1
    change dH=fderiv ℝ H (x y,y) (A,1)
    rw [show ((A,1):Plane)=A•planarBasis 0+planarBasis 1 by ext <;> simp [planarBasis],
      map_add,map_smul]
    change _=A*orbitD 0 H (x y,y)+orbitD 1 H (x y,y)
    dsimp [dH];ring
  have P:=(((hasDerivAt_id y).mul D).mul dU)
  change HasDerivAt (graphMomentum H x u) _ y at P
  have E:=mom.unique P
  change y*G=(Z+y*dH)*u y+(y*Z)*du at E
  change u y/y=J/Z at quot
  have q:=div_eq_div_iff hn H0.ne' |>.1 quot
  have eq:du=(G-u y*dH)/Z-Z⁻¹*J := by
    field_simp [H0.ne']
    apply (mul_left_cancel₀ hn)
    nlinarith only [E,q]
  convert dU using 1
  change (G-u y*dH)/Z-Z⁻¹*J=du
  exact eq.symm

/-- Smooth extension of the actual axis length graph and its
normalized tangential momentum, once its continuous signed graph
coordinates have been obtained from the distance-minimizing arc.
All coefficients are the derivatives of the actual smooth density
factor H. -/
theorem axis_graph_smooth_from_momentum {μ r:ℝ} (hm:μ≠0) (r0:0<r)
    {H:Plane→ℝ} (hH:ContDiff ℝ ∞ H) {x u:ℝ→ℝ}
    (cx:ContinuousOn x (Ioo (-r) r)) (cu:ContinuousOn u (Ioo (-r) r))
    (pos:∀y∈Ioo (-r) r,0<H (x y,y)) (smallU:∀y∈Ioo (-r) r,|u y|<1)
    (dx:∀y∈Ioo (-r) r,y≠0→HasDerivAt x (graphSlope μ (axisGraphJet x u y)) y)
    (du:∀y∈Ioo (-r) r,y≠0→DifferentiableAt ℝ u y)
    (mom:∀y∈Ioo (-r) r,y≠0→HasDerivAt (graphMomentum H x u)
      (y*graphSource μ H (axisGraphJet x u y)) y) :
    ContDiffOn ℝ ∞ x (Ioo (-r) r) ∧ ContDiffOn ℝ ∞ u (Ioo (-r) r) := by
  let Q:Set Triple:={z|0<H (z.1,z.2.2) ∧ |z.2.1|<1}
  have slot:ContDiff ℝ ∞ (fun z:Triple=>(z.1,z.2.2)):=
    contDiff_fst.prodMk contDiff_snd.snd
  have h0:ContDiff ℝ ∞ (fun z:Triple=>H (z.1,z.2.2)):=hH.comp slot
  have hD(i:OrbitSlot):ContDiff ℝ ∞ (fun z:Triple=>orbitD i H (z.1,z.2.2)):=
    ((hH.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=planarBasis i))).comp slot
  have root:∀z∈Q,0<1-z.2.1^2:=by
    intro z hz
    have q:|z.2.1|<1:=hz.2
    have h:= (sq_lt_sq₀ (abs_nonneg z.2.1) (show 0≤(1:ℝ) by norm_num)).2 q
    rw [sq_abs] at h
    nlinarith only [h]
  have sr:ContDiffOn ℝ ∞ (fun z:Triple=>Real.sqrt (1-z.2.1^2)) Q:=
    (contDiffOn_const.sub (contDiff_snd.fst.contDiffOn.pow 2)).sqrt (fun z hz=>(root z hz).ne')
  have nz:∀z∈Q,μ*Real.sqrt (1-z.2.1^2)≠0:=
    fun z hz=>mul_ne_zero hm (Real.sqrt_pos.2 (root z hz)).ne'
  have As:ContDiffOn ℝ ∞ (graphSlope μ) Q:=
    contDiff_snd.fst.contDiffOn.div (contDiffOn_const.mul sr) nz
  have Gs:ContDiffOn ℝ ∞ (graphSource μ H) Q:=
    (hD 0).contDiffOn.div (contDiffOn_const.mul sr) nz
  have Cs:ContDiffOn ℝ ∞ (graphInverseFactor H) Q:=
    h0.contDiffOn.inv (fun z hz=>hz.1.ne')
  have Bs:ContDiffOn ℝ ∞ (graphRegularRate μ H) Q:=
    (Gs.sub (contDiff_snd.fst.contDiffOn.mul (((hD 0).contDiffOn.mul As).add (hD 1).contDiffOn))).div
      h0.contDiffOn (fun z hz=>hz.1.ne')
  have inQ:∀y∈Ioo (-r) r,axisGraphJet x u y∈Q:=fun y hy=>⟨pos y hy,smallU y hy⟩
  have psi:ContinuousOn (axisGraphJet x u) (Ioo (-r) r):=cx.prodMk (cu.prodMk continuousOn_id)
  have q:=integrated_axis_momentum r0 cx cu hH.continuous pos (Gs.continuousOn.comp psi inQ) mom
  exact axisGraph_smooth r0 cx cu As Bs Cs Gs inQ dx
    (fun y hy yn=>regularized_axis_graph_rate yn (hH.differentiable (by simp) _) (pos y hy)
      (dx y hy yn) (du y hy yn).hasDerivAt (mom y hy yn) (q y hy yn))

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
