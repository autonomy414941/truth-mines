module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisDistanceSquare
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # A smooth square-root reparametrization of the genuine meridian

The distance square factor yields an ordinary inverse-function
theorem at the axis. The resulting signed graph curve is a real
smooth extension of the one-sided distance geodesic, with zero
longitudinal derivative and nonzero transverse derivative. -/
@[expose] public noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem signed_square_root_meridian {r:ℝ}(r0:0<r)
    {A X η:ℝ→ℝ}{γ:ℝ→Plane}(As:ContDiffAt ℝ ∞ A 0)(A0:0<A 0)
    (Xs:ContDiffAt ℝ ∞ X 0)(evenX:Function.Even X)
    (factor:∀y∈Ioo 0 r,η y=y^2*A y)
    (actual:∀y∈Ioo 0 r,γ (η y)=(X y,y)):
    ∃β:ℝ→Plane,ContDiffAt ℝ ∞ β 0∧β 0=(X 0,0)∧
      HasDerivAt β (0,(Real.sqrt (A 0))⁻¹) 0∧
      (∀ᶠ t in 𝓝[>] (0:ℝ),γ (t^2)=β t) := by
  let h:=fun y:ℝ=>y*Real.sqrt (A y)
  let w:=Real.sqrt (A 0)
  have w0:0<w:=Real.sqrt_pos.2 A0
  have hs:ContDiffAt ℝ ∞ h 0:=contDiffAt_id.mul (As.sqrt A0.ne')
  have hz:h 0=0:=by simp [h]
  have dh:HasDerivAt h w 0:=by
    have H:=((hasDerivAt_id (0:ℝ)).mul (((As.sqrt A0.ne').differentiableAt (by simp)).hasDerivAt))
    change HasDerivAt (id * fun y=>Real.sqrt (A y)) w 0
    convert H using 1
    simp [w]
  let d:=dh.hasFDerivAt_equiv w0.ne'
  let z:=hs.localInverse d (by simp)
  have zs:ContDiffAt ℝ ∞ z 0:=by rw [←hz];exact hs.to_localInverse d (by simp)
  have L:∀ᶠ a in 𝓝 (0:ℝ),z (h a)=a:= (hs.hasStrictFDerivAt' d (by simp)).eventually_left_inverse
  have R:∀ᶠ a in 𝓝 (0:ℝ),h (z a)=a:=by
    rw [←hz]
    exact (hs.hasStrictFDerivAt' d (by simp)).eventually_right_inverse
  have z0:z 0=0:=by simpa only [hz] using L.self_of_nhds
  have zd:HasDerivAt z w⁻¹ 0:=by
    have zd0:HasDerivAt z (deriv z 0) 0:=(zs.differentiableAt (by simp)).hasDerivAt
    have C:HasDerivAt (z∘h) (deriv z 0*w) 0:=zd0.comp_of_eq 0 dh hz.symm
    have LE:z∘h=ᶠ[𝓝 (0:ℝ)] id:=L
    have D:HasDerivAt id (deriv z 0*w) 0:=C.congr_of_eventuallyEq LE.symm
    have e:deriv z 0*w=1:=D.unique (hasDerivAt_id 0)
    have Ez:deriv z 0=1/w:=(eq_div_iff w0.ne').mpr e
    simpa only [Ez,one_div] using zd0
  have dx:=Xs.differentiableAt (by simp) |>.hasDerivAt
  have DX:deriv X 0=0:=by
    have Q:HasDerivAt (fun t:ℝ=>-t) (-1) 0:=by
      change HasDerivAt (-id) (-1) 0
      exact (hasDerivAt_id (0:ℝ)).neg
    have H:HasDerivAt (fun t=>X (-t)) (deriv X 0*(-1)) 0:=dx.comp_of_eq 0 Q (by simp)
    have E:(fun t=>X (-t))=X:=funext evenX
    rw [E] at H
    linarith only [H.unique dx]
  let β:=fun t:ℝ=>(X (z t),z t)
  have bs:ContDiffAt ℝ ∞ β 0:=((show ContDiffAt ℝ ∞ X (z 0) by rw [z0];exact Xs).comp 0 zs).prodMk zs
  have β0:β 0=(X 0,0):=by simp only [β,z0]
  have βd:HasDerivAt β (0,w⁻¹) 0:=by
    have T:HasDerivAt (X∘z) 0 0:=by simpa only [DX,zero_mul] using dx.comp_of_eq 0 zd z0.symm
    exact HasDerivAt.prodMk T zd
  refine ⟨β,bs,β0,βd,?_⟩
  have win:∀ᶠ t in 𝓝 (0:ℝ),z t∈Ioo (-r) r:=by
    apply zs.continuousAt.tendsto.eventually
    rw [z0];exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr r0,r0⟩
  have Apos:∀ᶠ t in 𝓝 (0:ℝ),0<A (z t):=by
    have C:ContinuousAt (fun t=>A (z t)) 0:=
      (show ContinuousAt A (z 0) by rw [z0];exact As.continuousAt).comp zs.continuousAt
    exact C.tendsto.eventually (eventually_gt_nhds (by rw [z0];exact A0))
  filter_upwards [self_mem_nhdsWithin,R.filter_mono nhdsWithin_le_nhds,
    win.filter_mono nhdsWithin_le_nhds,Apos.filter_mono nhdsWithin_le_nhds] with t t0 ht zwin pos
  have tp:0<t:=t0
  have zpos:0<z t:=by
    have H:z t*Real.sqrt (A (z t))=t:=ht
    apply pos_of_mul_pos_left (_:0<z t*Real.sqrt (A (z t))) (Real.sqrt_nonneg _)
    rwa [H]
  have zs':z t∈Ioo 0 r:=⟨zpos,zwin.2⟩
  have E:η (z t)=t^2:=by
    calc η (z t)=z t^2*A (z t):=factor _ zs'
         _=(h (z t))^2:=by dsimp [h];rw [mul_pow,Real.sq_sqrt pos.le]
         _=t^2:=congrArg (fun x:ℝ=>x^2) ht
  rw [←E,actual _ zs']

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
