/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeOpticalFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # A bounded product-time interval confines the true optical curves

The separated lapse and the optical unit identity give the actual
coordinate velocity bound. Monotonicity against the integrated
positive time factor confines the whole compact meridian to one
closed physical box. The positive lapse on that box bounds affine
time and actual velocities. This is not an assertion about an
undefined maximal trajectory or its extension. -/

@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => (ℝ × ℝ)
local notation "D∞" => (Set.prod (univ:Set ℝ) (Icc (0:ℝ) Real.pi))

/-- The actual product norm of an optical unit vector in the
physical coordinates is bounded by the positive lapse times the
inverse physical conformal factor. -/
theorem optical_unit_physical_norm_le {σ U:Plane→ℝ}{q v:Plane}{B:ℝ}
    (u0:0<U q)(hσ:-B≤σ q)
    (unit:conformalAreaPair 1 (fun p=>σ p-Real.log (U p)) q v v=1):
    ‖v‖≤Real.exp B*U q := by
  have E:Real.exp (2*(σ q-Real.log (U q)))*(v.1^2+v.2^2)=1:=by
    unfold conformalAreaPair at unit
    simp only [smul_apply,smul_eq_mul,flatAreaPair_apply] at unit
    convert unit using 1
    ring
  let c:=Real.exp (-σ q)*U q
  have c0:0≤c:=mul_nonneg (Real.exp_pos _).le u0.le
  have G:Real.exp (2*(σ q-Real.log (U q)))*c^2=1:=by
    rw [show 2*(σ q-Real.log (U q))=(2:ℕ)*(σ q-Real.log (U q)) by norm_num,
      Real.exp_nat_mul,Real.exp_sub,Real.exp_log u0]
    dsimp [c]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos (σ q)).ne',u0.ne']
  have sq:v.1^2+v.2^2=c^2:=mul_left_cancel₀ (Real.exp_pos _).ne' (E.trans G.symm)
  have x:|v.1|≤c:=by
    apply (sq_le_sq₀ (abs_nonneg _) c0).mp
    rw [sq_abs]
    nlinarith only [sq,sq_nonneg v.2]
  have y:|v.2|≤c:=by
    apply (sq_le_sq₀ (abs_nonneg _) c0).mp
    rw [sq_abs]
    nlinarith only [sq,sq_nonneg v.1]
  have C: c≤Real.exp B*U q:=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hσ])) u0.le
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (x.trans C) (y.trans C)

/-- The actual bound for displacement by a positive time factor.
Only derivatives and monotonicity on the common real interval are
used, not an independently chosen path parametrization. -/
theorem weighted_time_displacement {I:Set ℝ}(Ic:Convex ℝ I)
    {χ f g d:ℝ→ℝ}{M:ℝ}(_hM:0≤M)
    (hχ:∀t∈I,HasDerivAt χ (f t) t)(hf:∀t∈I,0≤f t)
    (hg:∀t∈I,HasDerivAt g (d t) t)(hd:∀t∈I,|d t|≤M*f t)
    {s t:ℝ}(hs:s∈I)(ht:t∈I):
    |g t-g s|≤M*|χ t-χ s| := by
  let P:=fun t:ℝ=>M*χ t+g t
  let Q:=fun t:ℝ=>M*χ t-g t
  have Pd(t:ℝ)(ht:t∈I):HasDerivAt P (M*f t+d t) t:=
    ((hχ t ht).const_mul M).add (hg t ht)
  have Qd(t:ℝ)(ht:t∈I):HasDerivAt Q (M*f t-d t) t:=
    ((hχ t ht).const_mul M).sub (hg t ht)
  have Pc:MonotoneOn P I:=by
    apply monotoneOn_of_deriv_nonneg Ic (fun t ht=>(Pd t ht).continuousAt.continuousWithinAt)
    · intro t ht;exact (Pd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hi:=interior_subset ht
      rw [(Pd t hi).deriv]
      linarith only [(abs_le.mp (hd t hi)).1]
  have Qc:MonotoneOn Q I:=by
    apply monotoneOn_of_deriv_nonneg Ic (fun t ht=>(Qd t ht).continuousAt.continuousWithinAt)
    · intro t ht;exact (Qd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hi:=interior_subset ht
      rw [(Qd t hi).deriv]
      exact sub_nonneg.mpr (abs_le.mp (hd t hi)).2
  have χc:MonotoneOn χ I:=by
    apply monotoneOn_of_deriv_nonneg Ic (fun t ht=>(hχ t ht).continuousAt.continuousWithinAt)
    · intro t ht;exact (hχ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht;rw [(hχ t (interior_subset ht)).deriv];exact hf t (interior_subset ht)
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (χc hs ht h))]
    apply abs_le.mpr
    have A:=Pc hs ht h
    have B:=Qc hs ht h
    dsimp [P] at A
    dsimp [Q] at B
    constructor <;> linarith only [A,B]
  · rw [abs_of_nonpos (sub_nonpos.mpr (χc ht hs h))]
    apply abs_le.mpr
    have A:=Pc ht hs h
    have B:=Qc ht hs h
    dsimp [P] at A
    dsimp [Q] at B
    constructor <;> linarith only [A,B]

/-- Conditional physical confinement on a bounded product-time
interval. The closed principal strip and the literal positive
separated lapse are retained as hypotheses; positions, lapse
bounds, affine time and velocities are conclusions. -/
theorem infinite_optical_product_bounded_window {I:Set ℝ}(_Io:IsOpen I)(Ic:Convex ℝ I)
    (h0:(0:ℝ)∈I){B A L:ℝ}(hA:0<A)(hL:0≤L)
    (σ U:Plane→ℝ)(hUc:ContinuousOn U D∞)
    (hU:∀q∈D∞,0<U q)(hσ:∀q∈D∞,-B≤σ q)
    (α f χ:ℝ→ℝ)(hα:∀s∈Icc (0:ℝ) 1,0<α s∧α s≤A)
    (hf:∀t∈I,0<f t)(hχ:∀t∈I,HasDerivAt χ (f t) t)
    (hχbound:∀t∈I,|χ t-χ 0|≤L)
    (φ:Plane→Plane)
    (hreg:∀z∈Icc (0:ℝ) 1×ˢ I,ContDiffAt ℝ 1 φ z)
    (himage:MapsTo φ (Icc (0:ℝ) 1×ˢ I) D∞)
    (hprod:∀z∈Icc (0:ℝ) 1×ˢ I,U (φ z)=α z.1*f z.2)
    (hunit:∀z∈Icc (0:ℝ) 1×ˢ I,
      conformalAreaPair 1 (fun p=>σ p-Real.log (U p)) (φ z) (planeD 1 φ z) (planeD 1 φ z)=1):
    ∃X≥0,∃m>0,∃P>0,
      let K:=Icc (-X) X×ˢ Icc (0:ℝ) Real.pi
      IsCompact K∧
      (∀q∈K,m≤U q∧U q≤P)∧
      (∀z∈Icc (0:ℝ) 1×ˢ I,φ z∈K∧‖planeD 1 φ z‖≤Real.exp B*P)∧
      ∀t∈I,m/A≤f t∧|t|≤A*L/m := by
  let M:=Real.exp B*A
  have M0:0≤M:=mul_nonneg (Real.exp_pos _).le hA.le
  have speed(z:Plane)(hz:z∈Icc (0:ℝ) 1×ˢ I):
      ‖planeD 1 φ z‖≤Real.exp B*U (φ z):=
    optical_unit_physical_norm_le (hU _ (himage hz)) (hσ _ (himage hz)) (hunit z hz)
  have sb(z:Plane)(hz:z∈Icc (0:ℝ) 1×ˢ I):‖planeD 1 φ z‖≤M*f z.2:=by
    calc ‖planeD 1 φ z‖≤Real.exp B*U (φ z):=speed z hz
      _ =Real.exp B*α z.1*f z.2:=by rw [hprod z hz];ring
      _ ≤_:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hα z.1 hz.1).2 (Real.exp_pos _).le) (hf _ hz.2).le
  have xdisp(s t:ℝ)(hs:s∈Icc (0:ℝ) 1)(ht:t∈I):
      |(φ (s,t)).1-(φ (s,0)).1|≤M*L:=by
    have D(r:ℝ)(hr:r∈I):HasDerivAt (fun τ:ℝ=>(φ (s,τ)).1) (planeD 1 φ (s,r)).1 r:=
      (planeD_time_section ((hreg (s,r) ⟨hs,hr⟩).differentiableAt (by norm_num))).fst
    have bd(r:ℝ)(hr:r∈I):|(planeD 1 φ (s,r)).1|≤M*f r:=
      (show |(planeD 1 φ (s,r)).1|≤‖planeD 1 φ (s,r)‖ from
        by rw [Prod.norm_def,Real.norm_eq_abs];exact le_max_left _ _).trans (sb (s,r) ⟨hs,hr⟩)
    exact (weighted_time_displacement Ic M0 hχ (fun t ht=>(hf t ht).le) D bd h0 ht).trans
      (mul_le_mul_of_nonneg_left (hχbound t ht) M0)
  let x₀:=fun s:ℝ=>|(φ (s,0)).1|
  have xc:ContinuousOn x₀ (Icc (0:ℝ) 1):=by
    intro s hs
    have G:ContinuousAt (fun t:ℝ=>(t,(0:ℝ))) s:=(continuous_id.prodMk continuous_const).continuousAt
    have H:ContinuousAt (fun t:ℝ=>φ (t,0)) s:=
      ContinuousAt.comp (f:=fun t:ℝ=>(t,(0:ℝ))) (x:=s) (hreg (s,0) ⟨hs,h0⟩).continuousAt G
    exact H.fst.abs.continuousWithinAt
  obtain ⟨s₀,hs₀,hmax⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,zero_le_one⟩) xc
  let X:=x₀ s₀+M*L
  have X0:0≤X:=add_nonneg (abs_nonneg _) (mul_nonneg M0 hL)
  let K:=Icc (-X) X×ˢ Icc (0:ℝ) Real.pi
  have Kc:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have Kne:K.Nonempty:=⟨(0,0),⟨neg_nonpos.mpr X0,X0⟩,le_rfl,Real.pi_pos.le⟩
  have KD:K⊆D∞:=fun q hq=>⟨mem_univ _,hq.2⟩
  have im(z:Plane)(hz:z∈Icc (0:ℝ) 1×ˢ I):φ z∈K:=by
    have x:|(φ z).1|≤X:=by
      calc |(φ z).1|=|((φ z).1-(φ (z.1,0)).1)+(φ (z.1,0)).1|:=by ring_nf
        _ ≤_:=abs_add_le _ _
        _ ≤_:=add_le_add (xdisp z.1 z.2 hz.1 hz.2) (hmax hz.1) |>.trans_eq (by ring)
    exact ⟨abs_le.mp x,(himage hz).2⟩
  obtain ⟨qmin,hqmin,lo⟩:=Kc.exists_isMinOn Kne (hUc.mono KD)
  obtain ⟨qmax,hqmax,hi⟩:=Kc.exists_isMaxOn Kne (hUc.mono KD)
  let m:=U qmin
  let P:=U qmax
  have m0:0<m:=hU _ (KD hqmin)
  have P0:0<P:=hU _ (KD hqmax)
  have flo(t:ℝ)(ht:t∈I):m/A≤f t:=by
    have z0:(0,t)∈Icc (0:ℝ) 1×ˢ I:=⟨⟨le_rfl,zero_le_one⟩,ht⟩
    have lower:m≤U (φ (0,t)):=lo (im _ z0)
    rw [hprod _ z0] at lower
    have E:α 0*f t≤A*f t:=mul_le_mul_of_nonneg_right (hα 0 z0.1).2 (hf t ht).le
    apply (div_le_iff₀ hA).2
    rw [mul_comm]
    exact lower.trans E
  have time(t:ℝ)(ht:t∈I):|t|≤A*L/m:=by
    have M'0:0≤A/m:=div_nonneg hA.le m0.le
    have d(r:ℝ)(hr:r∈I):|1|≤A/m*f r:=by
      have H:=mul_le_mul_of_nonneg_left (flo r hr) M'0
      have E:A/m*(m/A)=1:=by field_simp [hA.ne',m0.ne']
      rw [E] at H
      simpa only [abs_one] using H
    have H:=weighted_time_displacement Ic M'0 hχ (fun r hr=>(hf r hr).le)
      (fun r _=>hasDerivAt_id r) d h0 ht
    change |t-0|≤A/m*|χ t-χ 0| at H
    rw [sub_zero] at H
    calc |t|≤A/m*|χ t-χ 0|:=H
      _ ≤A/m*L:=mul_le_mul_of_nonneg_left (hχbound t ht) M'0
      _ =_:=by ring
  refine ⟨X,X0,m,m0,P,P0,Kc,fun q hq=>⟨lo hq,hi hq⟩,?_,fun t ht=>⟨flo t ht,time t ht⟩⟩
  intro z hz
  exact ⟨im z hz,(speed z hz).trans (mul_le_mul_of_nonneg_left (hi (im z hz)) (Real.exp_pos _).le)⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
