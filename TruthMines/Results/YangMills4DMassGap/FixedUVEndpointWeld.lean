/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.FixedUVStability
public import TruthMines.Results.YangMills4DMassGap.FixedUVEndpoint
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.Duality
import Mathlib.Tactic

/-! # Fixed-endpoint comparison for actual Wilson partitions

The physical conclusions are conditional on the real two-trajectory
comparison, global control of the effective interaction differences
at the selected ultraviolet endpoint, and exact partition-preserving
blocking. Retuning the input bare sequence is not performed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.TwoSeam
open TruthMines.Results.YangMills4DMassGap.TwoTrajectory
namespace TruthMines.Results.YangMills4DMassGap.FixedUV

variable {E:ℕ→Type*}[∀j,NormedAddCommGroup (E j)]

structure UVCoordinates (E:ℕ→Type*) where
  marginal : ℕ→ℕ→ℝ
  irrelevant : ∀ _N j:ℕ,E j

namespace UVCoordinates
def D (X:UVCoordinates E)(N m j:ℕ):ℝ:=|X.marginal N j-X.marginal m j|
def U (X:UVCoordinates E)(N m j:ℕ):ℝ:=‖X.irrelevant N j-X.irrelevant m j‖
omit [∀j,NormedAddCommGroup (E j)] in
theorem D_nonneg (X:UVCoordinates E)(N m j:ℕ):0≤X.D N m j:=abs_nonneg _
theorem U_nonneg (X:UVCoordinates E)(N m j:ℕ):0≤X.U N m j:=norm_nonneg _
end UVCoordinates

theorem wilsonAction_one_abs_le_sites {L:Fin 4→ℕ}[∀i,NeZero (L i)](x:GaugeConfig 2 L):
    |wilsonAction 1 x|≤12*(Fintype.card (Site4D L):ℝ):=by
  have H:=abs_wilsonAction_le 1 x
  rw [Wegner.card_plaquette4D] at H
  push_cast at H ⊢
  norm_num at H ⊢
  linarith

theorem action_decomposition_difference {Q R R' b b' V δ:ℝ}
    (_hV:0≤V)(hQ:|Q|≤12*V)(hR:|R-R'|≤V*δ):
    |(b*Q+R)-(b'*Q+R')|≤V*(12*|b-b'|+δ):=by
  rw [show b*Q+R-(b'*Q+R')=(b-b')*Q+(R-R') by ring]
  calc
    _≤|(b-b') * Q|+|R-R'|:=abs_add_le _ _
    _≤|b-b'| * (12*V)+V*δ:=by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hQ (abs_nonneg _)) hR
    _=_:=by ring

variable {beta:ℕ→ℝ}{h:ℕ}

/-- Actual endpoint remainder functions in the two shapes.
Their norm control is an input of the global effective interaction
description, not an inference from a small-field norm alone. -/
structure EndpointNormRealization (F:FixedEndpointActions beta h)(X:UVCoordinates E) where
  shortRemainder : ∀ _N p:ℕ,GaugeConfig 2 (retainedShortLengths p)→ℝ
  doubleRemainder : ∀ _N p:ℕ,GaugeConfig 2 (retainedDoubleLengths p)→ℝ
  short_decompose : ∀ N≥h,∀p x,F.shortAction N p x=
    X.marginal N h*wilsonAction 1 x+shortRemainder N p x
  double_decompose : ∀ N≥h,∀p x,F.doubleAction N p x=
    X.marginal N h*wilsonAction 1 x+doubleRemainder N p x
  short_control : ∀ m≥h,∀N≥m,∀p x,|shortRemainder N p x-shortRemainder m p x|≤
    shortVolume (dyadicSide p)*X.U N m h
  double_control : ∀ m≥h,∀N≥m,∀p x,|doubleRemainder N p x-doubleRemainder m p x|≤
    doubleVolume (dyadicSide p)*X.U N m h

namespace EndpointNormRealization
variable {F:FixedEndpointActions beta h}{X:UVCoordinates E}

theorem short_action_bound (R:EndpointNormRealization F X){m N:ℕ}(hm:h≤m)(hN:m≤N)(p:ℕ)
    (x:GaugeConfig 2 (retainedShortLengths p)):
    |F.shortAction N p x-F.shortAction m p x|≤
      shortVolume (dyadicSide p)*(12*X.D N m h+X.U N m h):=by
  rw [R.short_decompose N (hm.trans hN),R.short_decompose m hm]
  unfold UVCoordinates.D
  apply action_decomposition_difference (by unfold shortVolume;positivity) _ (R.short_control m hm N hN p x)
  simpa only [retainedShort_volume] using wilsonAction_one_abs_le_sites x

theorem double_action_bound (R:EndpointNormRealization F X){m N:ℕ}(hm:h≤m)(hN:m≤N)(p:ℕ)
    (x:GaugeConfig 2 (retainedDoubleLengths p)):
    |F.doubleAction N p x-F.doubleAction m p x|≤
      doubleVolume (dyadicSide p)*(12*X.D N m h+X.U N m h):=by
  rw [R.double_decompose N (hm.trans hN),R.double_decompose m hm]
  unfold UVCoordinates.D
  apply action_decomposition_difference (by unfold doubleVolume;positivity) _ (R.double_control m hm N hN p x)
  simpa only [retainedDouble_volume] using wilsonAction_one_abs_le_sites x

theorem comparison (R:EndpointNormRealization F X)(hbeta:∀N,0≤beta N)
    {m N q r:ℕ}(hm:h≤m)(hN:m≤N)(hgeom:m≤q+r+h):
    |wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q+r)) (hbeta N)-
      wilsonTwoBoxAlpha 2 (dyadicSide (q+r)) (hbeta m)|≤
      32*(dyadicSide (endpointIndex h m q r):ℝ)^4*(12*X.D N m h+X.U N m h):=
  F.bare_defect_comparison hbeta hm hN hgeom
    (R.short_action_bound hm hN _) (R.double_action_bound hm hN _)

end EndpointNormRealization

/-- The original pointwise initial estimates (15) may be converted
to the normalized m-dependent estimates whenever the positive
reference coupling and its logarithm are comparable. -/
theorem initial_rate_of_coupling {D U D₀ U₀ b c k ν:ℝ}{m:ℕ}
    (hm:1≤m)(hb:0<b)(hc:0<c)(hk:0≤k)(hν:0≤ν)
    (hD₀:0≤D₀)(hU₀:0≤U₀)(hcomp:c*(m:ℝ)≤b)
    (hlog₀:0≤Real.log b)(hlog:Real.log b≤k*Real.log (m:ℝ))
    (hD:D≤D₀/b)(hU:U≤U₀*(Real.log b)^ν/Real.sqrt b):
    D≤(D₀/c)/(m:ℝ) ∧
    U≤(U₀*k^ν/Real.sqrt c)*(Real.log (m:ℝ))^ν/Real.sqrt (m:ℝ):=by
  have hm':0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hs:0<Real.sqrt c:=Real.sqrt_pos.2 hc
  have ht:0<Real.sqrt (m:ℝ):=Real.sqrt_pos.2 hm'
  have hpow:Real.log b^ν≤k^ν*Real.log (m:ℝ)^ν:=by
    rw [←Real.mul_rpow hk (Real.log_nonneg (by exact_mod_cast hm))]
    exact Real.rpow_le_rpow hlog₀ hlog hν
  constructor
  · calc
      _≤D₀/b:=hD
      _≤D₀/(c*(m:ℝ)):=div_le_div_of_nonneg_left hD₀ (mul_pos hc hm') hcomp
      _=_:=by ring
  · calc
      _≤U₀*(Real.log b)^ν/Real.sqrt b:=hU
      _≤U₀*(k^ν*Real.log (m:ℝ)^ν)/Real.sqrt b:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hU₀) (by positivity)
      _≤U₀*(k^ν*Real.log (m:ℝ)^ν)/Real.sqrt (c*(m:ℝ)):=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (mul_pos hc hm')) (Real.sqrt_le_sqrt hcomp)
      _=_:=by rw [Real.sqrt_mul hc.le];ring

/-- Linear comparability of the positive reference coupling to m
implies the initial normalization, including the real logarithmic
loss. The constants are independent of the paired cutoffs. -/
theorem normalize_initial_estimates (X:UVCoordinates E)(beta:ℕ→ℝ)(m₀:ℕ)
    {c Cb D₀ U₀ ν:ℝ}(hc:0<c)(hCb:1≤Cb)(hD₀:0≤D₀)(hU₀:0≤U₀)(hν:0≤ν)
    (hcomp:∀m≥m₀,c*(m:ℝ)≤beta m∧beta m≤Cb*(m:ℝ))
    (hD:∀m≥m₀,∀N≥m,X.D N m m≤D₀/beta m)
    (hU:∀m≥m₀,∀N≥m,X.U N m m≤U₀*(Real.log (beta m))^ν/Real.sqrt (beta m)):
    ∃m₁≥m₀,∃D₁≥0,∃U₁≥0,∀m≥m₁,∀N≥m,
      X.D N m m≤D₁/(m:ℝ) ∧ X.U N m m≤U₁*(Real.log (m:ℝ))^ν/Real.sqrt (m:ℝ):=by
  let k:=1+Real.log Cb
  have hlogCb:0≤Real.log Cb:=Real.log_nonneg hCb
  have hk:0≤k:=by dsimp [k];linarith
  have hlarge:∀ᶠm:ℕ in atTop,1≤Real.log (m:ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨mLog,hmLog⟩:=eventually_atTop.mp hlarge
  obtain ⟨mLin,hmLin⟩:=exists_nat_gt (1/c)
  let m₁:=max m₀ (max 1 (max mLog mLin))
  refine ⟨m₁,le_max_left _ _,D₀/c,by positivity,U₀*k^ν/Real.sqrt c,by positivity,?_⟩
  intro m hm N hN
  have hm₀:m₀≤m:=(le_max_left _ _).trans hm
  have hm1:1≤m:=by dsimp [m₁] at hm;omega
  have hmLog':mLog≤m:=by dsimp [m₁] at hm;omega
  have hmLin':mLin≤m:=by dsimp [m₁] at hm;omega
  have hmp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hmb:1/c≤(m:ℝ):=hmLin.le.trans (by exact_mod_cast hmLin')
  have hβ:1≤beta m:=by
    have H:1≤(m:ℝ)*c:=(div_le_iff₀ hc).mp hmb
    linarith [(hcomp m hm₀).1]
  have hlog:Real.log (beta m)≤k*Real.log (m:ℝ):=by
    calc
      _≤Real.log (Cb*(m:ℝ)):=Real.log_le_log (by linarith) (hcomp m hm₀).2
      _=Real.log Cb+Real.log (m:ℝ):=Real.log_mul (by linarith) hmp.ne'
      _≤_:=by
        dsimp [k]
        nlinarith [mul_nonneg hlogCb (sub_nonneg.mpr (hmLog m hmLog'))]
  exact initial_rate_of_coupling hm1 (by linarith) hc hk hν hD₀ hU₀ (hcomp m hm₀).1
    (Real.log_nonneg hβ) hlog (hD m hm₀ N hN) (hU m hm₀ N hN)

/-- The actual Theorem 3 comparison at selected moving depths,
with the finite endpoint family and full feedback conditions. -/
theorem fixed_uv_comparison (F:FixedEndpointActions beta h)(X:UVCoordinates E)
    (R:EndpointNormRealization F X)(hbeta:∀N,0≤beta N)
    (q:ℕ→ℕ)(r Cbox m₀:ℕ)(hh:1≤h)
    {A B C ρ D₀ U₀ ν:ℝ}(hA:0≤A)(hB:0≤B)(hC:0≤C)(hρ:0≤ρ)(hstable:ρ*rootRatio h<1)
    (hD₀:0≤D₀)(hU₀:0≤U₀)
    (hgeom:∀m≥m₀,m≤q m+r+h ∧ q m≤m+Cbox)
    (hinitD:∀m≥m₀,∀N≥m,X.D N m m≤D₀/(m:ℝ))
    (hinitU:∀m≥m₀,∀N≥m,X.U N m m≤U₀*(Real.log (m:ℝ))^ν/Real.sqrt (m:ℝ))
    (hd:∀m≥m₀,∀N≥m,∀j,h≤j→j<m→X.D N m j≤
      (1+A/((j:ℝ)+1)^2)*X.D N m (j+1)+B/Real.sqrt ((j:ℝ)+1)*X.U N m (j+1))
    (hu:∀m≥m₀,∀N≥m,∀j,h≤j→j<m→X.U N m j≤
      ρ*X.U N m (j+1)+C/(((j:ℝ)+1)*Real.sqrt ((j:ℝ)+1))*X.D N m (j+1)):
    ∃K≥0,∀m≥max h m₀,∀N≥m,
      |wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)-
        wilsonTwoBoxAlpha 2 (dyadicSide (q m+r)) (hbeta m)|≤K*uvInitialRate ν m:=by
  obtain ⟨K₀,hK₀,HK⟩:=fixed_endpoint_uv_rate hh hA hB hC hρ hstable hD₀ hU₀
  let V:ℝ:=32*(dyadicSide (Cbox+r+h):ℝ)^4
  have hV:0≤V:=by dsimp [V];positivity
  refine ⟨V*12*K₀,by positivity,?_⟩
  intro m hm N hN
  have hmh:h≤m:=(le_max_left _ _).trans hm
  have hm₀:m₀≤m:=(le_max_right _ _).trans hm
  have H:=HK m hmh (X.D N m) (X.U N m) (fun j _=>X.D_nonneg N m j)
    (fun j _=>X.U_nonneg N m j) (hinitD m hm₀ N hN) (hinitU m hm₀ N hN)
    (hd m hm₀ N hN) (hu m hm₀ N hN)
  have Hvol:32*(dyadicSide (endpointIndex h m (q m) r):ℝ)^4≤V:=by
    unfold V
    gcongr
    have Hnat:dyadicSide (endpointIndex h m (q m) r)≤dyadicSide (Cbox+r+h):=
      endpoint_length_uniform (h:=h) (r:=r) (hgeom m hm₀).2
    exact_mod_cast Hnat
  have He:12*X.D N m h+X.U N m h≤12*(K₀*uvInitialRate ν m):=by
    linarith [X.U_nonneg N m h]
  calc
    _≤32*(dyadicSide (endpointIndex h m (q m) r):ℝ)^4*(12*X.D N m h+X.U N m h):=
      R.comparison hbeta hmh hN (hgeom m hm₀).1
    _≤V*(12*X.D N m h+X.U N m h):=
      mul_le_mul_of_nonneg_right Hvol (add_nonneg (mul_nonneg (by norm_num) (X.D_nonneg N m h)) (X.U_nonneg N m h))
    _≤V*(12*(K₀*uvInitialRate ν m)):=mul_le_mul_of_nonneg_left He hV
    _=_:=by ring

/-- The same comparison from the source's original beta-dependent
initial bounds, without requiring the user of the theorem to
postulate the normalized rate separately. -/
theorem fixed_uv_source_comparison (F:FixedEndpointActions beta h)(X:UVCoordinates E)
    (R:EndpointNormRealization F X)(hbeta:∀N,0≤beta N)
    (q:ℕ→ℕ)(r Cbox m₀:ℕ)(hh:1≤h)
    {A B C ρ D₀ U₀ ν c Cb:ℝ}(hA:0≤A)(hB:0≤B)(hC:0≤C)(hρ:0≤ρ)(hstable:ρ*rootRatio h<1)
    (hD₀:0≤D₀)(hU₀:0≤U₀)(hν:0≤ν)(hc:0<c)(hCb:1≤Cb)
    (hgeom:∀m≥m₀,m≤q m+r+h ∧ q m≤m+Cbox)
    (hcomp:∀m≥m₀,c*(m:ℝ)≤beta m∧beta m≤Cb*(m:ℝ))
    (hinitD:∀m≥m₀,∀N≥m,X.D N m m≤D₀/beta m)
    (hinitU:∀m≥m₀,∀N≥m,X.U N m m≤U₀*(Real.log (beta m))^ν/Real.sqrt (beta m))
    (hd:∀m≥m₀,∀N≥m,∀j,h≤j→j<m→X.D N m j≤
      (1+A/((j:ℝ)+1)^2)*X.D N m (j+1)+B/Real.sqrt ((j:ℝ)+1)*X.U N m (j+1))
    (hu:∀m≥m₀,∀N≥m,∀j,h≤j→j<m→X.U N m j≤
      ρ*X.U N m (j+1)+C/(((j:ℝ)+1)*Real.sqrt ((j:ℝ)+1))*X.D N m (j+1)):
    ∃m₁≥m₀,∃K≥0,∀m≥max h m₁,∀N≥m,
      |wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)-
        wilsonTwoBoxAlpha 2 (dyadicSide (q m+r)) (hbeta m)|≤K*uvInitialRate ν m:=by
  obtain ⟨m₁,hm₁,D₁,hD₁,U₁,hU₁,H⟩:=normalize_initial_estimates X beta m₀ hc hCb hD₀ hU₀ hν hcomp hinitD hinitU
  refine ⟨m₁,hm₁,?_⟩
  exact fixed_uv_comparison F X R hbeta q r Cbox m₁ hh hA hB hC hρ hstable hD₁ hU₁
    (fun m hm=>hgeom m (hm₁.trans hm))
    (fun m hm N hN=>(H m hm N hN).1)
    (fun m hm N hN=>(H m hm N hN).2)
    (fun m hm=>hd m (hm₁.trans hm)) (fun m hm=>hu m (hm₁.trans hm))

/-- Theorem 4's independent exact-matching route, now with its
actual finite endpoint partition consequence. The marginal
coordinates at the fixed endpoint must really agree. -/
theorem matched_uv_comparison (F:FixedEndpointActions beta h)(X:UVCoordinates E)
    (R:EndpointNormRealization F X)(hbeta:∀N,0≤beta N)
    {m N q r Cbox:ℕ}(hm:h≤m)(hN:m≤N)(hgeom:m≤q+r+h)(hq:q≤m+Cbox)
    {a b c ρ K:ℝ}(ha:0<a)(hb:0≤b)(hc:0≤c)(hρ:0<ρ)(hK:0<K)
    (hsep:ρ+c*K<a-b/K)(hσ:ρ+c*K<1)
    (hmatch:X.marginal N h=X.marginal m h)
    (hd:∀j,h≤j→j<m→a*X.D N m (j+1)-b*X.U N m (j+1)≤X.D N m j)
    (hu:∀j,h≤j→j<m→X.U N m j≤c*X.D N m (j+1)+ρ*X.U N m (j+1)):
    |wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q+r)) (hbeta N)-
      wilsonTwoBoxAlpha 2 (dyadicSide (q+r)) (hbeta m)|≤
      32*(dyadicSide (Cbox+r+h):ℝ)^4*(ρ+c*K)^(m-h)*X.U N m m:=by
  have hmatch':X.D N m h=0:=by simp [UVCoordinates.D,hmatch]
  have H:=(matched_endpoint_contraction hm (X.D N m) (X.U N m) ha hb hc hρ hK hsep hσ
     (fun j _=>X.D_nonneg N m j) (fun j _=>X.U_nonneg N m j) hmatch' hd hu).2
  have hv:32*(dyadicSide (endpointIndex h m q r):ℝ)^4≤32*(dyadicSide (Cbox+r+h):ℝ)^4:=by
    gcongr
    have Hnat:dyadicSide (endpointIndex h m q r)≤dyadicSide (Cbox+r+h):=
      endpoint_length_uniform (h:=h) (r:=r) hq
    exact_mod_cast Hnat
  calc
    _≤32*(dyadicSide (endpointIndex h m q r):ℝ)^4*(12*X.D N m h+X.U N m h):=R.comparison hbeta hm hN hgeom
    _=32*(dyadicSide (endpointIndex h m q r):ℝ)^4*X.U N m h:=by rw [hmatch'];ring
    _≤32*(dyadicSide (Cbox+r+h):ℝ)^4*X.U N m h:=mul_le_mul_of_nonneg_right hv (X.U_nonneg N m h)
    _≤_:=by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H
        (show 0≤32*(dyadicSide (Cbox+r+h):ℝ)^4 by positivity)

/-- The single-depth conclusion using a vanishing rate from
Theorem 3. This does not assert Hypothesis W or the actual physical
finite-size criterion. -/
theorem uv_rate_entry (beta:ℕ→ℝ)(hbeta:∀N,0≤beta N)(q:ℕ→ℕ)
    (hW:BareWilsonCrossover beta hbeta q)(r m₀:ℕ){K ν r₀:ℝ}(hr:0<r₀)
    (hcmp:∀m≥m₀,∀N≥m,
      |wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)-
        wilsonTwoBoxAlpha 2 (dyadicSide (q m+r)) (hbeta m)|≤K*uvInitialRate ν m):
    ∃m≥m₀,∃R>0,∀N≥m,R/latticeSpacing r₀ N=(dyadicSide (N-m+q m+r):ℝ) ∧
      wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)<(59/1000:ℝ):=by
  have H:Tendsto (fun m=>K*uvInitialRate ν m) atTop (𝓝 0):=by
    simpa using (uvInitialRate_tendsto ν).const_mul K
  have hev:∀ᶠm in atTop,K*uvInitialRate ν m<(47/1000:ℝ):=H.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨m,hm,hsmall⟩:=((eventually_ge_atTop m₀).and hev).exists
  exact ⟨m,hm,single_depth_entry beta hbeta q hW r m hsmall hr (hcmp m hm)⟩

/-- Full single-depth theorem for any vanishing comparison
envelope; the rate from Theorem 3 is only one sufficient choice. -/
theorem single_depth_of_convergence (beta:ℕ→ℝ)(hbeta:∀N,0≤beta N)(q:ℕ→ℕ)
    (hW:BareWilsonCrossover beta hbeta q)(r m₀:ℕ){r₀:ℝ}(hr:0<r₀)
    (eps:ℕ→ℝ)(hlim:Tendsto eps atTop (𝓝 0))
    (hcmp:∀m≥m₀,∀N≥m,
      |wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)-
        wilsonTwoBoxAlpha 2 (dyadicSide (q m+r)) (hbeta m)|≤eps m):
    ∃m≥m₀,∃R>0,∀N≥m,R/latticeSpacing r₀ N=(dyadicSide (N-m+q m+r):ℝ) ∧
      wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)<(59/1000:ℝ):=by
  have hev:∀ᶠm in atTop,eps m<(47/1000:ℝ):=hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨m,hm,hsmall⟩:=((eventually_ge_atTop m₀).and hev).exists
  exact ⟨m,hm,single_depth_entry beta hbeta q hW r m hsmall hr (hcmp m hm)⟩

/-- The supplied finite-size spectral criterion, if available
for this actual Wilson sequence, gives the claimed physical gap. -/
theorem physical_gap_of_entry (beta:ℕ→ℝ)(hbeta:∀N,0≤beta N)
    (mass:ℕ→ℝ)(q:ℕ→ℕ)(r m:ℕ){r₀ R:ℝ}(hr:0<r₀)(hR:0<R)
    (hcriterion:∀N p,wilsonTwoBoxAlpha 2 (dyadicSide p) (hbeta N)<(59/1000:ℝ)→
      (62/1000:ℝ)/(dyadicSide p:ℝ)≤mass N)
    (hentry:∀N≥m,R/latticeSpacing r₀ N=(dyadicSide (N-m+q m+r):ℝ) ∧
      wilsonTwoBoxAlpha 2 (dyadicSide (N-m+q m+r)) (hbeta N)<(59/1000:ℝ)):
    0<(62/1000:ℝ)/R ∧ ∀N≥m,(62/1000:ℝ)/R≤mass N/latticeSpacing r₀ N:=by
  refine ⟨by positivity,?_⟩
  intro N hN
  have H:=hcriterion N _ (hentry N hN).2
  rw [←(hentry N hN).1] at H
  have ha:=latticeSpacing_pos hr N
  apply (le_div_iff₀ ha).mpr
  calc
    _=(62/1000:ℝ)/(R/latticeSpacing r₀ N):=by field_simp [ha.ne',hR.ne']
    _≤_:=H

end TruthMines.Results.YangMills4DMassGap.FixedUV
end
