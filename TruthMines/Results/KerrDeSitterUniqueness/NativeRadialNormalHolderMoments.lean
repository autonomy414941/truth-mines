/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeNormalDivision
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanTwoBlockSplit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanRadialPowers
import all TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeNormalDivision
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The genuine normal derivative divided by its signed coordinate
has the elementary Holder bound of order beta-1 whenever the actual
normal derivative vanishes on the central hyperplane. The subsequent
ordinary radial Haar moment is finite precisely in the range needed
for the first gradient bootstrap. The value of a smooth quotient on
the radial axis is immaterial only for this integral estimate, because
that axis really is null. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

/-- The actual central coordinate projection is the true one
coordinate collapse, not an unspecified nearest point. -/
theorem normalDivisionScale_zero_delta (i:Fin n)(z:Euclidean n):
    z-normalDivisionScale i 0 z=z i•stdBasis i:=by
  rw [normalDivisionScale_apply]
  have h:divisionClamp 0=0:=by simp[divisionClamp]
  rw [h,zero_sub,neg_smul,one_smul]
  abel

theorem normalDerivative_quotient_holder_bound {β H:ℝ≥0}{R:ℝ}
    (_hR:0<R)(i:Fin n)(c:Euclidean n)(hc:c i=0)
    (u:Euclidean n→ℝ)(_hu:ContDiffOn ℝ 1 u (ball c (2*R)))
    (hH:HolderOnWith H β (fderiv ℝ u) (closedBall c R))
    (hzero:∀z∈closedBall c R,z i=0→partialDeriv i u z=0)
    {z:Euclidean n}(hz:z∈closedBall c R)(hzi:z i≠0):
    |partialDeriv i u z/z i|≤(H:ℝ)*|z i|^((β:ℝ)-1):=by
  let v:=normalDivisionScale i 0 z
  have hv:v∈closedBall c R:=normalDivisionScale_mem i 0 c z hc hz
  have hvi:v i=0:=by
    rw [show v=normalDivisionScale i 0 z from rfl,normalDivisionScale_coord,ite_eq_left rfl]
    simp [divisionClamp]
  have hd:dist z v=|z i|:=by
    rw [dist_eq_norm,show z-v=z i•stdBasis i from normalDivisionScale_zero_delta i z,
      norm_smul,Real.norm_eq_abs,norm_stdBasis,mul_one]
  have H₁:=hH.dist_le hz hv
  rw [dist_eq_norm,hd] at H₁
  have hzero':fderiv ℝ u v (stdBasis i)=0:=hzero v hv hvi
  have HH:|partialDeriv i u z|≤(H:ℝ)*|z i|^(β:ℝ):=by
    calc
      |partialDeriv i u z|=‖(fderiv ℝ u z-fderiv ℝ u v) (stdBasis i)‖:=by
        rw [sub_apply,hzero',sub_zero,Real.norm_eq_abs,partialDeriv]
      _≤‖fderiv ℝ u z-fderiv ℝ u v‖*‖stdBasis i‖:=
        (fderiv ℝ u z-fderiv ℝ u v).le_opNorm _
      _≤_:=by rw [norm_stdBasis,mul_one];exact H₁
  have hpos:0 < |z i|:=abs_pos.mpr hzi
  rw [abs_div]
  apply (div_le_iff₀ hpos).mpr
  refine HH.trans_eq ?_
  rw [Real.rpow_sub hpos,Real.rpow_one]
  field_simp [hpos.ne']

/-- Both actual finite Euclidean blocks have norm at most that of the
packed vector. -/
theorem euclideanTwoBlockSplit_norm_le (a b:ℕ)(z:Euclidean (a+b)):
    ‖(euclideanTwoBlockSplit a b z).1‖≤‖z‖∧‖(euclideanTwoBlockSplit a b z).2‖≤‖z‖:=by
  have H:‖z‖=Real.sqrt
      (‖(euclideanTwoBlockSplit a b z).1‖^2+‖(euclideanTwoBlockSplit a b z).2‖^2):=by
    rw [←(euclideanTwoBlockIso a b).norm_map z,WithLp.prod_norm_eq_of_L2]
    rfl
  have H₂:‖z‖^2=‖(euclideanTwoBlockSplit a b z).1‖^2+‖(euclideanTwoBlockSplit a b z).2‖^2:=by
    rw [H,Real.sq_sqrt (by positivity)]
  constructor <;> nlinarith [norm_nonneg z,norm_nonneg (euclideanTwoBlockSplit a b z).1,
    norm_nonneg (euclideanTwoBlockSplit a b z).2,sq_nonneg ‖(euclideanTwoBlockSplit a b z).1‖,
    sq_nonneg ‖(euclideanTwoBlockSplit a b z).2‖]

variable {a b k:ℕ}

/-- An actual radial block of positive dimension is nonzero almost
everywhere under the true measure-preserving packed coordinates. -/
theorem radialBlock_ae_nonzero (ha:0<a)
    (split:Euclidean k→Euclidean a×Euclidean b)
    (hm:MeasurePreserving split volume ((volume:Measure (Euclidean a)).prod volume)):
    ∀ᵐ z ∂(volume:Measure (Euclidean k)),(split z).1≠0:=by
  let :Nonempty (Fin a):=⟨⟨0,ha⟩⟩
  let :Nontrivial (Euclidean a):=inferInstance
  have hnull:((volume:Measure (Euclidean a)).prod (volume:Measure (Euclidean b)))
      ({0}×ˢ(univ:Set (Euclidean b)))=0:=by rw [Measure.prod_prod];simp
  have hAE:∀ᵐ z ∂((volume:Measure (Euclidean a)).prod (volume:Measure (Euclidean b))),
      z.1≠0:=by
    apply ae_iff.mpr
    have E:{z:Euclidean a×Euclidean b|¬z.1≠0}=({0}×ˢ(univ:Set (Euclidean b))):=by
      ext z
      simp
    rw [E]
    exact hnull
  exact hm.quasiMeasurePreserving.ae hAE

/-- A finite ordinary power moment of the true radial coordinate
on the packed ball. The coefficient is the actual product Haar
upper bound using the native radial-power formula. -/
theorem radialBlock_negative_power_moment (ha:0<a)
    (split:Euclidean k→Euclidean a×Euclidean b)
    (hm:MeasurePreserving split volume ((volume:Measure (Euclidean a)).prod volume))
    (hNorm:∀z,‖(split z).1‖≤‖z‖∧‖(split z).2‖≤‖z‖)
    {R γ:ℝ}(hR:0<R)(hγ:γ<0)(hExp:0<(a:ℝ)+γ):
    IntegrableOn (fun z=>‖(split z).1‖^γ) (ball (0:Euclidean k) R)∧
    (∫z in ball (0:Euclidean k) R,‖(split z).1‖^γ)≤
      euclideanSurfaceMass a*(R^((a:ℝ)+γ)/((a:ℝ)+γ))*
        (volume:Measure (Euclidean b)).real (ball 0 R):=by
  obtain ⟨hI,hE⟩:=radialPower_inner (n:=a) ha hR hExp
  let f:=radialPower (n:=a) (Ioo 0 R) γ
  let g:Euclidean b→ℝ:=(ball (0:Euclidean b) R).indicator (fun _=>1)
  let F:Euclidean a×Euclidean b→ℝ:=fun z=>f z.1*g z.2
  have hg:Integrable g:= (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const (measure_ball_lt_top.ne))
  have hF:Integrable F ((volume:Measure (Euclidean a)).prod volume):=hI.mul_prod hg
  have hF':Integrable (F∘split):=hm.integrable_comp_of_integrable hF
  have hF0:∀z,0≤F z:=by
    intro z
    apply mul_nonneg (radialPower_nonneg _ _ _) 
    unfold g
    by_cases h:z.2∈ball (0:Euclidean b) R <;> simp [h]
  have hEq:EqOn (F∘split) (fun z=>‖(split z).1‖^γ) (ball (0:Euclidean k) R):=by
    intro z hz
    have hzR:‖z‖<R:=by simpa [mem_ball,dist_zero_right] using hz
    have h₁:‖(split z).1‖<R:=(hNorm z).1.trans_lt hzR
    have h₂:(split z).2∈ball (0:Euclidean b) R:=by simpa [mem_ball,dist_zero_right] using (hNorm z).2.trans_lt hzR
    change f (split z).1*g (split z).2=_
    rw [show g (split z).2=1 from indicator_of_mem h₂ _,mul_one]
    unfold f radialPower
    by_cases he:(split z).1=0
    · simp [he,Real.zero_rpow hγ.ne]
    · exact indicator_of_mem (show ‖(split z).1‖∈Ioo (0:ℝ) R from ⟨norm_pos_iff.mpr he,h₁⟩) _
  have hEqI:IntegrableOn (fun z=>‖(split z).1‖^γ) (ball (0:Euclidean k) R):=
    (hF'.integrableOn).congr_fun hEq measurableSet_ball
  refine ⟨hEqI,?_⟩
  rw [←setIntegral_congr_fun measurableSet_ball hEq]
  calc
    _≤∫ z,F (split z):=setIntegral_le_integral hF' (Eventually.of_forall fun z=>hF0 (split z))
    _=∫z,F z ∂(volume:Measure (Euclidean a)).prod (volume:Measure (Euclidean b)):=by
      rw [←integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hF.aestronglyMeasurable),hm.map_eq]
    _=(∫x,f x)*(∫y,g y):=integral_prod_mul f g
    _=_:=by rw [show (∫x,f x)=_ from hE];simp [g,integral_indicator,measurableSet_ball]

/-- Uniform actual Lp control of any genuine measurable lifted
quotient agreeing off its radial axis with the signed partial
derivative divided by the signed normal coordinate. No axis value
is identified; the omitted radial axis is genuinely null. -/
theorem radialBlock_normalQuotient_memLp {β H:ℝ≥0}{p R:ℝ}
    (hβ:0<β)(hβ₁:β<1)(hp:0<p)(hR:0<R)(ha:0<a)
    (hExp:(1-(β:ℝ))*p<a)
    (split:Euclidean k→Euclidean a×Euclidean b)
    (hm:MeasurePreserving split volume ((volume:Measure (Euclidean a)).prod volume))
    (hNorm:∀z,‖(split z).1‖≤‖z‖∧‖(split z).2‖≤‖z‖):
    ∃N≥0,∀(i:Fin n)(c:Euclidean n),c i=0→∀(u:Euclidean n→ℝ),
      ContDiffOn ℝ 1 u (ball c (2*R))→
      HolderOnWith H β (fderiv ℝ u) (closedBall c R)→
      (∀z∈closedBall c R,z i=0→partialDeriv i u z=0)→
      ∀(π:Euclidean k→Euclidean n)(G:Euclidean k→ℝ),
      AEStronglyMeasurable G (volume.restrict (ball 0 R))→
      (∀z∈ball (0:Euclidean k) R,π z∈closedBall c R∧π z i=‖(split z).1‖)→
      (∀z∈ball (0:Euclidean k) R,(split z).1≠0→G z=partialDeriv i u (π z)/(π z i))→
      MemLp G (ENNReal.ofReal p) (volume.restrict (ball 0 R))∧
      (∫ z in ball (0:Euclidean k) R,|G z|^p)≤N:=by
  let γ:ℝ:=((β:ℝ)-1)*p
  have hβ':(β:ℝ)<1:=hβ₁
  have hγ:γ<0:=mul_neg_of_neg_of_pos (sub_neg.mpr hβ') hp
  have hE:0<(a:ℝ)+γ:=by dsimp[γ];nlinarith [show (0:ℝ)<β from hβ]
  obtain ⟨hI,hM⟩:=radialBlock_negative_power_moment ha split hm hNorm hR hγ hE
  let N:ℝ:=(H:ℝ)^p*(euclideanSurfaceMass a*(R^((a:ℝ)+γ)/((a:ℝ)+γ))*
      (volume:Measure (Euclidean b)).real (ball 0 R))
  refine ⟨N,by dsimp[N];positivity [euclideanSurfaceMass_pos ha],?_⟩
  intro i c hc u hu hH hz0 π G hG hπ hEq
  have hAE:∀ᵐ z ∂(volume:Measure (Euclidean k)).restrict (ball 0 R),
      |G z|^p≤(H:ℝ)^p*‖(split z).1‖^γ:=by
    filter_upwards [ae_restrict_of_ae (radialBlock_ae_nonzero ha split hm),
      ae_restrict_mem measurableSet_ball] with z hz hnz
    have Hπ:=hπ z hnz
    have hpz:0<‖(split z).1‖:=norm_pos_iff.mpr hz
    have H0:=normalDerivative_quotient_holder_bound hR i c hc u hu hH hz0 Hπ.1
      (by rw [Hπ.2];exact hpz.ne')
    rw [←hEq z hnz hz,Hπ.2,abs_of_nonneg hpz.le] at H0
    calc
      _≤((H:ℝ)*‖(split z).1‖^((β:ℝ)-1))^p:=
        Real.rpow_le_rpow (abs_nonneg _) H0 hp.le
      _=(H:ℝ)^p*‖(split z).1‖^γ:=by
        rw [Real.mul_rpow H.coe_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ←Real.rpow_mul (norm_nonneg _)]
  have hGI:IntegrableOn (fun z=>|G z|^p) (ball (0:Euclidean k) R):=by
    have hcont:Continuous (fun x:ℝ=>|x|^p):=continuous_id.abs.rpow_const (fun _=>Or.inr hp.le)
    refine (hI.const_mul ((H:ℝ)^p)).mono' (hcont.comp_aestronglyMeasurable hG) ?_
    filter_upwards [hAE] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hz
  refine ⟨?_,?_⟩
  · apply (integrable_norm_rpow_iff hG (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hp.le]
    exact hGI
  · have HH:=integral_mono_ae hGI (hI.const_mul ((H:ℝ)^p)) hAE
    rw [integral_const_mul] at HH
    exact HH.trans (mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg H.coe_nonneg _))

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
