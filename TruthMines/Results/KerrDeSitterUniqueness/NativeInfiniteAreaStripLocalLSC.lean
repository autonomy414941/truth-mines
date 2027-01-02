/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripCalibration
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripCalibration
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripPolarBounds
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ArcSubdivision
import Mathlib.Tactic

/-! Local varying-weight lower semicontinuity of the genuine collapsed
area distance. A short chain cannot reach the polar degeneracy: the
height test first controls its polar coordinate, and only then the
saturated coordinate test controls its longitudinal coordinate.
The translated arc length comparison concerns the actual finite chains
in their original domains. No global curve attainment is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric MeasureTheory Filter Function
open scoped ContDiff ENNReal Topology Interval NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

/-- Genuine translation used to recenter the finite curves. -/
def areaStripShift (s:ℝ)(p:OrbitPlane):OrbitPlane:=p-(s,0)

/-- The two endpoints of a genuine arc can reach each intermediate
point with cost no greater than the entire arc cost. -/
private theorem areaArc_endpoint_bounds {F:Fields}{D:Set OrbitPlane}{γ:ℝ→OrbitPlane}
    (hF:ContinuousOn (completionDensity F) D)
    (h:∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t)(hD:MapsTo γ (Icc 0 1) D)
    {t:ℝ}(ht:t∈Icc 0 1):
    areaDistance 1 F D (γ 0) (γ t)≤areaArcLength 1 F γ∧
    areaDistance 1 F D (γ 1) (γ t)≤areaArcLength 1 F γ:=by
  let f:=fun x=>areaSpeed 1 F (γ x) (deriv γ x)
  have I:IntervalIntegrable f volume 0 1:=(speed_continuous 1 F hF h hD).intervalIntegrable_of_Icc (by norm_num)
  have ht':t∈uIcc (0:ℝ) 1:=by simpa [uIcc_of_le zero_le_one] using ht
  have add:(∫x in (0:ℝ)..t,f x)+(∫x in t..1,f x)=∫x in (0:ℝ)..1,f x:=
    intervalIntegral.integral_add_adjacent_intervals
      (I.mono_set (uIcc_subset_uIcc_left ht')) (I.mono_set (uIcc_subset_uIcc_right ht'))
  have h0:0≤∫x in (0:ℝ)..t,f x:=
    intervalIntegral.integral_nonneg ht.1 (fun x _=>areaSpeed_nonneg 1 F _ _)
  have h1:0≤∫x in t..1,f x:=
    intervalIntegral.integral_nonneg ht.2 (fun x _=>areaSpeed_nonneg 1 F _ _)
  have A:areaDistance 1 F D (γ 0) (γ t)≤areaArcLength 1 F (arcSection γ 0 t):=by
    simpa [arcSection] using (areaDistance_le (HasAreaChain.arc (μ:=1) (F:=F)
      (arcSection γ 0 t) (section_regular h le_rfl ht.2 ht.1) (section_image hD le_rfl ht.2 ht.1)))
  have B:areaDistance 1 F D (γ 1) (γ t)≤areaArcLength 1 F (arcSection γ t 1):=by
    rw [areaDistance_symm]
    simpa [arcSection] using (areaDistance_le (HasAreaChain.arc (μ:=1) (F:=F)
      (arcSection γ t 1) (section_regular h ht.1 le_rfl ht.2) (section_image hD ht.1 le_rfl ht.2)))
  rw [section_length 1 F hF h hD le_rfl ht.2 ht.1] at A
  rw [section_length 1 F hF h hD ht.1 le_rfl ht.2] at B
  rw [areaArcLength_eq_integral 1 F hF h hD]
  exact ⟨A.trans (ENNReal.ofReal_le_ofReal (by change (∫x in (0:ℝ)..t,f x)≤_;linarith)),
    B.trans (ENNReal.ofReal_le_ofReal (by change (∫x in t..1,f x)≤_;linarith))⟩

/-- A translated actual arc has its unchanged velocity and controlled
ordinary length whenever its actual image obeys the weight comparison. -/
private theorem shiftArc_length_le {F G:Fields}{D E:Set OrbitPlane}{γ:ℝ→OrbitPlane}
    {fac s:ℝ}(hfac:0≤fac)
    (hF:ContinuousOn (completionDensity F) D)(hG:ContinuousOn (completionDensity G) E)
    (h:∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t)
    (hD:MapsTo γ (Icc 0 1) D)(hE:MapsTo (areaStripShift s∘γ) (Icc 0 1) E)
    (hcmp:∀t∈Icc (0:ℝ) 1,|completionDensity G (areaStripShift s (γ t))|≤fac*|completionDensity F (γ t)|):
    areaArcLength 1 G (areaStripShift s∘γ)≤ENNReal.ofReal fac*areaArcLength 1 F γ:=by
  let g:=areaStripShift s∘γ
  have hg(t:ℝ)(ht:t∈Icc (0:ℝ) 1):ContDiffAt ℝ 1 g t:=
    (h t ht).sub contDiffAt_const
  have hder(t:ℝ)(ht:t∈Icc (0:ℝ) 1):deriv g t=deriv γ t:=
    (((h t ht).differentiableAt (by norm_num)).hasDerivAt.sub_const (s,0)).deriv
  have leSpeed(t:ℝ)(ht:t∈Icc (0:ℝ) 1):areaSpeed 1 G (g t) (deriv g t)≤
      fac*areaSpeed 1 F (γ t) (deriv γ t):=by
    rw [hder t ht]
    unfold areaSpeed
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcmp t ht) (Real.sqrt_nonneg _)
  have I:IntervalIntegrable (fun t=>areaSpeed 1 F (γ t) (deriv γ t)) volume 0 1:=
    (speed_continuous 1 F hF h hD).intervalIntegrable_of_Icc zero_le_one
  have J:IntervalIntegrable (fun t=>areaSpeed 1 G (g t) (deriv g t)) volume 0 1:=
    (speed_continuous 1 G hG hg hE).intervalIntegrable_of_Icc zero_le_one
  have H:=intervalIntegral.integral_mono_on zero_le_one J (I.const_mul fac) leSpeed
  rw [intervalIntegral.integral_const_mul] at H
  rw [areaArcLength_eq_integral 1 G hG hg hE,areaArcLength_eq_integral 1 F hF h hD,←ENNReal.ofReal_mul hfac]
  exact ENNReal.ofReal_le_ofReal H

/-- Transfer a genuine finite chain, using a budget from either of its
endpoints to a fixed root. Subdivision controls every arc point, not
just the coarse chain vertices. The pointwise comparison is needed
only inside the budget region. -/
theorem HasAreaChain.shift_compare_of_root_budget {F G:Fields}{D E:Set OrbitPlane}
    {root:OrbitPlane}{L:ℝ≥0∞}{fac s:ℝ}(hfac:0≤fac)
    (hF:ContinuousOn (completionDensity F) D)(hG:ContinuousOn (completionDensity G) E)
    (hlocal:∀z∈D,areaDistance 1 F D root z≤L→
      areaStripShift s z∈E∧|completionDensity G (areaStripShift s z)|≤fac*|completionDensity F z|)
    {p q:OrbitPlane}{l:ℝ≥0∞}(C:HasAreaChain 1 F D p q l)
    (budget:areaDistance 1 F D root p+l≤L∨areaDistance 1 F D root q+l≤L):
    ∃l',HasAreaChain 1 G E (areaStripShift s p) (areaStripShift s q) l'∧l'≤ENNReal.ofReal fac*l:=by
  induction C with
  | @stationary p hp=>
    have h:=budget.elim id id
    have hmem:areaStripShift s p∈E:=(hlocal p hp (by simpa using h)).1
    exact ⟨0,.stationary hmem,by simp⟩
  | arc γ reg img=>
    have hpt(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
        areaDistance 1 F D root (γ t)≤L:=by
      obtain ⟨A,B⟩:=areaArc_endpoint_bounds hF reg img ht
      rcases budget with h|h
      · exact (areaDistance_triangle 1 F D root (γ 0) (γ t)).trans
          ((add_le_add le_rfl A).trans h)
      · exact (areaDistance_triangle 1 F D root (γ 1) (γ t)).trans
          ((add_le_add le_rfl B).trans h)
    have hg:∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 (areaStripShift s∘γ) t:=
      fun t ht=>(reg t ht).sub contDiffAt_const
    have himg:MapsTo (areaStripShift s∘γ) (Icc 0 1) E:=
      fun t ht=>(hlocal _ (img ht) (hpt t ht)).1
    exact ⟨_,.arc _ hg himg,shiftArc_length_le hfac hF hG reg img himg
      (fun t ht=>(hlocal _ (img ht) (hpt t ht)).2)⟩
  | reverse C ih=>
    obtain ⟨l',H,hH⟩:=ih budget.symm
    exact ⟨l',H.reverse,hH⟩
  | @join p q r l m C B ih ih' =>
    have hl:areaDistance 1 F D p q≤l:=areaDistance_le C
    have hm:areaDistance 1 F D q r≤m:=areaDistance_le B
    have h1:areaDistance 1 F D root p+l≤L∨areaDistance 1 F D root q+l≤L:=by
      rcases budget with h|h
      · exact Or.inl ((add_le_add le_rfl (show l≤l+m from le_self_add)).trans h)
      · apply Or.inr
        calc
          _≤(areaDistance 1 F D root r+m)+l:=by
            have hm':areaDistance 1 F D r q≤m:=by rwa [areaDistance_symm 1 F D r q]
            exact add_le_add ((areaDistance_triangle 1 F D root r q).trans
              (add_le_add le_rfl hm')) le_rfl
          _≤L:=by simpa [add_assoc,add_comm,add_left_comm] using h
    have h2:areaDistance 1 F D root q+m≤L∨areaDistance 1 F D root r+m≤L:=by
      rcases budget with h|h
      · apply Or.inl
        calc
          _≤(areaDistance 1 F D root p+l)+m:=add_le_add
            ((areaDistance_triangle 1 F D root p q).trans (add_le_add le_rfl hl)) le_rfl
          _≤L:=by simpa [add_assoc] using h
      · exact Or.inr ((add_le_add le_rfl (show m≤l+m from le_add_self)).trans h)
    obtain ⟨a,Ha,ha⟩:=ih h1
    obtain ⟨b,Hb,hb⟩:=ih' h2
    exact ⟨a+b,Ha.join Hb,(add_le_add ha hb).trans_eq (mul_add _ _ _).symm⟩

/-- The actual positive polar part of a fixed finite longitudinal box. -/
def areaShortChainBand (B κ:ℝ):Set OrbitPlane:=
  {z| |z.1|≤B+1∧areaCosineBand κ z}

theorem areaShortChainBand_compact (B κ:ℝ):IsCompact (areaShortChainBand B κ):=by
  have hC:IsClosed {z:OrbitPlane| κ≤1-Real.cos z.2∧κ≤1+Real.cos z.2}:=
    (isClosed_le continuous_const (continuous_const.sub (Real.continuous_cos.comp continuous_snd))).inter
      (isClosed_le continuous_const (continuous_const.add (Real.continuous_cos.comp continuous_snd)))
  have E:areaShortChainBand B κ=(Icc (-(B+1)) (B+1)×ˢIcc 0 Real.pi)∩
      {z:OrbitPlane|κ≤1-Real.cos z.2∧κ≤1+Real.cos z.2}:=by
    ext z
    simp only [areaShortChainBand,areaCosineBand,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_Icc,abs_le,and_assoc]
  rw [E]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right hC

theorem areaShortChainBand_interior {B κ:ℝ}(hκ:0<κ):
    areaShortChainBand B κ⊆(univ:Set ℝ)×ˢIoo 0 Real.pi:=by
  intro z hz
  have b:=hz.2
  have h0:0<z.2:=by
    rcases eq_or_lt_of_le b.1.1 with h|h
    · have H:=b.2.1
      rw [←h,Real.cos_zero,sub_self] at H
      linarith
    · exact h
  have hπ:z.2<Real.pi:=by
    rcases eq_or_lt_of_le b.1.2 with h|h
    · have H:=b.2.2
      rw [h,Real.cos_pi,add_neg_cancel] at H
      linarith
    · exact h
  exact ⟨mem_univ _,⟨h0,hπ⟩⟩

/-- Short genuine intrinsic balls rooted in the stronger 2κ-band
remain in the κ-band, and have background coordinate radius at most
one. The size selection precedes every finite window and field. -/
theorem finiteAreaStrip_short_ball_localization {c κ:ℝ}(hc:0<c)(hκ:0<κ):
    ∃δ>0,∀(F:Fields)(R:ℝ),ContinuousOn (completionDensity F) (finiteAreaStrip R)→
      (∀z∈finiteAreaStrip R,c*Real.sin z.2≤completionDensity F z)→
      ∀p∈finiteAreaStrip R,areaCosineBand (2*κ) p→
      ∀z∈finiteAreaStrip R,areaDistance 1 F (finiteAreaStrip R) p z≤ENNReal.ofReal δ→
        areaCosineBand κ z∧dist p z≤1:=by
  obtain ⟨δ0,hδ0,K,hK,H⟩:=finiteAreaStrip_band_coordinate_bound hc hκ
  let δ:=min δ0 (min (c*κ) (1/K))
  have hδ:0<δ:=lt_min hδ0 (lt_min (mul_pos hc hκ) (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro F R hF hlo p hp bp z hz hd
  have dLE:finiteAreaDistance 1 F (finiteAreaStrip R) p z≤δ:=by
    simpa only [finiteAreaDistance,ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  have hδc:δ≤c*κ:=(min_le_right _ _).trans (min_le_left _ _)
  have hδK:δ≤1/K:=(min_le_right _ _).trans (min_le_right _ _)
  have Hh:=window_height_lower hc hF hlo hp hz
  have hh:|Real.cos z.2-Real.cos p.2|≤κ:=
    (le_of_mul_le_mul_left ((Hh.trans dLE).trans hδc) hc)
  have bq:areaCosineBand κ z:=⟨hz.2,by linarith [(abs_le.mp hh).2,bp.2.1],
    by linarith [(abs_le.mp hh).1,bp.2.2]⟩
  have bp':areaCosineBand κ p:=⟨bp.1,by linarith [bp.2.1],by linarith [bp.2.2]⟩
  have E:=H F R hF hlo p z hp hz bp' bq (dLE.trans (min_le_left _ _))
  refine ⟨bq, E.trans ?_⟩
  calc
    _≤K*(1/K):=mul_le_mul_of_nonneg_left (dLE.trans hδK) hK.le
    _=1:=by field_simp [hK.ne']

private theorem infiniteAreaStrip_distance_finite {G:Fields}
    (hG:ContinuousOn (completionDensity G) infiniteAreaStrip)
    {p q:OrbitPlane}(hp:p∈infiniteAreaStrip)(hq:q∈infiniteAreaStrip):
    areaDistance 1 G infiniteAreaStrip p q≠⊤:=by
  let R:=max |p.1| |q.1|+1
  have hp':p∈finiteAreaStrip R:=⟨abs_le.mp ((le_max_left _ _).trans (by dsimp[R];linarith)),hp.2⟩
  have hq':q∈finiteAreaStrip R:=⟨abs_le.mp ((le_max_right _ _).trans (by dsimp[R];linarith)),hq.2⟩
  exact ne_top_of_le_ne_top (window_distance_finite (hG.mono (finiteAreaStrip_subset R)) hp' hq')
    (areaDistance_domain_anti 1 G (finiteAreaStrip_subset R) p q)

private theorem infiniteAreaStrip_real_triangle {G:Fields}
    (hG:ContinuousOn (completionDensity G) infiniteAreaStrip)
    {p q r:OrbitPlane}(hp:p∈infiniteAreaStrip)(hq:q∈infiniteAreaStrip)(hr:r∈infiniteAreaStrip):
    finiteAreaDistance 1 G infiniteAreaStrip p r≤finiteAreaDistance 1 G infiniteAreaStrip p q+
      finiteAreaDistance 1 G infiniteAreaStrip q r:=by
  have A:=infiniteAreaStrip_distance_finite hG hp hq
  have B:=infiniteAreaStrip_distance_finite hG hq hr
  have T:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨A,B⟩)
    (areaDistance_triangle 1 G infiniteAreaStrip p q r)
  rw [ENNReal.toReal_add A B] at T
  exact T

private theorem first_coord_distance (p q:OrbitPlane):|p.1-q.1|≤dist p q:=by
  rw [dist_eq_norm]
  exact norm_fst_le (p-q)

/-- True short distance comparison on an arbitrary finite window
against the infinite strip, with an actual longitudinal translation.
No point outside the old finite domain is used in the comparison. -/
theorem finiteAreaStrip_short_distance_compare {c κ:ℝ}(hc:0<c)(hκ:0<κ):
    ∃δ>0,∀(F G:Fields)(R s B ε:ℝ),0≤ε→
      ContinuousOn (completionDensity F) (finiteAreaStrip R)→
      ContinuousOn (completionDensity G) infiniteAreaStrip→
      (∀z∈finiteAreaStrip R,c*Real.sin z.2≤completionDensity F z)→
      (∀z∈areaShortChainBand B κ,|completionDensity F (z+(s,0))-completionDensity G z|≤ε)→
      ∀p q:OrbitPlane,p∈finiteAreaStrip R→q∈finiteAreaStrip R→areaCosineBand (2*κ) p→
        |(areaStripShift s p).1|≤B→
        finiteAreaDistance 1 F (finiteAreaStrip R) p q<δ/2→
        finiteAreaDistance 1 G infiniteAreaStrip (areaStripShift s p) (areaStripShift s q)≤
          (1+ε/(c*κ))*finiteAreaDistance 1 F (finiteAreaStrip R) p q:=by
  obtain ⟨δ,hδ,H⟩:=finiteAreaStrip_short_ball_localization hc hκ
  refine ⟨δ,hδ,?_⟩
  intro F G R s B ε hε hF hG hlo hw p q hp hq bp hb hd
  let D:=finiteAreaStrip R
  let d:=finiteAreaDistance 1 F D p q
  let fac:=1+ε/(c*κ)
  have hfac:0≤fac:=by dsimp[fac];positivity
  have hfac':0<fac+1:=by linarith
  have d0:0≤d:=ENNReal.toReal_nonneg
  have dfin:=window_distance_finite hF hp hq
  have hlocal(z:OrbitPlane)(hz:z∈D)(hzdist:areaDistance 1 F D p z≤ENNReal.ofReal δ):
      areaStripShift s z∈infiniteAreaStrip∧
      |completionDensity G (areaStripShift s z)|≤fac*|completionDensity F z|:=by
    obtain ⟨bz,bd⟩:=H F R hF hlo p hp bp z hz hzdist
    have hz1:|(areaStripShift s z).1|≤B+1:=by
      have A:|z.1-p.1|≤1:=(first_coord_distance z p).trans (by rwa [dist_comm])
      change |z.1-s|≤B+1
      calc
        _=|(z.1-p.1)+(p.1-s)|:=by ring_nf
        _≤|z.1-p.1|+|p.1-s|:=abs_add_le _ _
        _≤1+B:=add_le_add A hb
        _=_:=by ring
    have hk:areaStripShift s z∈areaShortChainBand B κ:=⟨hz1,by simpa only [areaStripShift,areaCosineBand,Prod.snd_sub,sub_zero] using bz⟩
    have hK:=areaShortChainBand_interior hκ hk
    have hW:c*κ≤completionDensity F z:=
      (mul_le_mul_of_nonneg_left (sine_ge_of_cosineBand hκ bz.1 bz.2.1 bz.2.2) hc.le).trans (hlo z hz)
    have w0:0≤completionDensity F z:=(mul_pos hc hκ).le.trans hW
    have E:=hw (areaStripShift s z) hk
    rw [show areaStripShift s z+(s,0)=z by unfold areaStripShift; abel] at E
    have hGabs:|completionDensity G (areaStripShift s z)|≤|completionDensity F z|+ε:=by
      calc
        _=|completionDensity F z-(completionDensity F z-completionDensity G (areaStripShift s z))|:=by ring_nf
        _≤|completionDensity F z|+|completionDensity F z-completionDensity G (areaStripShift s z)|:=abs_sub _ _
        _≤_:=add_le_add le_rfl E
    refine ⟨⟨hK.1,Ioo_subset_Icc_self hK.2⟩,hGabs.trans ?_⟩
    rw [abs_of_nonneg w0]
    have Hε:ε≤(ε/(c*κ))*completionDensity F z:=by
      calc
        ε=(ε/(c*κ))*(c*κ):=by field_simp [(mul_pos hc hκ).ne']
        _≤_:=mul_le_mul_of_nonneg_left hW (by positivity)
    dsimp[fac]
    linarith
  change finiteAreaDistance 1 G infiniteAreaStrip (areaStripShift s p) (areaStripShift s q)≤fac*d
  apply le_of_forall_pos_le_add
  intro e he
  let a:=min (δ/4) (e/(fac+1))
  have ha:0<a:=lt_min (by positivity) (div_pos he hfac')
  have hlt:areaDistance 1 F D p q<ENNReal.ofReal (d+a):=by
    rw [←ENNReal.ofReal_toReal dfin]
    exact ENNReal.ofReal_lt_ofReal_iff (by dsimp[d]; positivity) |>.2 (lt_add_of_pos_right _ ha)
  obtain ⟨⟨l,chain⟩,hl⟩:=iInf_lt_iff.mp hlt
  have hlfin:l≠⊤:=ne_top_of_lt hl
  have hrl:l.toReal<d+a:=by
    have P:=ENNReal.toReal_lt_toReal hlfin ENNReal.ofReal_ne_top |>.2 hl
    simpa only [ENNReal.toReal_ofReal (add_nonneg d0 ha.le)] using P
  have hs:l≤ENNReal.ofReal δ:=hl.le.trans (ENNReal.ofReal_le_ofReal (by linarith [min_le_left (δ/4) (e/(fac+1))]))
  obtain ⟨l',new,hl'⟩:=chain.shift_compare_of_root_budget (s:=s) (L:=ENNReal.ofReal δ)
    (root:=p) hfac hF hG hlocal (Or.inl (by simpa [areaDistance_self hp] using hs))
  have hfin:ENNReal.ofReal fac*l≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlfin
  have hbnd:=ENNReal.toReal_mono hfin ((areaDistance_le new).trans hl')
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hfac] at hbnd
  have haE:fac*a≤e:=by
    have A: a≤e/(fac+1):=min_le_right _ _
    have H: a*(fac+1)≤e:=(le_div_iff₀ hfac').mp A
    linarith
  exact hbnd.trans (by nlinarith only [mul_le_mul_of_nonneg_left hrl.le hfac,haE])

private theorem infiniteAreaStrip_local_distance_bound {G:Fields}
    (hG:ContinuousOn (completionDensity G) infiniteAreaStrip)
    {p:OrbitPlane}(hp:p∈infiniteAreaStrip):
    ∃K≥0,∀q∈infiniteAreaStrip,dist p q≤1→
      finiteAreaDistance 1 G infiniteAreaStrip p q≤K*dist p q:=by
  let R:=|p.1|+2
  have hp':p∈finiteAreaStrip R:=⟨abs_le.mp (by dsimp[R];linarith),hp.2⟩
  obtain ⟨K,HK⟩:=exists_areaDistance_bound (μ:=1)
    ((convex_Icc (-R) R).prod (convex_Icc 0 Real.pi)) (isCompact_Icc.prod isCompact_Icc)
    (hG.mono (finiteAreaStrip_subset R))
  refine ⟨(K:ℝ),K.coe_nonneg,?_⟩
  intro q hq hd
  have hq':q∈finiteAreaStrip R:=by
    have H:|q.1-p.1|≤1:=(first_coord_distance q p).trans (by rwa [dist_comm])
    refine ⟨abs_le.mp ?_,hq.2⟩
    calc
      |q.1|=|(q.1-p.1)+p.1|:=by rw [sub_add_cancel]
      _≤|q.1-p.1|+|p.1|:=abs_add_le _ _
      _≤R:=by dsimp[R];linarith
  have A:areaDistance 1 G infiniteAreaStrip p q≤ENNReal.ofReal ((K:ℝ)*dist p q):=
    (areaDistance_domain_anti 1 G (finiteAreaStrip_subset R) p q).trans (HK p hp' q hq')
  simpa only [finiteAreaDistance,ENNReal.toReal_ofReal (by positivity:(0:ℝ)≤(K:ℝ)*dist p q)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top A

private theorem infiniteAreaStrip_endpoint_tendsto {G:Fields}
    (hG:ContinuousOn (completionDensity G) infiniteAreaStrip)
    {p:OrbitPlane}(hp:p∈infiniteAreaStrip){q:ℕ→OrbitPlane}
    (hq:∀n,q n∈infiniteAreaStrip)(h:Tendsto q atTop (𝓝 p)):
    Tendsto (fun n=>finiteAreaDistance 1 G infiniteAreaStrip p (q n)) atTop (𝓝 0):=by
  obtain ⟨K,hK,HK⟩:=infiniteAreaStrip_local_distance_bound hG hp
  have hd:Tendsto (fun n=>dist p (q n)) atTop (𝓝 0):=by
    have H:Tendsto (fun n=>dist p (q n)) atTop (𝓝 (dist p p)):=tendsto_const_nhds.dist h
    simpa only [dist_self] using H
  have hnear:∀ᶠ n in atTop,dist p (q n)<1:=hd.eventually (gt_mem_nhds zero_lt_one)
  exact squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg)
    (hnear.mono fun n hn=>HK _ (hq n) hn.le) (by simpa only [mul_zero] using hd.const_mul K)

/-- The local varying-weight LSC needed by the recentered curve
extraction. The exact finite distances converge to a sufficiently
short real length. All finite domains, endpoint limits and compact
interior weight convergence are genuine and explicit. No global
limiting geodesic or endpoint regularity is concluded. -/
theorem finiteAreaStrip_local_distance_lsc {c κ:ℝ}(hc:0<c)(hκ:0<κ):
    ∃δ>0,∀(F:ℕ→Fields)(G:Fields)(R shift:ℕ→ℝ)(p q:ℕ→OrbitPlane)
      (P Q:OrbitPlane)(ℓ:ℝ),
      (∀n,ContinuousOn (completionDensity (F n)) (finiteAreaStrip (R n)))→
      ContinuousOn (completionDensity G) infiniteAreaStrip→
      (∀n z,z∈finiteAreaStrip (R n)→c*Real.sin z.2≤completionDensity (F n) z)→
      (∀n,p n∈finiteAreaStrip (R n))→(∀n,q n∈finiteAreaStrip (R n))→
      (∀ᶠ n in atTop,areaCosineBand (2*κ) (p n))→
      P∈(univ:Set ℝ)×ˢIoo 0 Real.pi→Q∈(univ:Set ℝ)×ˢIoo 0 Real.pi→
      Tendsto (fun n=>areaStripShift (shift n) (p n)) atTop (𝓝 P)→
      Tendsto (fun n=>areaStripShift (shift n) (q n)) atTop (𝓝 Q)→
      (∀K:Set OrbitPlane,IsCompact K→K⊆(univ:Set ℝ)×ˢIoo 0 Real.pi→
        TendstoUniformlyOn (fun n z=>completionDensity (F n) (z+(shift n,0))) (completionDensity G) atTop K)→
      Tendsto (fun n=>finiteAreaDistance 1 (F n) (finiteAreaStrip (R n)) (p n) (q n)) atTop (𝓝 ℓ)→ℓ<δ/2→
      finiteAreaDistance 1 G infiniteAreaStrip P Q≤ℓ:=by
  obtain ⟨δ,hδ,H⟩:=finiteAreaStrip_short_distance_compare hc hκ
  refine ⟨δ,hδ,?_⟩
  intro F G R shift p q P Q ℓ hF hG hlo hp hq hb hP hQ hpL hqL hW hd hℓ
  let p':ℕ→OrbitPlane:=fun n=>areaStripShift (shift n) (p n)
  let q':ℕ→OrbitPlane:=fun n=>areaStripShift (shift n) (q n)
  let d:ℕ→ℝ:=fun n=>finiteAreaDistance 1 (F n) (finiteAreaStrip (R n)) (p n) (q n)
  have hP':P∈infiniteAreaStrip:=⟨hP.1,Ioo_subset_Icc_self hP.2⟩
  have hQ':Q∈infiniteAreaStrip:=⟨hQ.1,Ioo_subset_Icc_self hQ.2⟩
  have hp'(n:ℕ):p' n∈infiniteAreaStrip:=⟨mem_univ _,by simpa [p',areaStripShift] using (hp n).2⟩
  have hq'(n:ℕ):q' n∈infiniteAreaStrip:=⟨mem_univ _,by simpa [q',areaStripShift] using (hq n).2⟩
  have ep:=infiniteAreaStrip_endpoint_tendsto hG hP' hp' hpL
  have eq' :=infiniteAreaStrip_endpoint_tendsto hG hQ' hq' hqL
  let B:=|P.1|+2
  have hpnear:∀ᶠ n in atTop,dist (p' n) P<1:=(Metric.tendsto_nhds.mp hpL) 1 zero_lt_one
  have hB:∀ᶠ n in atTop,|(p' n).1|≤B:=hpnear.mono fun n hn=>by
    have H0:=first_coord_distance (p' n) P
    calc
      _=|((p' n).1-P.1)+P.1|:=by rw [sub_add_cancel]
      _≤|((p' n).1-P.1)|+|P.1|:=abs_add_le _ _
      _≤B:=by dsimp[B];linarith
  have hshort:∀ᶠ n in atTop,d n<δ/2:=hd.eventually (gt_mem_nhds hℓ)
  have l0:0≤ℓ:=ge_of_tendsto hd (Eventually.of_forall fun n=>ENNReal.toReal_nonneg)
  apply le_of_forall_pos_le_add
  intro e he
  let ε:ℝ:=c*κ*e/(ℓ+1)
  have hε:0<ε:=by dsimp[ε];positivity
  have hU:∀ᶠ n in atTop,∀z∈areaShortChainBand B κ,
      |completionDensity (F n) (z+(shift n,0))-completionDensity G z|≤ε:=by
    have U:=Metric.tendstoUniformlyOn_iff.mp (hW _ (areaShortChainBand_compact B κ)
      (areaShortChainBand_interior hκ)) ε hε
    filter_upwards [U] with n hn z hz
    have H0:=hn z hz
    exact (by simpa only [Real.dist_eq,abs_sub_comm] using H0.le)
  let fac:=1+ε/(c*κ)
  have hCmp:∀ᶠ n in atTop,finiteAreaDistance 1 G infiniteAreaStrip (p' n) (q' n)≤fac*d n:=by
    filter_upwards [hb,hB,hshort,hU] with n hn hBn hsn hUn
    exact H (F n) G (R n) (shift n) B ε hε.le (hF n) hG (hlo n) hUn
      (p n) (q n) (hp n) (hq n) hn hBn hsn
  have hTotal:∀ᶠ n in atTop,finiteAreaDistance 1 G infiniteAreaStrip P Q≤
      finiteAreaDistance 1 G infiniteAreaStrip P (p' n)+fac*d n+
      finiteAreaDistance 1 G infiniteAreaStrip Q (q' n):=by
    filter_upwards [hCmp] with n hn
    have A:=infiniteAreaStrip_real_triangle hG hP' (hp' n) hQ'
    have B:=infiniteAreaStrip_real_triangle hG (hp' n) (hq' n) hQ'
    have hsym:finiteAreaDistance 1 G infiniteAreaStrip (q' n) Q=
        finiteAreaDistance 1 G infiniteAreaStrip Q (q' n):=
      congrArg ENNReal.toReal (areaDistance_symm 1 G infiniteAreaStrip (q' n) Q)
    rw [hsym] at B
    linarith
  have lim:Tendsto (fun n=>finiteAreaDistance 1 G infiniteAreaStrip P (p' n)+fac*d n+
      finiteAreaDistance 1 G infiniteAreaStrip Q (q' n)) atTop (𝓝 (fac*ℓ)):=by
    simpa only [zero_add,add_zero] using ((ep.add (hd.const_mul fac)).add eq')
  have res:=le_of_tendsto_of_tendsto tendsto_const_nhds lim hTotal
  have heq:ε/(c*κ)=e/(ℓ+1):=by dsimp[ε];field_simp [(mul_pos hc hκ).ne',show ℓ+1≠0 by positivity]
  have H0:(e/(ℓ+1))*ℓ≤e:=by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity:0<ℓ+1)).2 (by nlinarith)
  exact res.trans (by dsimp[fac];rw [heq];nlinarith)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end
