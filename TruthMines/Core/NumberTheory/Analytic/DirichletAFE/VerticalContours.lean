module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.SmoothedPerron
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Normalized vertical line integrals and the single-pole contour shift

A rational elementary kernel extracts the sole residue at zero, after which
the existing holomorphic strip integral theorem applies directly.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.DirichletAFE

open Complex MeasureTheory Set Filter Topology

/-- Point on a vertical line with real part c. -/
def verticalPoint (c t:ℝ) : ℂ := (c:ℂ)+(t:ℂ)*I

/-- The normalized upward line integral, represented as an actual real-axis
Bochner integral in the ordinate. -/
noncomputable def verticalIntegral (F:ℂ→ℂ) (c:ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹*∫ t:ℝ,F (verticalPoint c t)

theorem verticalPoint_re (c t:ℝ) : (verticalPoint c t).re=c := by simp [verticalPoint]
theorem verticalPoint_im (c t:ℝ) : (verticalPoint c t).im=t := by simp [verticalPoint]

theorem verticalPoint_ne_zero {c:ℝ} (hc:c≠0) (t:ℝ) :
    verticalPoint c t≠0 := by
  intro h
  exact hc (by simpa only [verticalPoint_re,Complex.zero_re] using congrArg Complex.re h)

private theorem norm_verticalPoint_sq (c t:ℝ) : ‖verticalPoint c t‖^2=c^2+t^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,verticalPoint_re,verticalPoint_im]
  ring

private theorem quadInv_eq {c:ℝ} (hc:c≠0) (t:ℝ) :
    (c^2+t^2)⁻¹=(c^2)⁻¹*(1+(c⁻¹*t)^2)⁻¹ := by
  have hp:0<c^2+t^2 := by positivity [sq_pos_of_ne_zero hc]
  field_simp [hc]

private theorem quadInv_integrable {c:ℝ} (hc:c≠0) :
    Integrable (fun t:ℝ=>(c^2+t^2)⁻¹) := by
  exact ((integrable_inv_one_add_mul_sq (inv_ne_zero hc)).const_mul (c^2)⁻¹).congr
    (Eventually.of_forall fun t=>(quadInv_eq hc t).symm)

private theorem quadInv_integral {c:ℝ} (hc:c≠0) :
    (∫ t:ℝ,(c^2+t^2)⁻¹)=Real.pi/|c| := by
  simp_rw [quadInv_eq hc]
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_inv]
  have ha:|c|≠0 := abs_ne_zero.mpr hc
  field_simp [hc,ha]
  rw [sq_abs]

private noncomputable def residueKernel (z:ℂ) : ℂ := z⁻¹-(z+2)⁻¹

private theorem residueKernel_eq {z:ℂ} (h0:z≠0) (h2:z+2≠0) :
    residueKernel z=2/(z*(z+2)) := by
  unfold residueKernel
  field_simp
  ring

private theorem inv_quad_bound {x y:ℝ} (hx:0<x) (hy:0<y) :
    2/(x*y)≤(x^2)⁻¹+(y^2)⁻¹ := by
  have he:2/(x*y)=(2*x*y)/(x^2*y^2) := by field_simp
  rw [he,show (x^2)⁻¹+(y^2)⁻¹=(x^2+y^2)/(x^2*y^2) by field_simp; ring]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x-y)]) (by positivity)

private theorem norm_residueKernel_line_le {c:ℝ} (h0:c≠0) (h2:c+2≠0) (t:ℝ) :
    ‖residueKernel (verticalPoint c t)‖≤(c^2+t^2)⁻¹+((c+2)^2+t^2)⁻¹ := by
  have hz:verticalPoint c t≠0 := verticalPoint_ne_zero h0 t
  have hnext:verticalPoint c t+2=verticalPoint (c+2) t := by unfold verticalPoint; push_cast; ring
  have hz2:verticalPoint (c+2) t≠0 := verticalPoint_ne_zero h2 t
  rw [residueKernel_eq hz (hnext.symm ▸ hz2),norm_div,norm_mul,norm_ofNat,hnext]
  have h:=inv_quad_bound (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hz2)
  rwa [norm_verticalPoint_sq,norm_verticalPoint_sq] at h

private theorem residueKernel_integrable {c:ℝ} (h0:c≠0) (h2:c+2≠0) :
    Integrable (fun t:ℝ=>residueKernel (verticalPoint c t)) := by
  refine Integrable.mono' ((quadInv_integrable h0).add (quadInv_integrable h2)) ?_
    (Eventually.of_forall (norm_residueKernel_line_le h0 h2))
  have hv : Continuous (verticalPoint c) := by unfold verticalPoint; fun_prop
  have hn (t:ℝ) : verticalPoint c t+2≠0 := by
    have he : verticalPoint c t+2=verticalPoint (c+2) t := by unfold verticalPoint; push_cast; ring
    rw [he]
    exact verticalPoint_ne_zero h2 t
  exact ((hv.inv₀ (verticalPoint_ne_zero h0)).sub
    ((hv.add continuous_const).inv₀ hn)).aestronglyMeasurable

private theorem residueKernel_re (c t:ℝ) :
    (residueKernel (verticalPoint c t)).re=c*(c^2+t^2)⁻¹-(c+2)*((c+2)^2+t^2)⁻¹ := by
  simp [residueKernel,verticalPoint,Complex.inv_re,Complex.normSq_apply,pow_two,div_eq_mul_inv]

private theorem residueKernel_im_odd (c t:ℝ) :
    (residueKernel (verticalPoint c (-t))).im=-(residueKernel (verticalPoint c t)).im := by
  simp [residueKernel,verticalPoint,Complex.inv_im,Complex.normSq_apply,div_eq_mul_inv]
  ring

private theorem residueKernel_integral (c:ℝ) (h0:c≠0) (h2:0<c+2) :
    (∫ t:ℝ,residueKernel (verticalPoint c t))=
      if 0<c then 0 else -(2*(Real.pi:ℂ)) := by
  have hi:=residueKernel_integrable h0 h2.ne'
  have hre:=integral_re hi
  have him:=integral_im hi
  change (∫ t:ℝ,(residueKernel (verticalPoint c t)).re) =
    (∫ t:ℝ,residueKernel (verticalPoint c t)).re at hre
  change (∫ t:ℝ,(residueKernel (verticalPoint c t)).im) =
    (∫ t:ℝ,residueKernel (verticalPoint c t)).im at him
  simp_rw [residueKernel_re] at hre
  rw [integral_sub ((quadInv_integrable h0).const_mul c)
    ((quadInv_integrable h2.ne').const_mul (c+2)),integral_const_mul,integral_const_mul,
    quadInv_integral h0,quadInv_integral h2.ne'] at hre
  have hneg : (∫ t:ℝ,(residueKernel (verticalPoint c (-t))).im)=
      ∫ t:ℝ,(residueKernel (verticalPoint c t)).im := by
    simpa using
      Measure.integral_comp_mul_left (fun t:ℝ=>(residueKernel (verticalPoint c t)).im) (-1)
  simp_rw [residueKernel_im_odd,integral_neg] at hneg
  have him0 : (∫ t:ℝ,residueKernel (verticalPoint c t)).im=0 := by linarith
  apply Complex.ext
  · split_ifs with h
    · rw [Complex.zero_re,← hre,abs_of_pos h,abs_of_pos h2]
      field_simp
      ring
    · have hlt:c<0 := lt_of_le_of_ne (le_of_not_gt h) h0
      rw [← hre,abs_of_neg hlt,abs_of_pos h2]
      norm_num [Complex.neg_re,Complex.mul_re]
      field_simp
      ring
  · rw [him0]
    split_ifs <;> simp

/-- A continuous function on a closed strip is bounded on its bounded-height rectangle. -/
private theorem compact_strip_bound {F:ℂ→ℂ} {a b T:ℝ}
    (hF:ContinuousOn F {z:ℂ|a≤z.re ∧ z.re≤b}) :
    ∃ B:ℝ, 0≤B ∧ ∀ z:ℂ, a≤z.re → z.re≤b → |z.im|≤T → ‖F z‖≤B := by
  let R := Set.Icc a b ×ℂ Set.Icc (-T) T
  have hc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun z=>‖F z‖) R :=
    hF.norm.mono (fun z hz=>(mem_reProdIm.mp hz).1)
  obtain ⟨B,hB⟩ := hc.bddAbove_image hcont
  refine ⟨max 0 B,le_max_left _ _,fun z ha hb ht=>?_⟩
  have hz : z∈R := mem_reProdIm.mpr ⟨⟨ha,hb⟩,abs_le.mp ht⟩
  exact (hB (mem_image_of_mem _ hz)).trans (le_max_right _ _)

/-- Extend a strip's inverse-quadratic decay estimate from its tails to its entire height. -/
theorem strip_decay_of_tail {F:ℂ→ℂ} {a b T C:ℝ} (hC:0≤C)
    (hF:ContinuousOn F {z:ℂ|a≤z.re ∧ z.re≤b})
    (hbound:∀ z:ℂ, a≤z.re → z.re≤b → T≤|z.im| → ‖F z‖≤C/(1+|z.im|)^2) :
    ∃ D:ℝ, 0≤D ∧ ∀ z:ℂ, a≤z.re → z.re≤b → ‖F z‖≤D/(1+|z.im|)^2 := by
  obtain ⟨B,hB,hb⟩ := compact_strip_bound (T:=T) hF
  refine ⟨max C (B*(1+T)^2),hC.trans (le_max_left _ _),fun z ha hz=>?_⟩
  by_cases ht : T≤|z.im|
  · exact (hbound z ha hz ht).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · apply (le_div_iff₀ (by positivity : 0<(1+|z.im|)^2)).mpr
    calc _ ≤ B*(1+|z.im|)^2 := mul_le_mul_of_nonneg_right (hb z ha hz (le_of_not_ge ht)) (by positivity)
      _ ≤ B*(1+T)^2 := by gcongr; exact le_of_not_ge ht
      _ ≤ _ := le_max_right _ _

private theorem rpow_decay_le (t:ℝ) : ((1+|t|)^2)⁻¹≤(1+|t|)^(-(3/2):ℝ) := by
  rw [← Real.rpow_natCast (1+|t|) 2,← Real.rpow_neg (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
  norm_num

/-- Contour shift without poles, directly using the existing holomorphic strip theorem. -/
theorem vertical_shift_regular {F:ℂ→ℂ} {a b C:ℝ} (hab:a≤b) (hC:0≤C)
    (hF:DifferentiableOn ℂ F {z:ℂ|a≤z.re ∧ z.re≤b})
    (hbound:∀ z:ℂ, a≤z.re → z.re≤b → ‖F z‖≤C/(1+|z.im|)^2) :
    Integrable (fun t:ℝ=>F (verticalPoint a t)) ∧
    Integrable (fun t:ℝ=>F (verticalPoint b t)) ∧
    verticalIntegral F a=verticalIntegral F b := by
  have hb (z:ℂ) (ha:a≤z.re) (hz:z.re≤b) :
      ‖F z‖≤C*(1+|z.im|)^(-(3/2):ℝ) :=
    (hbound z ha hz).trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (rpow_decay_le _) hC)
  obtain ⟨hia,heq⟩ := TruthMines.Core.NumberTheory.Analytic.integral_line_eq hab hF hb
  obtain ⟨hib,_⟩ := TruthMines.Core.NumberTheory.Analytic.integral_line_eq (σ:=b) (τ:=b) le_rfl
    (hF.mono fun z hz=>⟨hab.trans hz.1,hz.2⟩) (fun z hz hzb=>hb z (hab.trans hz) hzb)
  exact ⟨hia,hib,congrArg ((2*(Real.pi:ℂ))⁻¹ * ·) heq⟩

/-- Shift a contour across the sole simple pole at zero of F(w)/w.  The analytic
function F has inverse-quadratic decay, and the normalized vertical integrals
are absolutely convergent. -/
theorem vertical_shift_single_pole {F:ℂ→ℂ} {a b C:ℝ} (ha2:-2<a) (ha:a<0) (hb:0<b)
    (hC:0≤C) (hF:DifferentiableOn ℂ F {z:ℂ|a≤z.re ∧ z.re≤b})
    (hbound:∀ z:ℂ, a≤z.re → z.re≤b → ‖F z‖≤C/(1+|z.im|)^2) :
    Integrable (fun t:ℝ=>F (verticalPoint a t)/verticalPoint a t) ∧
    Integrable (fun t:ℝ=>F (verticalPoint b t)/verticalPoint b t) ∧
    verticalIntegral (fun z=>F z/z) b=verticalIntegral (fun z=>F z/z) a+F 0 := by
  let H : ℂ→ℂ := fun z=>dslope F 0 z + F 0/(z+2)
  have hpos (z:ℂ) (hz:a≤z.re) : z+2≠0 := by
    intro he
    have hh := congrArg Complex.re he
    norm_num [add_re] at hh
    linarith
  have hn : {z:ℂ|a≤z.re ∧ z.re≤b} ∈ 𝓝 (0:ℂ) := by
    have hO : IsOpen {z:ℂ|a<z.re ∧ z.re<b} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    exact mem_of_superset (hO.mem_nhds (by simpa using And.intro ha hb))
      (fun z hz=>⟨hz.1.le,hz.2.le⟩)
  have hH : DifferentiableOn ℂ H {z:ℂ|a≤z.re ∧ z.re≤b} := by
    apply ((Complex.differentiableOn_dslope hn).mpr hF).add
    exact DifferentiableOn.div (differentiableOn_const _) (differentiableOn_id.add_const _)
      (fun z hz=>hpos z hz.1)
  have hdecomp (z:ℂ) (hz:z≠0) (hz2:z+2≠0) :
      H z+F 0*residueKernel z=F z/z := by
    have he := sub_smul_dslope F 0 z
    simp only [sub_zero,smul_eq_mul] at he
    unfold H residueKernel
    field_simp
    linear_combination (z+2)*he
  have htail (z:ℂ) (hza:a≤z.re) (hzb:z.re≤b) (ht:1≤|z.im|) :
      ‖H z‖≤(C+8*‖F 0‖)/(1+|z.im|)^2 := by
    have hz : z≠0 := by intro he; norm_num [he] at ht
    have hz2 := hpos z hza
    have h1 : 1≤‖z‖ := ht.trans (abs_im_le_norm z)
    have h2 : |z.im|≤‖z+2‖ := by simpa using abs_im_le_norm (z+2)
    have hr : ‖residueKernel z‖≤8/(1+|z.im|)^2 := by
      rw [residueKernel_eq hz hz2,norm_div,norm_ofNat,norm_mul]
      calc _ ≤ 2/(|z.im| * |z.im|) := by
             apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
             exact mul_le_mul (abs_im_le_norm z) h2 (abs_nonneg _) (norm_nonneg _)
           _ ≤ _ := by
             apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
             nlinarith [mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg z.im)]
    have hf : ‖F z/z‖≤C/(1+|z.im|)^2 := by
      rw [norm_div]
      exact (div_le_self (norm_nonneg _) h1).trans (hbound z hza hzb)
    have he : H z=F z/z-F 0*residueKernel z := eq_sub_of_add_eq (hdecomp z hz hz2)
    rw [he]
    calc _ ≤ ‖F z/z‖+‖F 0*residueKernel z‖ := norm_sub_le _ _
      _ ≤ C/(1+|z.im|)^2+‖F 0‖*(8/(1+|z.im|)^2) := by
        rw [norm_mul]
        exact add_le_add hf (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
      _ = _ := by ring
  obtain ⟨D,hD,hd⟩ := strip_decay_of_tail
    (by positivity : 0≤C+8*‖F 0‖) hH.continuousOn htail
  obtain ⟨hia,hib,heq⟩ := vertical_shift_regular (ha.le.trans hb.le) hD hH hd
  have hline (c:ℝ) (hc:c≠0) (hc2:0<c+2) :
      (fun t:ℝ=>F (verticalPoint c t)/verticalPoint c t)=
      fun t:ℝ=>H (verticalPoint c t)+F 0*residueKernel (verticalPoint c t) := by
    funext t
    apply (hdecomp _ (verticalPoint_ne_zero hc t) _).symm
    intro he
    have h := congrArg Complex.re he
    norm_num [verticalPoint_re,add_re] at h
    linarith
  have hrA := (residueKernel_integrable ha.ne (by linarith : a+2≠0)).const_mul (F 0)
  have hrB := (residueKernel_integrable hb.ne' (by linarith : b+2≠0)).const_mul (F 0)
  have hia' : Integrable (fun t:ℝ=>F (verticalPoint a t)/verticalPoint a t) := by
    rw [hline a ha.ne (by linarith)]
    exact hia.add hrA
  have hib' : Integrable (fun t:ℝ=>F (verticalPoint b t)/verticalPoint b t) := by
    rw [hline b hb.ne' (by linarith)]
    exact hib.add hrB
  refine ⟨hia',hib',?_⟩
  unfold verticalIntegral at heq ⊢
  rw [hline a ha.ne (by linarith),hline b hb.ne' (by linarith),
    integral_add hia hrA,integral_add hib hrB,integral_const_mul,integral_const_mul,
    residueKernel_integral a ha.ne (by linarith),residueKernel_integral b hb.ne' (by linarith),
    ite_eq_right (not_lt.mpr ha.le),ite_eq_left hb,mul_zero,add_zero]
  have hnπ: (2*(Real.pi:ℂ))≠0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp at heq ⊢
  linear_combination -heq

end TruthMines.Core.NumberTheory.Analytic.DirichletAFE
