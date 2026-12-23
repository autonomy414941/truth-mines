module
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The beta kernel on the real logarithmic line
A genuinely integrable beta pairing is the Fourier input to the archimedean
Barnes rank reduction. All powers use the positive real branch. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Real Complex
open scoped Topology FourierTransform
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

def betaKernel (a c:ℂ)(x:ℝ):ℂ :=
  (Real.sigmoid x : ℂ)^a * (Real.sigmoid (-x):ℂ)^c

private def eulerIntegrand (a c:ℂ)(y:ℝ):ℂ :=
  (y:ℂ)^(a-1) * (1-(y:ℂ))^(c-1)

private theorem mul_cpow_pred (z a:ℂ)(hz:z≠0):z*z^(a-1)=z^a:=by
  calc
    _=z^(1:ℂ)*z^(a-1):=by rw [Complex.cpow_one]
    _=z^((1:ℂ)+(a-1)):=(Complex.cpow_add _ _ hz).symm
    _=z^a:=by congr 1;ring

private theorem beta_substitution (a c:ℂ)(x:ℝ):
    |Real.sigmoid x*(1-Real.sigmoid x)| • eulerIntegrand a c (Real.sigmoid x)=betaKernel a c x:=by
  let y:=Real.sigmoid x
  have pos:0<y:=Real.sigmoid_pos _
  have rem:0<1-y:=sub_pos.mpr (Real.sigmoid_lt_one _)
  have ny:(y:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pos.ne'
  have nr:1-(y:ℂ)≠0:=by exact_mod_cast rem.ne'
  change |y*(1-y)| • ((y:ℂ)^(a-1)*(1-(y:ℂ))^(c-1)) =
    (y:ℂ)^a*(Real.sigmoid (-x):ℂ)^c
  rw [abs_of_pos (mul_pos pos rem),Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,Real.sigmoid_neg,Complex.ofReal_sub,Complex.ofReal_one]
  change ((y:ℂ)*(1-(y:ℂ)))*((y:ℂ)^(a-1)*(1-(y:ℂ))^(c-1))=(y:ℂ)^a*(1-(y:ℂ))^c
  calc
    _=((y:ℂ)*(y:ℂ)^(a-1))*((1-(y:ℂ))*(1-(y:ℂ))^(c-1)):=by ring
    _=_:=by rw [mul_cpow_pred _ _ ny,mul_cpow_pred _ _ nr]

private theorem sigmoid_univ : Real.sigmoid '' (univ:Set ℝ)=Ioo 0 1:=by
  rw [image_univ,Real.range_sigmoid]

theorem betaKernel_integrable {a c:ℂ}(ha:0<a.re)(hc:0<c.re):Integrable (betaKernel a c):=by
  have ee:IntegrableOn (eulerIntegrand a c) (Ioc (0:ℝ) 1):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (Complex.betaIntegral_convergent ha hc)
  have val:IntegrableOn (eulerIntegrand a c) (Real.sigmoid '' (univ:Set ℝ)):=by
    rw [sigmoid_univ];exact ee.mono_set (fun _ hx=>⟨hx.1,hx.2.le⟩)
  have shift:=(integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _=>(Real.hasDerivAt_sigmoid x).hasDerivWithinAt) Real.sigmoid_injective.injOn
    (eulerIntegrand a c)).mp val
  simpa only [beta_substitution,integrableOn_univ] using shift

theorem betaKernel_integral (a c:ℂ): ∫x:ℝ,betaKernel a c x=Complex.betaIntegral a c:=by
  have shift:=integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _=>(Real.hasDerivAt_sigmoid x).hasDerivWithinAt) Real.sigmoid_injective.injOn
    (eulerIntegrand a c)
  rw [sigmoid_univ] at shift
  simp only [beta_substitution, setIntegral_univ] at shift
  rw [←shift,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  rfl

theorem gamma_betaKernel {a c:ℂ}(ha:0<a.re)(hc:0<c.re):
    Complex.Gamma (a+c)*(∫x:ℝ,betaKernel a c x)=Complex.Gamma a*Complex.Gamma c := by
  rw [betaKernel_integral];exact (Complex.Gamma_mul_Gamma_eq_betaIntegral ha hc).symm

/-- The frequency convention is Mathlib's Fourier character, with its actual factor of 2π. -/
def archFrequency (u:ℝ):ℂ:=((2*Real.pi*u:ℝ):ℂ)*Complex.I

private theorem log_sigmoid_difference (x:ℝ):
    Complex.log (Real.sigmoid x:ℂ)-Complex.log (Real.sigmoid (-x):ℂ)=(x:ℂ):=by
  have d:Real.log (Real.sigmoid x)-Real.log (Real.sigmoid (-x))=x:=by
    rw [←Real.sigmoid_mul_rexp_neg,Real.log_mul (Real.sigmoid_pos _).ne' (Real.exp_pos _).ne',Real.log_exp];ring
  rw [←Complex.ofReal_log (Real.sigmoid_nonneg _),←Complex.ofReal_log (Real.sigmoid_nonneg _),
    ←Complex.ofReal_sub,d]

private theorem beta_modulation (a c:ℂ)(ξ x:ℝ):
    Complex.exp (((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I)*betaKernel a c x =
      betaKernel (a-archFrequency ξ) (c+archFrequency ξ) x:=by
  have hn:((Real.sigmoid x:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sigmoid_pos _).ne'
  have hm:((Real.sigmoid (-x):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sigmoid_pos _).ne'
  have rep:((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I =
      (Complex.log (Real.sigmoid (-x):ℂ)-Complex.log (Real.sigmoid x:ℂ))*archFrequency ξ:=by
    rw [show Complex.log (Real.sigmoid (-x):ℂ)-Complex.log (Real.sigmoid x:ℂ)=-(x:ℂ) by
      linear_combination -(log_sigmoid_difference x)]
    unfold archFrequency;push_cast;ring
  simp only [betaKernel,Complex.cpow_def_of_ne_zero hn,Complex.cpow_def_of_ne_zero hm,←Complex.exp_add]
  congr 1
  rw [rep];ring

theorem betaKernel_fourier (a c:ℂ)(ξ:ℝ): 𝓕 (betaKernel a c) ξ =
    Complex.betaIntegral (a-archFrequency ξ) (c+archFrequency ξ):=by
  rw [Real.fourier_real_eq_integral_exp_smul,←betaKernel_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x=>beta_modulation a c ξ x)

@[simp] theorem archFrequency_re (ξ:ℝ):(archFrequency ξ).re=0:=by simp [archFrequency]
@[simp] theorem archFrequency_im (ξ:ℝ):(archFrequency ξ).im=2*Real.pi*ξ:=by simp [archFrequency]

private theorem beta_rise {u v:ℂ}(hu:0<u.re)(hv:0<v.re):
    u * Complex.betaIntegral u v=(u+v)*Complex.betaIntegral (u+1) v:=by
  have huv:0<(u+v).re:=by simpa using add_pos hu hv
  have hu1:0<(u+1).re:=by simp only [Complex.add_re,Complex.one_re];linarith
  have un:u≠0:=fun h=>by simp [h] at hu
  have sn:u+v≠0:=fun h=>by simp [h] at huv
  apply mul_left_cancel₀ (Complex.Gamma_ne_zero_of_re_pos huv)
  calc
    Complex.Gamma (u+v)*(u*Complex.betaIntegral u v)=u*(Complex.Gamma u*Complex.Gamma v):=by
      rw [Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv];ring
    _=Complex.Gamma (u+1)*Complex.Gamma v:=by rw [Complex.Gamma_add_one _ un];ring
    _=Complex.Gamma (u+1+v)*Complex.betaIntegral (u+1) v:=Complex.Gamma_mul_Gamma_eq_betaIntegral hu1 hv
    _=_:=by rw [show u+1+v=(u+v)+1 by ring,Complex.Gamma_add_one _ sn];ring

theorem betaKernel_fourier_rise {a c:ℂ}(ha:0<a.re)(hc:0<c.re)(ξ:ℝ):
    (a-archFrequency ξ)* 𝓕 (betaKernel a c) ξ=(a+c)* 𝓕 (betaKernel (a+1) c) ξ:=by
  have hu:0<(a-archFrequency ξ).re:=by simp [ha]
  have hv:0<(c+archFrequency ξ).re:=by simp [hc]
  rw [betaKernel_fourier,betaKernel_fourier]
  have e:=beta_rise hu hv
  rw [show a-archFrequency ξ+(c+archFrequency ξ)=a+c by ring,
    show a-archFrequency ξ+1=a+1-archFrequency ξ by ring] at e
  exact e

private theorem betaKernel_decay {a c:ℂ}(ha:0<a.re)(hc:0<c.re):
    ∃K:ℝ,∀ξ:ℝ, ‖𝓕 (betaKernel a c) ξ‖≤K*(1+ξ^2)⁻¹:=by
  let L (v:ℂ):= ∫x:ℝ,‖betaKernel v c x‖
  let F (v:ℂ)(ξ:ℝ):=𝓕 (betaKernel v c) ξ
  have bd (v:ℂ)(t:ℝ):‖F v t‖≤L v:=Real.norm_fourier_le_integral_norm _ _
  let K:ℝ:=(1+a.im^2)*L a+‖(a+1+c)*(a+c)‖*L (a+1+1)
  refine ⟨K,?_⟩
  intro t
  have ha1:0<(a+1).re:=by simp only [Complex.add_re,Complex.one_re];linarith
  have e:((a+1-archFrequency t)*(a-archFrequency t))*F a t =
      ((a+1+c)*(a+c))*F (a+1+1) t:=by
    calc
      _=(a+1-archFrequency t)*((a-archFrequency t)*F a t):=by ring
      _=(a+c)*((a+1-archFrequency t)*F (a+1) t):=by
        rw [show (a-archFrequency t)*F a t=(a+c)*F (a+1) t from betaKernel_fourier_rise ha hc t];ring
      _=_:=by rw [show (a+1-archFrequency t)*F (a+1) t=(a+1+c)*F (a+1+1) t from betaKernel_fourier_rise ha1 hc t];ring
  have p1:|a.im-2*Real.pi*t|≤‖a-archFrequency t‖:=by
    simpa only [Complex.sub_im,archFrequency_im] using Complex.abs_im_le_norm (a-archFrequency t)
  have p2:|a.im-2*Real.pi*t|≤‖a+1-archFrequency t‖:=by
    simpa only [Complex.sub_im,Complex.add_im,Complex.one_im,add_zero,archFrequency_im] using
      Complex.abs_im_le_norm (a+1-archFrequency t)
  have sqbd:(a.im-2*Real.pi*t)^2≤‖(a+1-archFrequency t)*(a-archFrequency t)‖:=by
    rw [norm_mul,←sq_abs,pow_two];exact mul_le_mul p2 p1 (abs_nonneg _) (norm_nonneg _)
  have g:(a.im-2*Real.pi*t)^2*‖F a t‖≤‖(a+1+c)*(a+c)‖*L (a+1+1):=by
    calc
      _≤‖(a+1-archFrequency t)*(a-archFrequency t)‖*‖F a t‖:=by gcongr
      _=‖((a+1+c)*(a+c))*F (a+1+1) t‖:=by rw [←norm_mul,e]
      _≤_:=by rw [norm_mul];gcongr;exact bd _ _
  have lp:1≤Real.pi^2:=by nlinarith [Real.two_le_pi,sq_nonneg (Real.pi-1)]
  have qt:t^2≤a.im^2+(a.im-2*Real.pi*t)^2:=by
    nlinarith [sq_nonneg (a.im-Real.pi*t),mul_nonneg (sub_nonneg.mpr lp) (sq_nonneg t),sq_nonneg (Real.pi*t)]
  change ‖F a t‖≤K*(1+t^2)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _≤(1+a.im^2)*‖F a t‖+(a.im-2*Real.pi*t)^2*‖F a t‖:=by nlinarith [mul_le_mul_of_nonneg_right qt (norm_nonneg (F a t))]
    _≤K:=add_le_add (mul_le_mul_of_nonneg_left (bd _ _) (by positivity)) g

theorem betaKernel_fourier_integrable {a c:ℂ}(ha:0<a.re)(hc:0<c.re):Integrable (𝓕 (betaKernel a c)):=by
  obtain ⟨K,bound⟩:=betaKernel_decay ha hc
  have cont:Continuous (𝓕 (betaKernel a c)):=VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ (betaKernel_integrable ha hc)
  exact (integrable_inv_one_add_sq.const_mul K).mono' cont.aestronglyMeasurable (Eventually.of_forall bound)

theorem betaKernel_continuous (a c:ℂ):Continuous (betaKernel a c):=by
  have rep:betaKernel a c=fun x:ℝ=>Complex.exp ((Real.log (Real.sigmoid x):ℂ)*a+
      (Real.log (Real.sigmoid (-x)):ℂ)*c):=by
    funext x
    simp only [betaKernel,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sigmoid_pos _).ne'),
      ←Complex.ofReal_log (Real.sigmoid_nonneg _),Complex.exp_add]
  rw [rep]
  have s:Continuous Real.sigmoid:=_root_.continuous_sigmoid
  have t:Continuous (fun x:ℝ=>Real.log (Real.sigmoid x)):=s.log (fun x=>(Real.sigmoid_pos x).ne')
  exact (((Complex.continuous_ofReal.comp t).mul_const _).add
    ((Complex.continuous_ofReal.comp (t.comp continuous_neg)).mul_const _)).cexp

private theorem betaKernel_product (a b c d:ℂ)(x:ℝ):
    betaKernel a c x*betaKernel b d (-x)=betaKernel (a+d) (c+b) x:=by
  have hn:((Real.sigmoid x:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sigmoid_pos _).ne'
  have hm:((Real.sigmoid (-x):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sigmoid_pos _).ne'
  simp only [betaKernel,neg_neg,Complex.cpow_add _ _ hn,Complex.cpow_add _ _ hm];ring

private theorem bilinear_parseval {f g:ℝ→ℂ}(hf:Integrable f)(hg:Integrable g)
    (hg':Integrable (𝓕 g))(cont:Continuous g):
    (∫ t:ℝ,𝓕 f t*𝓕 g t)=∫ x:ℝ,f x*g (-x):=by
  have hfub:=VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg'
  rw [flip_innerₗ] at hfub
  calc
    _=∫ x:ℝ,f x*𝓕 (𝓕 g) x:=hfub
    _=_:=by
      apply integral_congr_ae
      filter_upwards [] with x
      have inv:=hg.fourierInv_fourier_eq hg' (cont.continuousAt (x:=-x))
      rw [Real.fourierInv_eq_fourier_neg,neg_neg] at inv;rw [inv]

def gammaPair (a c:ℂ)(t:ℝ):ℂ:=Complex.Gamma (a-archFrequency t)*Complex.Gamma (c+archFrequency t)

private theorem gammaPair_eq {a c:ℂ}(ha:0<a.re)(hc:0<c.re)(t:ℝ):
    gammaPair a c t=Complex.Gamma (a+c)*𝓕 (betaKernel a c) t:=by
  rw [gammaPair,betaKernel_fourier,Complex.Gamma_mul_Gamma_eq_betaIntegral
    (show 0<(a-archFrequency t).re by simp [ha]) (show 0<(c+archFrequency t).re by simp [hc])]
  rw [show a-archFrequency t+(c+archFrequency t)=a+c by ring]

/-- Barnes's first lemma on the normalized real Fourier line. Its integral is
absolutely convergent; the two unreflected factors have one sign and the
two reflected factors the other. -/
theorem barnes_first_fourier {a b c d:ℂ}
    (ha:0<a.re)(hb:0<b.re)(hc:0<c.re)(hd:0<d.re):
    Integrable (fun t:ℝ=>gammaPair a c t*gammaPair b d t) ∧
    (∫t:ℝ,gammaPair a c t*gammaPair b d t)=
      Complex.Gamma (a+c)*Complex.Gamma (b+d)*Complex.Gamma (a+d)*Complex.Gamma (b+c)/
        Complex.Gamma (a+b+c+d):=by
  let f:=betaKernel a c
  let g:=betaKernel b d
  have hf:Integrable f:=betaKernel_integrable ha hc
  have hg:Integrable g:=betaKernel_integrable hb hd
  have hg':Integrable (𝓕 g):=betaKernel_fourier_integrable hb hd
  have cf:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have cg:Continuous (𝓕 g):=VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have eint:Integrable (fun t:ℝ=>𝓕 f t*𝓕 g t):=by
    apply (hg'.norm.const_mul (∫x:ℝ,‖f x‖)).mono' (cf.mul cg).aestronglyMeasurable
    filter_upwards [] with t
    change ‖𝓕 f t*𝓕 g t‖≤_
    rw [norm_mul];exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)
  let C:=Complex.Gamma (a+c)*Complex.Gamma (b+d)
  have rep:(fun t:ℝ=>gammaPair a c t*gammaPair b d t)=fun t:ℝ=>C*(𝓕 f t*𝓕 g t):=by
    funext t;rw [gammaPair_eq ha hc,gammaPair_eq hb hd];dsimp [C,f,g];ring
  rw [rep]
  refine ⟨eint.const_mul C,?_⟩
  rw [integral_const_mul,bilinear_parseval hf hg hg' (betaKernel_continuous _ _)]
  change C*(∫x:ℝ,betaKernel a c x*betaKernel b d (-x))=_
  simp_rw [betaKernel_product,betaKernel_integral]
  have h1:0<(a+d).re:=by simpa using add_pos ha hd
  have h2:0<(c+b).re:=by simpa using add_pos hc hb
  have h3:0<(a+b+c+d).re:=by simp only [Complex.add_re];linarith
  have h:=Complex.Gamma_mul_Gamma_eq_betaIntegral h1 h2
  rw [show a+d+(c+b)=a+b+c+d by ring,add_comm c b] at h
  apply (eq_div_iff (Complex.Gamma_ne_zero_of_re_pos h3)).mpr
  dsimp [C]
  calc
    _=(Complex.Gamma (a+c)*Complex.Gamma (b+d))*
      (Complex.Gamma (a+b+c+d)*Complex.betaIntegral (a+d) (b+c)):=by rw [add_comm c b];ring
    _=_:=by rw [←h];ring

private def piWeight (z:ℂ):ℂ := (Real.pi:ℂ)^(-z/2)
private theorem piWeight_add (a b:ℂ):piWeight (a+b)=piWeight a*piWeight b:=by
  unfold piWeight;rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)];congr 1;ring
private theorem piWeight_ne (z:ℂ):piWeight z≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
private theorem gammaR_product (a c:ℂ)(t:ℝ):
    Complex.Gammaℝ (a-2*archFrequency t)*Complex.Gammaℝ (c+2*archFrequency t)=
      piWeight (a+c)*gammaPair (a/2) (c/2) t:=by
  change (piWeight (a-2*archFrequency t)*Complex.Gamma ((a-2*archFrequency t)/2))*
    (piWeight (c+2*archFrequency t)*Complex.Gamma ((c+2*archFrequency t)/2)) = _
  rw [show (a-2*archFrequency t)/2=a/2-archFrequency t by ring,
    show (c+2*archFrequency t)/2=c/2+archFrequency t by ring]
  have eq:piWeight (a-2*archFrequency t)*piWeight (c+2*archFrequency t)=piWeight (a+c):=by
    rw [←piWeight_add];congr 1;ring
  rw [←eq];unfold gammaPair;ring

/-- The four real-place gamma factors on an actual vertical line, parameterized
by its imaginary coordinate carrying ordinary Lebesgue measure. -/
def realBarnesIntegrand (a b c d:ℂ)(t:ℝ):ℂ :=
  Complex.Gammaℝ (a+(t:ℂ)*Complex.I)*Complex.Gammaℝ (b+(t:ℂ)*Complex.I)*
    Complex.Gammaℝ (c-(t:ℂ)*Complex.I)*Complex.Gammaℝ (d-(t:ℂ)*Complex.I)

/-- The normalization used by Ishii--Stade (1.9). In particular the measure
factor is 1/(4π), not 1/(2π). No assumed analytic continuation or integrability. -/
theorem barnes_first_real_gamma {a b c d:ℂ}(ha:0<a.re)(hb:0<b.re)(hc:0<c.re)(hd:0<d.re):
    Integrable (realBarnesIntegrand a b c d) ∧
    (4*(Real.pi:ℂ))⁻¹*(∫t:ℝ,realBarnesIntegrand a b c d t)=
      Complex.Gammaℝ (a+c)*Complex.Gammaℝ (b+d)*Complex.Gammaℝ (a+d)*Complex.Gammaℝ (b+c)/
        Complex.Gammaℝ (a+b+c+d):=by
  let H:=realBarnesIntegrand a b c d
  let S:=a+b+c+d
  have half (z:ℂ)(hz:0<z.re):0<(z/2).re:=by simpa using hz
  obtain ⟨gi,ge⟩:=barnes_first_fourier (half a ha) (half b hb) (half c hc) (half d hd)
  have rep:(fun x:ℝ=>H ((-4*Real.pi)*x))=
      fun t:ℝ=>piWeight S*(gammaPair (a/2) (c/2) t*gammaPair (b/2) (d/2) t):=by
    funext t
    have fw:((((-4*Real.pi)*t:ℝ):ℂ)*Complex.I)= -(2*archFrequency t):=by
      unfold archFrequency;push_cast;ring
    dsimp only [H,realBarnesIntegrand]
    rw [fw];simp only [←sub_eq_add_neg,sub_neg_eq_add]
    calc
      _=(Complex.Gammaℝ (a-2*archFrequency t)*Complex.Gammaℝ (c+2*archFrequency t))*
        (Complex.Gammaℝ (b-2*archFrequency t)*Complex.Gammaℝ (d+2*archFrequency t)):=by ring
      _=_:=by rw [gammaR_product,gammaR_product,
          show piWeight S=piWeight (a+c)*piWeight (b+d) by rw [←piWeight_add];dsimp [S];congr 1;ring];ring
  have cn:(-4*Real.pi:ℝ)≠0:=by positivity
  have ui:Integrable H:=(integrable_comp_mul_left_iff H cn).mp (by rw [rep];exact gi.const_mul _)
  refine ⟨ui,?_⟩
  have changeVar:(∫x:ℝ,H ((-4*Real.pi)*x))=(4*(Real.pi:ℂ))⁻¹*(∫t:ℝ,H t):=by
    rw [Measure.integral_comp_mul_left,abs_inv,abs_of_neg (show (-4:ℝ)*Real.pi<0 from mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos),
      Complex.real_smul,Complex.ofReal_inv]
    push_cast;ring
  change (4*(Real.pi:ℂ))⁻¹*(∫t:ℝ,H t)=_
  rw [←changeVar,rep,integral_const_mul,ge]
  have pf:piWeight (a+c)*piWeight (b+d)*piWeight (a+d)*piWeight (b+c)=piWeight S*piWeight S:=by
    simp only [←piWeight_add];dsimp [S];congr 1;ring
  have hs:0<S.re:=by change 0<a.re+b.re+c.re+d.re;linarith
  have gz:=Complex.Gamma_ne_zero_of_re_pos (half S hs)
  have eq (z:ℂ):Complex.Gammaℝ z=piWeight z*Complex.Gamma (z/2):=rfl
  simp only [eq]
  rw [show a/2+c/2=(a+c)/2 by ring,show b/2+d/2=(b+d)/2 by ring,
    show a/2+d/2=(a+d)/2 by ring,show b/2+c/2=(b+c)/2 by ring,
    show a/2+b/2+c/2+d/2=S/2 by dsimp [S];ring]
  change piWeight S*(_/Complex.Gamma (S/2))=_/(piWeight S*Complex.Gamma (S/2))
  apply (eq_div_iff (mul_ne_zero (piWeight_ne S) gz)).mpr
  calc
    _=(piWeight S*piWeight S)*(Complex.Gamma ((a+c)/2)*Complex.Gamma ((b+d)/2)*
         Complex.Gamma ((a+d)/2)*Complex.Gamma ((b+c)/2)):=by field_simp [gz]
    _=_:=by rw [←pf];ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.betaKernel_integrable
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.gamma_betaKernel
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.betaKernel_fourier
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.betaKernel_fourier_integrable
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.barnes_first_fourier
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.barnes_first_real_gamma
