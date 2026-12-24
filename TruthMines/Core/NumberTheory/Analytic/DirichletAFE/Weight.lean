module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.AnalyticBounds
public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth weights and their analytic-conductor bounds

The weight is an absolutely convergent Mellin integral of the actual
conductor-gamma ratio. Its length is (q(1+|Im s|))^(k/2). Contour shifting
gives arbitrarily rapid decay beyond that length and the normalized
small-argument asymptotic, uniformly in the conductor and height. Compare
Iwaniec and Kowalski, Analytic Number Theory, Proposition 5.4.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.DirichletAFE

open Complex DirichletCharacter MeasureTheory Filter

variable {q:ℕ} [NeZero q]

/-- The natural conductor length for the kth power of a primitive Dirichlet L-function. -/
noncomputable def analyticLength (q:ℕ) (s:ℂ) (k:ℕ) : ℝ :=
  ((q:ℝ)*(1+|s.im|))^((k:ℝ)/2)

omit [NeZero q] in
theorem analyticLength_pos (hq:0<q) (s:ℂ) (k:ℕ) : 0<analyticLength q s k := by
  unfold analyticLength
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  positivity

/-- Numerator of the Mellin weight integrand (the simple pole 1/w is separate). -/
noncomputable def weightKernel (χ:DirichletCharacter ℂ q) (s:ℂ) (k:ℕ) (x:ℝ) (w:ℂ) : ℂ :=
  testKernel s k w*(archFactor χ (s+w)/archFactor χ s)^k*(x:ℂ)^(-w)

omit [NeZero q] in
/-- Separates the argument dependence of the weight from its conductor-gamma kernel. -/
theorem weightKernel_factor (χ:DirichletCharacter ℂ q) (s:ℂ) (k:ℕ) (x:ℝ) (w:ℂ) :
    weightKernel χ s k x w=weightKernel χ s k 1 w*(x:ℂ)^(-w) := by
  simp only [weightKernel,ofReal_one,one_cpow,mul_one]

/-- Smooth weight on the right-hand contour. -/
noncomputable def smoothWeight (χ:DirichletCharacter ℂ q) (s:ℂ) (k:ℕ) (x:ℝ) : ℂ :=
  verticalIntegral (fun w=>weightKernel χ s k x w/w) 1

omit [NeZero q] in
/-- The same weight expressed directly through Mathlib's inverse Mellin transform. -/
theorem smoothWeight_eq_mellinInv (χ:DirichletCharacter ℂ q) (s:ℂ) (k:ℕ) (x:ℝ) :
    smoothWeight χ s k x=mellinInv 1
      (fun w=>testKernel s k w*(archFactor χ (s+w)/archFactor χ s)^k/w) x := by
  unfold smoothWeight verticalIntegral mellinInv weightKernel
  rw [Complex.real_smul]
  push_cast
  rw [one_div]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t=>by simp only [smul_eq_mul]; ring

theorem weightKernel_zero (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:0<s.re) (k:ℕ) (x:ℝ) :
    weightKernel χ s k x 0=1 := by
  simp [weightKernel,testKernel_zero,archFactor_ne_zero χ hs]

theorem differentiableAt_archFactor (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:0<s.re) :
    DifferentiableAt ℂ (archFactor χ) s := by
  have hq:(q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  unfold archFactor
  exact ((by fun_prop : DifferentiableAt ℂ (fun z:ℂ=>z/2) s).const_cpow (Or.inl hq)).mul
    (differentiableAt_gammaFactor χ hs)

theorem differentiableAt_weightKernel (χ:DirichletCharacter ℂ q) (s:ℂ) (k:ℕ) {x:ℝ}
    (hx:0<x) {w:ℂ} (hw:0<(s+w).re) :
    DifferentiableAt ℂ (weightKernel χ s k x) w := by
  have h : DifferentiableAt ℂ (fun w=>archFactor χ (s+w)) w :=
    (differentiableAt_archFactor χ hw).comp w (by fun_prop : DifferentiableAt ℂ (fun z:ℂ=>s+z) w)
  have ht := (differentiable_testKernel s k).differentiableAt (x:=w)
  have hp : DifferentiableAt ℂ (fun w:ℂ=>(x:ℂ)^(-w)) w :=
    (by fun_prop : DifferentiableAt ℂ (fun z:ℂ=>-z) w).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  exact (ht.mul ((h.div_const _).pow k)).mul hp

private theorem norm_archRatio_le {a b:ℝ} (ha:0<a) (hab:a≤b) :
    ∃ A B:ℝ,0<A ∧ 0<B ∧ ∀ {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (s w:ℂ),
      a≤s.re→s.re≤b→a≤(s+w).re→(s+w).re≤b→
      ‖archFactor χ (s+w)/archFactor χ s‖≤
        A*Real.exp (B*|w.im|)*((q:ℝ)*(1+|s.im|))^(w.re/2) := by
  obtain ⟨A,B,hA,hB,hg⟩:=gammaFactor_ratio ha hab
  refine ⟨A,B,hA,hB,?_⟩
  intro q _ χ s w hs hs' hw hw'
  have hq:(q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hq':0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hγ := hg χ s (s+w) hs hs' hw hw'
  simp only [add_im,add_re,add_sub_cancel_left] at hγ
  rw [archFactor,archFactor,mul_div_mul_comm,← cpow_sub _ _ hq,norm_mul,
    norm_natCast_cpow_of_pos (NeZero.pos q),
    show ((s+w)/2-s/2:ℂ).re=w.re/2 by simp [sub_re,div_ofNat_re]; ring]
  calc _ ≤ (q:ℝ)^(w.re/2)*(A*Real.exp (B*|w.im|)*(1+|s.im|)^(w.re/2)) :=
      mul_le_mul_of_nonneg_left hγ (by positivity)
    _ = _ := by rw [Real.mul_rpow hq'.le (by positivity)]; ring

/-- Uniform inverse-square ordinate decay throughout every closed admissible
strip, with the exact conductor-length exponent equal to Re w. -/
theorem weightKernel_bound {δ a b:ℝ} (hδ:0<δ) (hδ':δ≤1/2)
    (ha:0<δ+a) (k:ℕ) :
    ∃ D:ℝ,0<D ∧ ∀ {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (s w:ℂ) (x:ℝ),
      δ≤s.re→s.re≤1-δ→0<x→a≤w.re→w.re≤b→
      ‖weightKernel χ s k x w‖≤D*(analyticLength q s k/x)^w.re/(1+|w.im|)^2 := by
  let α:ℝ:=min δ (δ+a)
  let β:ℝ:=max 1 (1+b)
  let R:ℝ:=max |a| |b|
  let M:ℝ:=1+(R+1)^2/δ^2
  have hα:0<α := lt_min hδ ha
  have hαβ:α≤β := (min_le_left _ _).trans (by linarith [le_max_left (1:ℝ) (1+b)])
  have hR:0≤R := (abs_nonneg a).trans (le_max_left _ _)
  obtain ⟨A,B,hA,hB,hg⟩:=norm_archRatio_le hα hαβ
  obtain ⟨E,hE,he⟩:=gaussian_polynomial_decay ((k:ℝ)*B) (4*k)
  let K:ℝ:=Real.exp (R^2)*M^(2*k)*A^k
  refine ⟨K*E,by dsimp [K,M]; positivity,?_⟩
  intro q _ χ s w x hs hs' hx hw hw'
  have hq:0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hL:0<analyticLength q s k := analyticLength_pos (NeZero.pos q) s k
  let N:ℝ:=(q:ℝ)*(1+|s.im|)
  have hN:0<N := by unfold N; positivity
  have hR' : |w.re|≤R := abs_le.mpr ⟨
    (neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hw),
    hw'.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  have htest := norm_testKernel_le hδ hR k hs hs' hR'
  change ‖testKernel s k w‖≤Real.exp (R^2-w.im^2)*M^(2*k)*(1+|w.im|)^(4*k) at htest
  have hratio := hg χ s w ((min_le_left _ _).trans hs)
    (by dsimp [β]; linarith [le_max_left (1:ℝ) (1+b)])
    (by simpa only [add_re] using (min_le_right δ (δ+a)).trans (add_le_add hs hw))
    (by dsimp [β]; linarith [le_max_right (1:ℝ) (1+b)])
  change ‖archFactor χ (s+w)/archFactor χ s‖≤A*Real.exp (B*|w.im|)*N^(w.re/2) at hratio
  have hpow : (N^(w.re/2))^k=(analyticLength q s k)^w.re := by
    rw [← Real.rpow_mul_natCast hN.le,analyticLength,← Real.rpow_mul (by positivity)]
    unfold N
    congr 1
    ring
  have hexp : (Real.exp (B*|w.im|))^k=Real.exp ((k:ℝ)*B*|w.im|) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hscale : (analyticLength q s k)^w.re*x^(-w.re)=(analyticLength q s k/x)^w.re := by
    rw [Real.div_rpow hL.le hx.le,Real.rpow_neg hx.le,div_eq_mul_inv]
  have hK:0≤K := by dsimp [K,M]; positivity
  rw [weightKernel,norm_mul,norm_mul,norm_pow,norm_cpow_eq_rpow_re_of_pos hx,neg_re]
  calc
    _ ≤ (Real.exp (R^2-w.im^2)*M^(2*k)*(1+|w.im|)^(4*k))*
      ((A*Real.exp (B*|w.im|)*N^(w.re/2))^k)*x^(-w.re) := by gcongr
    _ = K*((analyticLength q s k)^w.re*x^(-w.re))*
      (Real.exp (-w.im^2+(k:ℝ)*B*|w.im|)*(1+|w.im|)^(4*k)) := by
        unfold K
        rw [mul_pow,mul_pow,hpow,hexp,
          show R^2-w.im^2=R^2+(-w.im^2) by ring,Real.exp_add (R^2) _,
          Real.exp_add (-w.im^2) _]
        ring
    _ = K*(analyticLength q s k/x)^w.re*
      (Real.exp (-w.im^2+(k:ℝ)*B*|w.im|)*(1+|w.im|)^(4*k)) := by rw [hscale]
    _ ≤ K*(analyticLength q s k/x)^w.re*(E/(1+|w.im|)^2) :=
      mul_le_mul_of_nonneg_left (he _) (by positivity)
    _ = _ := by ring

private theorem weightKernel_strip_decay {δ a b:ℝ} (hδ:0<δ) (hδ':δ≤1/2) (ha:0<δ+a)
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:δ≤s.re) (hs':s.re≤1-δ)
    (k:ℕ) {x:ℝ} (hx:0<x) :
    ∃ C:ℝ,0≤C ∧ ∀ w:ℂ,a≤w.re→w.re≤b→
      ‖weightKernel χ s k x w‖≤C/(1+|w.im|)^2 := by
  obtain ⟨D,hD,h⟩:=weightKernel_bound hδ hδ' ha k
  let r:ℝ:=analyticLength q s k/x
  have hr:0<r := div_pos (analyticLength_pos (NeZero.pos q) s k) hx
  refine ⟨D*max (r^a) (r^b),by positivity,fun w hwa hwb=>?_⟩
  have hpow : r^w.re≤max (r^a) (r^b) := by
    by_cases h1:1≤r
    · exact (Real.rpow_le_rpow_of_exponent_le h1 hwb).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hr (le_of_not_ge h1) hwa).trans (le_max_left _ _)
  exact (h χ s w x hs hs' hx hwa hwb).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD.le) (by positivity))

/-- A uniform integrable majorant on every admissible nonzero line. -/
theorem weightLine_majorant {δ c:ℝ} (hδ:0<δ) (hδ':δ≤1/2) (hc:c≠0) (ha:0<δ+c) (k:ℕ) :
    ∃ C:ℝ,0<C ∧ ∀ {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (s:ℂ) (x t:ℝ),
      δ≤s.re→s.re≤1-δ→0<x→
      ‖weightKernel χ s k x (((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)‖≤
        C*(analyticLength q s k/x)^c*(1+t^2)⁻¹ := by
  obtain ⟨D,hD,h⟩:=weightKernel_bound (a:=c) (b:=c) hδ hδ' ha k
  refine ⟨D/|c|,by positivity,?_⟩
  intro q _ χ s x t hs hs' hx
  have hW:=h χ s (((c:ℂ)+(t:ℂ)*I)) x hs hs' hx (by simp) (by simp)
  simp at hW
  have hn : |c|≤‖((c:ℂ)+(t:ℂ)*I)‖ := by simpa using abs_re_le_norm (((c:ℂ)+(t:ℂ)*I))
  have hc' : 0 < |c| := abs_pos.mpr hc
  have hL:0<analyticLength q s k := analyticLength_pos (NeZero.pos q) s k
  rw [norm_div]
  calc _ ≤ ‖weightKernel χ s k x (((c:ℂ)+(t:ℂ)*I))‖/|c| :=
      div_le_div_of_nonneg_left (norm_nonneg _) hc' hn
    _ ≤ (D*(analyticLength q s k/x)^c/(1+|t|)^2)/|c| :=
      div_le_div_of_nonneg_right hW hc'.le
    _ = (D/|c|)*(analyticLength q s k/x)^c*((1+|t|)^2)⁻¹ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
      · apply inv_anti₀ (by positivity)
        nlinarith [sq_abs t,abs_nonneg t]
      · positivity

/-- Absolute convergence and a uniform bound for the normalized integral on
every nonzero vertical line in the positive half-plane of the gamma factor. -/
theorem weightLine_bound {δ c:ℝ} (hδ:0<δ) (hδ':δ≤1/2) (hc:c≠0) (ha:0<δ+c) (k:ℕ) :
    ∃ C:ℝ,0<C ∧ ∀ {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (s:ℂ) (x:ℝ),
      δ≤s.re→s.re≤1-δ→0<x→
      Integrable (fun t:ℝ=>weightKernel χ s k x (((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)) ∧
      ‖verticalIntegral (fun w=>weightKernel χ s k x w/w) c‖≤
        C*(analyticLength q s k/x)^c := by
  obtain ⟨C,hC,h⟩:=weightLine_majorant hδ hδ' hc ha k
  refine ⟨C,hC,?_⟩
  intro q _ χ s x hs hs' hx
  let M:ℝ:=C*(analyticLength q s k/x)^c
  have hL:0<analyticLength q s k := analyticLength_pos (NeZero.pos q) s k
  have hM:0≤M := by unfold M; positivity
  have hI := integrable_inv_one_add_sq.const_mul M
  have hv : Continuous (fun t:ℝ=>(c:ℂ)+(t:ℂ)*I) := by fun_prop
  have hW : Continuous (fun t:ℝ=>weightKernel χ s k x (((c:ℂ)+(t:ℂ)*I))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContinuousAt.comp' (f:=fun u:ℝ=>(c:ℂ)+(u:ℂ)*I) (x:=t)
    · exact (differentiableAt_weightKernel χ s k hx (w:=((c:ℂ)+(t:ℂ)*I))
        (by simp; linarith)).continuousAt
    · exact hv.continuousAt
  have hcont := hW.div hv (vertical_line_ne_zero hc)
  have hmaj : ∀ᵐ t:ℝ,‖weightKernel χ s k x (((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)‖≤M*(1+t^2)⁻¹ :=
    Eventually.of_forall fun t=>h χ s x t hs hs' hx
  refine ⟨hI.mono' hcont.aestronglyMeasurable hmaj,?_⟩
  have hnorm := norm_integral_le_of_norm_le hI hmaj
  have hπ : (∫ t:ℝ,(1+t^2)⁻¹)=Real.pi := by simp
  rw [integral_const_mul,hπ] at hnorm
  rw [verticalIntegral,norm_mul,norm_inv,norm_mul,norm_ofNat,norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  calc _ ≤ (2*Real.pi)⁻¹*(M*Real.pi) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = M/2 := by field_simp [Real.pi_ne_zero]
    _ ≤ _ := by change M/2≤M; linarith

/-- Moving the Mellin contour to any strictly positive abscissa preserves the weight. -/
theorem weight_shift_positive {δ:ℝ} (hδ:0<δ) (hδ':δ≤1/2) {c:ℝ} (hc:0<c)
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:δ≤s.re) (hs':s.re≤1-δ) (k:ℕ) {x:ℝ} (hx:0<x) :
    smoothWeight χ s k x=verticalIntegral (fun w=>weightKernel χ s k x w/w) c := by
  let a:ℝ:=min c 1
  let b:ℝ:=max c 1
  have ha:0<a := lt_min hc one_pos
  have hab:a≤b := (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨C,hC,hdec⟩:=weightKernel_strip_decay (a:=a) (b:=b) hδ hδ' (by linarith) χ hs hs' k hx
  have hd : DifferentiableOn ℂ (fun w=>weightKernel χ s k x w/w) {w:ℂ|a≤w.re ∧ w.re≤b} := by
    intro w hw
    have hw0 : w≠0 := by intro he; simp [he] at hw; linarith [hw.1]
    exact ((differentiableAt_weightKernel χ s k hx (by simp only [add_re]; linarith [hw.1])).div
      differentiableAt_id hw0).differentiableWithinAt
  have hbnd (w:ℂ) (hwa:a≤w.re) (hwb:w.re≤b) :
      ‖weightKernel χ s k x w/w‖≤(C/a)/(1+|w.im|)^2 := by
    have hn : a≤‖w‖ := hwa.trans (re_le_norm _)
    rw [norm_div]
    calc _ ≤ (C/(1+|w.im|)^2)/a :=
        (div_le_div_of_nonneg_left (norm_nonneg _) ha hn).trans
          (div_le_div_of_nonneg_right (hdec w hwa hwb) ha.le)
      _ = _ := by ring
  obtain ⟨_,_,heq⟩:=vertical_shift_regular hab (by positivity : 0≤C/a) hd hbnd
  unfold smoothWeight
  by_cases h:c≤1
  · simpa [a,b,min_eq_left h,max_eq_right h] using heq.symm
  · have hh:1≤c := le_of_not_ge h
    simpa [a,b,min_eq_right hh,max_eq_left hh] using heq

/-- Moving to a negative abscissa still inside the gamma half-plane yields
the normalized weight minus its residue one. -/
theorem weight_shift_negative {δ:ℝ} (hδ:0<δ) (hδ':δ≤1/2) {c:ℝ} (hc:c<0)
    (ha:0<δ+c) (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:δ≤s.re) (hs':s.re≤1-δ)
    (k:ℕ) {x:ℝ} (hx:0<x) :
    smoothWeight χ s k x-1=verticalIntegral (fun w=>weightKernel χ s k x w/w) c := by
  obtain ⟨D,hD,hd⟩:=weightKernel_strip_decay (a:=c) (b:=1) hδ hδ'
    ha χ hs hs' k hx
  have hdiff : DifferentiableOn ℂ (weightKernel χ s k x) {w:ℂ|c≤w.re ∧ w.re≤1} := by
    intro w hw
    exact (differentiableAt_weightKernel χ s k hx (by simp only [add_re]; linarith [hw.1])).differentiableWithinAt
  obtain ⟨_,_,hshift⟩:=vertical_shift_single_pole (a:=c) (b:=1) (by linarith)
    hc one_pos hD hdiff hd
  rw [weightKernel_zero χ (hδ.trans_le hs) k x] at hshift
  change smoothWeight χ s k x= _ at hshift
  rw [hshift,add_sub_cancel_right]

/-- Uniform smooth-weight estimates: arbitrarily rapid decay beyond the
analytic conductor length and the small-argument normalization. -/
theorem smoothWeight_bounds {δ A:ℝ} (hδ:0<δ) (hδ':δ≤1/2) (hA:0<A) (k:ℕ) :
    ∃ C:ℝ,0<C ∧ ∀ {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (s:ℂ) (x:ℝ),
      δ≤s.re→s.re≤1-δ→0<x→
      ‖smoothWeight χ s k x‖≤C*min 1 ((analyticLength q s k/x)^A) ∧
      ‖smoothWeight χ s k x-1‖≤C*(x/analyticLength q s k)^(δ/2) := by
  obtain ⟨C₁,hC₁,h₁⟩:=weightLine_bound (c:=A) hδ hδ' hA.ne' (by linarith) k
  let c:ℝ:=-δ/2
  have hc:c<0 := by unfold c; linarith
  obtain ⟨C₂,hC₂,h₂⟩:=weightLine_bound (c:=c) hδ hδ' hc.ne (by unfold c; linarith) k
  refine ⟨1+C₁+C₂,by positivity,?_⟩
  intro q _ χ s x hs hs' hx
  have hL:0<analyticLength q s k := analyticLength_pos (NeZero.pos q) s k
  have hr:0<analyticLength q s k/x := div_pos hL hx
  have htail : ‖smoothWeight χ s k x‖≤C₁*(analyticLength q s k/x)^A := by
    rw [weight_shift_positive hδ hδ' hA χ hs hs' k hx]
    exact (h₁ χ s x hs hs' hx).2
  have hsmall : ‖smoothWeight χ s k x-1‖≤C₂*(x/analyticLength q s k)^(δ/2) := by
    rw [weight_shift_negative hδ hδ' hc (by unfold c; linarith) χ hs hs' k hx]
    have he : (analyticLength q s k/x)^c=(x/analyticLength q s k)^(δ/2) := by
      rw [show c= -(δ/2) by unfold c; ring,Real.rpow_neg hr.le,← Real.inv_rpow hr.le,inv_div]
    exact (h₂ χ s x hs hs' hx).2.trans_eq (by rw [he])
  refine ⟨?_,hsmall.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  by_cases h:1≤analyticLength q s k/x
  · have hpow : 1≤(analyticLength q s k/x)^A := Real.one_le_rpow h hA.le
    rw [min_eq_left hpow,mul_one]
    have hxL : x/analyticLength q s k≤1 := (div_le_one hL).mpr ((one_le_div hx).mp h)
    have hsmall' : ‖smoothWeight χ s k x-1‖≤C₂ :=
      hsmall.trans (mul_le_of_le_one_right hC₂.le (Real.rpow_le_one (by positivity) hxL (by positivity)))
    calc _ = ‖(smoothWeight χ s k x-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖smoothWeight χ s k x-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  · have hpow : (analyticLength q s k/x)^A≤1 := Real.rpow_le_one hr.le (le_of_not_ge h) hA.le
    rw [min_eq_right hpow]
    exact htail.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end TruthMines.Core.NumberTheory.Analytic.DirichletAFE
