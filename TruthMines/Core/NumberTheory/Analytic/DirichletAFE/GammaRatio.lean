module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.DigammaStrip
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Uniform gamma ratios on positive vertical strips

The Euler series of digamma gives a bounded imaginary part and a bounded
difference of its real part from log(1+|t|). Integrating the derivative of
the real log modulus of gamma gives sharp polynomial ratios for real shifts
and exponential ratios for imaginary shifts. These estimates are the
archimedean input to the smooth approximate functional equation.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.DirichletAFE

open Complex Finset Filter Topology
open scoped Classical

private noncomputable def digammaSummand (z:ℂ) (n:ℕ) : ℂ :=
  ((n:ℂ)+1)⁻¹-(z+n)⁻¹

private theorem digammaSummand_re (z:ℂ) (n:ℕ) :
    (digammaSummand z n).re =
      ((n:ℝ)+1)⁻¹-(z.re+n)/((z.re+n)^2+z.im^2) := by
  simp [digammaSummand,Complex.inv_re,Complex.normSq_apply,pow_two,div_eq_mul_inv]
  have hn : (n:ℝ)+1≠0 := by positivity
  field_simp

private theorem digammaSummand_im (z:ℂ) (n:ℕ) :
    (digammaSummand z n).im = z.im/((z.re+n)^2+z.im^2) := by
  simp [digammaSummand,Complex.inv_im,Complex.normSq_apply,pow_two,div_eq_mul_inv]

private theorem norm_digamma_tail_le {a:ℝ} (ha:0<a) (ha1:a≤1)
    {z:ℂ} (hza:a≤z.re) {N:ℕ} (hN:1≤N) :
    ‖∑' n:ℕ,digammaSummand z (n+N)‖ ≤ (‖z‖+1)/(a*N) := by
  let c:ℝ:=(‖z‖+1)/a
  have hc:0≤c := by positivity
  have hs:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ)))).congr
      fun n=>by push_cast; ring
  have hss:Summable (fun n:ℕ=>c*(1/(((n+N:ℕ):ℝ)+1)^2)) :=
    ((summable_nat_add_iff N).mpr hs).mul_left c
  have hbound (n:ℕ) : ‖digammaSummand z (n+N)‖≤c*(1/(((n+N:ℕ):ℝ)+1)^2) := by
    have h:=norm_inv_add_one_sub_inv_le ha ha1 hza (le_rfl:‖z‖≤‖z‖) (n+N)
    exact h.trans_eq (by unfold c; field_simp [ha.ne'])
  have hnormsum:=Summable.of_nonneg_of_le (fun n:ℕ=>norm_nonneg (digammaSummand z (n+N))) hbound hss
  calc
    _ ≤ ∑' n:ℕ,‖digammaSummand z (n+N)‖ := norm_tsum_le_tsum_norm hnormsum
    _ ≤ ∑' n:ℕ,c*(1/(((n+N:ℕ):ℝ)+1)^2) := hnormsum.tsum_le_tsum hbound hss
    _ = c*(∑' n:ℕ,1/(((n+N:ℕ):ℝ)+1)^2) := tsum_mul_left
    _ ≤ c*(N:ℝ)⁻¹ := mul_le_mul_of_nonneg_left (tsum_one_div_natCast_add_add_one_sq_le hN) hc
    _ = _ := by unfold c; ring

private theorem digamma_head_tail (z:ℂ) (hz:0<z.re) (N:ℕ) :
    (∑ n∈range N,digammaSummand z n)+(∑' n:ℕ,digammaSummand z (n+N)) =
      digamma z+Real.eulerMascheroniConstant := by
  have h:HasSum (digammaSummand z) (digamma z+Real.eulerMascheroniConstant) :=
    hasSum_digamma_of_re_pos hz
  rw [h.summable.sum_add_tsum_nat_add N,h.tsum_eq]

private theorem norm_le_re_add_abs_im {z:ℂ} (hz:0≤z.re) : ‖z‖≤z.re+|z.im| := by
  calc
    ‖z‖ = ‖(z.re:ℂ)+(z.im:ℂ)*I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re:ℂ)‖+‖(z.im:ℂ)*I‖ := norm_add_le _ _
    _ = _ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]

/-- Uniform sharp real-part growth and uniform bounded imaginary part of
digamma, on every closed positive vertical strip. -/
theorem digamma_vertical_strip {a b:ℝ} (ha:0<a) (hab:a≤b) :
    ∃ C:ℝ,0<C ∧ ∀ z:ℂ,a≤z.re→z.re≤b→
      |(digamma z).re-Real.log (1+|z.im|)|≤C ∧ |(digamma z).im|≤C := by
  classical
  obtain ⟨B,hB,hBd⟩:=exists_norm_digamma_le_log (a:=a) (b:=b) ha
  let c:=min a 1
  let T:ℝ:=(b+2)/c
  let C:=B*Real.log 3+Real.log 2+1+2*(b+2)+T+|Real.eulerMascheroniConstant|
  have hc:0<c := lt_min ha one_pos
  have hc1:c≤1 := min_le_right _ _
  have hb:0<b := ha.trans_le hab
  have hT:0≤T := by unfold T; positivity
  have hlog2:0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3:0≤Real.log 3 := Real.log_nonneg (by norm_num)
  have hBlog:0≤B*Real.log 3 := mul_nonneg hB.le hlog3
  refine ⟨C,by unfold C; positivity,?_⟩
  intro z hza hzb
  have hzr:0<z.re := ha.trans_le hza
  have hcz:c≤z.re := (min_le_left _ _).trans hza
  by_cases hy:|z.im|≤1
  · have hψ : ‖digamma z‖≤B*Real.log 3 :=
      (hBd z hza hzb).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by linarith)) hB.le)
    have hl0:0≤Real.log (1+|z.im|) := Real.log_nonneg (by linarith [abs_nonneg z.im])
    have hl:Real.log (1+|z.im|)≤Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    refine ⟨?_,?_⟩
    · calc
        _ ≤ |(digamma z).re|+|Real.log (1+|z.im|)| := abs_sub _ _
        _ ≤ B*Real.log 3+Real.log 2 := add_le_add ((abs_re_le_norm _).trans hψ) (by rwa [abs_of_nonneg hl0])
        _ ≤ C := by unfold C; linarith [abs_nonneg Real.eulerMascheroniConstant]
    · exact ((abs_im_le_norm _).trans hψ).trans (by unfold C; linarith [abs_nonneg Real.eulerMascheroniConstant])
  · let Y:=|z.im|
    let N:=Nat.ceil Y
    let U:=∑' n:ℕ,digammaSummand z (n+N)
    have hY:1<Y := lt_of_not_ge hy
    have hYN:Y≤(N:ℝ) := Nat.le_ceil _
    have hN:1≤N := by
      exact Nat.one_le_ceil_iff.mpr (by linarith : 0<Y)
    have hN0:0<(N:ℝ) := by positivity
    have hNle:(N:ℝ)≤2*Y := by
      have := Nat.ceil_lt_add_one (abs_nonneg z.im)
      change (N:ℝ)<Y+1 at this
      linarith
    have htail:‖U‖≤T := by
      have h:=norm_digamma_tail_le hc hc1 hcz hN
      have hzn:‖z‖≤b+Y := (norm_le_re_add_abs_im hzr.le).trans (by linarith)
      change ‖U‖≤T
      refine h.trans ?_
      unfold T
      apply (div_le_div_iff₀ (by positivity : 0<c*(N:ℝ)) hc).mpr
      have haux:‖z‖+1≤(b+2)*(N:ℝ) := by
        have hN1:(1:ℝ)≤N := by exact_mod_cast hN
        nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hN1 : 0≤(N:ℝ)-1)]
      nlinarith [mul_le_mul_of_nonneg_right haux hc.le]
    have hsum:=digamma_head_tail z hzr N
    change (∑ n∈range N,digammaSummand z n)+U=digamma z+Real.eulerMascheroniConstant at hsum
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re,Complex.ofReal_re] at hre
    rw [show (∑ n∈range N,digammaSummand z n).re =
      ∑ n∈range N,(digammaSummand z n).re from map_sum Complex.reCLM _ _] at hre
    simp_rw [digammaSummand_re] at hre
    rw [sum_sub_distrib] at hre
    have him:=congrArg Complex.im hsum
    simp only [Complex.add_im,Complex.ofReal_im,add_zero] at him
    rw [show (∑ n∈range N,digammaSummand z n).im =
      ∑ n∈range N,(digammaSummand z n).im from map_sum Complex.imCLM _ _] at him
    simp_rw [digammaSummand_im] at him
    have hH : (∑ n∈range N,((n:ℝ)+1)⁻¹)=(harmonic N:ℝ) := by
      rw [harmonic]
      push_cast
      rfl
    rw [hH] at hre
    have hHl:Real.log (1+Y)≤(harmonic N:ℝ) := by
      have h:=log_add_one_le_harmonic N
      exact (Real.log_le_log (by positivity) (by push_cast; linarith)).trans h
    have hHu:(harmonic N:ℝ)≤1+Real.log (1+Y) := by
      have h:=harmonic_le_one_add_log N
      have hN':(N:ℝ)≤1+Y := by simpa only [N,Y,add_comm] using (Nat.ceil_lt_add_one (abs_nonneg z.im)).le
      have hl:=Real.log_le_log hN0 hN'
      linarith
    have hYsq:Y^2=z.im^2 := sq_abs _
    have hterm (n:ℕ) : 0≤(z.re+n)/((z.re+n)^2+z.im^2) := by positivity
    have hhead : (∑ n∈range N,(z.re+n)/((z.re+n)^2+z.im^2))≤2*(b+2) := by
      calc
        _ ≤ ∑ _n∈range N,(b+2*Y)/Y^2 := by
          refine sum_le_sum fun n hn=>?_
          have hn':(n:ℝ)<N := by exact_mod_cast mem_range.mp hn
          have hnY:(n:ℝ)≤2*Y := hn'.le.trans hNle
          have hd : Y^2≤(z.re+n)^2+z.im^2 := by rw [hYsq]; nlinarith [sq_nonneg (z.re+(n:ℝ))]
          exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans
            (div_le_div_of_nonneg_right (by linarith) (by positivity))
        _ = (N:ℝ)*((b+2*Y)/Y^2) := by rw [sum_const,card_range,nsmul_eq_mul]
        _ ≤ (2*Y)*((b+2*Y)/Y^2) := mul_le_mul_of_nonneg_right hNle (by positivity)
        _ ≤ _ := by
          rw [← mul_div_assoc]
          apply (div_le_iff₀ (by positivity)).mpr
          nlinarith [mul_nonneg hb.le (show 0≤Y*(Y-1) by exact mul_nonneg (by linarith) (by linarith))]
    have hhead0:0≤∑ n∈range N,(z.re+n)/((z.re+n)^2+z.im^2) :=
      sum_nonneg fun n _=>hterm n
    have himhead:|∑ n∈range N,z.im/((z.re+n)^2+z.im^2)|≤2 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _n∈range N,1/Y := by
          refine sum_le_sum fun n _=>?_
          rw [abs_div,abs_of_nonneg (by positivity : 0≤(z.re+(n:ℝ))^2+z.im^2)]
          change Y/((z.re+(n:ℝ))^2+z.im^2)≤1/Y
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith [sq_nonneg (z.re+(n:ℝ)),hYsq]
        _ = (N:ℝ)*(1/Y) := by rw [sum_const,card_range,nsmul_eq_mul]
        _ ≤ 2*Y*(1/Y) := mul_le_mul_of_nonneg_right hNle (by positivity)
        _ = 2 := by field_simp
    have hUr:|U.re|≤T := (abs_re_le_norm _).trans htail
    have hUi:|U.im|≤T := (abs_im_le_norm _).trans htail
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
    · have hUr':-T≤U.re := (abs_le.mp hUr).1
      change -C≤(digamma z).re-Real.log (1+Y)
      unfold C
      linarith [le_abs_self Real.eulerMascheroniConstant]
    · have hUr':U.re≤T := (abs_le.mp hUr).2
      change (digamma z).re-Real.log (1+Y)≤C
      unfold C
      linarith [neg_abs_le Real.eulerMascheroniConstant]
    · have h := abs_add_le (∑ n∈range N,z.im/((z.re+n)^2+z.im^2)) U.im
      rw [him] at h
      exact h.trans ((add_le_add himhead hUi).trans (by unfold C; linarith [abs_nonneg Real.eulerMascheroniConstant]))


private theorem logNorm_hasDerivAt_real {F:ℂ→ℂ} {t:ℝ} {u:ℂ}
    (hf:HasDerivAt F u (t:ℂ)) (h0:F (t:ℂ)≠0) :
    HasDerivAt (fun y:ℝ=>Real.log ‖F (y:ℂ)‖)
      (logDeriv F (t:ℂ)).re t := by
  have hnF := hf.div_const (F (t:ℂ))
  have hslit : F (t:ℂ)/F (t:ℂ)∈Complex.slitPlane := by
    rw [div_self h0]
    simp [Complex.slitPlane]
  have hcomp : HasDerivAt (fun z:ℂ=>Complex.log (F z/F (t:ℂ)))
      (u/F (t:ℂ)) (t:ℂ) := by
    simpa only [Function.comp_def,div_self h0,inv_one,one_mul] using
      (Complex.hasDerivAt_log hslit).comp (t:ℂ) hnF
  have hr := hcomp.real_of_complex.add_const (Real.log ‖F (t:ℂ)‖)
  have heq : (fun y:ℝ=>(Complex.log (F (y:ℂ)/F (t:ℂ))).re+Real.log ‖F (t:ℂ)‖)
      =ᶠ[𝓝 t] (fun y:ℝ=>Real.log ‖F (y:ℂ)‖) := by
    have hne : ∀ᶠ y:ℝ in 𝓝 t,F (y:ℂ)≠0 :=
      (hf.continuousAt.comp Complex.continuous_ofReal.continuousAt)
        (isOpen_ne.mem_nhds h0)
    filter_upwards [hne] with y hy
    rw [Complex.log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr h0)]
    ring
  rw [logDeriv_apply,hf.deriv]
  exact hr.congr_of_eventuallyEq heq.symm

private theorem gammaLog_im_hasDerivAt (x t:ℝ) (hx:0<x) :
    HasDerivAt (fun y:ℝ=>Real.log ‖Gamma ((x:ℂ)+(y:ℂ)*I)‖)
      (-(digamma ((x:ℂ)+(t:ℂ)*I)).im) t := by
  let g (z:ℂ):ℂ:=(x:ℂ)+z*I
  let F:=Gamma ∘ g
  have hg:HasDerivAt g I (t:ℂ) := by
    simpa only [g,id_eq,one_mul] using ((hasDerivAt_id (t:ℂ)).mul_const I).const_add (x:ℂ)
  have hre:0<(g (t:ℂ)).re := by simpa [g] using hx
  have hno:∀ n:ℕ,g (t:ℂ)≠-(n:ℂ) := by
    intro n h
    rw [h,Complex.neg_re,Complex.natCast_re] at hre
    linarith [show (0:ℝ)≤n from Nat.cast_nonneg n]
  have hF := (Complex.differentiableAt_Gamma _ hno).hasDerivAt.comp (t:ℂ) hg
  have hF0:F (t:ℂ)≠0 := Gamma_ne_zero hno
  have hlog:=logNorm_hasDerivAt_real hF hF0
  rw [show logDeriv F (t:ℂ)=I*digamma (g (t:ℂ)) from hg.logDeriv_Gamma hno] at hlog
  simpa only [F,Function.comp_apply,g,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] using hlog

private theorem gammaLog_re_hasDerivAt (x y:ℝ) (hx:0<x) :
    HasDerivAt (fun t:ℝ=>Real.log ‖Gamma ((t:ℂ)+(y:ℂ)*I)‖)
      (digamma ((x:ℂ)+(y:ℂ)*I)).re x := by
  let g (z:ℂ):ℂ:=z+(y:ℂ)*I
  let F:=Gamma ∘ g
  have hg:HasDerivAt g 1 (x:ℂ) := (hasDerivAt_id (x:ℂ)).add_const ((y:ℂ)*I)
  have hre:0<(g (x:ℂ)).re := by simpa [g] using hx
  have hno:∀ n:ℕ,g (x:ℂ)≠-(n:ℂ) := by
    intro n h
    rw [h,Complex.neg_re,Complex.natCast_re] at hre
    linarith [show (0:ℝ)≤n from Nat.cast_nonneg n]
  have hF := (Complex.differentiableAt_Gamma _ hno).hasDerivAt.comp (x:ℂ) hg
  have hF0:F (x:ℂ)≠0 := Gamma_ne_zero hno
  have hlog:=logNorm_hasDerivAt_real hF hF0
  rw [show logDeriv F (x:ℂ)=1*digamma (g (x:ℂ)) from hg.logDeriv_Gamma hno] at hlog
  simpa only [F,Function.comp_apply,g,one_mul] using hlog

/-- Uniform sharp gamma ratio in any fixed strip of positive real parts.
The exponent of 1+|y| is the actual real shift, not an unspecified
polynomial growth exponent. -/
theorem gamma_ratio_vertical_strip {a b:ℝ} (ha:0<a) (hab:a≤b) :
    ∃ C:ℝ,0<C ∧ ∀ (x x' y v:ℝ),a≤x→x≤b→a≤x'→x'≤b→
      ‖Gamma ((x':ℂ)+((y+v:ℝ):ℂ)*I)/Gamma ((x:ℂ)+(y:ℂ)*I)‖≤
        Real.exp (C*(|x'-x|+|v|))*(1+|y|)^(x'-x) := by
  obtain ⟨C,hC,hbound⟩:=digamma_vertical_strip ha hab
  refine ⟨C,hC,?_⟩
  intro x x' y v hxa hxb hx'a hx'b
  let f(t:ℝ):ℝ:=Real.log ‖Gamma ((x':ℂ)+(t:ℂ)*I)‖
  let g(t:ℝ):ℝ:=Real.log ‖Gamma ((t:ℂ)+(y:ℂ)*I)‖-t*Real.log (1+|y|)
  have hf (t:ℝ):HasDerivAt f (-(digamma ((x':ℂ)+(t:ℂ)*I)).im) t :=
    gammaLog_im_hasDerivAt x' t (ha.trans_le hx'a)
  have hfD:∀ t∈(Set.univ:Set ℝ),DifferentiableAt ℝ f t := fun t _=>(hf t).differentiableAt
  have hfB:∀ t∈(Set.univ:Set ℝ),‖deriv f t‖≤C := by
    intro t _
    rw [(hf t).deriv,Real.norm_eq_abs,abs_neg]
    have h:=hbound ((x':ℂ)+(t:ℂ)*I) (by simpa using hx'a) (by simpa using hx'b)
    exact h.2
  have hfi:=Convex.norm_image_sub_le_of_norm_deriv_le hfD hfB (convex_univ : Convex ℝ (Set.univ:Set ℝ))
    (Set.mem_univ y) (Set.mem_univ (y+v))
  have hi : f (y+v)-f y≤C*|v| := by
    rw [Real.norm_eq_abs,show y+v-y=v by ring,Real.norm_eq_abs] at hfi
    exact (abs_le.mp hfi).2
  have hg (t:ℝ) (ht:t∈Set.Icc a b) :
      HasDerivAt g ((digamma ((t:ℂ)+(y:ℂ)*I)).re-Real.log (1+|y|)) t := by
    exact (gammaLog_re_hasDerivAt t y (ha.trans_le ht.1)).sub
      (by simpa only [id_eq,one_mul] using (hasDerivAt_id t).mul_const (Real.log (1+|y|)))
  have hgD:∀ t∈Set.Icc a b,DifferentiableAt ℝ g t := fun t ht=>(hg t ht).differentiableAt
  have hgB:∀ t∈Set.Icc a b,‖deriv g t‖≤C := by
    intro t ht
    rw [(hg t ht).deriv,Real.norm_eq_abs]
    have h:=hbound ((t:ℂ)+(y:ℂ)*I) (by simpa using ht.1) (by simpa using ht.2)
    simpa using h.1
  have hgr:=Convex.norm_image_sub_le_of_norm_deriv_le hgD hgB (convex_Icc a b)
    (show x∈Set.Icc a b from ⟨hxa,hxb⟩) (show x'∈Set.Icc a b from ⟨hx'a,hx'b⟩)
  have hr:g x'-g x≤C*|x'-x| := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hgr
    exact (abs_le.mp hgr).2
  have hΓx : Gamma ((x:ℂ)+(y:ℂ)*I)≠0 :=
    Gamma_ne_zero_of_re_pos (by simpa using ha.trans_le hxa)
  have hΓx' : Gamma ((x':ℂ)+((y+v:ℝ):ℂ)*I)≠0 :=
    Gamma_ne_zero_of_re_pos (by simpa using ha.trans_le hx'a)
  rw [norm_div]
  apply (Real.log_le_log_iff (div_pos (norm_pos_iff.mpr hΓx') (norm_pos_iff.mpr hΓx))
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _))).mp
  rw [Real.log_div (norm_ne_zero_iff.mpr hΓx') (norm_ne_zero_iff.mpr hΓx),
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_exp,Real.log_rpow (by positivity)]
  unfold f at hi
  unfold g at hr
  push_cast at *
  nlinarith only [hi,hr]

end TruthMines.Core.NumberTheory.Analytic.DirichletAFE
