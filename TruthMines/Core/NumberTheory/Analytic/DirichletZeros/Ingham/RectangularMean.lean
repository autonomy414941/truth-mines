module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Rectangular point evaluation for analytic mean values

An elementary one-sided interval estimate controls the square of an
endpoint value by the integrals of the function and its derivative.
Applying it in both real directions of a holomorphic function gives a
rectangular mean estimate with its first two complex derivatives. This
is useful for evaluating Dirichlet polynomials at zeros with variable
real parts, without needing a maximal prefix inequality.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace TruthMines.Core.NumberTheory.Analytic

/-- Endpoint evaluation of a continuously differentiable function costs
the reciprocal interval length times its squared norm and the interval
length times its derivative's squared norm. -/
private theorem norm_sq_endpoint_le_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ‖f a‖^2 ≤ (2/δ)*(∫ t in Icc a (a+δ),‖f t‖^2) +
      (2*δ)*(∫ t in Icc a (a+δ),‖g t‖^2) := by
  let S := Icc a (a+δ)
  let J := ∫ t in S, ‖g t‖
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x=>(hf x).continuousAt
  have hconst (c:ℝ) : (∫ _t in S,c)=δ*c := by
    unfold S
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : a≤a+δ),
      intervalIntegral.integral_const]
    simp
  have hfi : IntegrableOn (fun x=>‖f x‖^2) S := (hfc.norm.pow 2).continuousOn.integrableOn_Icc
  have hgi : IntegrableOn (fun x=>‖g x‖^2) S := (hg.norm.pow 2).continuousOn.integrableOn_Icc
  have hni : IntegrableOn (fun x=>‖g x‖) S := hg.norm.continuousOn.integrableOn_Icc
  have hci (c:ℝ) : IntegrableOn (fun _ : ℝ=>c) S := continuous_const.continuousOn.integrableOn_Icc
  have hJ0 : 0≤J := integral_nonneg fun _=>norm_nonneg _
  have hJ : J^2≤δ*(∫ t in S,‖g t‖^2) := by
    have hn (t : ℝ) : 0≤δ*‖g t‖^2-2*J*‖g t‖+J^2/δ := by
      apply le_of_mul_le_mul_of_pos_left _ hδ
      calc
        δ*0 ≤ (δ*‖g t‖-J)^2 := by simpa only [mul_zero] using sq_nonneg (δ*‖g t‖-J)
        _ = _ := by field_simp; ring
    have hi : 0≤∫ t in S,δ*‖g t‖^2-2*J*‖g t‖+J^2/δ :=
      integral_nonneg fun t=>hn t
    have hsi : IntegrableOn (fun t=>δ*‖g t‖^2-2*J*‖g t‖) S :=
      (hgi.const_mul δ).sub (hni.const_mul (2*J))
    rw [integral_add hsi (hci _),
      integral_sub (hgi.const_mul δ) (hni.const_mul (2*J)),
      integral_const_mul,integral_const_mul,hconst] at hi
    change 0≤δ*(∫ t in S,‖g t‖^2)-2*J*J+δ*(J^2/δ) at hi
    have he : δ*(J^2/δ)=J^2 := by field_simp
    rw [he] at hi
    linarith
  have hp (x:ℝ) (hx:x∈S) : ‖f a‖^2≤2*‖f x‖^2+2*J^2 := by
    have hx' := mem_Icc.mp hx
    have hb := norm_sub_le_integral_of_norm_deriv_le_of_le hx'.1
      hfc.continuousOn (fun t _=>(hf t).differentiableAt.differentiableWithinAt)
      (Eventually.of_forall fun t _=>by rw [(hf t).deriv]) (hg.norm.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hx'.1,← integral_Icc_eq_integral_Ioc] at hb
    have hsub : Icc a x⊆S := Icc_subset_Icc le_rfl hx'.2
    have hmono := setIntegral_mono_set hni (Eventually.of_forall fun t=>norm_nonneg (g t))
      hsub.eventuallySubset
    have hB : ‖f a‖≤‖f x‖+J := by
      calc
        _ ≤ ‖f a-f x‖+‖f x‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by rw [norm_sub_rev]; linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg (f a)) hB 2
    nlinarith [sq_nonneg (‖f x‖-J)]
  have hri : IntegrableOn (fun x=>2*‖f x‖^2+2*J^2) S :=
    (hfi.const_mul 2).add (hci _)
  have hmono := setIntegral_mono_on (hci (‖f a‖^2)) hri
    (show MeasurableSet S from measurableSet_Icc) hp
  rw [hconst,integral_add (hfi.const_mul 2) (hci _),integral_const_mul,hconst] at hmono
  apply le_of_mul_le_mul_of_pos_left _ hδ
  calc
    _ ≤ _ := hmono
    _ ≤ 2*(∫ t in S,‖f t‖^2)+δ*(2*(δ*(∫ t in S,‖g t‖^2))) := by
      gcongr
    _ = _ := by field_simp; ring

/-- Integrated squared norms of a holomorphic function over the
one-sided rectangle starting at a+ib with horizontal and vertical
side length δ. -/
noncomputable def inghamRectangleNormSquare (f : ℂ→ℂ) (a b δ : ℝ) : ℝ :=
  ∫ x in Icc a (a+δ),∫ y in Icc b (b+δ),‖f ((x:ℂ)+(y:ℂ)*Complex.I)‖^2

/-- Sectionwise mean-square integrability on a compact rectangle. -/
theorem ingham_integrable_rectangle_section (f : ℂ→ℂ) (hf : Continuous f) (a b c d:ℝ) :
    IntegrableOn (fun x : ℝ=>∫ y in Icc c d,‖f ((x:ℂ)+(y:ℂ)*Complex.I)‖^2)
      (Icc a b) := by
  have hc : Continuous (fun p:ℝ×ℝ=>‖f ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖^2) := by fun_prop
  have hi : IntegrableOn (fun p:ℝ×ℝ=>‖f ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖^2)
      (Icc a b ×ˢ Icc c d) ((volume:Measure ℝ).prod volume) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

/-- A holomorphic point value is bounded by rectangular mean squares of
the function and its first and second complex derivatives. No uniform
separation of the evaluation points' real parts is needed. -/
theorem ingham_norm_sq_rectangle_le_integral {f g k : ℂ→ℂ}
    (hf:∀ z,HasDerivAt f (g z) z) (hg:∀ z,HasDerivAt g (k z) z) (hk:Continuous k)
    (a b:ℝ) {δ:ℝ} (hδ:0<δ) :
    ‖f ((a:ℂ)+(b:ℂ)*Complex.I)‖^2 ≤
      (4/δ^2)*inghamRectangleNormSquare f a b δ+
      8*inghamRectangleNormSquare g a b δ+4*δ^2*inghamRectangleNormSquare k a b δ := by
  let _ : NormedSpace ℝ ℂ := NormedSpace.complexToReal
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z=>(hf z).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun z=>(hg z).continuousAt
  have hrx (x y:ℝ) :
      HasDerivAt (fun t:ℝ=>f ((t:ℂ)+(y:ℂ)*Complex.I))
        (g ((x:ℂ)+(y:ℂ)*Complex.I)) x := by
    have h := (hf ((x:ℂ)+(y:ℂ)*Complex.I)).comp (x:ℂ)
      ((hasDerivAt_id' (x:ℂ)).add_const ((y:ℂ)*Complex.I))
    simpa only [Function.comp_apply,mul_one] using! h.comp_ofReal
  have hry (x y:ℝ) :
      HasDerivAt (fun t:ℝ=>f ((x:ℂ)+(t:ℂ)*Complex.I))
        (g ((x:ℂ)+(y:ℂ)*Complex.I)*Complex.I) y := by
    have h := (hf ((x:ℂ)+(y:ℂ)*Complex.I)).comp (y:ℂ)
      (((hasDerivAt_id' (y:ℂ)).mul_const Complex.I).const_add (x:ℂ))
    simpa only [Function.comp_apply,one_mul] using! h.comp_ofReal
  have hryg (x y:ℝ) :
      HasDerivAt (fun t:ℝ=>g ((x:ℂ)+(t:ℂ)*Complex.I))
        (k ((x:ℂ)+(y:ℂ)*Complex.I)*Complex.I) y := by
    have h := (hg ((x:ℂ)+(y:ℂ)*Complex.I)).comp (y:ℂ)
      (((hasDerivAt_id' (y:ℂ)).mul_const Complex.I).const_add (x:ℂ))
    simpa only [Function.comp_apply,one_mul] using! h.comp_ofReal
  let P (f:ℂ→ℂ) (x y:ℝ) := ‖f ((x:ℂ)+(y:ℂ)*Complex.I)‖^2
  let S := Icc a (a+δ)
  let T := Icc b (b+δ)
  have hx := norm_sq_endpoint_le_integral (fun x=>hrx x b)
    (by fun_prop : Continuous (fun x:ℝ=>g ((x:ℂ)+(b:ℂ)*Complex.I))) a hδ
  have hy (x:ℝ) : P f x b ≤ (2/δ)*(∫ y in T,P f x y)+(2*δ)*∫ y in T,P g x y := by
    have h := norm_sq_endpoint_le_integral (fun y=>hry x y)
      (by fun_prop : Continuous (fun y:ℝ=>g ((x:ℂ)+(y:ℂ)*Complex.I)*Complex.I)) b hδ
    simpa only [P,T,norm_mul,Complex.norm_I,mul_one] using h
  have hyg (x:ℝ) : P g x b ≤ (2/δ)*(∫ y in T,P g x y)+(2*δ)*∫ y in T,P k x y := by
    have h := norm_sq_endpoint_le_integral (fun y=>hryg x y)
      (by fun_prop : Continuous (fun y:ℝ=>k ((x:ℂ)+(y:ℂ)*Complex.I)*Complex.I)) b hδ
    simpa only [P,T,norm_mul,Complex.norm_I,mul_one] using h
  have hPi (l:ℂ→ℂ) (hl:Continuous l) :
      IntegrableOn (fun x:ℝ=>P l x b) S := by
    unfold P
    exact (by fun_prop : Continuous fun x:ℝ=>‖l ((x:ℂ)+(b:ℂ)*Complex.I)‖^2).continuousOn.integrableOn_Icc
  have hI (l:ℂ→ℂ) (hl:Continuous l) : IntegrableOn (fun x:ℝ=>∫ y in T,P l x y) S :=
    ingham_integrable_rectangle_section l hl a (a+δ) b (b+δ)
  have hY (l m:ℂ→ℂ) (hl:Continuous l) (hm:Continuous m)
      (h:∀ x,P l x b≤(2/δ)*(∫ y in T,P l x y)+(2*δ)*∫ y in T,P m x y) :
      (∫ x in S,P l x b)≤(2/δ)*inghamRectangleNormSquare l a b δ+(2*δ)*inghamRectangleNormSquare m a b δ := by
    have hi : IntegrableOn (fun x=> (2/δ)*(∫ y in T,P l x y)+(2*δ)*∫ y in T,P m x y) S :=
      ((hI l hl).const_mul (2/δ)).add ((hI m hm).const_mul (2*δ))
    have hh := integral_mono (hPi l hl) hi h
    rw [integral_add ((hI l hl).const_mul (2/δ)) ((hI m hm).const_mul (2*δ)),
      integral_const_mul,integral_const_mul] at hh
    exact hh
  have hfx := hY f g hfc hgc hy
  have hgx := hY g k hgc hk hyg
  calc
    _ ≤ (2/δ)*(∫ x in S,P f x b)+(2*δ)*(∫ x in S,P g x b) := hx
    _ ≤ (2/δ)*((2/δ)*inghamRectangleNormSquare f a b δ+(2*δ)*inghamRectangleNormSquare g a b δ)+
          (2*δ)*((2/δ)*inghamRectangleNormSquare g a b δ+(2*δ)*inghamRectangleNormSquare k a b δ) :=
      add_le_add (mul_le_mul_of_nonneg_left hfx (by positivity)) (mul_le_mul_of_nonneg_left hgx (by positivity))
    _ = _ := by field_simp; ring

end TruthMines.Core.NumberTheory.Analytic
