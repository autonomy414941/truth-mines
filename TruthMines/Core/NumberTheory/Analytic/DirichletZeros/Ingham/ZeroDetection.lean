module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.DetectionBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two-type zero detector for the Ingham density estimate

At every true nontrivial zero, either one of two Riesz-smoothed
Dirichlet polynomials is large, or the mollified L-function has a
large weighted ordinate integral on a line slightly left of one half.
No zero selection is involved, and the principal primitive character
is included.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeasureTheory Set Filter
open DirichletAFE

private theorem one_sub_pow_le_mul {u:ℝ} (hu:0≤u) (hu1:u≤1) (n:ℕ) :
    1-u^n≤n*(1-u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have h : 0≤1-u^n := sub_nonneg.mpr (pow_le_one₀ hu hu1)
    calc
      _ = (1-u)+u*(1-u^n) := by ring
      _ ≤ (1-u)+1*(n*(1-u)) := by
        gcongr
      _ = _ := by ring

private theorem correctedRiesz_unit_bound {D Y:ℝ} (hD:1≤D) (hY:80*(1+D)≤Y)
    {d:ℂ} (hd:‖d‖≤D) :
    ‖(1-20*d)*((1-1/Y)^20:ℝ)+20*d*((1-1/Y)^19:ℝ)-1‖≤1/4 := by
  have hY0:0<Y := by linarith
  let u:=1-1/Y
  have hu:0≤u := by unfold u; rw [sub_nonneg,div_le_iff₀ hY0,one_mul]; linarith
  have hu1:u≤1 := by unfold u; exact sub_le_self _ (by positivity)
  have h20 := one_sub_pow_le_mul hu hu1 20
  norm_num at h20
  have h19: u^19≤1 := pow_le_one₀ hu hu1
  have hdiff : 0≤u^19-u^20 := by
    rw [show u^19-u^20=u^19*(1-u) by ring]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu1)
  have hdiff' : u^19-u^20≤1/Y := by
    rw [show u^19-u^20=u^19*(1-u) by ring,show 1-u=1/Y by unfold u; ring]
    exact (mul_le_mul_of_nonneg_right h19 (by positivity)).trans_eq (one_mul _)
  change ‖(1-20*d)*(u^20:ℝ)+20*d*(u^19:ℝ)-1‖≤_
  have he : (1-20*d)*(u^20:ℝ)+20*d*(u^19:ℝ)-1=
      (((u^20-1:ℝ):ℂ))+20*d*((u^19-u^20:ℝ):ℂ) := by push_cast; ring
  rw [he]
  calc
    _ ≤ ‖((u^20-1:ℝ):ℂ)‖+‖20*d*((u^19-u^20:ℝ):ℂ)‖ := norm_add_le _ _
    _ = (1-u^20)+20*‖d‖*(u^19-u^20) := by
      rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonpos (by have:=pow_le_one₀ hu hu1 (n:=20); linarith),
        Real.norm_of_nonneg hdiff]
      ring
    _ ≤ 20*(1-u)+20*D*(1/Y) := add_le_add (by linarith)
      (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) hdiff' hdiff (by positivity))
    _ = 20*(1+D)/Y := by unfold u; ring
    _ ≤ _ := by rw [div_le_iff₀ hY0]; linarith

/-- Ingham's two alternatives for zero detection, uniformly for
all positive primitive conductors and all heights in the hybrid scale. -/
theorem exists_ingham_zero_detector :
    ∃ A K C:ℝ,2≤A ∧ 1≤K ∧ 1≤C ∧
      ∀ (B L:ℝ),2≤B→1≤L→L≤B→∀ (q:ℕ) [NeZero q],(q:ℝ)≤B→
      ∀ (χ:DirichletCharacter ℂ q),χ.IsPrimitive→∀ (X:ℕ),1≤X→(X:ℝ)≤2*B→
      ∀ Y:ℝ,A≤Y→∀ ρ:ℂ,‖ρ‖≤B+1→ρ.re<1→LFunction χ ρ=0→
      ∀ α:ℝ,1/4≤α→α≤1/2→α-ρ.re≤ -(1/(4*L))→
      1/C≤‖mollifiedRieszTail χ X Y 19 ρ‖^2+‖mollifiedRieszTail χ X Y 20 ρ‖^2 ∨
      1/C≤L*Y^(α-ρ.re)*
        (∫ v in Icc (-(K*B^3)) (K*B^3),
          inghamWeight v*‖LFunction χ ((α:ℂ)+((ρ.im+v:ℝ):ℂ)*I)*
            moebiusMollifier χ X ((α:ℂ)+((ρ.im+v:ℝ):ℂ)*I)‖) := by
  obtain ⟨D,hD,hd⟩ := exists_mollifierPoleCorrection_bound
  obtain ⟨K,hK,hTail⟩ := exists_mollifiedRiesz_tail_bound hD
  let A:=80*(1+D)
  let P:=8*(1+40*D)
  let C:=max (P^2) (32*D*inghamRieszConstant)
  have hA:2≤A := by unfold A; linarith
  have hP:1≤P := by unfold P; linarith
  have hC:1≤C := (show (1:ℝ)≤P^2 by nlinarith).trans (le_max_left _ _)
  refine ⟨A,K,C,hA,hK,hC,?_⟩
  intro B L hB hL hLB q hq hqB χ hχ X hX hXB Y hY ρ hρB hρ hzero α hα hα' hcδ
  by_cases hI:1/C≤‖mollifiedRieszTail χ X Y 19 ρ‖^2+‖mollifiedRieszTail χ X Y 20 ρ‖^2
  · exact Or.inl hI
  · right
    have hY1:1≤Y := by linarith
    let d:=mollifierPoleCorrection χ ρ
    have hdn : ‖d‖≤D := hd q χ hχ ρ ((poleFree_eq_zero_iff_strip χ hρ).mpr hzero)
    have hc: -3/4≤α-ρ.re := by linarith
    have hc0:α<ρ.re := by
      have h:0<1/(4*L) := by positivity
      linarith
    have hρ' : ρ≠1 := by intro h; subst ρ; norm_num at hρ
    let p19:=mollifiedRieszTail χ X Y 19 ρ
    let p20:=mollifiedRieszTail χ X Y 20 ρ
    have hsmall : ‖p19‖^2+‖p20‖^2<1/P^2 := by
      exact (lt_of_not_ge hI).trans_le (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (le_max_left _ _))
    have hp19:‖p19‖≤1/P := by
      by_contra! h; have h' := (sq_lt_sq₀ (by positivity : 0≤1/P) (norm_nonneg _)).mpr h
      rw [div_pow,one_pow] at h'
      linarith [sq_nonneg ‖p20‖]
    have hp20:‖p20‖≤1/P := by
      by_contra! h; have h' := (sq_lt_sq₀ (by positivity : 0≤1/P) (norm_nonneg _)).mpr h
      rw [div_pow,one_pow] at h'
      linarith [sq_nonneg ‖p19‖]
    have hcoef : ‖1-20*d‖≤1+20*D := by
      calc
        _ ≤ ‖(1:ℂ)‖+‖20*d‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_one,norm_mul,Complex.norm_ofNat]; gcongr
    have hp : ‖(1-20*d)*p20+20*d*p19‖≤1/8 := by
      calc
        _ ≤ ‖(1-20*d)*p20‖+‖20*d*p19‖ := norm_add_le _ _
        _ ≤ (1+20*D)*(1/P)+20*D*(1/P) := by
          rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
          exact add_le_add (mul_le_mul hcoef hp20 (norm_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hdn (by norm_num)) hp19 (norm_nonneg _) (by positivity))
        _ = _ := by field_simp [P]; ring
    let U:ℂ:=(1-20*d)*((1-1/Y)^20:ℝ)+20*d*((1-1/Y)^19:ℝ)
    have hU : ‖U-1‖≤1/4 := correctedRiesz_unit_bound hD hY hdn
    obtain ⟨hInt,hshift⟩:=shift_mollifiedRiesz χ (X:=X) hY1 hD hρ hzero hdn hα hc0
    have hright := corrected_mollifiedRiesz_right χ hX hY1 (by linarith) hρ'
    let J (v:ℝ) : ℂ := mollifiedRieszNumerator χ X Y ρ
      ((α-ρ.re:ℝ)+(v:ℂ)*I)/((α-ρ.re:ℝ)+(v:ℂ)*I)
    have hJ : (2*(Real.pi:ℂ))⁻¹*(∫ v,J v)=U+((1-20*d)*p20+20*d*p19) := by
      rw [hshift] at hright
      unfold verticalIntegral at hright
      rw [hright]
      unfold U d p19 p20
      ring
    have hlarge : 1/2≤‖(2*(Real.pi:ℂ))⁻¹*(∫ v,J v)‖ := by
      rw [hJ]
      have he := norm_add_le (U+((1-20*d)*p20+20*d*p19)) (-(U-1)-((1-20*d)*p20+20*d*p19))
      rw [show U+((1-20*d)*p20+20*d*p19)+(-(U-1)-((1-20*d)*p20+20*d*p19))=1 by ring,
        norm_one] at he
      have hh := norm_sub_le (-(U-1)) ((1-20*d)*p20+20*d*p19)
      rw [norm_neg] at hh
      linarith
    have hV : 0≤K*B^3 := by positivity
    let W := Icc (-(K*B^3)) (K*B^3)
    have ht := hTail B L hB hL hLB q hqB χ X hXB Y hY1 ρ hρB hdn α hα hc hcδ hInt
    have hJInt : Integrable J := hInt
    have hπ : ‖(2*(Real.pi:ℂ))⁻¹‖≤1 := by
      rw [norm_inv,norm_mul,norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,inv_le_one₀ (by positivity)]
      linarith [Real.pi_gt_three]
    have hnorm : ‖(2*(Real.pi:ℂ))⁻¹*(∫ v,J v)‖≤∫ v,‖J v‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hπ).trans (norm_integral_le_integral_norm _)
    have htrunc : 1/4≤∫ v in W,‖J v‖ := by
      have hh := hlarge.trans hnorm
      rw [← integral_add_compl measurableSet_Icc hJInt.norm] at hh
      change 1/2≤(∫ v in W,‖J v‖)+(∫ v in Wᶜ,‖J v‖) at hh
      linarith
    have hleft (v:ℝ) : ‖J v‖ ≤ (8*D*inghamRieszConstant*L)*Y^(α-ρ.re)*
          (inghamWeight v*‖LFunction χ ((α:ℂ)+((ρ.im+v:ℝ):ℂ)*I)*
            moebiusMollifier χ X ((α:ℂ)+((ρ.im+v:ℝ):ℂ)*I)‖) := by
      have h:=norm_mollifiedRiesz_left_le χ X hD hY1 hL hdn hρ' hα hα' hc hcδ v
      have he : ρ+((α-ρ.re:ℝ)+(v:ℂ)*I)= (α:ℂ)+((ρ.im+v:ℝ):ℂ)*I := by
        apply Complex.ext <;> simp
      rw [he] at h
      exact h.trans_eq (by ring)
    have hLc : Continuous (fun v:ℝ=>LFunction χ ((α:ℂ)+((ρ.im+v:ℝ):ℂ)*I)) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      have hne : ((α:ℂ)+((ρ.im+v:ℝ):ℂ)*I)≠1 := by
        intro h; have he:=congrArg Complex.re h; simp at he; linarith
      exact ContinuousAt.comp (f:=fun v:ℝ=>(α:ℂ)+((ρ.im+v:ℝ):ℂ)*I) (g:=LFunction χ)
        (differentiableAt_LFunction χ _ (Or.inl hne)).continuousAt (by fun_prop)
    have hGc : Continuous (fun v:ℝ=>inghamWeight v*‖LFunction χ ((α:ℂ)+((ρ.im+v:ℝ):ℂ)*I)*
        moebiusMollifier χ X ((α:ℂ)+((ρ.im+v:ℝ):ℂ)*I)‖) := by
      have hM := (differentiable_moebiusMollifier χ X).continuous
      exact continuous_inghamWeight.mul ((hLc.mul (hM.comp (by fun_prop))).norm)
    have hmean := setIntegral_mono_on (s:=W) hJInt.norm.integrableOn
      (hGc.continuousOn.integrableOn_Icc.const_mul ((8*D*inghamRieszConstant*L)*Y^(α-ρ.re)))
      measurableSet_Icc (fun v _=>hleft v)
    rw [integral_const_mul] at hmean
    have hI' := htrunc.trans hmean
    have hDc:0<D*inghamRieszConstant := by positivity [inghamRieszConstant_pos]
    have hDc' : 0<32*D*inghamRieszConstant := by rw [mul_assoc]; positivity
    refine le_trans (div_le_div_of_nonneg_left (by norm_num) hDc'
      (le_max_right _ _)) ?_
    rw [div_le_iff₀ hDc']
    nlinarith

end TruthMines.Core.NumberTheory.Analytic
