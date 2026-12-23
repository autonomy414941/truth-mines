module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalFamily
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.BaxterIntertwining
/-! # Positive comparison for genuine all-rank Toda integrals

The modulus of either Gaussian kernel is the same kernel at the real
part of its spectral parameter. Iteration therefore gives an integrable
positive majorant for complex radial Whittaker candidates and permits the
necessary uses of Fubini in the Baxter spectral computation. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

theorem squareTodaKernel_coe_norm (s:ℂ)(z x:Fin n→ℝ):
    (‖squareTodaKernel s z x‖:ℂ)=squareTodaKernel (s.re:ℂ) z x:=by
  unfold squareTodaKernel
  simp only [norm_mul,norm_pow,Complex.norm_two,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_exp]

theorem rankTodaKernel_coe_norm (s:ℂ)(z:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    (‖rankTodaKernel s z y‖:ℂ)=rankTodaKernel (s.re:ℂ) z y:=by
  unfold rankTodaKernel
  simp only [norm_mul,norm_pow,Complex.norm_two,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_exp]

/-- If a complex integrand takes nonnegative real values, its integral
has the same property, even with no prior simplification of its expression. -/
theorem positive_complex_integral {X:Type*}[MeasurableSpace X](m:Measure X)(f:X→ℂ)
    (h:∀x,(‖f x‖:ℂ)=f x):
    ‖∫x,f x ∂m‖=∫x,‖f x‖ ∂m ∧ (‖∫x,f x ∂m‖:ℂ)=∫x,f x ∂m:=by
  have e:(((∫x,‖f x‖ ∂m):ℝ):ℂ)=∫x,f x ∂m:=by
    rw [←integral_complex_ofReal];simp_rw [h]
  have he:=congrArg norm e
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))] at he
  exact ⟨he.symm,he ▸ e⟩

theorem radialGivental_real_nonneg (n:ℕ)(r:Fin n→ℝ)(x:Fin n→ℝ):
    (‖radialGivental n (fun i=>(r i:ℂ)) x‖:ℂ)=radialGivental n (fun i=>(r i:ℂ)) x:=by
  induction n with
  | zero=>simp [radialGivental]
  | succ n ih=>
    change (‖∫v:Fin n→ℝ,rankTodaKernel (r 0:ℂ) x v*radialGivental n (fun i=>(r i.succ:ℂ)) v‖:ℂ)=_
    apply (positive_complex_integral volume _ ?_).2
    intro v
    simp only [norm_mul,Complex.ofReal_mul,rankTodaKernel_coe_norm,Complex.ofReal_re]
    rw [ih (fun i=>r i.succ)]

/-- In every rank and at every boundary point the actual complex recursion
is dominated by the positive recursion at the componentwise real spectrum. -/
theorem radialGivental_norm_le_real (n:ℕ)(a:Fin n→ℂ)(x:Fin n→ℝ):
    ‖radialGivental n a x‖≤‖radialGivental n (fun i=>((a i).re:ℂ)) x‖:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    let b:=fun i:Fin (n+1)=>((a i).re:ℂ)
    let F:=fun v:Fin n→ℝ=>rankTodaKernel (a 0) x v*radialGivental n (fun i=>a i.succ) v
    let G:=fun v:Fin n→ℝ=>rankTodaKernel (b 0) x v*radialGivental n (fun i=>b i.succ) v
    have pos (v:Fin n→ℝ):(‖G v‖:ℂ)=G v:=by
      simp only [G,b,norm_mul,Complex.ofReal_mul,rankTodaKernel_coe_norm,Complex.ofReal_re,
        radialGivental_real_nonneg]
    have k (v:Fin n→ℝ):‖rankTodaKernel (b 0) x v‖=‖rankTodaKernel (a 0) x v‖:=by
      change ‖rankTodaKernel (((a 0).re):ℂ) x v‖=_
      rw [←rankTodaKernel_coe_norm (a 0),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    change ‖∫v,F v‖≤‖∫v,G v‖
    calc
      _≤∫v,‖F v‖:=norm_integral_le_integral_norm _
      _≤∫v,‖G v‖:=by
        apply integral_mono (radialGivental_rank_integrable a x).norm (radialGivental_rank_integrable b x).norm
        intro v
        simp only [F,G,norm_mul,k]
        exact mul_le_mul_of_nonneg_left (ih (fun i=>a i.succ) v) (norm_nonneg _)
      _=_:=(positive_complex_integral volume G pos).1.symm

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.radialGivental_norm_le_real
