module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalAbsolute
/-! # Absolute-mass transfer for the Baxter eigenfunction calculation

Taking absolute values of the kernels exactly replaces the spectral
parameters by their real parts. Thus the intertwiner at positive real
tilt gives an equality of the true fiberwise absolute masses. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

theorem continuous_radialGivental (n:ℕ)(a:Fin n→ℂ):Continuous (radialGivental n a):=by
  let R:ℝ:=∑i,|(a i).re|
  have hR:0≤R:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  obtain ⟨_,_,_,_,H⟩:=radialGivental_strip n hR
  exact (H a (fun i=>Finset.single_le_sum (f:=fun j:Fin n=>|(a j).re|)
    (fun _ _=>abs_nonneg _) (Finset.mem_univ i))).1

theorem continuous_squareToda (s:ℂ)(n:ℕ):
    Continuous fun p:(Fin n→ℝ)×(Fin n→ℝ)=>squareTodaKernel s p.1 p.2:=by
  cases n <;> unfold squareTodaKernel <;> simp only [squareEnergy,logEdge] <;> fun_prop

/-- The mass comparison is a consequence of the original (complex)
intertwining theorem; no asymptotic estimate is substituted for it. -/
theorem baxter_absolute_exchange {lam mu:ℂ}(h:0<(lam+mu).re)
    (z:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    (∫x:Fin (n+1)→ℝ,‖squareTodaKernel lam z x*rankTodaKernel mu x y‖)=
      ‖Complex.Gammaℝ ((lam.re:ℂ)+(mu.re:ℂ))‖*
        (∫v:Fin n→ℝ,‖rankTodaKernel mu z v*squareTodaKernel lam v y‖):=by
  have hp:0<((lam.re:ℂ)+(mu.re:ℂ)).re:=by simpa only [Complex.add_re,Complex.ofReal_re] using h
  have eq:=(baxter_kernel_intertwining (lam:=(lam.re:ℂ)) (mu:=(mu.re:ℂ)) hp z y).2.2
  have hi (x:Fin (n+1)→ℝ):((‖squareTodaKernel lam z x*rankTodaKernel mu x y‖:ℝ):ℂ)=
      squareTodaKernel (lam.re:ℂ) z x*rankTodaKernel (mu.re:ℂ) x y:=by
    rw [norm_mul,Complex.ofReal_mul,squareTodaKernel_coe_norm,rankTodaKernel_coe_norm]
  have lo (v:Fin n→ℝ):((‖rankTodaKernel mu z v*squareTodaKernel lam v y‖:ℝ):ℂ)=
      rankTodaKernel (mu.re:ℂ) z v*squareTodaKernel (lam.re:ℂ) v y:=by
    rw [norm_mul,Complex.ofReal_mul,rankTodaKernel_coe_norm,squareTodaKernel_coe_norm]
  have ec:
      (((∫x:Fin (n+1)→ℝ,‖squareTodaKernel lam z x*rankTodaKernel mu x y‖):ℝ):ℂ)=
      Complex.Gammaℝ ((lam.re:ℂ)+(mu.re:ℂ))*
      (((∫v:Fin n→ℝ,‖rankTodaKernel mu z v*squareTodaKernel lam v y‖):ℝ):ℂ):=by
    rw [←integral_complex_ofReal,←integral_complex_ofReal];simp_rw [hi,lo];exact eq
  have hn {k:ℕ}(f:(Fin k→ℝ)→ℂ):‖(((∫x:Fin k→ℝ,‖f x‖):ℝ):ℂ)‖=∫x,‖f x‖:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x=>norm_nonneg (f x)))]
  calc
    _=‖(((∫x:Fin (n+1)→ℝ,‖squareTodaKernel lam z x*rankTodaKernel mu x y‖):ℝ):ℂ)‖:=
      (hn (fun x=>squareTodaKernel lam z x*rankTodaKernel mu x y)).symm
    _=_:=by rw [ec,norm_mul,hn]

/-- Standard eigenvalue property formulated with its convergence assertion.
The proposition is used as an induction predicate below, not as input
to the final eigenfunction theorem. -/
def BaxterEigen (n:ℕ):Prop:=
  ∀(a:Fin n→ℂ)(lam:ℂ),(∀i,0<(lam+a i).re)→∀z:Fin n→ℝ,
    Integrable (fun x:Fin n→ℝ=>squareTodaKernel lam z x*radialGivental n a x) ∧
    (∫x:Fin n→ℝ,squareTodaKernel lam z x*radialGivental n a x)=
      (∏i:Fin n,Complex.Gammaℝ (lam+a i))*radialGivental n a z

/-- Positive absolute-value consequence of the eigenproperty in the
inductive lower rank: both the value and absolute convergence are retained. -/
theorem baxter_lower_positive (ih:BaxterEigen n)(a:Fin n→ℂ)(lam:ℂ)
    (ha:∀i,0<(lam+a i).re)(z:Fin n→ℝ):
    let b:=fun i:Fin n=>((a i).re:ℂ)
    let C:=‖∏i:Fin n,Complex.Gammaℝ ((lam.re:ℂ)+b i)‖
    Integrable (fun x:Fin n→ℝ=>‖squareTodaKernel lam z x‖*‖radialGivental n b x‖) ∧
    (∫x:Fin n→ℝ,‖squareTodaKernel lam z x‖*‖radialGivental n b x‖)=C*‖radialGivental n b z‖:=by
  let b:=fun i:Fin n=>((a i).re:ℂ)
  have hp (i:Fin n):0<((lam.re:ℂ)+b i).re:=by
    simpa only [b,Complex.add_re,Complex.ofReal_re] using ha i
  obtain ⟨hI,hV⟩:=ih b (lam.re:ℂ) hp z
  let F:=fun x:Fin n→ℝ=>squareTodaKernel (lam.re:ℂ) z x*radialGivental n b x
  have pos (x:Fin n→ℝ):(‖F x‖:ℂ)=F x:=by
    simp only [F,b,norm_mul,Complex.ofReal_mul,squareTodaKernel_coe_norm,Complex.ofReal_re,
      radialGivental_real_nonneg]
  have eq (x:Fin n→ℝ):‖F x‖=‖squareTodaKernel lam z x‖*‖radialGivental n b x‖:=by
    dsimp only [F];rw [norm_mul,←squareTodaKernel_coe_norm lam,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  refine ⟨hI.norm.congr (Filter.Eventually.of_forall eq),?_⟩
  change (∫x:Fin n→ℝ,‖squareTodaKernel lam z x‖*‖radialGivental n b x‖)=_
  simp_rw [←eq]
  rw [←(positive_complex_integral volume F pos).1]
  change ‖∫x:Fin n→ℝ,squareTodaKernel (lam.re:ℂ) z x*radialGivental n b x‖=_
  rw [hV,norm_mul]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.baxter_absolute_exchange
