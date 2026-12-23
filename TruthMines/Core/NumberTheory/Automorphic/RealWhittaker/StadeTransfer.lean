module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.BaxterEigenvalue
/-! # Fubini transfer from a radial Stade integral to the lower rank

This measure-theoretic step is shared by the equal and adjacent cases.
Its integrability input concerns only the positive lower-rank integral;
absolute integrability of the original double integral is then derived
from the proved Baxter eigenvalue, including for complex spectral data. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {m n:ℕ}

theorem radial_stade_transfer (a:Fin (n+1)→ℂ)(b:Fin m→ℂ)(s:ℂ)
    (hp:∀j,0<((s+a 0)+b j).re)
    (X:(Fin m→ℝ)→(Fin (n+1)→ℝ))(Y:(Fin n→ℝ)→(Fin m→ℝ))
    (u:(Fin m→ℝ)→ℂ)(w:(Fin n→ℝ)→ℂ)(hY:Continuous Y)(hw:Continuous w)
    (factor:∀x y,u x*rankTodaKernel (a 0) (X x) y=w y*squareTodaKernel (s+a 0) (Y y) x)
    (lower:Integrable (fun y:Fin n→ℝ=>‖w y‖*‖radialGivental n (fun i=>((a i.succ).re:ℂ)) y‖*
      ‖radialGivental m (fun j=>((b j).re:ℂ)) (Y y)‖)):
    Integrable (fun x:Fin m→ℝ=>u x*radialGivental (n+1) a (X x)*radialGivental m b x) ∧
    (∫x:Fin m→ℝ,u x*radialGivental (n+1) a (X x)*radialGivental m b x)=
      (∏j:Fin m,Complex.Gammaℝ (s+a 0+b j))*
      ∫y:Fin n→ℝ,w y*radialGivental n (fun i=>a i.succ) y*radialGivental m b (Y y):=by
  let lam:=s+a 0
  let gam:=∏j:Fin m,Complex.Gammaℝ (lam+b j)
  let br:=fun j:Fin m=>((b j).re:ℂ)
  let ar:=fun i:Fin n=>((a i.succ).re:ℂ)
  let C:=‖∏j:Fin m,Complex.Gammaℝ ((lam.re:ℂ)+br j)‖
  let T:=radialGivental n (fun i=>a i.succ)
  let B:=radialGivental m b
  let Tr:=radialGivental n ar
  let Br:=radialGivental m br
  let Q:=@squareTodaKernel m lam
  let F:=fun p:(Fin m→ℝ)×(Fin n→ℝ)=>(w p.2*T p.2)*(Q (Y p.2) p.1*B p.1)
  let P:=fun p:(Fin m→ℝ)×(Fin n→ℝ)=>(‖w p.2‖*‖Tr p.2‖)*(‖Q (Y p.2) p.1‖*‖Br p.1‖)
  have qcont:Continuous (fun p:(Fin m→ℝ)×(Fin n→ℝ)=>Q (Y p.2) p.1):=
    (continuous_squareToda lam m).comp ((hY.comp continuous_snd).prodMk continuous_fst)
  have pc:Continuous P:=
    ((hw.comp continuous_snd).norm.mul (((continuous_radialGivental n ar).comp continuous_snd).norm)).mul
      (qcont.norm.mul (((continuous_radialGivental m br).comp continuous_fst).norm))
  have fc:Continuous F:=
    ((hw.comp continuous_snd).mul ((continuous_radialGivental n _).comp continuous_snd)).mul
      (qcont.mul ((continuous_radialGivental m b).comp continuous_fst))
  have pn (x:Fin m→ℝ)(y:Fin n→ℝ):‖P (x,y)‖=P (x,y):=Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have pi:Integrable P:=by
    apply (integrable_prod_iff' pc.aestronglyMeasurable).mpr
    constructor
    · apply Filter.Eventually.of_forall;intro y
      exact ((baxter_lower_positive (baxter_givental_eigen m) b lam hp (Y y)).1).const_mul (‖w y‖*‖Tr y‖)
    · apply (lower.const_mul C).congr
      apply Filter.Eventually.of_forall;intro y
      simp_rw [pn]
      change C*(‖w y‖*‖Tr y‖*‖Br (Y y)‖)=
        ∫x:Fin m→ℝ,(‖w y‖*‖Tr y‖)*(‖Q (Y y) x‖*‖Br x‖)
      rw [integral_const_mul,(baxter_lower_positive (baxter_givental_eigen m) b lam hp (Y y)).2]
      dsimp only [C,br,Br];ring
  have fi:Integrable F:=by
    apply pi.mono' fc.aestronglyMeasurable
    apply Filter.Eventually.of_forall;rintro ⟨x,y⟩
    simp only [F,P,norm_mul]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (radialGivental_norm_le_real n _ y) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_left (radialGivental_norm_le_real m b x) (norm_nonneg _)
    · positivity
    · positivity
  have fx (x:Fin m→ℝ):(∫y:Fin n→ℝ,F (x,y))=u x*radialGivental (n+1) a (X x)*B x:=by
    have ev (y:Fin n→ℝ):F (x,y)=(u x*B x)*(rankTodaKernel (a 0) (X x) y*T y):=by
      change (w y*T y)*(Q (Y y) x*B x)=_
      calc
        _=(w y*Q (Y y) x)*(T y*B x):=by ring
        _=_:=by rw [←factor];ring
    simp_rw [ev]
    rw [integral_const_mul]
    change (u x*B x)*radialGivental (n+1) a (X x)=_
    ring
  have fy (y:Fin n→ℝ):(∫x:Fin m→ℝ,F (x,y))=gam*(w y*T y*B (Y y)):=by
    change (∫x:Fin m→ℝ,(w y*T y)*(Q (Y y) x*B x))=_
    rw [integral_const_mul,(baxter_givental_eigen m b lam hp (Y y)).2]
    dsimp only [gam,B];ring
  refine ⟨fi.integral_prod_left.congr (Filter.Eventually.of_forall fx),?_⟩
  calc
    _=∫x:Fin m→ℝ,∫y:Fin n→ℝ,F (x,y):=by simp_rw [fx];rfl
    _=∫y:Fin n→ℝ,∫x:Fin m→ℝ,F (x,y):=by rw [←integral_prod F fi,integral_prod_symm F fi]
    _=_:=by simp_rw [fy];rw [integral_const_mul]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.radial_stade_transfer
