module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.BaxterAbsolute
/-! # Absolute double-integral bounds for rank induction

Both orders of Baxter propagation are integrable on the full product, not
merely along individual fibers. The proof uses the lower-rank eigenproperty
only at the componentwise real spectrum to control the positive majorant. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def forwardChain (lam mu:ℂ)(b:Fin n→ℂ)(z:Fin (n+1)→ℝ)
    (p:(Fin (n+1)→ℝ)×(Fin n→ℝ)):ℂ:=
  (squareTodaKernel lam z p.1*rankTodaKernel mu p.1 p.2)*radialGivental n b p.2

def reverseChain (lam mu:ℂ)(b:Fin n→ℂ)(z:Fin (n+1)→ℝ)
    (p:(Fin n→ℝ)×(Fin n→ℝ)):ℂ:=
  (rankTodaKernel mu z p.1*squareTodaKernel lam p.1 p.2)*radialGivental n b p.2

theorem baxter_chains_integrable (ih:BaxterEigen n)(b:Fin n→ℂ)(lam mu:ℂ)
    (hp:0<(lam+mu).re)(hb:∀i,0<(lam+b i).re)(z:Fin (n+1)→ℝ):
    Integrable (forwardChain lam mu b z) ∧ Integrable (reverseChain lam mu b z):=by
  let br:=fun i:Fin n=>((b i).re:ℂ)
  let Q:=@squareTodaKernel n lam
  let QB:=@squareTodaKernel (n+1) lam
  let L:=@rankTodaKernel n mu
  let W:=radialGivental n b
  let Wr:=radialGivental n br
  let C:=‖∏i:Fin n,Complex.Gammaℝ ((lam.re:ℂ)+br i)‖
  let G:=‖Complex.Gammaℝ ((lam.re:ℂ)+(mu.re:ℂ))‖
  let P:=fun p:(Fin (n+1)→ℝ)×(Fin n→ℝ)=>‖QB z p.1*L p.1 p.2‖*‖Wr p.2‖
  let S:=fun p:(Fin n→ℝ)×(Fin n→ℝ)=>‖L z p.1‖*(‖Q p.1 p.2‖*‖Wr p.2‖)
  have cf:Continuous (forwardChain lam mu b z):=
    (((continuous_squareToda lam (n+1)).comp (continuous_const.prodMk continuous_fst)).mul
      (continuous_rankToda mu n)).mul ((continuous_radialGivental n b).comp continuous_snd)
  have cr:Continuous (reverseChain lam mu b z):=
    (((continuous_rankToda mu n).comp (continuous_const.prodMk continuous_fst)).mul
      (continuous_squareToda lam n)).mul ((continuous_radialGivental n b).comp continuous_snd)
  have cp:Continuous P:=
    ((((continuous_squareToda lam (n+1)).comp (continuous_const.prodMk continuous_fst)).mul
      (continuous_rankToda mu n)).norm).mul (((continuous_radialGivental n br).comp continuous_snd).norm)
  have cs:Continuous S:=(((continuous_rankToda mu n).comp (continuous_const.prodMk continuous_fst)).norm).mul
    ((continuous_squareToda lam n).norm.mul (((continuous_radialGivental n br).comp continuous_snd).norm))
  have sn (v y:Fin n→ℝ):‖S (v,y)‖=S (v,y):=Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have pn (x:Fin (n+1)→ℝ)(y:Fin n→ℝ):‖P (x,y)‖=P (x,y):=Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have ri:Integrable (fun v:Fin n→ℝ=>‖L z v‖*‖Wr v‖):=by
    let a:Fin (n+1)→ℂ:=Fin.cons mu br
    apply (radialGivental_rank_integrable a z).norm.congr
    apply Filter.Eventually.of_forall;intro v
    exact norm_mul _ _
  have tailI (v:Fin n→ℝ):Integrable (fun y:Fin n→ℝ=>‖Q v y‖*‖Wr y‖):=
    (baxter_lower_positive ih b lam hb v).1
  have tailV (v:Fin n→ℝ):(∫y:Fin n→ℝ,‖Q v y‖*‖Wr y‖)=C*‖Wr v‖:=
    (baxter_lower_positive ih b lam hb v).2
  have si:Integrable S:=by
    apply (integrable_prod_iff cs.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall (fun v=>(tailI v).const_mul (‖L z v‖))
    · apply (ri.const_mul C).congr
      apply Filter.Eventually.of_forall;intro v
      simp_rw [sn]
      change C*(‖L z v‖*‖Wr v‖)=∫y:Fin n→ℝ,‖L z v‖*(‖Q v y‖*‖Wr y‖)
      rw [integral_const_mul,tailV];ring
  have valS (y:Fin n→ℝ):(∫v:Fin n→ℝ,S (v,y))=
      (∫v:Fin n→ℝ,‖L z v*Q v y‖)*‖Wr y‖:=by
    simp only [S,norm_mul,←mul_assoc,integral_mul_const]
  have pi:Integrable P:=by
    apply (integrable_prod_iff' cp.aestronglyMeasurable).mpr
    constructor
    · apply Filter.Eventually.of_forall;intro y
      exact ((baxter_kernel_intertwining hp z y).1.norm).mul_const (‖Wr y‖)
    · apply (si.integral_prod_right.const_mul G).congr
      apply Filter.Eventually.of_forall;intro y
      simp_rw [pn]
      change G*(∫v:Fin n→ℝ,S (v,y))=∫x:Fin (n+1)→ℝ,‖QB z x*L x y‖*‖Wr y‖
      rw [valS,integral_mul_const,baxter_absolute_exchange hp z y];ring
  have wb (y:Fin n→ℝ):‖W y‖≤‖Wr y‖:=radialGivental_norm_le_real n b y
  constructor
  · apply pi.mono' cf.aestronglyMeasurable
    apply Filter.Eventually.of_forall;rintro ⟨x,y⟩
    change ‖(QB z x*L x y)*W y‖≤‖QB z x*L x y‖*‖Wr y‖
    rw [norm_mul];exact mul_le_mul_of_nonneg_left (wb y) (norm_nonneg _)
  · apply si.mono' cr.aestronglyMeasurable
    apply Filter.Eventually.of_forall;rintro ⟨v,y⟩
    change ‖(L z v*Q v y)*W y‖≤‖L z v‖*(‖Q v y‖*‖Wr y‖)
    rw [norm_mul,norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (wb y) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.baxter_chains_integrable
