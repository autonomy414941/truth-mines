module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.StadeWeights
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.Specification
/-! # The two Stade products for the all-rank positive radial recursion

The equal integral reduces to the adjacent integral of one lower size,
and the adjacent integral to the equal integral with its first spectral
entry removed. Each reduction is justified by the Baxter eigenfunction
identity and its full positive majorant. These are formulas for the
specified Gaussian radial recursion; the group identification is separate. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n m:ℕ}

def radialEqualIntegrand (a b:Fin (n+1)→ℂ)(s:ℂ)(x:Fin (n+1)→ℝ):ℂ:=
  equalTodaWeight s x*radialGivental (n+1) a x*radialGivental (n+1) b x

def radialAdjacentIntegrand (a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ)(y:Fin n→ℝ):ℂ:=
  adjacentTodaWeight s y*radialGivental (n+1) a (padZero y)*radialGivental n b y

def EqualEvaluation (n:ℕ):Prop:=
  ∀(a b:Fin (n+1)→ℂ)(s:ℂ),pairPositive a b s→Integrable (radialEqualIntegrand a b s) ∧
    (∫x:Fin (n+1)→ℝ,radialEqualIntegrand a b s x)=realRankinFactor a b s
def AdjacentEvaluation (n:ℕ):Prop:=
  ∀(a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ),pairPositive a b s→Integrable (radialAdjacentIntegrand a b s) ∧
    (∫y:Fin n→ℝ,radialAdjacentIntegrand a b s y)=realRankinFactor a b s

theorem realRankinFactor_comm (a:Fin m→ℂ)(b:Fin n→ℂ)(s:ℂ):
    realRankinFactor a b s=realRankinFactor b a s:=by
  unfold realRankinFactor
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl;intro j _
  apply Finset.prod_congr rfl;intro i _
  congr 1;ring

theorem realRankinFactor_cons (a:Fin (n+1)→ℂ)(b:Fin m→ℂ)(s:ℂ):
    realRankinFactor a b s=
      (∏j:Fin m,Complex.Gammaℝ (s+a 0+b j))*realRankinFactor (fun i:Fin n=>a i.succ) b s:=by
  unfold realRankinFactor
  rw [Fin.prod_univ_succ]

private theorem flat_pair {a:Fin n→ℂ}{b:Fin m→ℂ}{s:ℂ}(h:pairPositive a b s):
    pairPositive (fun i=>((a i).re:ℂ)) (fun j=>((b j).re:ℂ)) (s.re:ℂ):=by
  intro i j;simpa only [Complex.add_re,Complex.ofReal_re] using h i j

private theorem equal_from_adj (A:AdjacentEvaluation n):EqualEvaluation n:=by
  intro a b s h
  let c:=fun i:Fin n=>a i.succ
  have lo:pairPositive b c s:=by
    intro j i
    have hh:=h i.succ j
    dsimp only [c];rw [show s+b j+a i.succ=s+a i.succ+b j by ring];exact hh
  have R:=A (fun i=>((b i).re:ℂ)) (fun i=>((c i).re:ℂ)) (s.re:ℂ) (flat_pair lo)
  have mass:Integrable (fun y:Fin n→ℝ=>‖adjacentTodaWeight s y‖*
      ‖radialGivental n (fun i=>((a i.succ).re:ℂ)) y‖*
      ‖radialGivental (n+1) (fun j=>((b j).re:ℂ)) (padZero y)‖):=by
    apply R.1.norm.congr
    apply Filter.Eventually.of_forall;intro y
    simp only [radialAdjacentIntegrand,norm_mul,←adjacentWeight_coe_norm s,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),c]
    ring
  let t:=radial_stade_transfer a b s (h 0) id padZero (equalTodaWeight s) (adjacentTodaWeight s)
    (continuous_padZero n) (continuous_adjacentWeight s n) (equal_weight_step s (a 0)) mass
  refine ⟨t.1,?_⟩
  have flip (y:Fin n→ℝ):
      adjacentTodaWeight s y*radialGivental n c y*radialGivental (n+1) b (padZero y)=
      radialAdjacentIntegrand b c s y:=by unfold radialAdjacentIntegrand;ring
  calc
    _=(∏j:Fin (n+1),Complex.Gammaℝ (s+a 0+b j))*
        ∫y:Fin n→ℝ,adjacentTodaWeight s y*radialGivental n c y*radialGivental (n+1) b (padZero y):=t.2
    _=_:=by simp_rw [flip];rw [(A b c s lo).2,realRankinFactor_comm b c,realRankinFactor_cons a b]

private theorem adjacent_from_equal (E:EqualEvaluation n):AdjacentEvaluation (n+1):=by
  intro a b s h
  let c:=fun i:Fin (n+1)=>a i.succ
  have lo:pairPositive c b s:=fun i j=>h i.succ j
  have R:=E (fun i=>((c i).re:ℂ)) (fun i=>((b i).re:ℂ)) (s.re:ℂ) (flat_pair lo)
  have mass:Integrable (fun y:Fin (n+1)→ℝ=>‖equalTodaWeight s y‖*
      ‖radialGivental (n+1) (fun i=>((a i.succ).re:ℂ)) y‖*
      ‖radialGivental (n+1) (fun j=>((b j).re:ℂ)) y‖):=by
    apply R.1.norm.congr
    apply Filter.Eventually.of_forall;intro y
    simp only [radialEqualIntegrand,norm_mul,←equalWeight_coe_norm s,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),c]
  let t:=radial_stade_transfer a b s (h 0) padZero id (adjacentTodaWeight s) (equalTodaWeight s)
    continuous_id (continuous_equalWeight s n) (adjacent_weight_step s (a 0)) mass
  refine ⟨t.1,?_⟩
  calc
    _=(∏j:Fin (n+1),Complex.Gammaℝ (s+a 0+b j))*∫y:Fin (n+1)→ℝ,radialEqualIntegrand c b s y:=t.2
    _=_:=by rw [(E c b s lo).2,realRankinFactor_cons a b]

private theorem adjacent_zero:AdjacentEvaluation 0:=by
  intro a b s _
  have W (x:Fin 0→ℝ):radialGivental 1 a (padZero x)=1:=by
    change (∫v:Fin 0→ℝ,rankTodaKernel (a 0) (padZero x) v*radialGivental 0 _ v)=1
    simp only [rankTodaKernel,rankEnergy,sum_padZero,Fintype.sum_empty,sub_zero,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,pow_zero,mul_one,add_zero,mul_zero,Real.exp_zero,Complex.ofReal_one,
      radialGivental,one_mul]
    rw [Measure.volume_pi_eq_dirac (0:Fin 0→ℝ)];simp
  have H (x:Fin 0→ℝ):radialAdjacentIntegrand a b s x=1:=by
    unfold radialAdjacentIntegrand adjacentTodaWeight;rw [W];simp [radialGivental]
  simp_rw [funext H]
  rw [Measure.volume_pi_eq_dirac (0:Fin 0→ℝ)];simp [realRankinFactor]

/-- The equal and adjacent integrals for the Gaussian radial Whittaker
family are absolutely convergent and evaluate to the full Cartesian
product of real gamma factors wherever all pairwise real parts are positive. -/
theorem givental_stade_evaluations (n:ℕ):EqualEvaluation n ∧ AdjacentEvaluation n:=by
  induction n with
  | zero=>exact ⟨equal_from_adj adjacent_zero,adjacent_zero⟩
  | succ k ih=>
    have H:=adjacent_from_equal ih.1
    exact ⟨equal_from_adj H,H⟩

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.givental_stade_evaluations
