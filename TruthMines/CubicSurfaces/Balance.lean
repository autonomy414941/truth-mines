import TruthMines.CubicSurfaces.Choice

/-! # Summing the local inequalities by the product formula -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}

open SquarefreeBoxes (contribution contribution_mean)

def balance (E : Loss F) (w : Batch F m K l n) (v : Place ℚ) :=
  ((m : ℝ)-2)*contribution w.modulus v - contribution w.parameter v +
    (∑ i, baseline E w v i) - log (v.abv (w.coord none)) -
      ∑ i, log (v.abv (grad F w.coord w.last i 2))

omit [NeZero m] in
lemma balance_mean (E : Loss F) (w : Batch F m K l n) :
    HasMean (balance E w) (((m : ℝ)-2)*log w.modulus - log w.parameter +
      m * (0 - K*log w.size - mean E.e)) := by
  have hb (i : Fin m) : HasMean (fun v => baseline E w v i)
      (0 - K*log w.size - mean E.e) :=
    ((hasMean_log (P := Place ℚ) (w.pts i 3 : ℚ)).sub (hasMean_arch _)).sub E.light.hasMean
  have hh := (((((contribution_mean w.modulus).const_mul ((m : ℝ)-2)).sub
    (contribution_mean w.parameter)).add (hasMean_sum (s := univ)
      (f := fun i v => baseline E w v i) (m := fun _ => 0 - (K : ℝ)*log w.size - mean E.e)
        (fun i _ => hb i))).sub (hasMean_log (w.coord none))).sub (hasMean_sum (s := univ)
          (f := fun i v => log (v.abv (grad F w.coord w.last i 2))) (m := fun _ => 0)
          (fun i _ => hasMean_log _))
  unfold balance
  simpa only [abv_place,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,sub_zero] using hh

theorem Clean.balance_bound (s : Clean w) (h : F.IsHomogeneous 3)
    (E : Loss F) (he : Estimate w) :
    ((m : ℝ)-2)*log w.modulus - log w.parameter +
      m * (0 - K*log w.size - mean E.e) ≤ log w.size := by
  choose sel ha hl using s.select h E
  let g (v : Place ℚ) := log (v.abv (jac F w.coord w.last (sel v))) -
    penalty v (functions w.coord w.last (sel v))
  have hg : HasMean g (mean g) := by
    refine ⟨(light_place _).mpr ?_,rfl⟩
    exact (finiteSupport_log (jac F w.coord w.last) sel).sub
      (finiteSupport_penalty s.functions_ne sel)
  refine ((balance_mean E w).le hg ?_).trans (he sel ha)
  intro v
  unfold g balance
  rw [s.log_jac h v (ha v)]
  linarith only [hl v]

end CubicSurfaces
