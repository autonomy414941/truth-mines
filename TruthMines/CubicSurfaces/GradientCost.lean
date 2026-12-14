import TruthMines.CubicSurfaces.Normalization
import TruthMines.CubicSurfaces.Denominators

/-! # Ordinary local estimates on a smooth cubic -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}

lemma Clean.lift_ne (s : Clean w) (i : Fin m) (j : Fin 4) :
    lift w.coord w.last i j ≠ 0 := by
  fin_cases j
  · exact s.base (some (i,0))
  · exact s.base (some (i,1))
  · exact s.last _
  · exact one_ne_zero

def baseline (E : Loss F) (w : Batch F m K l n) (v : Place ℚ) (i : Fin m) :=
  log (v.abv (w.pts i 3)) - arch v (K*log w.size) - E.e v

lemma Clean.ordinary_bound (s : Clean w) (h : F.IsHomogeneous 3)
    (E : Loss F) (v : Place ℚ) (i : Fin m) :
    ∃ k, grad F w.coord w.last i k ≠ 0 ∧
      baseline E w v i + penalty v (ordinary k (lift w.coord w.last i)) ≤
        log (v.abv (ratio k (lift w.coord w.last i) (grad F w.coord w.last i))) := by
  let u := lift w.coord w.last i
  let g := grad F w.coord w.last i
  have hn := normalize v (w.chart i).small (w.chart i).last
  rw [← w.lift_eq] at hn
  obtain ⟨t,ht,ht',hu,hi⟩ := hn
  obtain ⟨k,hk⟩ := E.bound v _ hu hi
  change exp (-E.e v) ≤ v.abv (eval _ (MvPolynomial.map _ _)) at hk
  rw [scale_eval (h.pderiv.map _)] at hk
  change exp (-E.e v) ≤ v.abv (t^2*g k) at hk
  have hp := (exp_pos _).trans_le hk
  have hg : g k ≠ 0 := fun hh => hp.ne' (by rw [hh,mul_zero,map_zero])
  refine ⟨k,hg,?_⟩
  let a := fun j => t * u (retained k j)
  have ha (j) : a j ≠ 0 := mul_ne_zero ht (s.lift_ne _ _)
  have hD := mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (ha 2)
  have hC : penalty v ![a 0 / a 2,a 1 / a 2] ≤ -log (v.abv (a 0*a 1*a 2)) :=
    triple_cost v (ha 0) (ha 1) (ha 2) (hu _) (hu _) (hu _)
  obtain ⟨h₁,h₂⟩ := rescale_ratio k u g rfl t ht v
  change baseline E w v i + penalty v (ordinary k u) ≤ log (v.abv (ratio k u g))
  rw [h₁,h₂,map_div₀,log_div (v.abv.pos
    (mul_ne_zero ht (mul_ne_zero (pow_ne_zero _ ht) hg))).ne' (v.abv.pos hD).ne',
    map_mul,log_mul (v.abv.pos ht).ne' hp.ne',sub_eq_add_neg,baseline]
  exact add_le_add (by rw [sub_eq_add_neg]; exact add_le_add ht' ((le_log_iff_exp_le hp).mpr hk)) hC

end CubicSurfaces
