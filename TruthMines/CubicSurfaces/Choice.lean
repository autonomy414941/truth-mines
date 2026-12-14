import TruthMines.CubicSurfaces.SpecialCost
import TruthMines.CubicSurfaces.OrdinaryCost

/-! # Selecting logarithmic coordinates at all places -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}

open SquarefreeBoxes (contribution contribution_fin contribution_inf ord ord_nat step_le_ord unit_coprime int_le)

lemma Clean.select (s : Clean w) (h : F.IsHomogeneous 3)
    (E : Loss F) (v : Place ℚ) :
    ∃ a : Mode m, Valid F w.coord w.last a ∧
      ((m : ℝ)-2)*contribution w.modulus v - contribution w.parameter v +
        (∑ i, baseline E w v i) + penalty v (functions w.coord w.last a) ≤
          ∑ i, log (v.abv (localJac F w.coord w.last i a)) := by
  by_cases hc : contribution w.modulus v = 0
  · rw [hc,mul_zero,zero_sub]
    exact s.ordinary_sum h E v
  cases v with
  | inf v => exact (hc (contribution_inf v _)).elim
  | fin v =>
    have hv : v.abv w.modulus ≠ 1 := by
      intro he
      apply hc
      rw [show Place.fin v = v.place from rfl,contribution_fin,ord,show v.place.abv = v.abv from rfl,he,log_one,neg_zero]
    refine ⟨none,True.intro,?_⟩
    have hu : ∑ i, baseline E w v.place i ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      rw [baseline,arch_eq_zero (by simp [Place.IsInf,FinPlace.place]),
        show v.place.abv = v.abv from rfl,(Batch.units v hv i).1,log_one,sub_zero]
      exact sub_nonpos.mpr (E.nonneg _)
    rw [show Place.fin v = v.place from rfl,contribution_fin]
    refine le_trans ?_ (s.special_sum v h hv)
    exact add_le_add_left ((add_le_of_nonpos_right hu).trans
      (sub_le_self _ (parameter_cost w v.place).1)) _

lemma Clean.functions_ne (s : Clean w) (a : Mode m) (j : Slot m) :
    functions w.coord w.last a j ≠ 0 := by
  rcases j with _ | ⟨i,j⟩
  · exact s.base none
  cases a with
  | none =>
    fin_cases j
    · exact s.shear i
    · exact s.base (some (i,1))
  | some k => exact ordinary_ne (s.lift_ne i 0) (s.lift_ne i 1) (s.lift_ne i 2) (k i) j

lemma Clean.local_ne (s : Clean w) (h : F.IsHomogeneous 3)
    {a : Mode m} (ha : Valid F w.coord w.last a) (i : Fin m) :
    localJac F w.coord w.last i a ≠ 0 := by
  cases a with
  | none => exact div_ne_zero (w.regular h i) (mul_ne_zero (s.shear i) (s.base (some (i,1))))
  | some k => exact ratio_ne (s.lift_ne i 0) (s.lift_ne i 1) (s.lift_ne i 2) (ha i)

lemma Clean.log_jac (s : Clean w) (h : F.IsHomogeneous 3)
    (v : Place ℚ) {a : Mode m} (ha : Valid F w.coord w.last a) :
    log (v.abv (jac F w.coord w.last a)) =
      -log (v.abv (w.coord none)) + ((∑ i, log (v.abv (localJac F w.coord w.last i a))) -
        ∑ i, log (v.abv (grad F w.coord w.last i 2))) := by
  have hn (i) (_ : i ∈ (univ : Finset (Fin m))) :=
    (v.abv.pos (div_ne_zero (s.local_ne h ha i) (w.regular h i))).ne'
  rw [jac,map_mul,map_prod,log_mul (v.abv.pos (inv_ne_zero (s.base none))).ne'
    (prod_ne_zero_iff.mpr hn),map_inv₀,log_inv,log_prod hn,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_div₀,log_div (v.abv.pos (s.local_ne h ha i)).ne' (v.abv.pos (w.regular h i)).ne']

end CubicSurfaces
