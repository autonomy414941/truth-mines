import TruthMines.CubicSurfaces.Modulus

/-! # Local gains at the selected primes -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}

open SquarefreeBoxes (contribution contribution_fin contribution_inf ord ord_nat step_le_ord unit_coprime int_le)

lemma Batch.shear_eq (w : Batch F m K l n) {i : Fin m} (hi : i ≠ 0) :
    shear w.coord i = ((label F w.size K (w.pts i)).det
      (label F w.size K (w.pts 0)) : ℚ) / (w.pts i 3 * (w.pts 0 3 : ℚ)) := by
  have h₁ : (w.pts i 3 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).last
  have h₂ : (w.pts 0 3 : ℚ) ≠ 0 := by exact_mod_cast (w.chart 0).last
  simp [shear,hi,linear,coord,params,proj,det_expand,cross,frame]
  field_simp
  ring

variable (v : FinPlace ℚ)

lemma Batch.shear_bound (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (shear w.coord i) ≤ if i = 0 then 1 else v.abv w.modulus := by
  split_ifs with hi
  · simp only [shear,hi,ite_true]
    exact proj_bound v hv 0 0
  · rw [w.shear_eq hi,map_div₀,map_mul,(units v hv i).1,(units v hv 0).1,one_mul,div_one]
    obtain ⟨z,hz⟩ := w.divides i 0
    rw [hz,Int.cast_mul,Int.cast_natCast,map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (int_le v z)

lemma Clean.special (s : Clean w) (h : F.IsHomogeneous 3)
    (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    (if i = 0 then 0 else ord v.place w.modulus) ≤
      log (v.abv (localJac F w.coord w.last i none)) := by
  have hp := v.abv.pos (mul_ne_zero (s.shear i) (s.base (some (i,1))))
  have hb : v.abv (CubicSurfaces.shear w.coord i * w.coord (some (i,1))) ≤
      if i = 0 then 1 else v.abv w.modulus := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (Batch.proj_bound v hv i 1)).trans
      (Batch.shear_bound v hv i)
  rw [localJac,map_div₀,Batch.grad_unit v h hv,one_div,log_inv]
  refine le_trans ?_ (neg_le_neg (log_le_log hp hb))
  split <;> simp [ord,FinPlace.place]

lemma Clean.special_sum (s : Clean w) (h : F.IsHomogeneous 3)
    (hv : v.abv w.modulus ≠ 1) :
    ((m : ℝ)-2)*ord v.place w.modulus + penalty v.place (functions w.coord w.last none) ≤
      ∑ i, log (v.abv (localJac F w.coord w.last i none)) := by
  have hp := (penalty_le v.place (functions w.coord w.last none)).trans
    (step_le_ord v w.modulus_pos hv)
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => s.special v h hv i)
  have he (i : Fin m) : (if i = 0 then (0 : ℝ) else ord v.place w.modulus) =
      ord v.place w.modulus - if i = 0 then ord v.place w.modulus else 0 := by
    split <;> simp
  simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  linarith

end CubicSurfaces
