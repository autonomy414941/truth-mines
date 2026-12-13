import TruthMines.CubicSurfaces.Modulus

/-! # Bounding the total cost of the ordinary charts -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}

open SquarefreeBoxes (contribution contribution_fin contribution_inf ord ord_nat step_le_ord unit_coprime int_le)

omit [NeZero m] in
lemma parameter_cost (w : Batch F m K l n) (v : Place ℚ) :
    0 ≤ contribution w.parameter v ∧
    (v.abv (w.coord none) ≠ 1 → step v ≤ contribution w.parameter v) := by
  rw [w.parameter_eq]
  cases v with
  | inf w' =>
    rw [contribution_inf]
    exact ⟨le_rfl,fun _ => le_rfl⟩
  | fin w' =>
    change 0 ≤ contribution w.parameter w'.place ∧ (_ → step w'.place ≤
      contribution w.parameter w'.place)
    rw [contribution_fin]
    exact ⟨ord_nat w' _,step_le_ord w' w.parameter_pos⟩

lemma function_cost (w : Batch F m K l n) (v : Place ℚ) (a : Mode m) :
    penalty v (functions w.coord w.last a) ≤ contribution w.parameter v +
      ∑ i, penalty v (pair w.coord w.last i a) := by
  have hp := parameter_cost w v
  have hn (i) (_ : i ∈ (univ : Finset (Fin m))) := penalty_nonneg v (pair w.coord w.last i a)
  unfold penalty
  split
  · exact add_nonneg hp.1 (sum_nonneg hn)
  next h =>
    push Not at h
    obtain ⟨_|⟨i,j⟩,hj⟩ := h
    · exact (hp.2 hj).trans (le_add_of_nonneg_right (sum_nonneg hn))
    refine le_trans ?_ ((single_le_sum hn (mem_univ i)).trans (le_add_of_nonneg_left hp.1))
    have hh : ¬ ∀ j, v.abv (pair w.coord w.last i a j) = 1 := fun h => hj (h j)
    simp [penalty,hh]

lemma Clean.ordinary_sum (s : Clean w) (h : F.IsHomogeneous 3)
    (E : Loss F) (v : Place ℚ) :
    ∃ a : Mode m, Valid F w.coord w.last a ∧
      -contribution w.parameter v + (∑ i, baseline E w v i) +
        penalty v (functions w.coord w.last a) ≤
          ∑ i, log (v.abv (localJac F w.coord w.last i a)) := by
  choose k hk hl using s.ordinary_bound h E v
  refine ⟨some k,hk,?_⟩
  have hb : ∑ i, (baseline E w v i + penalty v (pair w.coord w.last i (some k))) ≤
      ∑ i, log (v.abv (localJac F w.coord w.last i (some k))) :=
    sum_le_sum fun i _ => hl i
  rw [sum_add_distrib] at hb
  linarith only [hb,function_cost w v (some k)]

end CubicSurfaces
