import TruthMines.SquarefreeBoxes.Global
import TruthMines.CubicSurfaces.Forms

/-! # Uniform local bounds for polynomials on the unit polydisc -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
open scoped Classical
noncomputable section
namespace CubicSurfaces

abbrev RatForm := MvPolynomial (Fin 4) ℚ

def UnitBox (v : Place ℚ) (u : Vec ℚ) := ∀ j, v.abv (u j) ≤ 1

lemma abv_sum (v : Place ℚ) {x y : ℚ} {a : ℝ} (hx : v.abv x ≤ exp a)
    (hy : v.abv y ≤ exp a) : v.abv (x+y) ≤ exp (arch v (log 2) + a) := by
  cases v with
  | inf w =>
    rw [arch_eq (by simp [Place.IsInf]),exp_add,exp_log (by norm_num),two_mul]
    exact (AbsoluteValue.add_le _ _ _).trans (add_le_add hx hy)
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf]),zero_add]
    exact (FinPlace.isNonarchimedean w x y).trans (max_le hx hy)

lemma local_poly (P : RatForm) :
    ∃ C : Place ℚ → ℝ, Light C ∧ ∀ (v : Place ℚ) (u : Vec ℚ), UnitBox v u →
      v.abv (eval u P) ≤ exp (C v) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_,light_log (P := Place ℚ) a,fun v u _ => ?_⟩
    rw [eval_C,abv_place]
    exact le_exp_log _
  | add p q hp hq =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,hB,hq⟩ := hq
    refine ⟨_,(light_arch (log 2)).add (hA.max hB),fun v u hu => ?_⟩
    rw [map_add]
    exact abv_sum v ((hp v u hu).trans (exp_le_exp.mpr (le_max_left _ _)))
      ((hq v u hu).trans (exp_le_exp.mpr (le_max_right _ _)))
  | mul_X p i hp =>
    obtain ⟨A,hA,hp⟩ := hp
    refine ⟨A,hA,fun v u hu => ?_⟩
    rw [map_mul,eval_X,map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu i)).trans (hp v u hu)

lemma ideal_bound (g : Fin 4 → RatForm) {P : RatForm} (h : P ∈ Ideal.span (Set.range g)) :
    ∃ C : Place ℚ → ℝ, Light C ∧
      ∀ (v : Place ℚ) (u : Vec ℚ), UnitBox v u → ∀ A : ℝ,
      (∀ j, v.abv (eval u (g j)) ≤ exp A) → v.abv (eval u P) ≤ exp (C v + A) := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j,rfl⟩ := hp
    exact ⟨_,light_zero,fun _ _ _ _ hj => by simpa using hj j⟩
  | zero =>
    exact ⟨_,light_zero,fun _ _ _ _ _ => by simp [exp_nonneg]⟩
  | add p q _ _ hp hq =>
    obtain ⟨C,hC,hp⟩ := hp
    obtain ⟨D,hD,hq⟩ := hq
    refine ⟨_,(light_arch (log 2)).add (hC.max hD),fun v u hu A hj => ?_⟩
    rw [map_add,add_assoc]
    exact abv_sum v ((hp v u hu A hj).trans (exp_le_exp.mpr (add_le_add_left
      (le_max_left _ _) _))) ((hq v u hu A hj).trans (exp_le_exp.mpr
        (add_le_add_left (le_max_right _ _) _)))
  | smul p q _ hq =>
    obtain ⟨C,hC,hp⟩ := local_poly p
    obtain ⟨D,hD,hq⟩ := hq
    refine ⟨_,hC.add hD,fun v u hu A hj => ?_⟩
    rw [smul_eq_mul,map_mul,map_mul,add_assoc,exp_add]
    exact mul_le_mul (hp v u hu) (hq v u hu A hj) (v.abv.nonneg _) (exp_pos _).le

end CubicSurfaces
