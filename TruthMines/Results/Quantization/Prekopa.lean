module

public import TruthMines.Results.Quantization.Marginal

/-!
# Tensorization and Gaussian Prékopa–Leindler in a real Hilbert space
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

private abbrev grid (n : ℕ) := Measure.pi (fun _ : Fin n => normal)

private def join {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) r x

variable {n : ℕ}

private theorem cont_join : Continuous (fun z : ℝ × (Fin n → ℝ) => join z.1 z.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp [join]; fun_prop
  | succ i => simp [join]; fun_prop

private theorem join_weight {f : (Fin (n+1) → ℝ) → ℝ} (hf : UnitWeight f) (r : ℝ) :
    UnitWeight (fun x => f (join r x)) :=
  hf.comp (cont_join.comp (continuous_const.prodMk continuous_id))

private theorem first_weight {f : (Fin (n+1) → ℝ) → ℝ} (hf : UnitWeight f) :
    UnitWeight (fun r => ∫ x, f (join r x) ∂grid n) :=
  UnitWeight.marginal _ (join_weight hf) fun _ =>
    hf.cont.comp (cont_join.comp (continuous_id.prodMk continuous_const))

set_option backward.isDefEq.respectTransparency false in
private theorem integrate_join {f : (Fin (n+1) → ℝ) → ℝ} (hf : UnitWeight f) :
    (∫ x, f x ∂grid (n+1)) = ∫ r, ∫ x, f (join r x) ∂grid n ∂normal := by
  rw [← integral_prod (fun z : ℝ × (Fin n → ℝ) => f (join z.1 z.2)) (hf.comp cont_join).integ]
  rw [← ((measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ)
    (fun _ => normal) 0).symm).integral_comp']
  simp [join, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private theorem join_combo (a b r s : ℝ) (x y : Fin n → ℝ) :
    a • join r x + b • join s y = join (a*r+b*s) (a • x + b • y) := by
  ext i
  cases i using Fin.cases <;> simp [join]

private theorem grid_marginal {P : Prop} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) {f g h : (Fin n → ℝ) → ℝ}
    (hf : UnitWeight f) (hg : UnitWeight g) (hh : UnitWeight h)
    (hl : ∀ x y, Bound P (a * log (f x) + b * log (g y))
      (log (h (a • x + b • y)) + (c + a*b/2 * ∑ i, (x i - y i)^2))) :
    Bound P (a * log (∫ x, f x ∂grid n) + b * log (∫ y, g y ∂grid n))
      (log (∫ z, h z ∂grid n) + c) := by
  induction n generalizing c with
  | zero =>
    have he (p : (Fin 0 → ℝ) → ℝ) : (∫ x, p x ∂grid 0) = p 0 :=
      integral_eq_const (ae_of_all _ fun x => congrArg p (Subsingleton.elim _ _))
    rw [he, he, he]
    simpa using hl 0 0
  | succ n ih =>
    rw [integrate_join hf, integrate_join hg, integrate_join hh]
    apply normal_marginal ha hb hab (first_weight hf) (first_weight hg) (first_weight hh)
    intro r s
    apply ih (join_weight hf r) (join_weight hg s) (join_weight hh (a*r+b*s))
    intro x y
    have H := hl (join r x) (join s y)
    rw [join_combo, Fin.sum_univ_succ] at H
    simpa only [join, Fin.cons_zero, Fin.cons_succ, mul_add, add_assoc] using H

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_marginal {P : Prop} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) {f g h : E → ℝ}
    (hf : UnitWeight f) (hg : UnitWeight g) (hh : UnitWeight h)
    (hl : ∀ x y, Bound P (a * log (f x) + b * log (g y))
      (log (h (a • x + b • y)) + a*b/2 * ‖x-y‖^2)) :
    Bound P (a * log (∫ x, f x ∂stdGaussian E) + b * log (∫ y, g y ∂stdGaussian E))
      (log (∫ z, h z ∂stdGaussian E)) := by
  let d := Module.finrank ℝ E
  let B := stdOrthonormalBasis ℝ E
  let T : (Fin d → ℝ) → E := fun x => ∑ i, x i • B i
  have hc : Continuous T := by unfold T; fun_prop
  have hi {p : E → ℝ} (hp : UnitWeight p) :
      (∫ x, p x ∂stdGaussian E) = ∫ u, p (T u) ∂grid d := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis B]
    exact integral_map hc.aemeasurable hp.cont.aestronglyMeasurable
  have hn (x : Fin d → ℝ) : ‖T x‖^2 = ∑ i, x i^2 := by
    have he := B.equiv_apply_euclideanSpace (WithLp.toLp 2 x)
    change _ = T x at he
    rw [← he, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  rw [hi hf, hi hg, hi hh, ← add_zero (log (∫ u, h (T u) ∂grid d))]
  apply grid_marginal ha hb hab (hf.comp hc) (hg.comp hc) (hh.comp hc)
  intro x y
  have H := hl (T x) (T y)
  have he : T x - T y = T (x-y) := by simp [T, Finset.sum_sub_distrib, sub_smul]
  have hs : a • T x + b • T y = T (a • x + b • y) := by
    simp [T, Finset.smul_sum, Finset.sum_add_distrib, add_smul, smul_smul]
  rw [he, hn, hs] at H
  simpa only [zero_add, Pi.sub_apply] using H

end TruthMines.Results.Quantization
