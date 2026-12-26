module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Algebra
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
public import TruthMines.Core.Geometry.Lorentzian.Basic

/-! # Differentiating the shape operator in a Jacobi basis -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ}
  {G B : ℝ → Matrix ι ι ℝ} {X Y : Matrix ι ι ℝ}

def EntryRate (G : ℝ → Matrix ι ι ℝ) (X : Matrix ι ι ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun z => G z i j) (X i j) t

namespace EntryRate

lemma det_diff (h : ∀ i j, DifferentiableAt ℝ (fun s => G s i j) t) :
    DifferentiableAt ℝ (fun s => (G s).det) t := by
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  exact DifferentiableAt.fun_finsetProd (fun i _ => h (σ i) i)

lemma inv_diff (h : EntryRate G X t) (hd : IsUnit (G t).det) (i j : ι) :
    DifferentiableAt ℝ (fun s => (G s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv,smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((det_diff (G := G) (fun i j => (h i j).differentiableAt)).inv hd.ne_zero).mul ?_
  apply det_diff (G := fun s => (G s).updateRow j (Pi.single i 1))
  intro a b
  by_cases he : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne he]
    exact (h a b).differentiableAt

omit [DecidableEq ι] in
lemma mul (h : EntryRate G X t) (hb : EntryRate B Y t) :
    EntryRate (fun s => G s * B s) (X * B t + G t * Y) t := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (h i k).mul (hb k j)

omit [DecidableEq ι] in
lemma trace (h : EntryRate G X t) :
    HasDerivAt (fun z => (G z).trace) X.trace t :=
  HasDerivAt.fun_sum (fun i _ => h i i)

omit [Fintype ι] [DecidableEq ι] in
lemma unique (h : EntryRate G X t) (h' : EntryRate B Y t) (he : G =ᶠ[𝓝 t] B) : X = Y := by
  ext i j
  apply (h i j).unique
  apply (h' i j).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  rw [hx]

/-- Differentiate the matrix equation G A = B. -/
lemma solve (h : EntryRate G X t) (hb : EntryRate B Y t) (hd : IsUnit (G t).det) :
    EntryRate (fun s => (G s)⁻¹ * B s) ((G t)⁻¹ * (Y - X * ((G t)⁻¹ * B t))) t := by
  let A := fun s => (G s)⁻¹ * B s
  let Z := Matrix.of fun i j => deriv (fun s => A s i j) t
  have ha : EntryRate A Z t := by
    intro i j
    apply DifferentiableAt.hasDerivAt
    simp only [A,Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ =>
      (h.inv_diff hd i k).mul (hb k j).differentiableAt
  have he : (fun s => G s * A s) =ᶠ[𝓝 t] B := by
    have hc := (det_diff (G := G) (fun i j => (h i j).differentiableAt)).continuousAt
    filter_upwards [hc.eventually_ne hd.ne_zero] with s hs
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hs)
  have hu := (h.mul ha).unique hb he
  have hz : G t * Z = Y - X * A t := eq_sub_of_add_eq' hu
  change EntryRate A ((G t)⁻¹ * (Y - X * A t)) t
  rwa [← hz,Matrix.nonsing_inv_mul_cancel_left _ _ hd]


lemma mass (h : EntryRate G X t) (hd : IsUnit (G t).det) :
    HasDerivAt (fun z => Real.sqrt |(G z).det|)
      ((2:ℝ)⁻¹ * Real.sqrt |(G t).det| * ((G t)⁻¹ * X).trace) t := by
  let D := fun i j => ContinuousLinearMap.toSpanSingleton ℝ (X i j)
  have ha := ManifoldDivergence.hasFDerivWithinAt_sqrt_abs_det
    (G := G) (G' := D) (s := univ) (fun i j => (h i j).hasFDerivAt.hasFDerivWithinAt) hd
  have hb := (hasFDerivWithinAt_univ.mp ha).hasDerivAt
  simpa only [D,_root_.smul_apply,smul_eq_mul,
    _root_.sum_apply,ContinuousLinearMap.toSpanSingleton_apply,
    one_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply] using hb

end EntryRate

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
