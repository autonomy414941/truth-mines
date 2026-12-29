module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Ring

/-!
# Levi-Civita calculus in finite coordinates

Work with an explicit family of coordinate vectors. This accommodates the product and
Euclidean norms on coordinate charts, without changing the metric or transporting
its derivatives. The metric may have arbitrary signature.
-/

@[expose] public noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.Coordinate

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
  {U : Set E} {g : E → Matrix ι ι ℝ}

/-- Smoothness of the determinant from the component functions. -/
theorem smooth_det (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (g x).det) U := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hg (σ i) i)

/-- The cofactor formula only needs componentwise smoothness and nonvanishing
of the determinant on the set in question. -/
theorem smooth_inv (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U)
    (hdet : ∀ x ∈ U, (g x).det ≠ 0) (a b : ι) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ a b) U := by
  have hadj : ContDiffOn ℝ ∞ (fun x => (g x).adjugate a b) U := by
    simp only [Matrix.adjugate_apply]
    refine smooth_det (g := fun x => (g x).updateRow b (Pi.single a 1)) fun i j => ?_
    by_cases h : i = b
    · subst i
      simpa using (contDiffOn_const (s := U) (𝕜 := ℝ) (n := ∞)
        (c := (Pi.single a (1 : ℝ) : ι → ℝ) j))
    · simpa [h] using hg i j
  refine (hadj.div (smooth_det hg) hdet).congr fun x _ => ?_
  simp [Matrix.inv_def, Ring.inverse_eq_inv', div_eq_inv_mul]

variable (e : ι → E)

/-- Differentiate a scalar component in a fixed coordinate direction. -/
def partialAlong (i : ι) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x (e i)

theorem smooth_christoffel (ho : IsOpen U)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U)
    (hdet : ∀ x ∈ U, (g x).det ≠ 0) (a i j : ι) :
    ContDiffOn ℝ ∞ (fun x => christoffel (partialAlong e) g x a i j) U := by
  have hp (k i j : ι) : ContDiffOn ℝ ∞ (partialAlong e k (fun x => g x i j)) U :=
    ((hg i j).fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
  exact contDiffOn_const.mul (ContDiffOn.sum fun k _ =>
    (smooth_inv hg hdet a k).mul (((hp i j k).add (hp j i k)).sub (hp k i j)))

omit [Fintype ι] [DecidableEq ι] in
theorem partial_comm (ho : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {x : E} (hx : x ∈ U) (a b : ι) :
    partialAlong e a (partialAlong e b f) x = partialAlong e b (partialAlong e a f) x := by
  have h := hf.contDiffAt (ho.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hp (i j : ι) : partialAlong e i (partialAlong e j f) x =
      fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hd.hasFDerivAt
    exact congr_arg (fun L => L (e i)) hcomp.fderiv
  rw [hp, hp]
  exact h.isSymmSndFDerivAt (by simp) (e a) (e b)

omit [Fintype ι] [DecidableEq ι] in
theorem partial_symm (ho : IsOpen U) (hs : ∀ x ∈ U, (g x).IsSymm)
    {x : E} (hx : x ∈ U) (k i j : ι) :
    partialAlong e k (fun z => g z i j) x = partialAlong e k (fun z => g z j i) x := by
  have he : (fun z => g z i j) =ᶠ[𝓝 x] fun z => g z j i := by
    filter_upwards [ho.mem_nhds hx] with z hz
    exact congr_fun (congr_fun (hs z hz) j) i
  exact congr_arg (fun L => L (e k)) (he.fderiv_eq (𝕜 := ℝ))

theorem christoffel_symm (ho : IsOpen U) (hs : ∀ x ∈ U, (g x).IsSymm)
    {x : E} (hx : x ∈ U) (a i j : ι) :
    christoffel (partialAlong e) g x a i j = christoffel (partialAlong e) g x a j i := by
  unfold christoffel
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [partial_symm e ho hs hx k i j, add_comm]

/-- The metric derivative is the sum of two lowered connection coefficients. -/
theorem metric_compatible (ho : IsOpen U) (hs : ∀ x ∈ U, (g x).IsSymm)
    {x : E} (hx : x ∈ U) (hn : (g x).det ≠ 0) (i j k : ι) :
    partialAlong e i (fun z => g z j k) x =
      (∑ l, g x k l * christoffel (partialAlong e) g x l i j) +
      (∑ l, g x j l * christoffel (partialAlong e) g x l i k) := by
  rw [lower_christoffel _ hn, lower_christoffel _ hn, partial_symm e ho hs hx i k j]
  ring

end TruthMines.Core.Geometry.Lorentzian.Coordinate
