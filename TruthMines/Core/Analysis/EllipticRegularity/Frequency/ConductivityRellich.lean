/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev
public import TruthMines.Core.Topology.BrouwerDegree.PiolaDivergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Pointwise Green and Rellich identities for scalar conductivity

The fields and divergence are the actual Euclidean coordinate derivatives.
In particular the Rellich identity follows from symmetry of mixed
derivatives and the product rule, without an energy or frequency premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace TruthMines.Core.Analysis.EllipticRegularity.Frequency

open TruthMines.Core.Analysis.EllipticRegularity

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The existing Euclidean divergence from the Piola identity. -/
abbrev coordDiv := TruthMines.Core.Topology.BrouwerDegree.divergence (n:=n)

/-- Express the actual divergence in terms of the scalar coordinate derivatives. -/
theorem coordDiv_eq_sum_partial {F : E n → E n} {x : E n}
    (hF : DifferentiableAt ℝ F x) :
    coordDiv F x = ∑ i : Fin n, partialDeriv i (fun y => F y i) x := by
  unfold coordDiv TruthMines.Core.Topology.BrouwerDegree.divergence
  apply Finset.sum_congr rfl
  intro i _
  have h := ((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  unfold partialDeriv stdBasis
  change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜:=ℝ) i) ∘ F) x (EuclideanSpace.single i 1)
  rw [h]
  rfl

/-- Scalar conductivity divergence, div(a grad u). -/
def conductivityDiv (a u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n, partialDeriv i (fun y => a y * partialDeriv i u y) x

/-- Squared length of the coordinate gradient. -/
def gradSq (u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n, (partialDeriv i u x)^2

/-- The radial Euler derivative, x · grad u. -/
def radialDeriv (u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n, x i * partialDeriv i u x

/-- Green's vector field a u grad u. -/
def greenField (a u : E n → ℝ) (x : E n) : E n :=
  WithLp.toLp 2 (fun i : Fin n => u x * (a x * partialDeriv i u x))

/-- Rellich's vector field a |grad u|² x − 2 a (x · grad u) grad u. -/
def rellichField (a u : E n → ℝ) (x : E n) : E n :=
  WithLp.toLp 2 (fun i : Fin n =>
    (a x * gradSq u x) * x i - 2 * radialDeriv u x * (a x * partialDeriv i u x))

theorem partialDeriv_smooth {u : E n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (partialDeriv i u) := by
  exact (hu.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem partialDeriv_comm_of_smooth {u : E n → ℝ} (hu : ContDiff ℝ ∞ u)
    (i j : Fin n) (x : E n) :
    partialDeriv i (partialDeriv j u) x = partialDeriv j (partialDeriv i u) x := by
  have hcd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m:=∞) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x := hcd.differentiable (by simp) x
  have hsym : IsSymmSndFDerivAt ℝ u x := hu.contDiffAt.isSymmSndFDerivAt (by simp)
  unfold partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const (stdBasis j)), fderiv_clm_apply hd (differentiableAt_const (stdBasis i))]
  simpa [ContinuousLinearMap.flip_apply] using hsym (stdBasis i) (stdBasis j)

theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ}
    (i : Fin n) (x : E n) (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    partialDeriv i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, partialDeriv i (f j) x := by
  unfold partialDeriv
  rw [show (fun y => ∑ j ∈ s, f j y) = ∑ j ∈ s, f j by ext y; simp]
  rw [fderiv_sum hf]
  simp

theorem partialDeriv_coord (i j : Fin n) (x : E n) :
    partialDeriv i (fun y => y j) x = if i=j then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj (𝕜:=ℝ) j) x (stdBasis i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [stdBasis,PiLp.single_apply,eq_comm]

theorem partialDeriv_proj (i j : Fin n) (x : E n) :
    partialDeriv i (EuclideanSpace.proj (𝕜:=ℝ) j) x = if i=j then 1 else 0 :=
  partialDeriv_coord i j x

theorem gradSq_smooth {u : E n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (gradSq u) :=
  ContDiff.sum (fun i _ => (partialDeriv_smooth hu i).pow 2)

theorem radialDeriv_smooth {u : E n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (radialDeriv u) :=
  ContDiff.sum (fun i _ => (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.mul
    (partialDeriv_smooth hu i))

theorem partialDeriv_gradSq {u : E n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) (x : E n) :
    partialDeriv i (gradSq u) x = 2 * ∑ j : Fin n,
      partialDeriv j u x * partialDeriv i (partialDeriv j u) x := by
  unfold gradSq
  rw [partialDeriv_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [partialDeriv_sq ((partialDeriv_smooth hu j).differentiable (by simp) x)]
    ring
  · intro j hj
    exact ((partialDeriv_smooth hu j).pow 2).differentiable (by simp) x

theorem partialDeriv_radialDeriv {u : E n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) (x : E n) :
    partialDeriv i (radialDeriv u) x = partialDeriv i u x + ∑ j : Fin n,
      x j * partialDeriv i (partialDeriv j u) x := by
  unfold radialDeriv
  rw [partialDeriv_finset_sum]
  · trans ∑ j : Fin n, ((if i=j then 1 else 0) * partialDeriv j u x +
      x j * partialDeriv i (partialDeriv j u) x)
    · apply Finset.sum_congr rfl
      intro j hj
      change partialDeriv i (fun y => (EuclideanSpace.proj (𝕜:=ℝ) j) y * partialDeriv j u y) x = _
      rw [partialDeriv_mul (EuclideanSpace.proj (𝕜:=ℝ) j).differentiableAt
        ((partialDeriv_smooth hu j).differentiable (by simp) x),partialDeriv_proj]
      rfl
    · rw [Finset.sum_add_distrib]
      simp
  · intro j hj
    exact (EuclideanSpace.proj (𝕜:=ℝ) j).differentiableAt.mul
      ((partialDeriv_smooth hu j).differentiable (by simp) x)

theorem greenField_smooth {a u : E n → ℝ} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (greenField a u) := by
  unfold greenField
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp
  exact contDiff_pi.mpr fun i => hu.mul (ha.mul (partialDeriv_smooth hu i))

theorem rellichField_smooth {a u : E n → ℝ} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (rellichField a u) := by
  unfold rellichField
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp
  exact contDiff_pi.mpr fun i =>
    ((ha.mul (gradSq_smooth hu)).mul (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff).sub
      ((contDiff_const.mul (radialDeriv_smooth hu)).mul (ha.mul (partialDeriv_smooth hu i)))

/-- Exact pointwise Green identity. -/
theorem green_div {a u : E n → ℝ} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) (x : E n) :
    coordDiv (greenField a u) x = a x * gradSq u x + u x * conductivityDiv a u x := by
  rw [coordDiv_eq_sum_partial ((greenField_smooth ha hu).differentiable (by simp) x)]
  unfold greenField conductivityDiv gradSq
  trans ∑ i : Fin n, (partialDeriv i u x * (a x * partialDeriv i u x) +
    u x * partialDeriv i (fun y => a y * partialDeriv i u y) x)
  · apply Finset.sum_congr rfl
    intro i hi
    exact partialDeriv_mul (hu.differentiable (by simp) x)
      ((ha.mul (partialDeriv_smooth hu i)).differentiable (by simp) x)
  · rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- Exact Rellich identity in every finite Euclidean dimension, including
the coefficient derivative and the conductivity equation term. -/
theorem rellich_div {a u : E n → ℝ} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) (x : E n) :
    coordDiv (rellichField a u) x =
      ((n:ℝ)-2) * a x * gradSq u x + radialDeriv a x * gradSq u x -
        2 * radialDeriv u x * conductivityDiv a u x := by
  have hd (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) := hf.differentiable (by simp) x
  have hcross :
      (∑ i : Fin n, x i * (∑ j : Fin n, partialDeriv j u x *
        partialDeriv i (partialDeriv j u) x)) =
      ∑ i : Fin n, partialDeriv i u x * (∑ j : Fin n, x j *
        partialDeriv i (partialDeriv j u) x) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [partialDeriv_comm_of_smooth hu j i x]
    ring
  have hpoint (i : Fin n) :
      partialDeriv i (fun y => rellichField a u y i) x =
        (partialDeriv i a x * gradSq u x + a x * (2 * ∑ j : Fin n,
          partialDeriv j u x * partialDeriv i (partialDeriv j u) x)) * x i +
          a x * gradSq u x -
          (2 * (partialDeriv i u x + ∑ j : Fin n,
            x j * partialDeriv i (partialDeriv j u) x) * (a x * partialDeriv i u x) +
          2 * radialDeriv u x * partialDeriv i (fun y => a y * partialDeriv i u y) x) := by
    change partialDeriv i (fun y => a y * gradSq u y * (EuclideanSpace.proj (𝕜:=ℝ) i) y -
        (2*radialDeriv u y)*(a y*partialDeriv i u y)) x = _
    rw [partialDeriv_sub
      (hd _ ((ha.mul (gradSq_smooth hu)).mul (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff))
      (hd _ ((contDiff_const.mul (radialDeriv_smooth hu)).mul (ha.mul (partialDeriv_smooth hu i)))),
      partialDeriv_mul (hd _ (ha.mul (gradSq_smooth hu))) (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt,
      partialDeriv_mul (hd _ ha) (hd _ (gradSq_smooth hu)),
      partialDeriv_proj,ite_eq_left rfl, partialDeriv_gradSq hu,
      partialDeriv_mul (hd _ (contDiff_const.mul (radialDeriv_smooth hu)))
        (hd _ (ha.mul (partialDeriv_smooth hu i))),
      partialDeriv_smul (hd _ (radialDeriv_smooth hu)),partialDeriv_radialDeriv hu]
    rw [show (EuclideanSpace.proj (𝕜:=ℝ) i) x = x i by rfl]
    ring
  rw [coordDiv_eq_sum_partial ((rellichField_smooth ha hu).differentiable (by simp) x)]
  simp_rw [hpoint]
  -- Collect the two mixed sums using Hessian symmetry.
  have hsum : (∑ i : Fin n,
      ((partialDeriv i a x * gradSq u x + a x * (2 * ∑ j : Fin n,
        partialDeriv j u x * partialDeriv i (partialDeriv j u) x)) * x i +
      a x * gradSq u x -
      (2 * (partialDeriv i u x + ∑ j : Fin n,
        x j * partialDeriv i (partialDeriv j u) x) * (a x * partialDeriv i u x) +
      2 * radialDeriv u x * partialDeriv i (fun y => a y * partialDeriv i u y) x))) =
      gradSq u x * (∑ i : Fin n, x i * partialDeriv i a x) +
      (2*a x) * (∑ i : Fin n, x i * (∑ j : Fin n,
        partialDeriv j u x * partialDeriv i (partialDeriv j u) x)) +
      (n:ℝ)*a x*gradSq u x -
      (2*a x)*gradSq u x -
      (2*a x) * (∑ i : Fin n, partialDeriv i u x * (∑ j : Fin n,
        x j * partialDeriv i (partialDeriv j u) x)) -
      (2*radialDeriv u x)*conductivityDiv a u x := by
    trans ∑ i : Fin n, (gradSq u x * (x i*partialDeriv i a x) +
      (2*a x)*(x i * ∑ j : Fin n, partialDeriv j u x * partialDeriv i (partialDeriv j u) x) +
      a x*gradSq u x - (2*a x)*(partialDeriv i u x)^2 -
      (2*a x)*(partialDeriv i u x * ∑ j : Fin n, x j * partialDeriv i (partialDeriv j u) x) -
      (2*radialDeriv u x)*partialDeriv i (fun y => a y * partialDeriv i u y) x)
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold gradSq conductivityDiv
      ring
  rw [hsum,hcross]
  unfold radialDeriv
  ring

end TruthMines.Core.Analysis.EllipticRegularity.Frequency
end
