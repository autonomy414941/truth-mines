/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKVacuumCurvatureWave5
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Algebra

@[expose] public noncomputable section

open Finset Filter Function Matrix Set
open scoped BigOperators ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

def nativeMetricDensity5 (g : Sym2Field5) (x : Vec5) : ℝ := Real.sqrt |(g x).det|

lemma nativeMetricDensity_pos5 {g : Sym2Field5} {x : Vec5} (hd : (g x).det≠0) :
    0<nativeMetricDensity5 g x := Real.sqrt_pos.mpr (abs_pos.mpr hd)

lemma christoffel_trace5 {U : Set Vec5} (hu : IsOpen U) {g : Sym2Field5}
    (hs : ∀ z∈U,(g z).IsSymm) {x : Vec5} (hx : x∈U) (a : Fin 5) :
    (∑ k : Fin 5,christoffel5 g x k a k)=
      (1/2:ℝ)*∑ k : Fin 5,∑ l : Fin 5,(g x)⁻¹ k l*pderiv5 a (fun z=>g z l k) x := by
  have hSymm := (hs x hx).inv
  have hInv (i j : Fin 5) : (g x)⁻¹ i j=(g x)⁻¹ j i := by
    exact (congr_fun (congr_fun hSymm j) i)
  unfold christoffel5 Coordinate.christoffel
  rw [←Finset.mul_sum]
  congr 1
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have he : (∑ k : Fin 5,∑ l : Fin 5,(g x)⁻¹ k l*pderiv5 k (fun z=>g z a l) x)=
      ∑ k : Fin 5,∑ l : Fin 5,(g x)⁻¹ k l*pderiv5 l (fun z=>g z a k) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun k _=>by rw [hInv l k]
  rw [he]
  simp_rw [IKFive.pderiv5_metric_symm hu hs hx a]
  ring

/-- The exact native density derivative: no orientation or gauge
assumption is used beyond nonsingularity of the actual metric. -/
lemma nativeMetricDensity_partial5 {U : Set Vec5} (hu : IsOpen U) {g : Sym2Field5}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U)
    (hs : ∀ z∈U,(g z).IsSymm) (hd : ∀ z∈U,(g z).det≠0)
    {x : Vec5} (hx : x∈U) (a : Fin 5) :
    pderiv5 a (nativeMetricDensity5 g) x=
      nativeMetricDensity5 g x*(∑ k,christoffel5 g x k a k) := by
  have hG (i j : Fin 5) := ((hg i j).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hder := ManifoldDivergence.hasFDerivWithinAt_sqrt_abs_det (s:=Set.univ)
    (fun i j=>(hG i j).hasFDerivAt.hasFDerivWithinAt) (isUnit_iff_ne_zero.mpr (hd x hx))
  have he := (hasFDerivWithinAt_univ.mp hder).fderiv
  unfold pderiv5 Coordinate.partialAlong nativeMetricDensity5
  rw [he]
  simp only [_root_.smul_apply,_root_.sum_apply,smul_eq_mul]
  rw [christoffel_trace5 hu hs hx a]
  unfold pderiv5 Coordinate.partialAlong
  ring

/-- Scalar d'Alembertian in the actual coordinate metric. -/
def nativeScalarWave5 (g : Sym2Field5) (f : Vec5→ℝ) (x : Vec5) : ℝ :=
  ∑ i : Fin 5,∑ j : Fin 5,(g x)⁻¹ i j*
    (pderiv5 i (pderiv5 j f) x-(∑ k : Fin 5,christoffel5 g x k i j*pderiv5 k f x))

def nativeScalarFlux5 (g : Sym2Field5) (f : Vec5→ℝ) (x : Vec5) (i : Fin 5) : ℝ :=
  nativeMetricDensity5 g x*(∑ j : Fin 5,(g x)⁻¹ i j*pderiv5 j f x)

lemma nativeMetricDensity_smooth5 {U : Set Vec5} {g : Sym2Field5}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U)
    (hd : ∀ z∈U,(g z).det≠0) :
    ContDiffOn ℝ ∞ (nativeMetricDensity5 g) U := by
  unfold nativeMetricDensity5
  exact (Coordinate.smooth_det hg |>.abs fun z hz=>hd z hz).sqrt fun z hz=>abs_ne_zero.mpr (hd z hz)

lemma nativeScalarFlux_partial5 {U : Set Vec5} (hu : IsOpen U) {g : Sym2Field5} {f : Vec5→ℝ}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : ∀ z∈U,(g z).IsSymm) (hd : ∀ z∈U,(g z).det≠0)
    {x : Vec5} (hx : x∈U) (i : Fin 5) :
    pderiv5 i (fun z=>nativeScalarFlux5 g f z i) x=
      nativeMetricDensity5 g x*(
        (∑ k,christoffel5 g x k i k)*(∑ j,(g x)⁻¹ i j*pderiv5 j f x)+
        ∑ j,(pderiv5 i (fun z=>(g z)⁻¹ i j) x*pderiv5 j f x+
          (g x)⁻¹ i j*pderiv5 i (pderiv5 j f) x)) := by
  have hμ := ((nativeMetricDensity_smooth5 hg hd).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hInv (j : Fin 5) := ((Coordinate.smooth_inv hg hd i j).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hdf (j : Fin 5) := ((contDiffOn_pderiv5_of_isOpen hu hf j).contDiffAt
    (hu.mem_nhds hx)).differentiableAt (by simp)
  have hsum : DifferentiableAt ℝ (fun z=>∑ j : Fin 5,(g z)⁻¹ i j*pderiv5 j f z) x :=
    DifferentiableAt.fun_sum fun j _=>(hInv j).fun_mul (hdf j)
  unfold nativeScalarFlux5
  rw [pderiv5_mul hμ hsum,nativeMetricDensity_partial5 hu hg hs hd hx i,
    pderiv5_sum Finset.univ (fun j _=>(hInv j).fun_mul (hdf j))]
  simp_rw [pderiv5_mul (hInv _) (hdf _)]
  ring

/-- Exact divergence expression for the native scalar wave, derived
from determinant differentiation and actual Levi-Civita metric
compatibility. -/
theorem nativeScalarWave_divergence5
    {U : Set Vec5} (hu : IsOpen U) {g : Sym2Field5} {f : Vec5→ℝ}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : ∀ z∈U,(g z).IsSymm) (hd : ∀ z∈U,(g z).det≠0)
    {x : Vec5} (hx : x∈U) :
    nativeMetricDensity5 g x*nativeScalarWave5 g f x=
      ∑ i : Fin 5,pderiv5 i (fun z=>nativeScalarFlux5 g f z i) x := by
  simp_rw [nativeScalarFlux_partial5 hu hg hf hs hd hx]
  rw [←Finset.mul_sum]
  unfold nativeScalarWave5
  congr 1
  simp only [IKFive.pderiv5_inv_metric5_eq hu hg hs hd hx,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,neg_mul,Finset.sum_neg_distrib]
  have h₁ :
      (∑ i : Fin 5,∑ j : Fin 5,∑ k : Fin 5,christoffel5 g x k i k*((g x)⁻¹ i j*pderiv5 j f x))=
      ∑ i : Fin 5,∑ j : Fin 5,∑ k : Fin 5,christoffel5 g x i i k*(g x)⁻¹ k j*pderiv5 j f x := by
    calc
      _ = (∑ i : Fin 5,∑ k : Fin 5,∑ j : Fin 5,christoffel5 g x k i k*((g x)⁻¹ i j*pderiv5 j f x)) :=
        Finset.sum_congr rfl fun i _=>Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _=>?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>by
          rw [IKFive.christoffel5_symm hu hs hx i k i]; ring
  have h₂ :
      (∑ i : Fin 5,∑ j : Fin 5,∑ k : Fin 5,christoffel5 g x j i k*(g x)⁻¹ i k*pderiv5 j f x)=
      ∑ i : Fin 5,∑ k : Fin 5,∑ j : Fin 5,(g x)⁻¹ i k*(christoffel5 g x j i k*pderiv5 j f x) := by
    refine Finset.sum_congr rfl fun i _=>?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun j _=>by ring
  rw [h₁,←h₂]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
