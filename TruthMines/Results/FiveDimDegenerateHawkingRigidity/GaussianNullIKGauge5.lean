/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKVacuumCurvatureWave5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveGauge5

@[expose] public noncomputable section

open Filter Finset Set Function Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace IKFive

/-- Gaussian-null radial duality at the component level. -/
lemma gaussianNull_radial_row5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hGauge : ∀ x∈S.collarDomain5,∀ V : Vec5,bilinForm5 (g x) (S.radialDir5 x) V=V 0)
    {x : Vec5} (hx : x∈S.collarDomain5) (j : Fin 5) :
    (∑ μ : Fin 5,g x j μ*S.radialDir5 x μ)=basisVec5 0 j := by
  have h := hGauge x hx (basisVec5 j)
  have hsym := (hg.lorentzian x hx).isSymm
  rw [bilinForm5_symm hsym] at h
  unfold bilinForm5 at h
  have he : (∑ μ : Fin 5,∑ ν : Fin 5,g x μ ν*basisVec5 j μ*S.radialDir5 x ν)=
      ∑ ν : Fin 5,g x j ν*S.radialDir5 x ν := by
    rw [Finset.sum_comm]
    simp [basisVec5,EuclideanSpace.single]
  rw [he] at h
  simpa [basisVec5,EuclideanSpace.single,eq_comm] using h

/-- A true Gaussian-null transverse vector equals the inverse metric
column of the time covector. -/
lemma gaussianNull_radial_inverse5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hGauge : ∀ x∈S.collarDomain5,∀ V : Vec5,bilinForm5 (g x) (S.radialDir5 x) V=V 0)
    {x : Vec5} (hx : x∈S.collarDomain5) (i : Fin 5) :
    S.radialDir5 x i=(g x)⁻¹ i 0 := by
  rw [raise_lower (hg.lorentzian x hx).det_neg.ne (fun k=>S.radialDir5 x k) i]
  simp_rw [gaussianNull_radial_row5 hg hGauge hx]
  simp [basisVec5,EuclideanSpace.single]

/-- Affine null geodesicity of the actual transverse field follows
from the metric inverse derivative and its vanishing time component:
no geodesic equation is added to the frozen specification. -/
theorem gaussianNull_radial_geodesic5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hGauge : ∀ x∈S.collarDomain5,∀ V : Vec5,bilinForm5 (g x) (S.radialDir5 x) V=V 0)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    covDerivVec5 g S.radialDir5 S.radialDir5 x=0 := by
  let L := S.radialDir5
  have hsym : ∀ z∈S.collarDomain5,(g z).IsSymm := fun z hz=>(hg.lorentzian z hz).isSymm
  have hdet : ∀ z∈S.collarDomain5,(g z).det≠0 := fun z hz=>(hg.lorentzian z hz).det_neg.ne
  have hInvSym : (g x)⁻¹.IsSymm := (hsym x hx).inv
  have hder (a i : Fin 5) :
      pderiv5 a (fun z=>L z i) x=
        -(∑ k : Fin 5,christoffel5 g x i a k*(g x)⁻¹ k 0)-
        (∑ k : Fin 5,christoffel5 g x 0 a k*(g x)⁻¹ i k) := by
    have hev : (fun z=>L z i)=ᶠ[nhds x] fun z=>(g z)⁻¹ i 0 := by
      filter_upwards [S.isOpen_collarDomain5.mem_nhds hx] with z hz
      exact gaussianNull_radial_inverse5 hg hGauge hz i
    rw [pderiv5_congr_nhds hev, pderiv5_inv_metric5_eq S.isOpen_collarDomain5 hg.smooth hsym hdet hx a i 0]
  have hzero (a : Fin 5) : pderiv5 a (fun z=>L z 0) x=0 := pderiv5_const a 0 x
  have hΓ (a : Fin 5) :
      (∑ k : Fin 5,christoffel5 g x 0 a k*L x k)=0 := by
    have he := hder a 0
    rw [hzero] at he
    have he' : ∀ k : Fin 5,(g x)⁻¹ 0 k=(g x)⁻¹ k 0 := fun k=>congr_fun (congr_fun hInvSym k) 0
    simp_rw [he',←gaussianNull_radial_inverse5 hg hGauge hx] at he
    linarith
  have hcov (a i : Fin 5) :
      covDerivVec10_5 g L x a i= -∑ k : Fin 5,christoffel5 g x 0 a k*(g x)⁻¹ i k := by
    unfold covDerivVec10_5 Coordinate.covariant
    rw [hder]
    simp_rw [←gaussianNull_radial_inverse5 hg hGauge hx]
    ring
  ext i
  change (∑ a : Fin 5,L x a*covDerivVec10_5 g L x a i)=0
  simp_rw [hcov]
  have he :
      (∑ a : Fin 5,L x a*(-∑ k : Fin 5,christoffel5 g x 0 a k*(g x)⁻¹ i k))=
        -∑ k : Fin 5,(g x)⁻¹ i k*(∑ a : Fin 5,christoffel5 g x 0 k a*L x a) := by
    have hsymΓ (a k : Fin 5) : christoffel5 g x 0 a k=christoffel5 g x 0 k a :=
      christoffel5_symm S.isOpen_collarDomain5 hsym hx 0 a k
    have hh : (∑ a : Fin 5,L x a*(-∑ k : Fin 5,christoffel5 g x 0 a k*(g x)⁻¹ i k))=
        -∑ k : Fin 5,(g x)⁻¹ i k*(∑ a : Fin 5,christoffel5 g x 0 a k*L x a) := by
      simp only [Fin.sum_univ_five]
      ring
    rw [hh]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hsymΓ a k]
  rw [he]
  simp_rw [hΓ,mul_zero]
  simp

end IKFive
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
