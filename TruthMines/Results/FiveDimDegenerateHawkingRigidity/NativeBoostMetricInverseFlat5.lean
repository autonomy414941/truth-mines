/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostMetricTimeFlat5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

def matrixPderiv5 (a : Fin 5) (M : Vec5→Matrix (Fin 5) (Fin 5) ℝ) (x : Vec5) :
    Matrix (Fin 5) (Fin 5) ℝ := fun i j=>pderiv5 a (fun z=>M z i j) x

lemma matrixPderiv_mul5 {U : Set Vec5} (hu : IsOpen U)
    {M N : Vec5→Matrix (Fin 5) (Fin 5) ℝ}
    (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) U)
    (hN : ∀ i j,ContDiffOn ℝ ∞ (fun z=>N z i j) U)
    {x : Vec5} (hx : x∈U) (a : Fin 5) :
    matrixPderiv5 a (fun z=>M z*N z) x=
      matrixPderiv5 a M x*N x+M x*matrixPderiv5 a N x := by
  ext i j
  have hdM (k l : Fin 5) := ((hM k l).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hdN (k l : Fin 5) := ((hN k l).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  change pderiv5 a (fun z=>∑ s,M z i s*N z s j) x=
    (∑ s,pderiv5 a (fun z=>M z i s) x*N x s j)+(∑ s,M x i s*pderiv5 a (fun z=>N z s j) x)
  rw [pderiv5_sum Finset.univ (fun s _=>(hdM i s).fun_mul (hdN s j))]
  simp_rw [pderiv5_mul (hdM i _) (hdN _ j),Finset.sum_add_distrib]

lemma matrixPderiv_inv5 {U : Set Vec5} (hu : IsOpen U)
    {M : Vec5→Matrix (Fin 5) (Fin 5) ℝ}
    (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) U)
    (hd : ∀ z∈U,(M z).det≠0) {x : Vec5} (hx : x∈U) (a : Fin 5) :
    matrixPderiv5 a (fun z=>(M z)⁻¹) x= -((M x)⁻¹*matrixPderiv5 a M x*(M x)⁻¹) := by
  have hN := Coordinate.smooth_inv hM hd
  have hdProd := matrixPderiv_mul5 hu hM hN hx a
  have hz : matrixPderiv5 a (fun z=>M z*(M z)⁻¹) x=0 := by
    ext i j
    have hev : (fun z=>(M z*(M z)⁻¹) i j)=ᶠ[𝓝 x] fun _=>((1:Matrix (Fin 5) (Fin 5) ℝ) i j) := by
      filter_upwards [hu.mem_nhds hx] with z hz
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd z hz))]
    change pderiv5 a (fun z=>(M z*(M z)⁻¹) i j) x=0
    rw [pderiv5_congr_nhds hev a,pderiv5_const]
  rw [hz] at hdProd
  have h := congrArg (fun z=>(M x)⁻¹*z) hdProd
  rw [Matrix.mul_zero,Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd x hx)),Matrix.one_mul] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

lemma NativeTimeJetFlat5.matrix_inv
    {S : CompactT2HorizonShell3} {M : Vec5→Matrix (Fin 5) (Fin 5) ℝ}
    (hM : ∀ i j,NativeTimeJetFlat5 S (fun z=>M z i j))
    (hd : ∀ z∈S.collarDomain5,(M z).det≠0) (i j : Fin 5) :
    NativeTimeJetFlat5 S (fun z=>(M z)⁻¹ i j) := by
  have hs (i j : Fin 5) := (hM i j).smooth
  have hI := Coordinate.smooth_inv hs hd
  refine ⟨hI i j,?_⟩
  have hFlat : AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun z=>∑ a : Fin 5,∑ b : Fin 5,-1*((M z)⁻¹ i b*pderiv5 0 (fun w=>M w b a) z)*(M z)⁻¹ a j) :=
    AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ fun a _=>
      AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ fun b _=>
        ((AmbientFlat5.mul_left S.isOpen_collarDomain5 (fun _ h=>h.1) (hI i b) (hM b a).flat).mul_left
          S.isOpen_collarDomain5 (fun _ h=>h.1) (contDiffOn_const (c:=(-1:ℝ)))).mul_right
            S.isOpen_collarDomain5 (fun _ h=>h.1) (hI a j)
  apply hFlat.congr_on S.isOpen_collarDomain5 (fun _ h=>h.1)
  intro z hz
  have h:=congrFun (congrFun (matrixPderiv_inv5 S.isOpen_collarDomain5 hs hd hz 0) i) j
  change pderiv5 0 (fun z=>(M z)⁻¹ i j) z=-(∑ a : Fin 5,(∑ b : Fin 5,(M z)⁻¹ i b*pderiv5 0 (fun w=>M w b a) z)*(M z)⁻¹ a j) at h
  rw [h]
  simp_rw [Finset.sum_mul,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring

/-- Full time-flatness of every component of the actual smooth
inverse boost metric, as required for the singular angular
transport coefficient. -/
theorem nativeBoostMetricExtension_inverse_timeFlat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (i j : Fin 5) :
    NativeTimeJetFlat5 S (fun x=>(nativeBoostMetricExtension5 S g A B x)⁻¹ i j) := by
  apply NativeTimeJetFlat5.matrix_inv (nativeBoostMetricExtension_timeFlat5 D hAs hBs hA hB)
  intro z hz
  rw [nativeBoostMetricExtension_det5 D hAs hBs hA hB hz]
  exact mul_ne_zero (pow_ne_zero _ (collingFactor5_pos S g z).ne') (D.vacuum.lorentzian z hz).det_neg.ne

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
