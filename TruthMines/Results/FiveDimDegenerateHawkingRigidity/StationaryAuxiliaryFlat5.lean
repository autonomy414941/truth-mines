/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.FlatRadialTransport5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryDeformationJets5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- The actual IK auxiliary tensor is flat to all orders as a
consequence of its radial transport equation and the genuine
deformation jets, rather than by assuming its flatness. -/
theorem stationaryAuxiliary_ambient_flat
    {S : CompactT2HorizonShell3} {g A : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (Ω₁ Ω₂ : ℝ)
    (hπ : ∀ i j,AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun x=>lieDerivMetric5 (torusLinGen5 Ω₁ Ω₂) g x i j))
    (hA : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>A x i j) S.collarDomain5)
    (hzero : ∀ x∈S.horizonSet5,A x=0)
    (hODE : ∀ x∈S.collarDomain5,∀ i j : Fin 5,
      (∑ μ : Fin 5,S.radialDir5 x μ*IKFive.covDerivSym2_5 g A x μ i j)=
        ikAuxSource5 g (torusLinGen5 Ω₁ Ω₂) S.radialDir5 x i j) :
    ∀ i j,AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun x=>A x i j) := by
  let U := S.collarDomain5
  let H := S.horizonSet5
  let Z := torusLinGen5 Ω₁ Ω₂
  let L := S.radialDir5
  let C := ikAuxConnectionAlong5 g L
  let F := ikAuxSource5 g Z L
  have hU : IsOpen U := S.isOpen_collarDomain5
  have hHU : H⊆U := fun _ h=>h.1
  let As := fun (ij : Fin 5×Fin 5) x=>A x ij.1 ij.2
  let Bs := fun (ij kl : Fin 5×Fin 5) x=>
    (if kl.2=ij.2 then C x kl.1 ij.1 else 0)+(if kl.1=ij.1 then C x kl.2 ij.2 else 0)
  let Gs := fun (ij : Fin 5×Fin 5) x=>F x ij.1 ij.2
  have hL := radialDir5_smooth S
  have hChr := IKFive.contDiffOn_christoffel5 hU hg.smooth (fun x hx=>(hg.lorentzian x hx).det_neg.ne)
  have hC (k i : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>C x k i) U :=
    ContDiffOn.sum fun μ _=>(IKFive.smoothComponent5 hL μ).mul (hChr k μ i)
  have hB (ij kl : Fin 5×Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (Bs ij kl) U := by
    unfold Bs
    apply ContDiffOn.add
    · split <;> first | exact hC _ _ | exact contDiffOn_const
    · split <;> first | exact hC _ _ | exact contDiffOn_const
  have hcov (i j : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>covDerivVec10_5 g L x i j) U :=
    (contDiffOn_pderiv5_of_isOpen hU (IKFive.smoothComponent5 hL j) i).add
      (ContDiffOn.sum fun k _ => (hChr j i k).mul (IKFive.smoothComponent5 hL k))
  have hG (ij : Fin 5×Fin 5) : AmbientFlat5 U H (Gs ij) := by
    have h₁ : AmbientFlat5 U H (fun x=>∑ μ : Fin 5,covDerivVec10_5 g L x ij.2 μ*lieDerivMetric5 Z g x ij.1 μ) :=
      AmbientFlat5.sum hU hHU univ fun k _=>AmbientFlat5.mul_left hU hHU (hcov ij.2 k) (hπ ij.1 k)
    have h₂ : AmbientFlat5 U H (fun x=>∑ μ : Fin 5,covDerivVec10_5 g L x ij.1 μ*lieDerivMetric5 Z g x ij.2 μ) :=
      AmbientFlat5.sum hU hHU univ fun k _=>AmbientFlat5.mul_left hU hHU (hcov ij.1 k) (hπ ij.2 k)
    refine ⟨h₁.1.sub h₂.1,fun x hx N=>?_⟩
    change iterPderiv5 N (fun x=>(∑ μ : Fin 5,covDerivVec10_5 g L x ij.2 μ*lieDerivMetric5 Z g x ij.1 μ)-
      (∑ μ : Fin 5,covDerivVec10_5 g L x ij.1 μ*lieDerivMetric5 Z g x ij.2 μ)) x=0
    rw [iterPderiv5_sub hU h₁.1 h₂.1 N hx.1,h₁.2 x hx N,h₂.2 x hx N,sub_self]
  have hinit : ∀ x∈H,∀ ij,As ij x=0 := by intro x hx ij; unfold As; rw [hzero x hx]; rfl
  have hEq (x : Vec5) (hx : x∈U) (ij : Fin 5×Fin 5) :
      radialDeriv5 S (As ij) x=(∑ kl,Bs ij kl x*As kl x)+Gs ij x := by
    have he := hODE x hx ij.1 ij.2
    change radialDeriv5 S (fun z=>A z ij.1 ij.2) x=
      (∑ kl,Bs ij kl x*As kl x)+F x ij.1 ij.2
    have hsum : (∑ kl,Bs ij kl x*As kl x)=
      (∑ k : Fin 5,C x k ij.1*A x k ij.2)+(∑ k : Fin 5,C x k ij.2*A x ij.1 k) := by
      unfold Bs As
      simp_rw [add_mul,Finset.sum_add_distrib,Fintype.sum_prod_type,ite_mul,zero_mul]
      simp [Finset.sum_ite_eq']
    rw [hsum]
    unfold radialDeriv5
    unfold IKFive.covDerivSym2_5 at he
    change _= (∑ k : Fin 5, (∑ μ : Fin 5,L x μ*christoffel5 g x k μ ij.1)*A x k ij.2)+
      (∑ k : Fin 5, (∑ μ : Fin 5,L x μ*christoffel5 g x k μ ij.2)*A x ij.1 k)+F x ij.1 ij.2
    change _=F x ij.1 ij.2 at he
    simp only [Fin.sum_univ_five] at he ⊢
    ring_nf at he ⊢
    linarith
  exact fun i j=>ambientFlat5_of_linear_radial_transport S As Bs Gs
    (fun ij=>hA ij.1 ij.2) hB hG hinit hEq (i,j)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
