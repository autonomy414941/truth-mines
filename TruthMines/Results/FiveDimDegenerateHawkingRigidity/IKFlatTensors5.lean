/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.AmbientFlatCalculus5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKModifiedCurvatureWave5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace IKFive

variable {U H : Set Vec5} {g : Sym2Field5}

/-! Covariant differentiation preserves genuine all-order ambient
flatness on the horizon. These are the component expressions of the
actual metric connection, not surrogate scalar derivatives. -/

lemma flat_covDerivSym2_5 (hU : IsOpen U) (hH : H⊆U)
    (hΓ : ∀ s a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>christoffel5 g z s a b) U)
    {T : Sym2Field5} (hf : ∀ i j,AmbientFlat5 U H (fun z=>T z i j)) (a i j : Fin 5) :
    AmbientFlat5 U H (fun z=>covDerivSym2_5 g T z a i j) := by
  exact (( (hf i j).pderiv hU a).sub hU hH
    (AmbientFlat5.sum hU hH univ fun k _=>AmbientFlat5.mul_left hU hH (hΓ k a i) (hf k j))).sub hU hH
    (AmbientFlat5.sum hU hH univ fun k _=>AmbientFlat5.mul_left hU hH (hΓ k a j) (hf i k))

lemma flat_covDeriv11_5 (hU : IsOpen U) (hH : H⊆U)
    (hΓ : ∀ s a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>christoffel5 g z s a b) U)
    {T : Sym2Field5} (hf : ∀ i j,AmbientFlat5 U H (fun z=>T z i j)) (a i j : Fin 5) :
    AmbientFlat5 U H (fun z=>covDeriv11_5 g T z a i j) := by
  exact (( (hf i j).pderiv hU a).add hU hH
    (AmbientFlat5.sum hU hH univ fun k _=>AmbientFlat5.mul_left hU hH (hΓ i a k) (hf k j))).sub hU hH
    (AmbientFlat5.sum hU hH univ fun k _=>AmbientFlat5.mul_left hU hH (hΓ k a j) (hf i k))

lemma flat_covDeriv12_5 (hU : IsOpen U) (hH : H⊆U)
    (hΓ : ∀ s a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>christoffel5 g z s a b) U)
    {T : Vec5→Fin 5→Fin 5→Fin 5→ℝ}
    (hf : ∀ i j k,AmbientFlat5 U H (fun z=>T z i j k)) (a i j k : Fin 5) :
    AmbientFlat5 U H (fun z=>covDeriv12_5 g T z a i j k) := by
  exact ((( (hf i j k).pderiv hU a).add hU hH
    (AmbientFlat5.sum hU hH univ fun l _=>AmbientFlat5.mul_left hU hH (hΓ i a l) (hf l j k))).sub hU hH
    (AmbientFlat5.sum hU hH univ fun l _=>AmbientFlat5.mul_left hU hH (hΓ l a j) (hf i l k))).sub hU hH
    (AmbientFlat5.sum hU hH univ fun l _=>AmbientFlat5.mul_left hU hH (hΓ l a k) (hf i j l))

lemma flat_covDeriv13_5 (hU : IsOpen U) (hH : H⊆U)
    (hΓ : ∀ s a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>christoffel5 g z s a b) U)
    {T : Vec5→Fin 5→Fin 5→Fin 5→Fin 5→ℝ}
    (hf : ∀ i j k l,AmbientFlat5 U H (fun z=>T z i j k l)) (a i j k l : Fin 5) :
    AmbientFlat5 U H (fun z=>covDeriv13_5 g T z a i j k l) := by
  exact (((( (hf i j k l).pderiv hU a).add hU hH
    (AmbientFlat5.sum hU hH univ fun m _=>AmbientFlat5.mul_left hU hH (hΓ i a m) (hf m j k l))).sub hU hH
    (AmbientFlat5.sum hU hH univ fun m _=>AmbientFlat5.mul_left hU hH (hΓ m a j) (hf i m k l))).sub hU hH
    (AmbientFlat5.sum hU hH univ fun m _=>AmbientFlat5.mul_left hU hH (hΓ m a k) (hf i j m l))).sub hU hH
    (AmbientFlat5.sum hU hH univ fun m _=>AmbientFlat5.mul_left hU hH (hΓ m a l) (hf i j k m))

/-- All the actual tensors entering the coupled IK wave-transport
system are flat, from the deformation and auxiliary initial jets. -/
theorem ik_tensors_flat5 (hU : IsOpen U) (hH : H⊆U)
    {Z L : VecField5} {A : Sym2Field5}
    (hg : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>g z i j) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U) (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (hSymm : ∀ z∈U,(g z).IsSymm) (hdet : ∀ z∈U,(g z).det≠0)
    (hπ : ∀ i j,AmbientFlat5 U H (fun z=>lieDerivMetric5 Z g z i j))
    (hA : ∀ i j,AmbientFlat5 U H (fun z=>A z i j)) :
    (∀ i j,AmbientFlat5 U H (fun z=>ikDeformB5 g Z A z i j)) ∧
    (∀ i j,AmbientFlat5 U H (fun z=>ikDeformBdot5 g Z L A z i j)) ∧
    (∀ i j k,AmbientFlat5 U H (fun z=>ikCurlP5 g Z A z i j k)) ∧
    (∀ i j k l,AmbientFlat5 U H (fun z=>ikModifiedCurvature5 g Z A z i j k l)) := by
  have hI := contDiffOn_matrix5_inv hg hdet
  have hΓ := contDiffOn_christoffel5 hU hg hdet
  have hB (i j : Fin 5) : AmbientFlat5 U H (fun z=>ikDeformB5 g Z A z i j) :=
    AmbientFlat5.mul_left hU hH contDiffOn_const
      (AmbientFlat5.sum hU hH univ fun k _=>AmbientFlat5.mul_left hU hH (hI i k)
        ((hπ j k).add hU hH (hA j k)))
  have hP (i j k : Fin 5) : AmbientFlat5 U H (fun z=>ikCurlP5 g Z A z i j k) :=
    AmbientFlat5.sum hU hH univ fun l _=>AmbientFlat5.mul_left hU hH (hI i l)
      (((flat_covDerivSym2_5 hU hH hΓ hπ j l k).sub hU hH
        (flat_covDerivSym2_5 hU hH hΓ hπ l j k)).sub hU hH
        (flat_covDerivSym2_5 hU hH hΓ hA k j l))
  have hdot (i j : Fin 5) : AmbientFlat5 U H (fun z=>ikDeformBdot5 g Z L A z i j) :=
    AmbientFlat5.sum hU hH univ fun k _=>AmbientFlat5.mul_left hU hH (smoothComponent5 hL k)
      (flat_covDeriv11_5 hU hH hΓ hB k i j)
  have hLieΓ (i j k : Fin 5) : AmbientFlat5 U H (fun z=>lieDerivChristoffel5 Z g z i j k) := by
    have hP' : AmbientFlat5 U H (fun z=>(1/2:ℝ)*ikCurlP5 g Z A z i k j) :=
      AmbientFlat5.mul_left hU hH contDiffOn_const (hP i k j)
    refine ((flat_covDeriv11_5 hU hH hΓ hB j i k).add hU hH hP').congr_on hU hH fun z hz=>?_
    have he := ionescu_klainerman_palatini_cancellation hU hg hZ (fun i j=>(hA i j).1) hSymm hdet hz i j k
    change _=lieDerivChristoffel5 Z g z i j k
    linarith
  have hLieR (i j k l : Fin 5) : AmbientFlat5 U H (fun z=>lieDerivRiemann5 Z g z i j k l) :=
    ((flat_covDeriv12_5 hU hH hΓ hLieΓ k i l j).sub hU hH
      (flat_covDeriv12_5 hU hH hΓ hLieΓ l i k j)).congr_on hU hH fun z hz=>
        (lieDerivRiemann5_eq_covDeriv_lieDerivChristoffel5 hU hg hZ hSymm hdet hz i j k l).symm
  have hR (i j k l : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>riemann5 g z i j k l) U := by
    unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen hU (hΓ i l j) k).sub
      (contDiffOn_pderiv5_of_isOpen hU (hΓ i k j) l)).add
      (ContDiffOn.sum fun m _=>((hΓ i k m).mul (hΓ m l j)).sub ((hΓ i l m).mul (hΓ m k j)))
  refine ⟨hB,hdot,hP,fun i j k l=>?_⟩
  exact (hLieR i j k l).add hU hH
    ((((AmbientFlat5.sum hU hH univ fun m _=>(hB i m).mul_right hU hH (hR m j k l)).sub hU hH
      (AmbientFlat5.sum hU hH univ fun m _=>(hB m j).mul_right hU hH (hR i m k l))).sub hU hH
      (AmbientFlat5.sum hU hH univ fun m _=>(hB m k).mul_right hU hH (hR i j m l))).sub hU hH
      (AmbientFlat5.sum hU hH univ fun m _=>(hB m l).mul_right hU hH (hR i j k m)))

end IKFive
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
