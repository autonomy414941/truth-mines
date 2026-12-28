/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingConnectionContract5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingGlobalNull5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- In affine null-geodesic gauge the pulled metric dual covector satisfies
the Lie-transport equation. Its coordinate proof uses only the genuine
Levi-Civita metric compatibility, nullness, and the geodesic equation. -/
theorem null_covector_transport_coefficients {U : Set Vec5} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g U) {L : VecField5}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (hnull : ∀ x∈U, quadForm5 (g x) (L x)=0)
    {x : Vec5} (hx : x∈U) (hgeo : connectionVector5 g x (L x) (L x)=0) (i : Fin 5) :
    (∑ j : Fin 5, (∑ k : Fin 5,L x k*pderiv5 k (fun z => g z i j) x)*L x j)=
      -(∑ a : Fin 5, pderiv5 i (fun z => L z a) x*(∑ b : Fin 5,g x a b*L x b)) := by
  let u := L x
  let Γ := christoffel5 g x
  have hLdiff (j : Fin 5) : DifferentiableAt ℝ (fun z => L z j) x :=
    (((proj5CLM j).contDiff.comp_contDiffOn hL).contDiffAt (hg.isOpen_domain.mem_nhds hx)).differentiableAt (by simp)
  have hGdiff (j k : Fin 5) : DifferentiableAt ℝ (fun z => g z j k) x :=
    (((hg.smooth j k).contDiffAt (hg.isOpen_domain.mem_nhds hx)).differentiableAt (by simp))
  have hZ : pderiv5 i (fun z => quadForm5 (g z) (L z)) x=0 := by
    have he : (fun z => quadForm5 (g z) (L z))=ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [hg.isOpen_domain.mem_nhds hx] with z hz
      exact hnull z hz
    rw [show pderiv5 i (fun z => quadForm5 (g z) (L z)) x=
        pderiv5 i (fun _ => (0:ℝ)) x from partialAlong_congr_nhds basisVec5 he i]
    exact partialAlong_const basisVec5 i 0 x
  have hterm (j k : Fin 5) :
      pderiv5 i (fun z => g z j k*L z j*L z k) x=
        pderiv5 i (fun z => g z j k) x*u j*u k+
        g x j k*pderiv5 i (fun z => L z j) x*u k+
        g x j k*u j*pderiv5 i (fun z => L z k) x := by
    have hh := (((hGdiff j k).hasFDerivAt.mul (hLdiff j).hasFDerivAt).mul (hLdiff k).hasFDerivAt)
    change HasFDerivAt (fun z : Vec5 => g z j k*L z j*L z k) _ x at hh
    unfold pderiv5 Coordinate.partialAlong
    rw [hh.fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Pi.mul_apply]
    dsimp [u]
    ring
  have hsum (j : Fin 5) :
      pderiv5 i (fun z => ∑ k : Fin 5,g z j k*L z j*L z k) x=
        ∑ k : Fin 5,(pderiv5 i (fun z => g z j k) x*u j*u k+
          g x j k*pderiv5 i (fun z => L z j) x*u k+
          g x j k*u j*pderiv5 i (fun z => L z k) x) := by
    have hd : ∀ k : Fin 5, k∈(univ : Finset (Fin 5)) →
        DifferentiableAt ℝ (fun z => g z j k*L z j*L z k) x :=
      fun k _ => ((hGdiff j k).mul (hLdiff j)).mul (hLdiff k)
    have hh := partialAlong_sum basisVec5 (univ : Finset (Fin 5)) hd i
    change pderiv5 i (fun z => ∑ k : Fin 5,g z j k*L z j*L z k) x=_ at hh
    rw [hh]
    exact sum_congr rfl fun k _ => hterm j k
  have hN :
      (∑ j : Fin 5,∑ k : Fin 5,(
        pderiv5 i (fun z => g z j k) x*u j*u k+
        g x j k*pderiv5 i (fun z => L z j) x*u k+
        g x j k*u j*pderiv5 i (fun z => L z k) x))=0 := by
    have hd : ∀ j : Fin 5, j∈(univ : Finset (Fin 5)) →
        DifferentiableAt ℝ (fun z => ∑ k : Fin 5,g z j k*L z j*L z k) x :=
      fun j _ => DifferentiableAt.fun_sum fun k _ => ((hGdiff j k).mul (hLdiff j)).mul (hLdiff k)
    have hh := partialAlong_sum basisVec5 (univ : Finset (Fin 5)) hd i
    change pderiv5 i (fun z => ∑ j : Fin 5,∑ k : Fin 5,g z j k*L z j*L z k) x=
      ∑ j : Fin 5,pderiv5 i (fun z => ∑ k : Fin 5,g z j k*L z j*L z k) x at hh
    change pderiv5 i (fun z => ∑ j : Fin 5,∑ k : Fin 5,g z j k*L z j*L z k) x=0 at hZ
    rw [hh] at hZ
    simpa only [hsum] using hZ
  have hcomp (k a b : Fin 5) :
      pderiv5 k (fun z => g z a b) x=
        (∑ l : Fin 5,g x b l*Γ l k a)+∑ l : Fin 5,g x a l*Γ l k b :=
    Coordinate.metric_compatible basisVec5 hg.isOpen_domain (fun _ h => (hg.lorentzian _ h).isSymm)
      hx (hg.lorentzian x hx).det_neg.ne k a b
  have hsym (a b : Fin 5) : g x a b=g x b a :=
    congr_fun (congr_fun (hg.lorentzian x hx).isSymm b) a
  have hΓ (a b c : Fin 5) : Γ a b c=Γ a c b :=
    Coordinate.christoffel_symm basisVec5 hg.isOpen_domain (fun _ h => (hg.lorentzian _ h).isSymm) hx a b c
  have hΓzero (a : Fin 5) : (∑ j : Fin 5,∑ k : Fin 5,Γ a j k*u j*u k)=0 := by
    have he := congr_arg (fun v : Vec5 => v a) hgeo
    exact he
  have hC : (∑ a : Fin 5,g x i a*(∑ j : Fin 5,∑ k : Fin 5,Γ a j k*u j*u k))=0 := by
    simp [hΓzero]
  change (∑ j : Fin 5,(∑ k : Fin 5,u k*pderiv5 k (fun z => g z i j) x)*u j)=_
  change _=-(∑ a : Fin 5,pderiv5 i (fun z => L z a) x*(∑ b : Fin 5,g x a b*u b))
  simp only [hcomp,Fin.sum_univ_five,hsym,hΓ] at hN hC ⊢
  linear_combination (1/2:ℝ)*hN+hC

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
