/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WickBoundaryPartitions

/-! # Connected Wick formula for classical cumulants of Gaussian products

The product expectation on every partition of boundary labels expands
into the Wick pairings respecting its lifted partition. Möbius inversion
then leaves exactly the connected-component partition equal to the top.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv IncidenceAlgebra
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.FreeProbability
variable {α β : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]

def groupedProd {R : Type*} [CommMonoid R] (l : α→β) (p : α→R) (B : Finset β) : R :=
  ∏ i∈fiberSet l B,p i

theorem groupedProd_singletons {R : Type*} [CommMonoid R] (l : α→β) (p : α→R) (B : Finset β) :
    (∏ b∈B,groupedProd l p {b})=groupedProd l p B := by
  classical
  unfold groupedProd
  rw [← prod_fiberwise_of_maps_to (g:=l) (fun i hi=>(mem_fiberSet l B i).mp hi) p]
  apply prod_congr rfl
  intro b hb
  congr 1
  ext i
  simp only [mem_fiberSet,mem_singleton,mem_filter]
  exact ⟨fun h=>⟨h ▸ hb,h⟩,fun h=>h.2⟩

theorem wick_grouped_momentPart {ι : Type*} [Fintype ι] (g : α→GaussianLinear ι)
    (l : α→β) (hl : Function.Surjective l) (Q : Finpartition (univ : Finset β)) :
    classicalMomentPart expectation (fun b=>groupedProd l (fun i=>(g i).polynomial) {b}) Q=
      ∑ P : FullPairing α,if boundaryComponents P l≤Q then pairingWeight g P else 0 := by
  classical
  unfold classicalMomentPart
  simp_rw [groupedProd_singletons,groupedProd,gaussian_wick]
  calc
    _ = ∏ C∈(pullBoundaryPartition l hl Q).parts,∑ R : PairPartition C,pairingWeight g R := by
      rw [pullBoundary_parts,Finset.prod_image (fiberSet_injective hl).injOn]
    _ = ∏ C : (pullBoundaryPartition l hl Q).parts,∑ R : PairPartition C.val,pairingWeight g R := by
      exact (prod_attach (pullBoundaryPartition l hl Q).parts (fun C=>∑ R : PairPartition C,pairingWeight g R)).symm
    _ = _ := by
      rw [← sum_pairWeight_refine g (pullBoundaryPartition l hl Q)]
      simp_rw [pairing_respects_iff _ l hl Q]

theorem classicalCumulant_grouped_wick {ι : Type*} [Fintype ι] (g : α→GaussianLinear ι)
    (l : α→β) (hl : Function.Surjective l) :
    classicalCumulant expectation (fun b=>groupedProd l (fun i=>(g i).polynomial) {b}) univ=
      ∑ P : FullPairing α,if boundaryComponents P l=⊤ then pairingWeight g P else 0 := by
  classical
  unfold classicalCumulant
  simp_rw [wick_grouped_momentPart g l hl,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  calc
    _ = (∑ Q : Finpartition (univ : Finset β),if boundaryComponents P l≤Q then mu ℂ Q ⊤ else 0)*
          pairingWeight g P := by
      rw [sum_mul]
      apply sum_congr rfl
      intro Q _
      by_cases h : boundaryComponents P l≤Q <;> simp [h]
    _ = _ := by
      rw [mobius_sum_above_top]
      split_ifs <;> simp

end TruthMines.Core.Probability.GaussianWick
