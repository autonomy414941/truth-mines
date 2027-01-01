/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ConnectedWickCycleSums

/-! # Native Gaussian quadratic cumulants from the exact Wick pair counts. -/

@[expose] public section

set_option autoImplicit false
open Finset
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.FreeProbability
open scoped BigOperators

namespace TruthMines.Results.YangMills4DMassGap

noncomputable section

private def firstLeg {n : ℕ} (i : Fin n) : Fin (n*2) :=
  ⟨2*i.val,by omega⟩
private def secondLeg {n : ℕ} (i : Fin n) : Fin (n*2) :=
  ⟨2*i.val+1,by omega⟩

private theorem wickLegVertex_first {n : ℕ} (i : Fin n) :
    wickLegVertex (firstLeg i)=i := by
  apply Fin.ext
  simp [wickLegVertex,firstLeg]

private theorem wickLegVertex_second {n : ℕ} (i : Fin n) :
    wickLegVertex (secondLeg i)=i := by
  apply Fin.ext
  change (2*i.val+1)/2=i.val
  omega

private theorem wickLegVertex_surjective (n : ℕ) :
    Function.Surjective (wickLegVertex (n:=n)) :=
  fun i=>⟨firstLeg i,wickLegVertex_first i⟩

private theorem groupedProd_square {n : ℕ} {R : Type*} [CommMonoid R]
    (g : Fin n→R) (i : Fin n) :
    groupedProd wickLegVertex (g ∘ wickLegVertex) {i}=(g i)^2 := by
  have h : fiberSet wickLegVertex {i} = {firstLeg i,secondLeg i} := by
    ext a
    simp only [mem_fiberSet, mem_singleton, mem_insert]
    constructor
    · intro he
      have he' := congrArg Fin.val he
      change a.val/2=i.val at he'
      have h' : a.val=2*i.val ∨ a.val=2*i.val+1 := by omega
      exact h'.imp Fin.ext Fin.ext
    · rintro (rfl|rfl)
      · exact wickLegVertex_first i
      · exact wickLegVertex_second i
  unfold groupedProd
  rw [h,prod_pair]
  · simp [wickLegVertex_first,wickLegVertex_second,pow_two]
  · intro he
    have hh := congrArg Fin.val he
    change 2*i.val=2*i.val+1 at hh
    omega

variable {γ : Type*} [Fintype γ]

private theorem pairingWeight_legVertices {n : ℕ} (g : Fin n→GaussianLinear γ)
    (P : FullPairing (Fin (n*2))) :
    pairingWeight (g∘wickLegVertex) P =
      ∏ B∈P.val.parts,blockCovariance g (B.image wickLegVertex) := by
  unfold pairingWeight
  apply prod_congr rfl
  intro B hB
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (P.property B hB)
  rw [blockCovariance_pair,image_insert,image_singleton,blockCovariance_pair]
  rfl

theorem gaussianSquare_cumulant3 (g : Fin 3→GaussianLinear γ) :
    classicalCumulant expectation (fun i=>(g i).polynomial^2) univ =
      8*(g 0).covariance (g 1)*(g 1).covariance (g 2)*(g 2).covariance (g 0) := by
  classical
  have hw := classicalCumulant_grouped_wick (g∘wickLegVertex)
    wickLegVertex (wickLegVertex_surjective 3)
  have hg : (fun i=>groupedProd wickLegVertex
      (fun j=>( (g∘wickLegVertex) j).polynomial) {i}) =
      (fun i=>(g i).polynomial^2) := by
    funext i
    exact groupedProd_square (fun i=>(g i).polynomial) i
  rw [hg] at hw
  rw [hw]
  simp_rw [pairingWeight_legVertices]
  rw [sum_connectedWick3]
  rw [wickCycle3,prod_insert (by decide),prod_insert (by decide),prod_singleton]
  simp only [blockCovariance_pair]
  rw [GaussianLinear.covariance_symm (g 0) (g 2)]
  ring

theorem gaussianSquare_cumulant4 (g : Fin 4→GaussianLinear γ) :
    classicalCumulant expectation (fun i=>(g i).polynomial^2) univ =
      16*((g 0).covariance (g 1)*(g 1).covariance (g 2)*(g 2).covariance (g 3)*(g 3).covariance (g 0)+
          (g 0).covariance (g 1)*(g 1).covariance (g 3)*(g 3).covariance (g 2)*(g 2).covariance (g 0)+
          (g 0).covariance (g 2)*(g 2).covariance (g 1)*(g 1).covariance (g 3)*(g 3).covariance (g 0)) := by
  classical
  have hw := classicalCumulant_grouped_wick (g∘wickLegVertex)
    wickLegVertex (wickLegVertex_surjective 4)
  have hg : (fun i=>groupedProd wickLegVertex
      (fun j=>((g∘wickLegVertex) j).polynomial) {i}) =
      (fun i=>(g i).polynomial^2) := by
    funext i
    exact groupedProd_square (fun i=>(g i).polynomial) i
  rw [hg] at hw
  rw [hw]
  simp_rw [pairingWeight_legVertices]
  rw [sum_connectedWick4]
  rw [wickCycle4a,prod_insert (by decide),prod_insert (by decide),prod_insert (by decide),prod_singleton,
    wickCycle4b,prod_insert (by decide),prod_insert (by decide),prod_insert (by decide),prod_singleton,
    wickCycle4c,prod_insert (by decide),prod_insert (by decide),prod_insert (by decide),prod_singleton]
  simp only [blockCovariance_pair]
  simp only [GaussianLinear.covariance_symm (g 3) (g 0),
    GaussianLinear.covariance_symm (g 2) (g 0),GaussianLinear.covariance_symm (g 3) (g 2),
    GaussianLinear.covariance_symm (g 2) (g 1)]
  ring

end
end TruthMines.Results.YangMills4DMassGap