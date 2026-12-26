/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartModel

/-! # Independent colored Wishart matrices: exact Gaussian linear weights -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.Probability.FreeProbability
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction

variable {α ι : Type*} [LinearOrder α] [Fintype α] [Fintype ι] [DecidableEq ι]

def coloredWishLinear {N M : ℕ} (γ : Perm α) {f : α→Bool} (hγ : AlternatingCycle γ f)
    (c : α→ι) (x : Assignments N M f) (i : α) : GaussianLinear (ι×(Fin N×Fin M)) :=
  if f i then conjugateLinear (c i,edgeCoordinate γ hγ x i) else directLinear (c i,edgeCoordinate γ hγ x i)

theorem coloredWishLinear_realize {N M : ℕ} (γ : Perm α) {f : α→Bool} (hγ : AlternatingCycle γ f)
    (c : α→ι) (x : Assignments N M f) (i : α) (z : ι×(Fin N×Fin M)→ℂ) :
    realize (coloredWishLinear γ hγ c x i).polynomial z=
      if f i then star (z (c i,edgeCoordinate γ hγ x i)) else z (c i,edgeCoordinate γ hγ x i) := by
  unfold coloredWishLinear
  cases h : f i <;> simp [h,directLinear_realize,conjugateLinear_realize]

theorem coloredWishLinear_covariance {N M : ℕ} (γ : Perm α) {f : α→Bool} (hγ : AlternatingCycle γ f)
    (c : α→ι) (x : Assignments N M f) (i j : α) :
    (coloredWishLinear γ hγ c x i).covariance (coloredWishLinear γ hγ c x j)=
      if c i=c j then (wishLinear γ hγ x i).covariance (wishLinear γ hγ x j) else 0 := by
  unfold coloredWishLinear wishLinear
  cases hi : f i <;> cases hj : f j <;>
    simp [hi,hj,direct_conjugate_covariance,conjugate_direct_covariance] <;>
    split_ifs <;> simp_all

theorem coloredWishPairingWeight {N M : ℕ} (P : FullPairing α) (γ : Perm α) {f : α→Bool}
    (hγ : AlternatingCycle γ f) (c : α→ι) (x : Assignments N M f) :
    pairingWeight (coloredWishLinear γ hγ c x) P=
      if colorRespect P c then pairingWeight (wishLinear γ hγ x) P else 0 := by
  classical
  by_cases hc : colorRespect P c
  · rw [ite_eq_left hc]
    unfold pairingWeight
    apply prod_congr rfl
    intro B hB
    obtain ⟨i,hi⟩ := P.val.nonempty_of_mem_parts hB
    rw [← P.val.part_eq_of_mem hB hi,pair_part,← pairingPerm_apply,blockCovariance_pair,
      blockCovariance_pair,coloredWishLinear_covariance,ite_eq_left (hc i)]
  · rw [ite_eq_right hc]
    unfold colorRespect at hc
    push Not at hc
    obtain ⟨i,hi⟩ := hc
    apply prod_eq_zero (P.val.part_mem.mpr (mem_univ i))
    rw [pair_part,← pairingPerm_apply,blockCovariance_pair,coloredWishLinear_covariance,ite_eq_right hi]

def coloredWishTracePolynomial (N M : ℕ) (γ : Perm α) {f : α→Bool} (hγ : AlternatingCycle γ f)
    (c : α→ι) : GPoly (ι×(Fin N×Fin M)) :=
  ∑ x : Assignments N M f,∏ i : α,(coloredWishLinear γ hγ c x i).polynomial

def coloredWishTraceRaw (N M : ℕ) (γ : Perm α) {f : α→Bool} (hγ : AlternatingCycle γ f)
    (c : α→ι) (z : ι×(Fin N×Fin M)→ℂ) : ℂ :=
  ∑ x : Assignments N M f,∏ i : α,
    if f i then star (z (c i,edgeCoordinate γ hγ x i)) else z (c i,edgeCoordinate γ hγ x i)

theorem coloredWishTracePolynomial_realize (N M : ℕ) (γ : Perm α) {f : α→Bool}
    (hγ : AlternatingCycle γ f) (c : α→ι) (z : ι×(Fin N×Fin M)→ℂ) :
    realize (coloredWishTracePolynomial N M γ hγ c) z=coloredWishTraceRaw N M γ hγ c z := by
  unfold realize coloredWishTracePolynomial coloredWishTraceRaw
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_prod]
  exact prod_congr rfl (fun i _=>coloredWishLinear_realize γ hγ c x i z)

theorem sum_coloredWishPairingWeight (N M : ℕ) (P : FullPairing α) (γ : Perm α) {f : α→Bool}
    (hγ : AlternatingCycle γ f) (c : α→ι) :
    (∑ x : Assignments N M f,pairingWeight (coloredWishLinear γ hγ c x) P)=
      if colorRespect P c then wishPairTerm N M P γ hγ else 0 := by
  classical
  simp_rw [coloredWishPairingWeight]
  by_cases hc : colorRespect P c <;> simp [hc,sum_wishPairingWeight]

end TruthMines.Core.Probability.GaussianWick.Wishart
