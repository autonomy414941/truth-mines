/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartPermutationCumulants

/-! # First and second order limits for independent complex Wishart words

The exact multiannular permutation formula and Euler inequality give
the classical Mingo–Nica limiting covariance and vanishing of every
higher trace cumulant, for a common arbitrary converging aspect ratio.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory IncidenceAlgebra Filter Topology
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open scoped GaussianWick
open TruthMines.Core.Probability.FreeProbability
variable {β ι : Type*} [LinearOrder β] [Fintype β] [Fintype ι] [DecidableEq ι]

-- The generic cycle count in the annular geodesic criterion.
def permutationCycleCount {α : Type*} (δ σ : Perm α) : ℕ :=
  Nat.card (BoundaryVertex (σ⁻¹*δ))+Nat.card (BoundaryVertex σ)

local instance {α : Type*} (δ σ : Perm α) : Decidable (PermConnected δ σ) := Classical.propDecidable _
local instance {α : Type*} (σ : Perm α) (c : α→ι) : Decidable (PermColorRespect σ c) := Classical.propDecidable _

theorem wishWordEuler_bound (n : β→ℕ) (hn : ∀ b,0<n b) [Nonempty β]
    (σ : Perm (WordPositions n)) (hc : PermConnected (wordBoundaryPerm n) σ) :
    permutationCycleCount (wordBoundaryPerm n) σ+Fintype.card β≤(∑ b,n b)+2 := by
  haveI : Nonempty (WordPositions n) := ⟨⟨Classical.choice inferInstance,⟨0,hn _⟩⟩⟩
  have h := connected_pairing_euler (permutationPairing σ) (doubleWordBoundary n)
    ((permutationPairing_connected (wordBoundaryPerm n) σ).mpr hc)
  have hb := boundaryCard (doubleWordBoundary n) (doubleWordLabel n) (doubleWordLabel_surj n hn)
    (doubleWordLabel_sameCycle n)
  rw [hb] at h
  change Nat.card (PairCycleVertex (permutationPairing σ) (doubleBoundary (wordBoundaryPerm n)))+
    Fintype.card β≤(permutationPairing σ).val.parts.card+2 at h
  rw [permutationPairing_cardCycles,Nat.card_congr (boundaryVertex_mulComm (wordBoundaryPerm n) σ⁻¹)] at h
  have hp := pair_count (permutationPairing σ)
  rw [Fintype.card_sum] at hp
  have hcard : Fintype.card (WordPositions n)=∑ b,n b := by
    rw [Fintype.card_sigma]
    simp
  rw [hcard] at hp
  unfold permutationCycleCount
  omega

/-- Algebraic weighted connected annular noncrossing permutations for two
boundaries and t=0; the disc criterion for one boundary and t=1.
The integer t records extra inverse-size normalization. -/
def wishWordGenusLimit (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) (t : ℕ) (r : ℂ) : ℂ :=
  ∑ σ : Perm (WordPositions n),
    if PermConnected (wordBoundaryPerm n) σ ∧ PermColorRespect σ (wordBoundaryColor n c) ∧
      permutationCycleCount (wordBoundaryPerm n) σ=t+(∑ b,n b)
    then r^Nat.card (BoundaryVertex σ) else 0

theorem wishWordCumulant_limit (n : β→ℕ) (hn : ∀ b,0<n b) [Nonempty β]
    (c : ∀ b,Fin (n b)→ι) (rows cols : ℕ→ℕ) (hrows : Tendsto rows atTop atTop) (hpos : ∀ k,0<rows k) (r : ℝ)
    (hRatio : Tendsto (fun k : ℕ=>(cols k:ℝ)/(rows k)) atTop (𝓝 r))
    (t : ℕ) (ht : 2≤Fintype.card β+t) :
    Tendsto (fun N : ℕ=>(((rows N:ℂ)⁻¹)^t)*wishWordJointCumulant (rows N) (cols N) n c)
      atTop (𝓝 (wishWordGenusLimit n c t r)) := by
  classical
  simp_rw [wishWordJointCumulant_permutations _ _ n hn c,← mul_assoc,← pow_add,mul_sum]
  unfold wishWordGenusLimit
  have hR : Tendsto (fun N : ℕ=>(cols N:ℂ)/(rows N:ℂ)) atTop (𝓝 (r:ℂ)) := by
    simpa [Function.comp_def,Complex.ofReal_div] using (Complex.continuous_ofReal.tendsto r).comp hRatio
  have hI : Tendsto (fun N : ℕ=>((rows N:ℂ)⁻¹)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ=>(rows N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hrows)
    simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp h
  apply tendsto_finsetSum
  intro σ _
  by_cases hc : PermConnected (wordBoundaryPerm n) σ ∧ PermColorRespect σ (wordBoundaryColor n c)
  · have hb := wishWordEuler_bound n hn σ hc.1
    let d := t+(∑ b,n b)
    let s := permutationCycleCount (wordBoundaryPerm n) σ
    have hs : s≤d := by unfold s d; omega
    have he (N : ℕ) : ((rows N:ℂ)⁻¹)^d *
        wishPermutationTerm (rows N) (cols N) (wordBoundaryPerm n) σ=
          ((rows N:ℂ)⁻¹)^(d-s)*((cols N:ℂ)/(rows N:ℂ))^Nat.card (BoundaryVertex σ) := by
      exact normalize_bipartite _ _ (by exact_mod_cast (hpos N).ne') hs
    simp only [hc,true_and,ite_true,hc.1,hc.2]
    change Tendsto (fun N : ℕ=>((rows N:ℂ)⁻¹)^d *
        wishPermutationTerm (rows N) (cols N) (wordBoundaryPerm n) σ) atTop
      (𝓝 (if s=d then (r:ℂ)^Nat.card (BoundaryVertex σ) else 0))
    simp_rw [he]
    by_cases hsd : s=d
    · simp only [hsd,Nat.sub_self,pow_zero,one_mul,ite_true]
      exact hR.pow _
    · rw [ite_eq_right hsd]
      have hpos : 0<d-s := by omega
      have h := (hI.pow (d-s)).mul (hR.pow (Nat.card (BoundaryVertex σ)))
      rw [zero_pow hpos.ne',zero_mul] at h
      exact h
  · have hn' : ¬(PermConnected (wordBoundaryPerm n) σ ∧ PermColorRespect σ (wordBoundaryColor n c) ∧
        permutationCycleCount (wordBoundaryPerm n) σ=t+(∑ b,n b)) := fun h=>hc ⟨h.1,h.2.1⟩
    simp [hc,hn']

/-- The ordinary unnormalized trace covariance tends to the weighted
connected annular noncrossing permutation sum. -/
theorem wishWordJointCumulant_second_limit (n : β→ℕ) (hn : ∀ b,0<n b) (hcard : Fintype.card β=2)
    (c : ∀ b,Fin (n b)→ι) (rows cols : ℕ→ℕ) (hrows : Tendsto rows atTop atTop) (hpos : ∀ k,0<rows k) (r : ℝ)
    (hRatio : Tendsto (fun k : ℕ=>(cols k:ℝ)/(rows k)) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ=>wishWordJointCumulant (rows N) (cols N) n c) atTop
      (𝓝 (wishWordGenusLimit n c 0 r)) := by
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  simpa only [pow_zero,one_mul] using wishWordCumulant_limit n hn c rows cols hrows hpos r hRatio 0 (by omega)

/-- Every classical joint cumulant of three or more Wishart word
traces tends to zero, without any centering or aspect-ratio correction. -/
theorem wishWordJointCumulant_higher_vanish (n : β→ℕ) (hn : ∀ b,0<n b) (hcard : 2<Fintype.card β)
    (c : ∀ b,Fin (n b)→ι) (rows cols : ℕ→ℕ) (hrows : Tendsto rows atTop atTop) (hpos : ∀ k,0<rows k) (r : ℝ)
    (hRatio : Tendsto (fun k : ℕ=>(cols k:ℝ)/(rows k)) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ=>wishWordJointCumulant (rows N) (cols N) n c) atTop (𝓝 0) := by
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have h := wishWordCumulant_limit n hn c rows cols hrows hpos r hRatio 0 (by omega)
  have he : wishWordGenusLimit n c 0 r=0 := by
    unfold wishWordGenusLimit
    apply sum_eq_zero
    intro σ _
    apply ite_eq_right
    rintro ⟨hc,_,hs⟩
    have hb := wishWordEuler_bound n hn σ hc
    omega
  rw [he] at h
  simpa only [pow_zero,one_mul] using h

end TruthMines.Core.Probability.GaussianWick.Wishart
