/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.UniformJetLimit
public import TruthMines.Core.Analysis.HolderSpaces.Inclusion
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Compactness of uniformly bounded Hölder jets on a compact test set

This includes functions supported in a fixed compact set and periodic
functions on a fixed fundamental cell. The limit remains in the original
big Hölder ball. No density in the big Hölder norm is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [fdE : FiniteDimensional ℝ E] [fdF : FiniteDimensional ℝ F]
  {m : ℕ} {α : ℝ≥0}

local instance derivativeValueFD (n : ℕ) :
    FiniteDimensional ℝ (DerivativeValue E F n) :=
  FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

private abbrev JetValues (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) :=
  ∀ j : Fin (m+1), DerivativeValue E F j.val

private def restrictedJets (K : Set E) [CompactSpace K] (u : BoundedHolder E F m α) :
    K →ᵇ JetValues E F m :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x j => u.val.1 j x.val,
      continuous_pi fun j => (u.val.1 j).continuous.comp continuous_subtype_val⟩

/-- A family whose jet differences are controlled by a common compact set
has a uniformly jet-convergent subsequence in the same Hölder ball. The
comparison hypothesis is immediate for periodic functions on a common
fundamental cell or functions vanishing outside a common compact region. -/
theorem exists_subseq_uniformJets [CompleteSpace F] (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : ℕ → BoundedHolder E F m α) (C : ℝ≥0) (hu : ∀ n, ‖u n‖ ≤ (C:ℝ))
    (K : Set E) (hK : IsCompact K)
    (hreduce : ∀ (a b : ℕ) (j : Fin (m+1)) (x : E), ∃ y ∈ K,
      dist ((u a).val.1 j x) ((u b).val.1 j x) ≤
        dist ((u a).val.1 j y) ((u b).val.1 j y)) :
    ∃ (v : BoundedHolder E F m α) (φ : ℕ → ℕ), StrictMono φ ∧ ‖v‖ ≤ (C:ℝ) ∧
      ∀ j, Tendsto (fun n => (u (φ n)).val.1 j) atTop (𝓝 (v.val.1 j)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let : FiniteDimensional ℝ E := fdE
  let : FiniteDimensional ℝ F := fdF
  let : ProperSpace (JetValues E F m) := FiniteDimensional.proper ℝ _
  let P : ℕ → K →ᵇ JetValues E F m := fun n => restrictedJets K (u n)
  have hbound (n : ℕ) (x : K) : P n x ∈ closedBall 0 C := by
    rw [mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg C.coe_nonneg).2
    intro j
    rw [show P n x j = (u n).val.1 j x.val from rfl, ← BoundedHolder.iteratedFDeriv_eq_jet]
    exact (((u n).norm_le_iff C).1 (hu n)).1 j.val (by omega) x.val
  have hmod (n : ℕ) (x y : K) : dist (P n x) (P n y) ≤ 2*(C:ℝ)*dist x y ^ (α:ℝ) := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    change ‖(u n).val.1 j x.val - (u n).val.1 j y.val‖ ≤ _
    rw [← BoundedHolder.iteratedFDeriv_eq_jet]
    have h := (BoundedHolder.iteratedFDeriv_holderWith_lower (u n) (show j.val ≤ m by omega) hα₁).dist_le
      x.val y.val
    rw [dist_eq_norm] at h
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hu n) (by norm_num)) (Real.rpow_nonneg dist_nonneg _))
  have hEq : Equicontinuous ((↑) : (range P) → K → JetValues E F m) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t => 2*(C:ℝ)*t^(α:ℝ))
    · have hh : ContinuousAt (fun t : ℝ => t^(α:ℝ)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by exact_mod_cast hα.le))
      have h' : ContinuousAt (fun t : ℝ => 2*(C:ℝ)*t^(α:ℝ)) 0 := continuousAt_const.mul hh
      change Tendsto _ _ (𝓝 (2*(C:ℝ)*0^(α:ℝ))) at h'
      rw [Real.zero_rpow (show (α:ℝ) ≠ 0 by exact_mod_cast hα.ne'),mul_zero] at h'
      exact h'
    · intro x y a
      obtain ⟨n,hn⟩ := a.property
      rw [← hn]
      exact hmod n x y
  have hcompact : IsCompact (closure (range P)) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 C) _
      (fun g x hg => by obtain ⟨n,rfl⟩ := hg; exact hbound n x) hEq
  obtain ⟨p,_,φ,hφ,hlim⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have hCauchy := hlim.cauchySeq
  have hc (j : Fin (m+1)) : CauchySeq (fun n => (u (φ n)).val.1 j) := by
    rw [Metric.cauchySeq_iff] at hCauchy ⊢
    intro ε hε
    obtain ⟨N,hN⟩ := hCauchy (ε/2) (half_pos hε)
    refine ⟨N,fun a ha b hb => ?_⟩
    apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 ?_)
      (half_lt_self hε)
    intro x
    obtain ⟨y,hy,hxy⟩ := hreduce (φ a) (φ b) j x
    let yy : K := ⟨y,hy⟩
    have he : dist ((u (φ a)).val.1 j y) ((u (φ b)).val.1 j y) ≤
        dist (P (φ a) yy) (P (φ b) yy) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_le_pi_norm (P (φ a) yy-P (φ b) yy) j
    exact hxy.trans (he.trans ((BoundedContinuousFunction.dist_coe_le_dist yy).trans (hN a ha b hb).le))
  obtain ⟨v,hv,hvlim⟩ := exists_of_cauchyJets (fun n => u (φ n)) C (fun n => hu _) hc
  exact ⟨v,φ,hφ,hv,hvlim⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
