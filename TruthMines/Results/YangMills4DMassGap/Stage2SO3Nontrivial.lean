/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Stage2SO3ActualCost

/-! # Positive index for every nontrivial native unitary action

A unitary endomorphism with real character equal to its dimension
must be the identity: the sum of squared displacements of an actual
orthonormal basis is zero. Hence a nontrivial SO(3) representation
has a positive rotation index, and the actual ratio theorem needs
no additional index assumption.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel CompactGraph
open CompactGraph.RepCoeff
open scoped BigOperators Classical InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Genuine trace equality forces the actual unitary map to be one. -/
theorem unitary_real_character_eq_dim (ρ : Representation ℂ SO3 H)
    (hρ : PreservesInner ρ) (g : SO3)
    (h : (ρ.character g).re=(Module.finrank ℂ H:ℝ)) : ρ g=1 := by
  let b := stdOrthonormalBasis ℂ H
  have hn (i) : ‖ρ g (b i)‖=1 := by
    have he := congrArg (RCLike.re (K:=ℂ)) (hρ g (b i) (b i))
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq,b.orthonormal.1 i] at he
    nlinarith [norm_nonneg (ρ g (b i))]
  have ht : ρ.character g=∑ i, ⟪b i,ρ g (b i)⟫_ℂ := by
    rw [Representation.character,LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    change (LinearMap.toMatrix b.toBasis b.toBasis (ρ g)) i i = _
    rw [LinearMap.toMatrix_apply]
    exact b.repr_apply_apply _ _
  have ht' := congrArg Complex.re ht
  rw [Complex.re_sum,h] at ht'
  change (Module.finrank ℂ H:ℝ)=∑ i,RCLike.re ⟪b i,ρ g (b i)⟫_ℂ at ht'
  have hsum : (∑ i, ‖b i-ρ g (b i)‖^2)=0 := by
    simp_rw [norm_sub_sq (𝕜:=ℂ),hn,b.orthonormal.1,one_pow,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum]
    linarith
  have hpoint (i) : ρ g (b i)=b i := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>sq_nonneg ‖b i-ρ g (b i)‖)).1
      hsum i (Finset.mem_univ i)
    have hz : ‖b i-ρ g (b i)‖=0 := by nlinarith [norm_nonneg (b i-ρ g (b i))]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  apply b.toBasis.ext
  intro i
  exact hpoint i

/-- Any genuinely nontrivial finite-dimensional unitary SO(3) action
has positive index in the physical-angle convention. -/
theorem rotationIndex_pos_of_nontrivial (ρ : Representation ℂ SO3 H)
    (hρ : PreservesInner ρ) (hc : ContinuousOrbits ρ)
    (hne : ∃ g, ρ g≠1) : 0<rotationIndex ρ := by
  obtain ⟨l,j,hd,hχ⟩ := so3_unitary_character_profile ρ hρ hc
  have hidx := rotationIndex_eq_profile ρ j hχ
  have hn : ∃ i, 0<j i := by
    by_contra! hzero
    obtain ⟨g,hg⟩ := hne
    obtain ⟨u,rfl⟩ := su2ToSO3_surjective g
    apply hg
    apply unitary_real_character_eq_dim ρ hρ
    rw [hχ,Complex.re_sum,hd]
    have hz (i : Fin l) : j i=0 := Nat.eq_zero_of_le_zero (hzero i)
    simp [hz]
  obtain ⟨i,hi⟩ := hn
  rw [hidx]
  have hp : 0<spinIndex (j i) := by unfold spinIndex spinDimension; positivity
  exact hp.trans_le (Finset.single_le_sum (f:=fun i=>spinIndex (j i))
    (fun i _=>by unfold spinIndex spinDimension; positivity) (Finset.mem_univ i))

/-- Universal native representation ceiling; the source equality
condition is exactly support in the trivial and spin-one sectors. -/
theorem nontrivial_SO3_cost_ratio (ρ : Representation ℂ SO3 H)
    (hρ : PreservesInner ρ) (hc : ContinuousOrbits ρ)
    (hne : ∃ g, ρ g≠1) :
    actualLoopCost ρ/actualVolumeCost ρ ≤ spinRatioCeiling ∧
      ∃ (l : ℕ) (j : Fin l→ℕ),
        (Module.finrank ℂ H=∑ i,(2*j i+1)) ∧
        (∀ g : SUN 2, ρ.character (su2ToSO3 g)=∑ i,(spinCharacter (2*j i) g:ℂ)) ∧
        (actualLoopCost ρ/actualVolumeCost ρ=spinRatioCeiling ↔ ∀ i, j i=0 ∨ j i=1) :=
  actual_SO3_cost_ratio ρ hρ hc (rotationIndex_pos_of_nontrivial ρ hρ hc hne)

end TruthMines.Results.YangMills4DMassGap.Stage2
