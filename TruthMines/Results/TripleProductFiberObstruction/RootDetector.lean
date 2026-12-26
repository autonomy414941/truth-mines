/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Whittaker
public import TruthMines.Results.TripleProductFiberObstruction.RightShift

/-!
# Uniform detection of a rank-one unipotent translation

The matrix 1 + a (gv) ⊗ (lg⁻¹) belongs to the upper unitriangular
group. Its simple-root sum is a. Choosing a on which the character
is nontrivial gives a quantitative test at every nonzero value of W.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix Topology Filter
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic

variable {n : ℕ} {D : InducingData} {ε : K}

@[expose] public def Detects (δ : ℝ) (g : G n) : Prop :=
  ∀ v l : Vec n,
    let X := vecMulVec (g.val *ᵥ v) (l ᵥ* g⁻¹.val)
    (∀ i j, j ≤ i → X i j = 0) →
    (∑ i : Fin (n-1), X ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩) = 1 →
    ∃ i j, δ ≤ ‖v i * l j‖

private lemma unit_phase (D : InducingData) (he : ‖ε‖ = 1) :
    ∃ a : K, ‖a‖ ≤ 1 ∧ D.ψ (ε * a) ≠ 1 := by
  obtain ⟨b,hb,hψ⟩ := D.level.2
  refine ⟨b/ε,by rwa [norm_div,he,div_one],?_⟩
  rwa [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero))]

private lemma matrix_test (a : K) (X : Mat n n K)
    (hu : ∀ i j, j ≤ i → X i j = 0)
    (hs : (∑ i : Fin (n-1), X ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩) = 1) :
    ∃ u : Gn.N n K, u.val.val = 1 + a • X ∧ globalSimpleRootSum u = a := by
  have hf : (Pattern.full n).Fits (1 + a • X) := by
    intro i j hij
    have hji : j ≤ i := not_lt.mp hij
    rw [Matrix.add_apply,Matrix.smul_apply,hu _ _ hji,smul_zero,add_zero]
  let u : G n := GeneralLinearGroup.mkOfDetNeZero (1 + a • X) (by rw [hf.det]; exact one_ne_zero)
  refine ⟨⟨u,hf⟩,rfl,?_⟩
  calc
    _ = a * ∑ i : Fin (n-1), X ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩ := by
      rw [globalSimpleRootSum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (1 + a • X) ⟨i.val,_⟩ ⟨i.val+1,_⟩ = _
      rw [Matrix.add_apply,one_apply_ne (by intro h; have := congrArg Fin.val h; simp at this),
        zero_add,Matrix.smul_apply,smul_eq_mul]
    _ = a := by rw [hs,mul_one]

public theorem detect (he : ‖ε‖ = 1) (W : Whittaker D ε n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p g, W.val (p,g) ≠ 0 → Detects δ g := by
  obtain ⟨δ,hδ,hk⟩ := entry_level W.smooth
  obtain ⟨a,ha,hψ⟩ := unit_phase D he
  refine ⟨δ,hδ,?_⟩
  intro p g hg v l X hu hs
  obtain ⟨u,hm,hu'⟩ := matrix_test a X hu hs
  by_contra! hj
  have hw := hk (g⁻¹ * u.val * g) (by
    intro i j
    rw [conjugated_entries g u.val v l a hm,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt (hj i j)) p g
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,W.equivariant,hu'] at hw
  exact hψ (mul_right_cancel₀ hg (hw.trans (one_mul _).symm))

end TruthMines.Results.TripleProductFiberObstruction.Chart
