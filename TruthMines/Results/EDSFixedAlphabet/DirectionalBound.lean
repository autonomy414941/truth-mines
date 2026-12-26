module

public import TruthMines.Results.EDSFixedAlphabet.Grounding
public import TruthMines.Results.EDSFixedAlphabet.CenteredMoments

/-!
# A drift bound on one lower level of the truncated score

Bounding each level before summing avoids a special endpoint estimate.
On these levels both adjacent moment denominators are at least as
large as the appropriate square-root scale.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.DirectionalBound

open scoped BigOperators
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.Costs
open TruthMines.Results.EDSFixedAlphabet.PermutationBridge
open TruthMines.Results.EDSFixedAlphabet.Grounding
open TruthMines.Results.EDSFixedAlphabet.Marginals
open TruthMines.Results.EDSFixedAlphabet.CenteredMoments

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

noncomputable def drift (F : α → Q → Option Q) (P : α → Equiv.Perm Q) (a : α)
    (S : Finset Q) : ℝ :=
  realCost F S - realCost F (S.map (P a).toEmbedding)

noncomputable def tiltCap (Q : Type*) [Fintype Q] : ℝ := 1+(Fintype.card Q : ℝ)^2

omit [DecidableEq Q] in
theorem one_lt_tiltCap [Nonempty Q] : (1 : ℝ) < tiltCap Q := by
  unfold tiltCap
  have h : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  nlinarith

noncomputable def directionRadius (U : Finset Q) : ℝ :=
  Real.sqrt (2*Real.log (tiltCap Q)*((U.card : ℝ)/(Fintype.card Q : ℝ)))

noncomputable def correlation (delta : Finset Q → ℝ) (U : Finset Q) (j : ℕ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset Q).powersetCard j, delta S*((S∩U).card : ℝ)) /
    (((Finset.univ : Finset Q).powersetCard j).card : ℝ)

omit [DecidableEq Q] in
theorem drift_zero (F : α → Q → Option Q) (P : α → Equiv.Perm Q) (a : α) (j : ℕ) :
    (∑ S ∈ (Finset.univ : Finset Q).powersetCard j, drift F P a S) = 0 :=
  permutation_drift_sum_zero _ (P a) (map_univ_perm (P a)) (realCost F) j

theorem drift_range (F : α → Q → Option Q) (P : α → Equiv.Perm Q)
    (hP : Completes F P) (hm : Mortal F) (a : α) (S : Finset Q) :
    1-tiltCap Q ≤ drift F P a S ∧ drift F P a S ≤ 1 := by
  unfold tiltCap drift realCost
  constructor
  · have h := cost_cap F hm (S.map (P a).toEmbedding)
    have hh : (cost F (S.map (P a).toEmbedding) : ℝ) ≤ (Fintype.card Q : ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast h
    have h0 : 0 ≤ (cost F S : ℝ) := by positivity
    linarith
  · have h := cost_le_completion F hm S a (P a) (hP a)
    have hh : (cost F S : ℝ) ≤ (cost F (S.map (P a).toEmbedding) : ℝ)+1 := by
      exact_mod_cast h
    linarith

omit [DecidableEq Q] in
theorem nonnegative_directionRadius (U : Finset Q) : 0 ≤ directionRadius U :=
  Real.sqrt_nonneg _

theorem drift_correlation [Nonempty Q] (F : α → Q → Option Q)
    (P : α → Equiv.Perm Q) (hP : Completes F P) (hm : Mortal F)
    (a : α) (U : Finset Q) (j : ℕ) (hj : j ≤ Fintype.card Q) :
    correlation (drift F P a) U j ≤ directionRadius U * Real.sqrt (j : ℝ) := by
  by_cases hj0 : j = 0
  · subst j
    simp [correlation]
  by_cases hu0 : U.Nonempty
  · have hX : (Finset.univ : Finset Q).Nonempty := Finset.univ_nonempty
    have hh := tilted_layer_moment Finset.univ U (Finset.subset_univ U) hX hu0 j
      (by simpa using hj) (Nat.pos_of_ne_zero hj0) (tiltCap Q) one_lt_tiltCap
      (drift F P a) (drift_zero F P a j) (fun S _ => drift_range F P hP hm a S)
    change correlation (drift F P a) U j ≤
      Real.sqrt (2*Real.log (tiltCap Q)*((j : ℝ)*((U.card : ℝ)/(Fintype.card Q : ℝ)))) at hh
    have hn : 0 ≤ 2*Real.log (tiltCap Q)*((U.card : ℝ)/(Fintype.card Q : ℝ)) := by
      have := (Real.log_pos (one_lt_tiltCap (Q := Q))).le
      positivity
    rw [show (2*Real.log (tiltCap Q)*((j : ℝ)*((U.card : ℝ)/(Fintype.card Q : ℝ)))) =
      (2*Real.log (tiltCap Q)*((U.card : ℝ)/(Fintype.card Q : ℝ)))*(j : ℝ) by ring,
      Real.sqrt_mul hn] at hh
    exact hh
  · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu0
    subst U
    simp [correlation,directionRadius]

theorem one_layer_step [Nonempty Q] (F : α → Q → Option Q)
    (P : α → Equiv.Perm Q) (hP : Completes F P) (hm : Mortal F)
    (a : α) (U : Finset Q) (j : ℕ) (hj : 2*j+1 ≤ Fintype.card Q) :
    (∑ x ∈ U, (layerMarginal Finset.univ (realCost F) j x -
      layerMarginal Finset.univ (realCost F) j (P a x))) ≤
      2*directionRadius U / Real.sqrt ((j+1 : ℕ) : ℝ) := by
  let m := Fintype.card Q
  change 2*j+1 ≤ m at hj
  let s : ℝ := Real.sqrt ((j+1 : ℕ) : ℝ)
  let n : ℝ := (m-j : ℕ)
  let R := directionRadius U
  let delta := drift F P a
  let X : Finset Q := Finset.univ
  have hj1 : j+1 ≤ m := by omega
  have hj0 : j ≤ m := by omega
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hn : 0 < n := by unfold n; exact_mod_cast (show 0 < m-j by omega)
  have ht : 0 < ((j+1 : ℕ) : ℝ) := by positivity
  have hR : 0 ≤ R := nonnegative_directionRadius _
  have hp := drift_correlation F P hP hm a U (j+1) hj1
  have hl := drift_correlation F P hP hm a U j hj0
  have hys : Real.sqrt (j : ℝ)*s ≤ n := by
    calc
      _ ≤ s*s := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast (show j ≤ j+1 by omega))) hs.le
      _ = ((j+1 : ℕ) : ℝ) := by rw [← pow_two, Real.sq_sqrt ht.le]
      _ ≤ _ := by unfold n; exact_mod_cast (show j+1 ≤ m-j by omega)
  have hp' : correlation delta U (j+1) / ((j+1 : ℕ) : ℝ) ≤ R/s := by
    apply (div_le_div_iff₀ ht hs).mpr
    calc
      _ ≤ (R*s)*s := mul_le_mul_of_nonneg_right hp hs.le
      _ = R*((j+1 : ℕ) : ℝ) := by rw [mul_assoc, ← pow_two, Real.sq_sqrt ht.le]
  have hl' : correlation delta U j / n ≤ R/s := by
    apply (div_le_div_iff₀ hn hs).mpr
    calc
      _ ≤ (R*Real.sqrt (j : ℝ))*s := mul_le_mul_of_nonneg_right hl hs.le
      _ ≤ R*n := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hys hR
  have he :
      (∑ x ∈ U, (layerMarginal X (realCost F) j x - layerMarginal X (realCost F) j (P a x))) =
        ∑ x ∈ U, layerMarginal X delta j x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact layerMarginal_drift X (P a) (map_univ_perm (P a)) (realCost F) j x
  rw [he, restricted_directional_marginal X U (Finset.subset_univ U) delta j (drift_zero F P a j)]
  calc
    _ = correlation delta U (j+1) / ((j+1 : ℕ) : ℝ) + correlation delta U j / n := by
      unfold correlation
      simp only [div_eq_mul_inv, mul_inv_rev]
      unfold X n m
      simp only [Finset.card_univ]
      ring
    _ ≤ R/s+R/s := add_le_add hp' hl'
    _ = _ := by unfold R s; ring

end TruthMines.Results.EDSFixedAlphabet.DirectionalBound
