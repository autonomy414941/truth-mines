module

public import TruthMines.Results.CyclicPhaseMomentMatching.SubsetMixtures
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Field

set_option autoImplicit false

/-!
# Constructive Acyclic Realizations, Cyclic Feedback Witnesses, and Atom-Removal Crossover

This module completes all constructive realization and separation theorems for cyclic versus
acyclic three-moment phase-type matching:
1. General `N`-phase upper-bidiagonal Coxian representations (`coxianRep`), covering Family A,
   Family B, 2-phase eigenvalue reductions, and the rational 4-phase `(4, 24, 200)` realization.
2. Same-order acyclic equivalence `MatchesAPH allowAtom n ↔ MatchesPH allowAtom n` for `n = 1`
   and `n = 2` under both atom conventions.
3. Exact `(n + 1)`-phase atom-free realization (`strict_interior_matchesAPH_false_succ`) for all
   strict interior triples `x > (n + 1) / n, r > (n + 2) / (n + 1)` via Families A and B and the
   Intermediate Value Theorem, establishing the universal `n`-or-`(n + 1)` theorem under either
   consistent atom convention (`ph_matches_aph_succ`, `minAPHOrder_eq_or_succ`).
4. Explicit `n`-phase cyclic feedback loop witnesses (`feedbackLoopRep`) for every `n ≥ 3` and
   `0 < t ≤ 1 / (n - 1)` (`p = t^2`), proving exact minimal PH order `n` and exact minimal APH
   order `n + 1` under both atom conventions (`feedbackLoop_min_orders`), including the `(4, 24, 200)`
   rational witness at `(n, p) = (3, 1 / 4)`.
5. Exact mixed-convention atom-removal theorem (`ph_with_atom_matches_atomFree_aph_add_two`) and
   sharp `r = (n + 2) / (n + 1)` boundary crossover at `x_* = (n + 5) / (n + 2)`
   (`mixed_boundary_min_atomFree_aph_order`), achieving `n + 2` for every `n ≥ 1`.
-/

@[expose] public section

namespace TruthMines.Results.CyclicPhaseMomentMatching

open scoped BigOperators
open Matrix Equiv

/-! ### General Upper-Bidiagonal Coxian Representation (`coxianRep`) -/

/-- Upper-bidiagonal `N`-phase Coxian representation (`N ≥ 1`): starts in state `0` with probability
`1`, holds in state `i` for mean `mean i > 0` (exit rate `(mean i)⁻¹`), and for `i + 1 < N`
continues to state `i + 1` with probability `cont i ∈ [0, 1]` (absorbing otherwise). -/
noncomputable def coxianRep (N : ℕ) (hN : 1 ≤ N)
    (mean : Fin N → ℝ) (hmean : ∀ i, 0 < mean i)
    (cont : Fin N → ℝ) (hcont0 : ∀ i, 0 ≤ cont i) (hcont1 : ∀ i, cont i ≤ 1) : PHRep N := by
  refine
    { α := fun i => if i.1 = 0 then 1 else 0
      T := fun i j =>
        if i = j then -(mean i)⁻¹
        else if j.1 = i.1 + 1 then cont i * (mean i)⁻¹
        else 0
      α_nonneg := fun i => by split_ifs <;> norm_num
      α_sum_le_one := ?_
      subgen := ?_ }
  · have h0 : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ h0]
    have hrest :
        ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (if x.1 = 0 then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
      have hv : x.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [hv]
    simp [hrest]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp [inv_pos.mpr (hmean i)]
    · intro i j hij
      simp only [hij, ite_false]
      split_ifs
      · exact mul_nonneg (hcont0 i) (le_of_lt (inv_pos.mpr (hmean i)))
      · norm_num
    · intro i
      have hrinv : 0 < (mean i)⁻¹ := inv_pos.mpr (hmean i)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true]
      by_cases hlast : i.1 + 1 < N
      · let nxt : Fin N := ⟨i.1 + 1, hlast⟩
        have hnxt_ne : nxt ≠ i := by
          intro h
          have hv : nxt.1 = i.1 := congrArg Fin.val h
          dsimp [nxt] at hv; omega
        have hnxt_mem : nxt ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hnxt_ne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hnxt_mem]
        have hzero : ∑ x ∈ (Finset.univ.erase i).erase nxt,
            (if i = x then -(mean i)⁻¹ else if x.1 = i.1 + 1 then cont i * (mean i)⁻¹ else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hne1 : x ≠ nxt := (Finset.mem_erase.mp hx).1
          have hne2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hv1 : x.1 ≠ i.1 + 1 := fun h => hne1 (Fin.ext h)
          simp [Ne.symm hne2, hv1]
        have hval : (if i = nxt then -(mean i)⁻¹
            else if nxt.1 = i.1 + 1 then cont i * (mean i)⁻¹ else 0) = cont i * (mean i)⁻¹ := by
          simp [Ne.symm hnxt_ne, nxt]
        rw [hval, hzero, add_zero]
        have hle : cont i * (mean i)⁻¹ ≤ 1 * (mean i)⁻¹ :=
          mul_le_mul_of_nonneg_right (hcont1 i) (le_of_lt hrinv)
        linarith
      · have hzero : ∑ x ∈ Finset.univ.erase i,
            (if i = x then -(mean i)⁻¹ else if x.1 = i.1 + 1 then cont i * (mean i)⁻¹ else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hne : x ≠ i := (Finset.mem_erase.mp hx).1
          have hv : x.1 ≠ i.1 + 1 := by omega
          simp [Ne.symm hne, hv]
        rw [hzero]
        linarith
    · intro C hC
      obtain ⟨i_max, hi_maxC, hmax⟩ := Finset.exists_max_image C Fin.val hC
      have hrinv : 0 < (mean i_max)⁻¹ := inv_pos.mpr (hmean i_max)
      refine ⟨i_max, hi_maxC, ?_⟩
      by_cases hlast : i_max.1 + 1 < N
      · by_cases hpos_c : 0 < cont i_max
        · right
          let nxt : Fin N := ⟨i_max.1 + 1, hlast⟩
          have hnot : nxt ∉ C := by
            intro hmem
            have := hmax nxt hmem
            dsimp [nxt] at this; omega
          have hne : i_max ≠ nxt := by
            intro h
            have hv : i_max.1 = nxt.1 := congrArg Fin.val h
            dsimp [nxt] at hv; omega
          refine ⟨nxt, hnot, ?_⟩
          simp [hne, nxt, mul_pos hpos_c hrinv]
        · left
          have hc0 : cont i_max = 0 := le_antisymm (not_lt.mp hpos_c) (hcont0 i_max)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_max)]
          have hzero : ∑ x ∈ Finset.univ.erase i_max,
              (if i_max = x then -(mean i_max)⁻¹
               else if x.1 = i_max.1 + 1 then cont i_max * (mean i_max)⁻¹ else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            have hne : x ≠ i_max := (Finset.mem_erase.mp hx).1
            simp [Ne.symm hne, hc0]
          simp [hzero, hrinv]
      · left
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_max)]
        have hzero : ∑ x ∈ Finset.univ.erase i_max,
            (if i_max = x then -(mean i_max)⁻¹
             else if x.1 = i_max.1 + 1 then cont i_max * (mean i_max)⁻¹ else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hne : x ≠ i_max := (Finset.mem_erase.mp hx).1
          have hv : x.1 ≠ i_max.1 + 1 := by omega
          simp [Ne.symm hne, hv]
        simp [hzero, hrinv]

lemma coxianRep_isAtomFree (N : ℕ) (hN : 1 ≤ N)
    (mean : Fin N → ℝ) (hmean : ∀ i, 0 < mean i)
    (cont : Fin N → ℝ) (hcont0 : ∀ i, 0 ≤ cont i) (hcont1 : ∀ i, cont i ≤ 1) :
    (coxianRep N hN mean hmean cont hcont0 hcont1).IsAtomFree := by
  unfold PHRep.IsAtomFree coxianRep
  dsimp only
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
  have hrest :
      ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (if x.1 = 0 then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
    have hv : x.1 ≠ 0 := fun h => hne (Fin.ext h)
    simp [hv]
  simp [hrest]

lemma coxianRep_isAcyclic (N : ℕ) (hN : 1 ≤ N)
    (mean : Fin N → ℝ) (hmean : ∀ i, 0 < mean i)
    (cont : Fin N → ℝ) (hcont0 : ∀ i, 0 ≤ cont i) (hcont1 : ∀ i, cont i ≤ 1) :
    IsAcyclic (coxianRep N hN mean hmean cont hcont0 hcont1).T := by
  refine ⟨1, ?_⟩
  intro i j hlt
  change j < i at hlt
  have hij : i ≠ j := ne_of_gt hlt
  have hv : j.1 ≠ i.1 + 1 := by omega
  simp [coxianRep, hij, hv]

lemma coxianRep_rawMoment_eq_zero_entry (N : ℕ) (hN : 1 ≤ N)
    (mean : Fin N → ℝ) (hmean : ∀ i, 0 < mean i)
    (cont : Fin N → ℝ) (hcont0 : ∀ i, 0 ≤ cont i) (hcont1 : ∀ i, cont i ≤ 1) (k : ℕ) :
    (coxianRep N hN mean hmean cont hcont0 hcont1).rawMoment (k + 1) =
      PHRep.momentVec (coxianRep N hN mean hmean cont hcont0 hcont1).T (k + 1) ⟨0, by omega⟩ := by
  let P := coxianRep N hN mean hmean cont hcont0 hcont1
  change P.α ⬝ᵥ PHRep.momentVec P.T (k + 1) = _
  unfold dotProduct
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
  have hrest : ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
      P.α x * PHRep.momentVec P.T (k + 1) x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
    have hv : x.1 ≠ 0 := fun h => hne (Fin.ext h)
    simp [P, coxianRep, hv]
  rw [hrest, add_zero]
  simp [P, coxianRep]

/-- Backward-recurrence characterization of `momentVec` for `coxianRep`. -/
lemma coxianRep_momentVec_succ_eq (N : ℕ) (hN : 1 ≤ N)
    (mean : Fin N → ℝ) (hmean : ∀ i, 0 < mean i)
    (cont : Fin N → ℝ) (hcont0 : ∀ i, 0 ≤ cont i) (hcont1 : ∀ i, cont i ≤ 1)
    (k : ℕ) (v : Fin N → ℝ)
    (hv : ∀ i : Fin N,
      v i = ((k + 1 : ℝ)) * mean i *
          PHRep.momentVec (coxianRep N hN mean hmean cont hcont0 hcont1).T k i +
        if h : i.1 + 1 < N then cont i * v ⟨i.1 + 1, h⟩ else 0) :
    PHRep.momentVec (coxianRep N hN mean hmean cont hcont0 hcont1).T (k + 1) = v := by
  let P := coxianRep N hN mean hmean cont hcont0 hcont1
  apply sub_eq_zero.mp
  apply P.subgen.eq_zero_of_neg_mulVec_eq_zero
  rw [Matrix.mulVec_sub, PHRep.neg_mulVec_momentVec P.subgen k]
  ext i
  rw [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  have hrow : ((-P.T) *ᵥ v) i =
      (mean i)⁻¹ * (v i - if h : i.1 + 1 < N then cont i * v ⟨i.1 + 1, h⟩ else 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply]
    simp only [P, coxianRep]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [ite_true, neg_neg]
    by_cases hlast : i.1 + 1 < N
    · let nxt : Fin N := ⟨i.1 + 1, hlast⟩
      have hnxt_ne : nxt ≠ i := by
        intro h
        have hv1 : nxt.1 = i.1 := congrArg Fin.val h
        dsimp [nxt] at hv1; omega
      have hnxt_mem : nxt ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hnxt_ne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hnxt_mem]
      have hzero : ∑ x ∈ (Finset.univ.erase i).erase nxt,
          -(if i = x then -(mean i)⁻¹
            else if x.1 = i.1 + 1 then cont i * (mean i)⁻¹ else 0) * v x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hne1 : x ≠ nxt := (Finset.mem_erase.mp hx).1
        have hne2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hv1 : x.1 ≠ i.1 + 1 := fun h => hne1 (Fin.ext h)
        simp [Ne.symm hne2, hv1]
      simp only [hlast, dite_true, Ne.symm hnxt_ne, ite_false, hzero, add_zero]
      have hv_nxt : nxt.1 = i.1 + 1 := rfl
      simp only [hv_nxt, ite_true]
      dsimp [nxt]
      ring
    · have hzero : ∑ x ∈ Finset.univ.erase i,
          -(if i = x then -(mean i)⁻¹
            else if x.1 = i.1 + 1 then cont i * (mean i)⁻¹ else 0) * v x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        have hv1 : x.1 ≠ i.1 + 1 := by omega
        simp [Ne.symm hne, hv1]
      simp only [hlast, dite_false, hzero, add_zero]
      ring
  rw [hrow]
  have hvi := hv i
  have hdiff : v i - (if h : i.1 + 1 < N then cont i * v ⟨i.1 + 1, h⟩ else 0) =
      ((k + 1 : ℝ)) * mean i * PHRep.momentVec P.T k i := by linarith
  rw [hdiff]
  have hne : mean i ≠ 0 := ne_of_gt (hmean i)
  field_simp
  ring

/-! ### Concrete Rational 4-Phase Atom-Free Realization of `(4, 24, 200)` -/

/-- Explicit rational 4-phase atom-free Coxian realization from `README.md` matching `(4, 24, 200)`:
holding means `(116/43, 1/2, 1/2, 1/2)` and continuation probabilities `(128/129, 1, 5/8)`. -/
noncomputable def rational4Phase200Rep : PHRep 4 :=
  coxianRep 4 (by decide)
    ![116 / 43, 1 / 2, 1 / 2, 1 / 2]
    (fun i => by fin_cases i <;> norm_num)
    ![128 / 129, 1, 5 / 8, 0]
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)

theorem rational4Phase200Rep_moments :
    rational4Phase200Rep.IsAtomFree ∧
    IsAcyclic rational4Phase200Rep.T ∧
    rational4Phase200Rep.m1 = 4 ∧
    rational4Phase200Rep.m2 = 24 ∧
    rational4Phase200Rep.m3 = 200 := by
  have hv1 : PHRep.momentVec rational4Phase200Rep.T 1 = ![4, 21 / 16, 13 / 16, 1 / 2] := by
    apply coxianRep_momentVec_succ_eq
    intro i
    fin_cases i <;> simp [PHRep.momentVec, onesVec] <;> norm_num
  have hv2 : PHRep.momentVec rational4Phase200Rep.T 2 = ![24, 39 / 16, 9 / 8, 1 / 2] := by
    apply coxianRep_momentVec_succ_eq
    intro i
    have hv1i := congrFun hv1 i
    unfold rational4Phase200Rep at hv1i
    rw [hv1i]
    fin_cases i <;> simp <;> norm_num
  have hv3 : PHRep.momentVec rational4Phase200Rep.T 3 = ![200, 93 / 16, 69 / 32, 3 / 4] := by
    apply coxianRep_momentVec_succ_eq
    intro i
    have hv2i := congrFun hv2 i
    unfold rational4Phase200Rep at hv2i
    rw [hv2i]
    fin_cases i <;> simp <;> norm_num
  refine ⟨coxianRep_isAtomFree _ _ _ _ _ _ _, coxianRep_isAcyclic _ _ _ _ _ _ _, ?_, ?_, ?_⟩
  · rw [PHRep.m1, rational4Phase200Rep, coxianRep_rawMoment_eq_zero_entry]
    change PHRep.momentVec rational4Phase200Rep.T 1 0 = 4
    rw [hv1]; simp
  · rw [PHRep.m2, rational4Phase200Rep, coxianRep_rawMoment_eq_zero_entry]
    change PHRep.momentVec rational4Phase200Rep.T 2 0 = 24
    rw [hv2]; simp
  · rw [PHRep.m3, rational4Phase200Rep, coxianRep_rawMoment_eq_zero_entry]
    change PHRep.momentVec rational4Phase200Rep.T 3 0 = 200
    rw [hv3]; simp

/-! ### Same-Order Acyclic Equivalence at Orders `n = 1` and `n = 2` -/

/-- Every `1 × 1` matrix is trivially acyclic (no off-diagonal pairs exist). -/
lemma isAcyclic_one (T : Matrix (Fin 1) (Fin 1) ℝ) : IsAcyclic T :=
  ⟨1, fun i j hlt => absurd (Subsingleton.elim i j) (ne_of_gt hlt)⟩

/-- At order `n = 1`, `PH(1)` and `APH(1)` three-moment realizability coincide under both atom
conventions. -/
theorem matchesAPH_iff_matchesPH_one (allowAtom : Bool) (μ₁ μ₂ μ₃ : ℝ) :
    MatchesAPH allowAtom 1 μ₁ μ₂ μ₃ ↔ MatchesPH allowAtom 1 μ₁ μ₂ μ₃ := by
  constructor
  · exact matchesAPH_imp_matchesPH
  · rintro ⟨P, hadm, h1, h2, h3⟩
    exact ⟨P, hadm, isAcyclic_one P.T, h1, h2, h3⟩

/-- Cayley–Hamilton moment equations for any `2`-state `PHRep 2` in terms of
`tr = -T 0 0 - T 1 1`, `det = T 0 0 * T 1 1 - T 0 1 * T 1 0`, `s = P.α 0 + P.α 1`, and
initial mean exit rate `d = P.α 0 * (-T 0 0 - T 0 1) + P.α 1 * (-T 1 0 - T 1 1)`. -/
private lemma ph2_moments_invariants (P : PHRep 2) :
    let tr := -P.T 0 0 - P.T 1 1
    let det := P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0
    let s := P.α 0 + P.α 1
    let d := P.α 0 * (-P.T 0 0 - P.T 0 1) + P.α 1 * (-P.T 1 0 - P.T 1 1)
    0 < det ∧
    det * P.m1 = tr * s - d ∧
    det * P.m2 = 2 * tr * P.m1 - 2 * s ∧
    det * P.m3 = 3 * tr * P.m2 - 6 * P.m1 := by
  let a := -P.T 0 0
  let b := -P.T 1 1
  let u := P.T 0 1
  let v := P.T 1 0
  have ha_pos : 0 < a := neg_pos.mpr (P.subgen.diag_neg 0)
  have hb_pos : 0 < b := neg_pos.mpr (P.subgen.diag_neg 1)
  have hu_nonneg : 0 ≤ u := P.subgen.offDiag_nonneg 0 1 (by decide)
  have hv_nonneg : 0 ≤ v := P.subgen.offDiag_nonneg 1 0 (by decide)
  have hrow0 : u ≤ a := by
    have h := P.subgen.rowSum_nonpos 0
    rw [Fin.sum_univ_two] at h
    dsimp [a, u]; linarith
  have hrow1 : v ≤ b := by
    have h := P.subgen.rowSum_nonpos 1
    rw [Fin.sum_univ_two] at h
    dsimp [b, v]; linarith
  have hdet_nonneg : 0 ≤ P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0 := by
    have huv_le : u * v ≤ a * b := mul_le_mul hrow0 hrow1 hv_nonneg (le_of_lt ha_pos)
    have : P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0 = a * b - u * v := by dsimp [a, b, u, v]; ring
    linarith
  have hdet_ne : P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0 ≠ 0 := by
    have hunit := P.subgen.isUnit_neg_det
    rw [Matrix.det_fin_two] at hunit
    simp only [Matrix.neg_apply] at hunit
    have hd : (-P.T 0 0 * -P.T 1 1 - -P.T 0 1 * -P.T 1 0) ≠ 0 := IsUnit.ne_zero hunit
    intro h0
    apply hd
    linarith
  have hdet_pos : 0 < P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0 :=
    lt_of_le_of_ne hdet_nonneg (Ne.symm hdet_ne)
  -- Explicit equations `(-P.T) *ᵥ momentVec P.T (k + 1) = (k + 1) • momentVec P.T k` for `k = 0, 1, 2`
  have hr : ∀ (k : ℕ),
      (-P.T 0 0 * PHRep.momentVec P.T (k + 1) 0 - P.T 0 1 * PHRep.momentVec P.T (k + 1) 1 =
        ((k + 1 : ℝ)) * PHRep.momentVec P.T k 0) ∧
      (-P.T 1 0 * PHRep.momentVec P.T (k + 1) 0 - P.T 1 1 * PHRep.momentVec P.T (k + 1) 1 =
        ((k + 1 : ℝ)) * PHRep.momentVec P.T k 1) := by
    intro k
    have h0 := congrFun (PHRep.neg_mulVec_momentVec P.subgen k) 0
    have h1 := congrFun (PHRep.neg_mulVec_momentVec P.subgen k) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.neg_apply,
      Pi.smul_apply, smul_eq_mul] at h0 h1
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hr00, hr01⟩ := hr 0
  obtain ⟨hr10, hr11⟩ := hr 1
  obtain ⟨hr20, hr21⟩ := hr 2
  have hm00 : PHRep.momentVec P.T 0 0 = 1 := rfl
  have hm01 : PHRep.momentVec P.T 0 1 = 1 := rfl
  rw [hm00] at hr00
  rw [hm01] at hr01
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hr00 hr01 hr10 hr11 hr20 hr21
  have hm1_def : P.m1 = P.α 0 * PHRep.momentVec P.T (0 + 1) 0 +
      P.α 1 * PHRep.momentVec P.T (0 + 1) 1 := by
    simp [PHRep.m1, PHRep.rawMoment, dotProduct, Fin.sum_univ_two]
  have hm2_def : P.m2 = P.α 0 * PHRep.momentVec P.T (1 + 1) 0 +
      P.α 1 * PHRep.momentVec P.T (1 + 1) 1 := by
    simp [PHRep.m2, PHRep.rawMoment, dotProduct, Fin.sum_univ_two]
  have hm3_def : P.m3 = P.α 0 * PHRep.momentVec P.T (2 + 1) 0 +
      P.α 1 * PHRep.momentVec P.T (2 + 1) 1 := by
    simp [PHRep.m3, PHRep.rawMoment, dotProduct, Fin.sum_univ_two]
  -- Solve `2 × 2` Cramer's rule in each step:
  -- Notice `det * w_{k+1, 0} = -T 1 1 * ((k+1)*w_{k,0}) + T 0 1 * ((k+1)*w_{k,1})`
  -- and    `det * w_{k+1, 1} =  T 1 0 * ((k+1)*w_{k,0}) - T 0 0 * ((k+1)*w_{k,1})`!
  dsimp only
  refine ⟨hdet_pos, ?_, ?_, ?_⟩
  · rw [hm1_def]
    have hc0 : (P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (0 + 1) 0 =
        -P.T 1 1 * (-P.T 0 0 * PHRep.momentVec P.T (0 + 1) 0 - P.T 0 1 * PHRep.momentVec P.T (0 + 1) 1) +
         P.T 0 1 * (-P.T 1 0 * PHRep.momentVec P.T (0 + 1) 0 - P.T 1 1 * PHRep.momentVec P.T (0 + 1) 1) := by
      ring
    have hc1 : (P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (0 + 1) 1 =
         P.T 1 0 * (-P.T 0 0 * PHRep.momentVec P.T (0 + 1) 0 - P.T 0 1 * PHRep.momentVec P.T (0 + 1) 1) -
         P.T 0 0 * (-P.T 1 0 * PHRep.momentVec P.T (0 + 1) 0 - P.T 1 1 * PHRep.momentVec P.T (0 + 1) 1) := by
      ring
    rw [hr00, hr01] at hc0 hc1
    have he0 : P.α 0 * ((P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (0 + 1) 0) =
        P.α 0 * (-P.T 1 1 * ((0 + 1) * 1) + P.T 0 1 * ((0 + 1) * 1)) := by
      rw [hc0]
    have he1 : P.α 1 * ((P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (0 + 1) 1) =
        P.α 1 * (P.T 1 0 * ((0 + 1) * 1) - P.T 0 0 * ((0 + 1) * 1)) := by
      rw [hc1]
    linarith
  · rw [hm2_def, hm1_def]
    have hc0 : (P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (1 + 1) 0 =
        -P.T 1 1 * (-P.T 0 0 * PHRep.momentVec P.T (1 + 1) 0 - P.T 0 1 * PHRep.momentVec P.T (1 + 1) 1) +
         P.T 0 1 * (-P.T 1 0 * PHRep.momentVec P.T (1 + 1) 0 - P.T 1 1 * PHRep.momentVec P.T (1 + 1) 1) := by
      ring
    have hc1 : (P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (1 + 1) 1 =
         P.T 1 0 * (-P.T 0 0 * PHRep.momentVec P.T (1 + 1) 0 - P.T 0 1 * PHRep.momentVec P.T (1 + 1) 1) -
         P.T 0 0 * (-P.T 1 0 * PHRep.momentVec P.T (1 + 1) 0 - P.T 1 1 * PHRep.momentVec P.T (1 + 1) 1) := by
      ring
    rw [hr10, hr11] at hc0 hc1
    -- Also note `-T 1 1 * w1_0 + T 0 1 * w1_1 = tr * w1_0 - (-T 0 0 * w1_0 - T 0 1 * w1_1) = tr * w1_0 - 1`!
    have he0 : P.α 0 * ((P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (1 + 1) 0) =
        P.α 0 * (2 * (-P.T 0 0 - P.T 1 1) * PHRep.momentVec P.T (0 + 1) 0 -
          2 * (-P.T 0 0 * PHRep.momentVec P.T (0 + 1) 0 - P.T 0 1 * PHRep.momentVec P.T (0 + 1) 1)) := by
      rw [hc0]; ring
    have he1 : P.α 1 * ((P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (1 + 1) 1) =
        P.α 1 * (2 * (-P.T 0 0 - P.T 1 1) * PHRep.momentVec P.T (0 + 1) 1 -
          2 * (-P.T 1 0 * PHRep.momentVec P.T (0 + 1) 0 - P.T 1 1 * PHRep.momentVec P.T (0 + 1) 1)) := by
      rw [hc1]; ring
    rw [hr00] at he0
    rw [hr01] at he1
    linarith
  · rw [hm3_def, hm2_def, hm1_def]
    have hc0 : (P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (2 + 1) 0 =
        -P.T 1 1 * (-P.T 0 0 * PHRep.momentVec P.T (2 + 1) 0 - P.T 0 1 * PHRep.momentVec P.T (2 + 1) 1) +
         P.T 0 1 * (-P.T 1 0 * PHRep.momentVec P.T (2 + 1) 0 - P.T 1 1 * PHRep.momentVec P.T (2 + 1) 1) := by
      ring
    have hc1 : (P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (2 + 1) 1 =
         P.T 1 0 * (-P.T 0 0 * PHRep.momentVec P.T (2 + 1) 0 - P.T 0 1 * PHRep.momentVec P.T (2 + 1) 1) -
         P.T 0 0 * (-P.T 1 0 * PHRep.momentVec P.T (2 + 1) 0 - P.T 1 1 * PHRep.momentVec P.T (2 + 1) 1) := by
      ring
    rw [hr20, hr21] at hc0 hc1
    have he0 : P.α 0 * ((P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (2 + 1) 0) =
        P.α 0 * (3 * (-P.T 0 0 - P.T 1 1) * PHRep.momentVec P.T (1 + 1) 0 -
          3 * (-P.T 0 0 * PHRep.momentVec P.T (1 + 1) 0 - P.T 0 1 * PHRep.momentVec P.T (1 + 1) 1)) := by
      rw [hc0]; ring
    have he1 : P.α 1 * ((P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0) * PHRep.momentVec P.T (2 + 1) 1) =
        P.α 1 * (3 * (-P.T 0 0 - P.T 1 1) * PHRep.momentVec P.T (1 + 1) 1 -
          3 * (-P.T 1 0 * PHRep.momentVec P.T (1 + 1) 0 - P.T 1 1 * PHRep.momentVec P.T (1 + 1) 1)) := by
      rw [hc1]; ring
    rw [hr10] at he0
    rw [hr11] at he1
    linarith

/-- At order `n = 2`, every `PH(2)` representation admits an exact same-order `APH(2)` moment match
under the same initial-atom convention (`allowAtom = false` or `allowAtom = true`). -/
theorem matchesAPH_iff_matchesPH_two (allowAtom : Bool) (μ₁ μ₂ μ₃ : ℝ) :
    MatchesAPH allowAtom 2 μ₁ μ₂ μ₃ ↔ MatchesPH allowAtom 2 μ₁ μ₂ μ₃ := by
  constructor
  · exact matchesAPH_imp_matchesPH
  · rintro ⟨P, hadm, rfl, rfl, rfl⟩
    let s : ℝ := P.α 0 + P.α 1
    have hs_nonneg : 0 ≤ s := add_nonneg (P.α_nonneg 0) (P.α_nonneg 1)
    have hs_le1 : s ≤ 1 := by
      have := P.α_sum_le_one
      rwa [Fin.sum_univ_two] at this
    rcases eq_or_lt_of_le hs_nonneg with hs0_symm | hs_pos
    · -- Zero initial mass (`s = 0`): only possible when `allowAtom = true`!
      have hs0 : s = 0 := hs0_symm.symm
      have hα0 : P.α 0 = 0 := by linarith [P.α_nonneg 0, P.α_nonneg 1]
      have hα1 : P.α 1 = 0 := by linarith [P.α_nonneg 0, P.α_nonneg 1]
      cases allowAtom
      · exfalso
        change P.IsAtomFree at hadm
        unfold PHRep.IsAtomFree at hadm
        rw [Fin.sum_univ_two, hα0, hα1] at hadm
        norm_num at hadm
      · let E0 := (erlangRep 2 (by decide) 1 zero_lt_one).thin 0 le_rfl zero_le_one
        have hPm : ∀ k : ℕ, P.rawMoment (k + 1) = 0 := by
          intro k
          simp [PHRep.rawMoment, dotProduct, Fin.sum_univ_two, hα0, hα1]
        refine ⟨E0, trivial, erlangRep_isAcyclic 2 (by decide) 1 zero_lt_one, ?_, ?_, ?_⟩
        · rw [PHRep.m1, PHRep.thin_rawMoment_succ, zero_mul]; exact (hPm 0).symm
        · rw [PHRep.m2, PHRep.thin_rawMoment_succ, zero_mul]; exact (hPm 1).symm
        · rw [PHRep.m3, PHRep.thin_rawMoment_succ, zero_mul]; exact (hPm 2).symm
    · -- Positive initial mass `0 < s ≤ 1`: `2 × 2` eigenvalue Coxian reduction!
      obtain ⟨hdet_pos, hP1, hP2, hP3⟩ := ph2_moments_invariants P
      let a := -P.T 0 0
      let b := -P.T 1 1
      let u := P.T 0 1
      let v := P.T 1 0
      have ha_pos : 0 < a := neg_pos.mpr (P.subgen.diag_neg 0)
      have hb_pos : 0 < b := neg_pos.mpr (P.subgen.diag_neg 1)
      have hu_nonneg : 0 ≤ u := P.subgen.offDiag_nonneg 0 1 (by decide)
      have hv_nonneg : 0 ≤ v := P.subgen.offDiag_nonneg 1 0 (by decide)
      have he0_nonneg : 0 ≤ a - u := by
        have h := P.subgen.rowSum_nonpos 0
        rw [Fin.sum_univ_two] at h; dsimp [a, u]; linarith
      have he1_nonneg : 0 ≤ b - v := by
        have h := P.subgen.rowSum_nonpos 1
        rw [Fin.sum_univ_two] at h; dsimp [b, v]; linarith
      let tr := a + b
      let det := a * b - u * v
      have hdet_eq : det = P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0 := by dsimp [det, a, b, u, v]; ring
      have hdet_pos' : 0 < det := by rwa [hdet_eq]
      let disc := (a - b) ^ 2 + 4 * u * v
      have hdisc_nonneg : 0 ≤ disc := add_nonneg (sq_nonneg _) (by positivity)
      let ρ := (tr + Real.sqrt disc) / 2
      let σ := (tr - Real.sqrt disc) / 2
      have hρ_pos : 0 < ρ := by
        dsimp [ρ, tr]; linarith [Real.sqrt_nonneg disc]
      have hρσ : ρ * σ = det := by
        dsimp [ρ, σ, tr, det]
        have hsq : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
        have : ((a + b + Real.sqrt disc) / 2) * ((a + b - Real.sqrt disc) / 2) =
            ((a + b) ^ 2 - (Real.sqrt disc) ^ 2) / 4 := by ring
        rw [this, hsq]
        dsimp [disc]
        ring
      have hσ_pos : 0 < σ := pos_of_mul_pos_right (by rwa [hρσ]) (le_of_lt hρ_pos)
      have hsqrt_ge_ab : a - b ≤ Real.sqrt disc := by
        by_cases hab : a - b ≤ 0
        · exact le_trans hab (Real.sqrt_nonneg _)
        · push Not at hab
          rw [← Real.sqrt_sq (le_of_lt hab)]
          apply Real.sqrt_le_sqrt
          dsimp [disc]
          linarith [mul_nonneg hu_nonneg hv_nonneg]
      have hsqrt_ge_ba : b - a ≤ Real.sqrt disc := by
        by_cases hba : b - a ≤ 0
        · exact le_trans hba (Real.sqrt_nonneg _)
        · push Not at hba
          rw [← Real.sqrt_sq (le_of_lt hba)]
          apply Real.sqrt_le_sqrt
          dsimp [disc]
          have : (b - a) ^ 2 = (a - b) ^ 2 := by ring
          rw [this]
          linarith [mul_nonneg hu_nonneg hv_nonneg]
      have ha_le_ρ : a ≤ ρ := by dsimp [ρ, tr]; linarith
      have hb_le_ρ : b ≤ ρ := by dsimp [ρ, tr]; linarith
      -- Conditional initial mean exit rate `d0 = (α₀(a - u) + α₁(b - v)) / s ∈ [0, ρ]`
      let d_raw := P.α 0 * (a - u) + P.α 1 * (b - v)
      let d0 := d_raw / s
      have hd0_nonneg : 0 ≤ d0 :=
        div_nonneg (add_nonneg (mul_nonneg (P.α_nonneg 0) he0_nonneg)
          (mul_nonneg (P.α_nonneg 1) he1_nonneg)) (le_of_lt hs_pos)
      have hd0_le_ρ : d0 ≤ ρ := by
        dsimp [d0]
        rw [div_le_iff₀ hs_pos]
        have h0 : P.α 0 * (a - u) ≤ P.α 0 * ρ :=
          mul_le_mul_of_nonneg_left (by linarith) (P.α_nonneg 0)
        have h1 : P.α 1 * (b - v) ≤ P.α 1 * ρ :=
          mul_le_mul_of_nonneg_left (by linarith) (P.α_nonneg 1)
        dsimp [d_raw, s]
        linarith
      let q := 1 - d0 / ρ
      have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hρ_pos).mpr hd0_le_ρ)
      have hq1 : q ≤ 1 := by dsimp [q]; linarith [div_nonneg hd0_nonneg (le_of_lt hρ_pos)]
      let C0 : PHRep 2 := coxianRep 2 (by decide)
        ![ρ⁻¹, σ⁻¹]
        (fun i => by fin_cases i <;> simp [inv_pos, hρ_pos, hσ_pos])
        ![q, 0]
        (fun i => by fin_cases i <;> simp [hq0])
        (fun i => by fin_cases i <;> simp [hq1])
      let C : PHRep 2 := C0.thin s (le_of_lt hs_pos) hs_le1
      obtain ⟨_, hC1, hC2, hC3⟩ := ph2_moments_invariants C
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
      have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have htr_C : -C.T 0 0 - C.T 1 1 = -P.T 0 0 - P.T 1 1 := by
        change -C0.T 0 0 - C0.T 1 1 = a + b
        simp only [C0, coxianRep]
        dsimp [ρ, σ, tr]
        norm_num
        ring
      have hdet_C : C.T 0 0 * C.T 1 1 - C.T 0 1 * C.T 1 0 =
          P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0 := by
        rw [← hdet_eq, ← hρσ]
        change C0.T 0 0 * C0.T 1 1 - C0.T 0 1 * C0.T 1 0 = ρ * σ
        simp [C0, coxianRep]
      have hs_C : C.α 0 + C.α 1 = s := by
        simp [C, C0, PHRep.thin, coxianRep]
      have hd_C : C.α 0 * (-C.T 0 0 - C.T 0 1) + C.α 1 * (-C.T 1 0 - C.T 1 1) =
          P.α 0 * (-P.T 0 0 - P.T 0 1) + P.α 1 * (-P.T 1 0 - P.T 1 1) := by
        have hd_eq : P.α 0 * (-P.T 0 0 - P.T 0 1) + P.α 1 * (-P.T 1 0 - P.T 1 1) = d_raw := by
          dsimp [d_raw, a, b, u, v]; ring
        rw [hd_eq]
        change (s * C0.α 0) * (-C0.T 0 0 - C0.T 0 1) +
            (s * C0.α 1) * (-C0.T 1 0 - C0.T 1 1) = d_raw
        simp only [C0, coxianRep]
        norm_num
        dsimp [q, d0]
        field_simp
        ring
      rw [htr_C, hdet_C, hs_C, hd_C] at hC1
      rw [htr_C, hdet_C, hs_C] at hC2
      rw [htr_C, hdet_C] at hC3
      have hdet_ne : P.T 0 0 * P.T 1 1 - P.T 0 1 * P.T 1 0 ≠ 0 := ne_of_gt hdet_pos
      have hm1_eq : C.m1 = P.m1 :=
        mul_left_cancel₀ hdet_ne (hC1.trans hP1.symm)
      rw [hm1_eq] at hC2 hC3
      have hm2_eq : C.m2 = P.m2 :=
        mul_left_cancel₀ hdet_ne (hC2.trans hP2.symm)
      rw [hm2_eq] at hC3
      have hm3_eq : C.m3 = P.m3 :=
        mul_left_cancel₀ hdet_ne (hC3.trans hP3.symm)
      have hC_acyc : IsAcyclic C.T := by
        change IsAcyclic C0.T
        exact coxianRep_isAcyclic _ _ _ _ _ _ _
      refine ⟨C, ?_, hC_acyc, hm1_eq, hm2_eq, hm3_eq⟩
      cases allowAtom
      · change C.IsAtomFree
        change P.IsAtomFree at hadm
        unfold PHRep.IsAtomFree at hadm ⊢
        rw [Fin.sum_univ_two] at hadm ⊢
        have hs1 : s = 1 := hadm
        rw [hs_C, hs1]
      · trivial

/-! ### Constructive `(n + 1)`-Phase Atom-Free Realizations (Families A and B) -/

/-- Third raw moment `M_A(b) = 3 b x + c_n (x - 2 b)^2 / (1 - b)` of unit-mean Family A. -/
noncomputable def familyAM3 (n : ℕ) (x b : ℝ) : ℝ :=
  3 * b * x + (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (x - 2 * b) ^ 2 / (1 - b)

/-- Optional-tail mean `h(z) = (x - 2 z + ((n - 1)/n) z^2) / (2 (1 - z))` of unit-mean Family B. -/
noncomputable def familyBH (n : ℕ) (x z : ℝ) : ℝ :=
  (x - 2 * z + (((n : ℝ) - 1) / (n : ℝ)) * z ^ 2) / (2 * (1 - z))

/-- Third raw moment `M_B(z)` of unit-mean Family B. -/
noncomputable def familyBM3 (n : ℕ) (x z : ℝ) : ℝ :=
  let h := familyBH n x z
  ((((n : ℝ) + 1) * ((n : ℝ) + 2)) / (n : ℝ) ^ 2) * z ^ 3 +
    3 * (((n : ℝ) + 1) / (n : ℝ)) * z ^ 2 * (1 - z) +
    6 * z * (1 - z) * h +
    6 * (1 - z) * h ^ 2

/-- Unit-mean Family A realization: for `n ≥ 1`, `0 < b < 1`, and
`2 b + ((n + 1) / n) (1 - b)^2 ≤ x`, `(1, x, familyAM3 n x b)` is realized by an atom-free
acyclic `(n + 1)`-phase Coxian representation. -/
lemma familyA_unit_realization {n : ℕ} (hn : 1 ≤ n) {x b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1)
    (hfeas : 2 * b + ((n + 1 : ℝ) / n) * (1 - b) ^ 2 ≤ x) :
    MatchesAPH false (n + 1) 1 x (familyAM3 n x b) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
  have h1b_pos : 0 < 1 - b := by linarith
  have h1b_ne : 1 - b ≠ 0 := ne_of_gt h1b_pos
  have hxb_ge : ((n + 1 : ℝ) / n) * (1 - b) ^ 2 ≤ x - 2 * b := by linarith
  have hxb_pos : 0 < x - 2 * b :=
    lt_of_lt_of_le (mul_pos (div_pos hn1_pos hn_pos) (sq_pos_of_pos h1b_pos)) hxb_ge
  let a : ℝ := (x - 2 * b) / (((n : ℝ) + 1) * (1 - b))
  have ha_pos : 0 < a := div_pos hxb_pos (mul_pos hn1_pos h1b_pos)
  have hna_pos : 0 < (n : ℝ) * a := mul_pos hn_pos ha_pos
  let qA : ℝ := (1 - b) / ((n : ℝ) * a)
  have hqA0 : 0 ≤ qA := div_nonneg (le_of_lt h1b_pos) (le_of_lt hna_pos)
  have hqA1 : qA ≤ 1 := by
    dsimp [qA]
    rw [div_le_one hna_pos]
    dsimp [a]
    have hmul := mul_le_mul_of_nonneg_left hxb_ge (le_of_lt hn_pos)
    have hcl : (n : ℝ) * (((n + 1 : ℝ) / n) * (1 - b) ^ 2) = ((n : ℝ) + 1) * (1 - b) ^ 2 := by
      field_simp
    rw [hcl] at hmul
    rw [mul_div_assoc', le_div_iff₀ (mul_pos hn1_pos h1b_pos)]
    nlinarith
  let mean : Fin (n + 1) → ℝ := Fin.cases b (fun _ => a)
  let cont : Fin (n + 1) → ℝ := Fin.cases qA (fun _ => 1)
  have hmean : ∀ i, 0 < mean i := by
    intro i; refine Fin.cases ?_ ?_ i
    · exact hb0
    · intro _; exact ha_pos
  have hcont0 : ∀ i, 0 ≤ cont i := by
    intro i; refine Fin.cases ?_ ?_ i
    · exact hqA0
    · intro _; dsimp [cont]; norm_num
  have hcont1 : ∀ i, cont i ≤ 1 := by
    intro i; refine Fin.cases ?_ ?_ i
    · exact hqA1
    · intro _; dsimp [cont]; norm_num
  let P := coxianRep (n + 1) (by omega) mean hmean cont hcont0 hcont1
  let v1 : Fin (n + 1) → ℝ := Fin.cases 1 (fun j : Fin n => ((n - j.1 : ℕ) : ℝ) * a)
  let v2 : Fin (n + 1) → ℝ :=
    Fin.cases x (fun j : Fin n => ((n - j.1 : ℕ) : ℝ) * (((n - j.1 : ℕ) : ℝ) + 1) * a ^ 2)
  let v3 : Fin (n + 1) → ℝ :=
    Fin.cases (familyAM3 n x b) (fun j : Fin n =>
      ((n - j.1 : ℕ) : ℝ) * (((n - j.1 : ℕ) : ℝ) + 1) * (((n - j.1 : ℕ) : ℝ) + 2) * a ^ 3)
  have hv1 : PHRep.momentVec P.T 1 = v1 := by
    apply coxianRep_momentVec_succ_eq
    intro i
    refine Fin.cases ?_ ?_ i
    · have h0 : (0 : Fin (n + 1)).1 + 1 < n + 1 := by simp; omega
      simp only [Fin.cases_zero, v1, mean, cont, PHRep.momentVec, onesVec,
        Nat.cast_zero, zero_add, one_mul, mul_one, h0, dite_true]
      have hnxt : (⟨(0 : Fin (n + 1)).1 + 1, h0⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ := rfl
      rw [hnxt, Fin.cases_succ]
      simp only [Nat.sub_zero]
      dsimp [qA]
      have hna_ne : (n : ℝ) * a ≠ 0 := ne_of_gt hna_pos
      field_simp
      ring
    · intro j
      simp only [Fin.cases_succ, v1, mean, cont, PHRep.momentVec, onesVec,
        Nat.cast_zero, zero_add, one_mul, mul_one]
      by_cases h : j.succ.1 + 1 < n + 1
      · have hj : j.1 + 1 < n := by simp [Fin.val_succ] at h; omega
        have hnxt : (⟨j.succ.1 + 1, h⟩ : Fin (n + 1)) = (⟨j.1 + 1, hj⟩ : Fin n).succ := by
          ext; simp [Fin.val_succ]
        simp only [h, dite_true, hnxt, Fin.cases_succ]
        have hcast : ((n - j.1 : ℕ) : ℝ) = ((n - (j.1 + 1) : ℕ) : ℝ) + 1 := by
          have : n - j.1 = (n - (j.1 + 1)) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]; ring
      · have hlast : n - j.1 = 1 := by simp [Fin.val_succ] at h; omega
        simp only [h, dite_false, hlast, Nat.cast_one]
        ring
  have hv2 : PHRep.momentVec P.T 2 = v2 := by
    apply coxianRep_momentVec_succ_eq
    intro i
    have hv1i := congrFun hv1 i
    unfold P at hv1i
    rw [hv1i]
    refine Fin.cases ?_ ?_ i
    · have h0 : (0 : Fin (n + 1)).1 + 1 < n + 1 := by simp; omega
      simp only [Fin.cases_zero, v1, v2, mean, cont, Nat.cast_one, mul_one, h0, dite_true]
      have hnxt : (⟨(0 : Fin (n + 1)).1 + 1, h0⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ := rfl
      rw [hnxt, Fin.cases_succ]
      simp only [Nat.sub_zero]
      dsimp [qA, a]
      have hxb_ne : x - 2 * b ≠ 0 := ne_of_gt hxb_pos
      field_simp
      ring
    · intro j
      simp only [Fin.cases_succ, v1, v2, mean, cont, Nat.cast_one]
      by_cases h : j.succ.1 + 1 < n + 1
      · have hj : j.1 + 1 < n := by simp [Fin.val_succ] at h; omega
        have hnxt : (⟨j.succ.1 + 1, h⟩ : Fin (n + 1)) = (⟨j.1 + 1, hj⟩ : Fin n).succ := by
          ext; simp [Fin.val_succ]
        simp only [h, dite_true, hnxt, Fin.cases_succ]
        have hcast : ((n - j.1 : ℕ) : ℝ) = ((n - (j.1 + 1) : ℕ) : ℝ) + 1 := by
          have : n - j.1 = (n - (j.1 + 1)) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]; ring
      · have hlast : n - j.1 = 1 := by simp [Fin.val_succ] at h; omega
        simp only [h, dite_false, hlast, Nat.cast_one]
        ring
  have hv3 : PHRep.momentVec P.T 3 = v3 := by
    apply coxianRep_momentVec_succ_eq
    intro i
    have hv2i := congrFun hv2 i
    unfold P at hv2i
    rw [hv2i]
    refine Fin.cases ?_ ?_ i
    · have h0 : (0 : Fin (n + 1)).1 + 1 < n + 1 := by simp; omega
      simp only [Fin.cases_zero, v2, v3, mean, cont, Nat.cast_ofNat, h0, dite_true]
      have hnxt : (⟨(0 : Fin (n + 1)).1 + 1, h0⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ := rfl
      rw [hnxt, Fin.cases_succ]
      simp only [Nat.sub_zero]
      unfold familyAM3
      dsimp [qA, a]
      have hxb_ne : x - 2 * b ≠ 0 := ne_of_gt hxb_pos
      field_simp
      ring
    · intro j
      simp only [Fin.cases_succ, v2, v3, mean, cont, Nat.cast_ofNat]
      by_cases h : j.succ.1 + 1 < n + 1
      · have hj : j.1 + 1 < n := by simp [Fin.val_succ] at h; omega
        have hnxt : (⟨j.succ.1 + 1, h⟩ : Fin (n + 1)) = (⟨j.1 + 1, hj⟩ : Fin n).succ := by
          ext; simp [Fin.val_succ]
        simp only [h, dite_true, hnxt, Fin.cases_succ]
        have hcast : ((n - j.1 : ℕ) : ℝ) = ((n - (j.1 + 1) : ℕ) : ℝ) + 1 := by
          have : n - j.1 = (n - (j.1 + 1)) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]; ring
      · have hlast : n - j.1 = 1 := by simp [Fin.val_succ] at h; omega
        simp only [h, dite_false, hlast, Nat.cast_one]
        ring
  refine ⟨P, coxianRep_isAtomFree _ _ _ _ _ _ _, coxianRep_isAcyclic _ _ _ _ _ _ _, ?_, ?_, ?_⟩
  · rw [PHRep.m1, show P = coxianRep _ _ _ _ _ _ _ from rfl, coxianRep_rawMoment_eq_zero_entry]
    change PHRep.momentVec P.T 1 0 = 1
    rw [hv1]; rfl
  · rw [PHRep.m2, show P = coxianRep _ _ _ _ _ _ _ from rfl, coxianRep_rawMoment_eq_zero_entry]
    change PHRep.momentVec P.T 2 0 = x
    rw [hv2]; rfl
  · rw [PHRep.m3, show P = coxianRep _ _ _ _ _ _ _ from rfl, coxianRep_rawMoment_eq_zero_entry]
    change PHRep.momentVec P.T 3 0 = familyAM3 n x b
    rw [hv3]; rfl

lemma familyBH_num_ge_delta {n : ℕ} (hn : 1 ≤ n) {x z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    x - ((n + 1 : ℝ) / n) ≤ x - 2 * z + (((n : ℝ) - 1) / (n : ℝ)) * z ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hid : (x - 2 * z + (((n : ℝ) - 1) / (n : ℝ)) * z ^ 2) - (x - ((n + 1 : ℝ) / n)) =
      (1 - z) ^ 2 + (1 - z ^ 2) / (n : ℝ) := by
    field_simp; ring
  have hz2_le1 : z ^ 2 ≤ 1 := by
    calc
      z ^ 2 = z * z := sq z
      _ ≤ 1 * 1 := mul_le_mul hz1 hz1 hz0 zero_le_one
      _ = 1 := one_mul 1
  have h1 : 0 ≤ (1 - z) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 - z ^ 2) / (n : ℝ) := div_nonneg (by linarith) (le_of_lt hn_pos)
  linarith

/-- Unit-mean Family B realization: for `n ≥ 1`, `x > (n + 1) / n`, `0 < z < 1`, and
`2 (1 - z) + ((n + 1) / n) z^2 ≤ x`, `(1, x, familyBM3 n x z)` is realized by an atom-free
acyclic `(n + 1)`-phase Coxian representation. -/
lemma familyB_unit_realization {n : ℕ} (hn : 1 ≤ n) {x z : ℝ}
    (hx : ((n + 1 : ℝ) / n) < x)
    (hz0 : 0 < z) (hz1 : z < 1)
    (hfeas : 2 * (1 - z) + ((n + 1 : ℝ) / n) * z ^ 2 ≤ x) :
    MatchesAPH false (n + 1) 1 x (familyBM3 n x z) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h1z_pos : 0 < 1 - z := by linarith
  have h1z_ne : 1 - z ≠ 0 := ne_of_gt h1z_pos
  let h : ℝ := familyBH n x z
  have hh_num_pos : 0 < x - 2 * z + (((n : ℝ) - 1) / (n : ℝ)) * z ^ 2 := by
    have hge := familyBH_num_ge_delta hn (x := x) (le_of_lt hz0) (le_of_lt hz1)
    linarith
  have hh_pos : 0 < h := div_pos hh_num_pos (by linarith)
  have hh_ne : h ≠ 0 := ne_of_gt hh_pos
  let qB : ℝ := (1 - z) / h
  have hqB0 : 0 ≤ qB := div_nonneg (le_of_lt h1z_pos) (le_of_lt hh_pos)
  have hqB1 : qB ≤ 1 := by
    dsimp [qB]
    rw [div_le_one hh_pos]
    dsimp [h, familyBH]
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - z))]
    have hid : (x - 2 * z + (((n : ℝ) - 1) / (n : ℝ)) * z ^ 2) - (1 - z) * (2 * (1 - z)) =
        x - (2 * (1 - z) + ((n + 1 : ℝ) / n) * z ^ 2) := by
      field_simp; ring
    linarith
  have hqh : qB * h = 1 - z := div_mul_cancel₀ (1 - z) hh_ne
  let a : ℝ := z / (n : ℝ)
  have ha_pos : 0 < a := div_pos hz0 hn_pos
  let mean : Fin (n + 1) → ℝ := fun i => if i.1 < n then a else h
  let cont : Fin (n + 1) → ℝ := fun i =>
    if i.1 + 1 < n then 1 else if i.1 + 1 = n then qB else 0
  have hmean : ∀ i, 0 < mean i := by
    intro i; dsimp [mean]; split_ifs
    · exact ha_pos
    · exact hh_pos
  have hcont0 : ∀ i, 0 ≤ cont i := by
    intro i; dsimp [cont]; split_ifs <;> linarith
  have hcont1 : ∀ i, cont i ≤ 1 := by
    intro i; dsimp [cont]; split_ifs <;> linarith
  let P := coxianRep (n + 1) (by omega) mean hmean cont hcont0 hcont1
  let v1 : Fin (n + 1) → ℝ := fun i =>
    if i.1 < n then ((n - i.1 : ℕ) : ℝ) * a + qB * h else h
  let v2 : Fin (n + 1) → ℝ := fun i =>
    if i.1 < n then
      ((n - i.1 : ℕ) : ℝ) * (((n - i.1 : ℕ) : ℝ) + 1) * a ^ 2 +
        2 * ((n - i.1 : ℕ) : ℝ) * a * (qB * h) + 2 * qB * h ^ 2
    else 2 * h ^ 2
  let v3 : Fin (n + 1) → ℝ := fun i =>
    if i.1 < n then
      ((n - i.1 : ℕ) : ℝ) * (((n - i.1 : ℕ) : ℝ) + 1) * (((n - i.1 : ℕ) : ℝ) + 2) * a ^ 3 +
        3 * ((n - i.1 : ℕ) : ℝ) * (((n - i.1 : ℕ) : ℝ) + 1) * a ^ 2 * (qB * h) +
        6 * ((n - i.1 : ℕ) : ℝ) * a * (qB * h ^ 2) + 6 * qB * h ^ 3
    else 6 * h ^ 3
  have hv1 : PHRep.momentVec P.T 1 = v1 := by
    apply coxianRep_momentVec_succ_eq
    intro i
    simp only [PHRep.momentVec, onesVec, Nat.cast_zero, zero_add, one_mul, mul_one]
    by_cases h1 : i.1 + 1 < n
    · have hi_lt : i.1 < n := by omega
      have hsucc : i.1 + 1 < n + 1 := by omega
      have hcast : ((n - i.1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) + 1 := by
        have : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      simp only [v1, mean, cont, hi_lt, h1, hsucc, ite_true, dite_true]
      rw [hcast]; ring
    · by_cases h2 : i.1 + 1 = n
      · have hi_lt : i.1 < n := by omega
        have hlast : n - i.1 = 1 := by omega
        simp [v1, mean, cont, hi_lt, h2, hlast]
      · have hnot_lt : ¬ (i.1 < n) := by omega
        have hnot_succ : ¬ (i.1 + 1 < n + 1) := by omega
        simp only [v1, mean, hnot_lt, hnot_succ, ite_false, dite_false]
        ring
  have hv2 : PHRep.momentVec P.T 2 = v2 := by
    apply coxianRep_momentVec_succ_eq
    intro i
    have hv1i := congrFun hv1 i
    unfold P at hv1i
    rw [hv1i]
    simp only [Nat.cast_one]
    by_cases h1 : i.1 + 1 < n
    · have hi_lt : i.1 < n := by omega
      have hsucc : i.1 + 1 < n + 1 := by omega
      have hcast : ((n - i.1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) + 1 := by
        have : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      simp only [v1, v2, mean, cont, hi_lt, h1, hsucc, ite_true, dite_true]
      rw [hcast]; ring
    · by_cases h2 : i.1 + 1 = n
      · have hi_lt : i.1 < n := by omega
        have hlast : n - i.1 = 1 := by omega
        simp [v1, v2, mean, cont, hi_lt, h2, hlast]
        ring
      · have hnot_lt : ¬ (i.1 < n) := by omega
        have hnot_succ : ¬ (i.1 + 1 < n + 1) := by omega
        simp only [v1, v2, mean, hnot_lt, hnot_succ, ite_false, dite_false]
        ring
  have hv3 : PHRep.momentVec P.T 3 = v3 := by
    apply coxianRep_momentVec_succ_eq
    intro i
    have hv2i := congrFun hv2 i
    unfold P at hv2i
    rw [hv2i]
    simp only [Nat.cast_ofNat]
    by_cases h1 : i.1 + 1 < n
    · have hi_lt : i.1 < n := by omega
      have hsucc : i.1 + 1 < n + 1 := by omega
      have hcast : ((n - i.1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) + 1 := by
        have : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      simp only [v2, v3, mean, cont, hi_lt, h1, hsucc, ite_true, dite_true]
      rw [hcast]; ring
    · by_cases h2 : i.1 + 1 = n
      · have hi_lt : i.1 < n := by omega
        have hlast : n - i.1 = 1 := by omega
        simp [v2, v3, mean, cont, hi_lt, h2, hlast]
        ring
      · have hnot_lt : ¬ (i.1 < n) := by omega
        have hnot_succ : ¬ (i.1 + 1 < n + 1) := by omega
        simp only [v2, v3, mean, hnot_lt, hnot_succ, ite_false, dite_false]
        ring
  have h0_lt : 0 < n := by omega
  refine ⟨P, coxianRep_isAtomFree _ _ _ _ _ _ _, coxianRep_isAcyclic _ _ _ _ _ _ _, ?_, ?_, ?_⟩
  · rw [PHRep.m1, show P = coxianRep _ _ _ _ _ _ _ from rfl, coxianRep_rawMoment_eq_zero_entry]
    change PHRep.momentVec P.T 1 0 = 1
    rw [hv1]
    simp only [v1, Fin.val_zero, h0_lt, ite_true, Nat.sub_zero, hqh]
    dsimp [a]; field_simp; ring
  · rw [PHRep.m2, show P = coxianRep _ _ _ _ _ _ _ from rfl, coxianRep_rawMoment_eq_zero_entry]
    change PHRep.momentVec P.T 2 0 = x
    rw [hv2]
    have hqB_h2 : qB * h ^ 2 = (1 - z) * h := by
      calc
        qB * h ^ 2 = (qB * h) * h := by ring
        _ = (1 - z) * h := by rw [hqh]
    simp only [v2, Fin.val_zero, h0_lt, ite_true, Nat.sub_zero, hqh]
    have h2qh2 : 2 * qB * h ^ 2 = 2 * ((1 - z) * h) := by rw [← hqB_h2]; ring
    rw [h2qh2]
    have h2h : 2 * ((1 - z) * h) = x - 2 * z + (((n : ℝ) - 1) / (n : ℝ)) * z ^ 2 := by
      dsimp [h, familyBH]; field_simp
    rw [h2h]
    dsimp [a]; field_simp; ring
  · rw [PHRep.m3, show P = coxianRep _ _ _ _ _ _ _ from rfl, coxianRep_rawMoment_eq_zero_entry]
    change PHRep.momentVec P.T 3 0 = familyBM3 n x z
    rw [hv3]
    have hqh2 : qB * h ^ 2 = (1 - z) * h := by
      calc qB * h ^ 2 = (qB * h) * h := by ring
      _ = (1 - z) * h := by rw [hqh]
    have hqh3 : qB * h ^ 3 = (1 - z) * h ^ 2 := by
      calc qB * h ^ 3 = (qB * h) * h ^ 2 := by ring
      _ = (1 - z) * h ^ 2 := by rw [hqh]
    simp only [v3, Fin.val_zero, h0_lt, ite_true, Nat.sub_zero, hqh, hqh2]
    have h6qh3 : 6 * qB * h ^ 3 = 6 * (1 - z) * h ^ 2 := by
      calc 6 * qB * h ^ 3 = 6 * (qB * h ^ 3) := by ring
      _ = 6 * (1 - z) * h ^ 2 := by rw [hqh3]; ring
    rw [h6qh3]
    unfold familyBM3
    dsimp [a, h]
    field_simp

private lemma continuousOn_familyAM3 (n : ℕ) (x b_lo b_hi : ℝ) (hhi : b_hi < 1) :
    ContinuousOn (familyAM3 n x) (Set.Icc b_lo b_hi) := by
  unfold familyAM3
  apply ContinuousOn.add
  · exact (continuousOn_const.mul continuousOn_id).mul continuousOn_const
  · apply ContinuousOn.div
    · exact continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
    · exact continuousOn_const.sub continuousOn_id
    · intro b hb h0
      change 1 - b = 0 at h0
      linarith [hb.2]

private lemma continuousOn_familyBM3 (n : ℕ) (x z_lo z_hi : ℝ) (hhi : z_hi < 1) :
    ContinuousOn (familyBM3 n x) (Set.Icc z_lo z_hi) := by
  unfold familyBM3 familyBH
  have h1z : ContinuousOn (fun z : ℝ => 1 - z) (Set.Icc z_lo z_hi) :=
    continuousOn_const.sub continuousOn_id
  have hh : ContinuousOn
      (fun z : ℝ => (x - 2 * z + (((n : ℝ) - 1) / (n : ℝ)) * z ^ 2) / (2 * (1 - z)))
      (Set.Icc z_lo z_hi) := by
    apply ContinuousOn.div
    · exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul (continuousOn_id.pow 2))
    · exact continuousOn_const.mul h1z
    · intro z hz h0
      change 2 * (1 - z) = 0 at h0
      linarith [hz.2]
  have ht1 : ContinuousOn
      (fun z : ℝ => ((((n : ℝ) + 1) * ((n : ℝ) + 2)) / (n : ℝ) ^ 2) * z ^ 3)
      (Set.Icc z_lo z_hi) := continuousOn_const.mul (continuousOn_id.pow 3)
  have ht2 : ContinuousOn
      (fun z : ℝ => 3 * (((n : ℝ) + 1) / (n : ℝ)) * z ^ 2 * (1 - z))
      (Set.Icc z_lo z_hi) := (continuousOn_const.mul (continuousOn_id.pow 2)).mul h1z
  have ht3 : ContinuousOn
      (fun z : ℝ => 6 * z * (1 - z) *
        ((x - 2 * z + (((n : ℝ) - 1) / (n : ℝ)) * z ^ 2) / (2 * (1 - z))))
      (Set.Icc z_lo z_hi) := ((continuousOn_const.mul continuousOn_id).mul h1z).mul hh
  have ht4 : ContinuousOn
      (fun z : ℝ => 6 * (1 - z) *
        ((x - 2 * z + (((n : ℝ) - 1) / (n : ℝ)) * z ^ 2) / (2 * (1 - z))) ^ 2)
      (Set.Icc z_lo z_hi) := (continuousOn_const.mul h1z).mul (hh.pow 2)
  exact ((ht1.add ht2).add ht3).add ht4

/-- Unified IVT realization for `((n + 1) / n) < x < 2`: given ANY `b₀ ∈ [0, 1)` feasible for
Family A (`2 b₀ + ((n + 1) / n) (1 - b₀)^2 ≤ x`) with `familyAM3 n x b₀ < y` (`y > 0`),
Families A and B joined at `b_* = 1 - z_*` produce an exact atom-free `(n + 1)`-phase APH match
for `(1, x, y)`. -/
private lemma familyAB_below_two_from_point {n : ℕ} (hn : 1 ≤ n) {x y b₀ : ℝ}
    (hx_lo : ((n + 1 : ℝ) / n) < x) (hx_lt2 : x < 2) (hy_pos : 0 < y)
    (hb₀_nonneg : 0 ≤ b₀) (hb₀_lt1 : b₀ < 1)
    (hb₀_feas : 2 * b₀ + ((n + 1 : ℝ) / n) * (1 - b₀) ^ 2 ≤ x)
    (hb₀_m3 : familyAM3 n x b₀ < y) :
    MatchesAPH false (n + 1) 1 x y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
  let bn : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  have hbn_pos : 0 < bn := div_pos hn1_pos hn_pos
  have hbn_ne : bn ≠ 0 := ne_of_gt hbn_pos
  -- Discriminant `disc = 1 - bn * (2 - x) > (1 / n)^2 > 0` and `< 1`:
  let disc : ℝ := 1 - bn * (2 - x)
  have hdisc_gt_sq : (1 / (n : ℝ)) ^ 2 < disc := by
    have h1 : bn * (2 - x) < bn * (2 - bn) :=
      mul_lt_mul_of_pos_left (by linarith) hbn_pos
    have hid : 1 - bn * (2 - bn) = (1 / (n : ℝ)) ^ 2 := by
      dsimp [bn]; field_simp; ring
    dsimp [disc]; linarith
  have hdisc_pos : 0 < disc := lt_trans (sq_pos_of_pos (div_pos one_pos hn_pos)) hdisc_gt_sq
  have hdisc_lt1 : disc < 1 := by
    dsimp [disc]
    have : 0 < bn * (2 - x) := mul_pos hbn_pos (by linarith)
    linarith
  let sqd : ℝ := Real.sqrt disc
  have hsqd_gt : 1 / (n : ℝ) < sqd := by
    rw [← Real.sqrt_sq (le_of_lt (div_pos one_pos hn_pos))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt_sq
  have hsqd_lt1 : sqd < 1 := by
    have : Real.sqrt disc < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hdisc_pos) hdisc_lt1
    simpa using this
  let z_star : ℝ := (1 - sqd) / bn
  let z_plus : ℝ := (1 + sqd) / bn
  let b_star : ℝ := 1 - z_star
  have hz_star_pos : 0 < z_star := div_pos (by linarith) hbn_pos
  have hz_star_lt1 : z_star < 1 := by
    dsimp [z_star]
    rw [div_lt_one hbn_pos]
    have hbn_val : bn = 1 + 1 / (n : ℝ) := by dsimp [bn]; field_simp
    have hinv_pos : 0 < 1 / (n : ℝ) := div_pos one_pos hn_pos
    have hsqd_pos : 0 < sqd := lt_trans hinv_pos hsqd_gt
    linarith
  have hz_plus_gt1 : 1 < z_plus := by
    dsimp [z_plus]
    rw [one_lt_div hbn_pos]
    have hbn_val : bn = 1 + 1 / (n : ℝ) := by dsimp [bn]; field_simp
    linarith
  have hb_star_pos : 0 < b_star := by dsimp [b_star]; linarith
  have hb_star_lt1 : b_star < 1 := by dsimp [b_star]; linarith
  -- Quadratic factorization `2 * (1 - z) + bn * z^2 - x = bn * (z - z_star) * (z - z_plus)`!
  have hquad_fact : ∀ z : ℝ,
      2 * (1 - z) + bn * z ^ 2 - x = bn * (z - z_star) * (z - z_plus) := by
    intro z
    have hsq_eq : sqd ^ 2 = 1 - bn * (2 - x) := Real.sq_sqrt (le_of_lt hdisc_pos)
    dsimp [z_star, z_plus]
    have hprod : bn * (z - (1 - sqd) / bn) * (z - (1 + sqd) / bn) =
        bn * z ^ 2 - 2 * z + (1 - sqd ^ 2) / bn := by
      field_simp; ring
    rw [hprod, hsq_eq]
    field_simp
    ring
  have hfeas_A : ∀ b : ℝ, 0 ≤ b → b ≤ b_star → 2 * b + bn * (1 - b) ^ 2 ≤ x := by
    intro b hb0 hb_le
    have hz_ge : z_star ≤ 1 - b := by dsimp [b_star] at hb_le; linarith
    have hzp_neg : (1 - b) - z_plus ≤ 0 := by linarith
    have hq := hquad_fact (1 - b)
    have hprod_nonpos : bn * ((1 - b) - z_star) * ((1 - b) - z_plus) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (le_of_lt hbn_pos) (sub_nonneg.mpr hz_ge)) hzp_neg
    have hrew : 2 * (1 - (1 - b)) + bn * (1 - b) ^ 2 - x = 2 * b + bn * (1 - b) ^ 2 - x := by
      ring
    rw [hrew] at hq
    linarith
  have hb₀_le_star : b₀ ≤ b_star := by
    have hq := hquad_fact (1 - b₀)
    have hrew : 2 * (1 - (1 - b₀)) + bn * (1 - b₀) ^ 2 - x =
        2 * b₀ + bn * (1 - b₀) ^ 2 - x := by ring
    rw [hrew] at hq
    have hprod_le : bn * ((1 - b₀) - z_star) * ((1 - b₀) - z_plus) ≤ 0 := by linarith
    have hzp_neg : (1 - b₀) - z_plus < 0 := by linarith
    have h1 : 0 ≤ bn * ((1 - b₀) - z_star) :=
      nonneg_of_mul_nonpos_left hprod_le hzp_neg
    have h2 : 0 ≤ (1 - b₀) - z_star := nonneg_of_mul_nonneg_right h1 hbn_pos
    dsimp [b_star]
    linarith
  have hfeas_B : ∀ z : ℝ, z_star ≤ z → z < 1 → 2 * (1 - z) + bn * z ^ 2 ≤ x := by
    intro z hz_ge hz_lt
    have hq := hquad_fact z
    have hzp_neg : z - z_plus ≤ 0 := by linarith
    have hprod_nonpos : bn * (z - z_star) * (z - z_plus) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (le_of_lt hbn_pos) (sub_nonneg.mpr hz_ge)) hzp_neg
    linarith
  have hx_at_star : x = 2 * (1 - z_star) + bn * z_star ^ 2 := by
    have hq := hquad_fact z_star
    rw [sub_self, mul_zero, zero_mul] at hq
    linarith
  have hjoin : familyAM3 n x b_star = familyBM3 n x z_star := by
    have hbst : b_star = 1 - z_star := rfl
    have hz_ne : z_star ≠ 0 := ne_of_gt hz_star_pos
    have h1z_ne : 1 - z_star ≠ 0 := ne_of_gt hb_star_pos
    have h1sub : 1 - (1 - z_star) = z_star := by ring
    unfold familyAM3 familyBM3 familyBH
    rw [hbst, h1sub, hx_at_star]
    dsimp [bn]
    field_simp
    ring
  by_cases hy_le : y ≤ familyAM3 n x b_star
  · obtain ⟨b, hb_mem, hby⟩ :=
      intermediate_value_Icc hb₀_le_star (continuousOn_familyAM3 n x b₀ b_star hb_star_lt1)
        ⟨le_of_lt hb₀_m3, hy_le⟩
    have hb_ge0 : 0 ≤ b := le_trans hb₀_nonneg hb_mem.1
    have hb_ne_b₀ : b ≠ b₀ := by
      intro heq; subst heq; linarith
    have hb_pos : 0 < b := by
      rcases eq_or_lt_of_le hb₀_nonneg with rfl | hb₀_pos
      · exact lt_of_le_of_ne hb_ge0 (Ne.symm hb_ne_b₀)
      · exact lt_of_lt_of_le hb₀_pos hb_mem.1
    have hb_lt1 : b < 1 := lt_of_le_of_lt hb_mem.2 hb_star_lt1
    have hfeas := hfeas_A b hb_ge0 hb_mem.2
    rw [← hby]
    exact familyA_unit_realization hn hb_pos hb_lt1 hfeas
  · push Not at hy_le
    rw [hjoin] at hy_le
    let Δ : ℝ := x - bn
    have hΔ_pos : 0 < Δ := sub_pos.mpr hx_lo
    let δ : ℝ := min ((1 - z_star) / 2) ((3 * Δ ^ 2) / (2 * (y + 1)))
    have hδ_pos : 0 < δ := by
      apply lt_min
      · linarith
      · exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hΔ_pos)) (by linarith)
    have hδ_le1 : δ ≤ (1 - z_star) / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ (3 * Δ ^ 2) / (2 * (y + 1)) := min_le_right _ _
    let z₂ : ℝ := 1 - δ
    have hz_star_lt_z2 : z_star < z₂ := by dsimp [z₂]; linarith
    have hz2_lt1 : z₂ < 1 := by dsimp [z₂]; linarith
    have hz2_pos : 0 < z₂ := lt_trans hz_star_pos hz_star_lt_z2
    have hBM3_z2 : y ≤ familyBM3 n x z₂ := by
      have h1z2 : 1 - z₂ = δ := by dsimp [z₂]; ring
      have hnum_ge : Δ ≤ x - 2 * z₂ + (((n : ℝ) - 1) / (n : ℝ)) * z₂ ^ 2 :=
        familyBH_num_ge_delta hn (le_of_lt hz2_pos) (le_of_lt hz2_lt1)
      have hh_ge : Δ / (2 * δ) ≤ familyBH n x z₂ := by
        unfold familyBH
        rw [h1z2]
        exact div_le_div_of_nonneg_right hnum_ge (by linarith)
      have hh_pos : 0 < familyBH n x z₂ :=
        lt_of_lt_of_le (div_pos hΔ_pos (by linarith)) hh_ge
      have h6_ge : (3 * Δ ^ 2) / (2 * δ) ≤ 6 * (1 - z₂) * (familyBH n x z₂) ^ 2 := by
        have hsq : (Δ / (2 * δ)) ^ 2 ≤ (familyBH n x z₂) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (div_pos hΔ_pos (by linarith))) hh_ge 2
        have hmul := mul_le_mul_of_nonneg_left hsq (by rw [h1z2]; linarith : (0 : ℝ) ≤ 6 * (1 - z₂))
        have hcl : 6 * (1 - z₂) * (Δ / (2 * δ)) ^ 2 = (3 * Δ ^ 2) / (2 * δ) := by
          rw [h1z2]
          have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
          field_simp; ring
        rwa [hcl] at hmul
      have hrest_nonneg : 0 ≤
          ((((n : ℝ) + 1) * ((n : ℝ) + 2)) / (n : ℝ) ^ 2) * z₂ ^ 3 +
            3 * (((n : ℝ) + 1) / (n : ℝ)) * z₂ ^ 2 * (1 - z₂) +
            6 * z₂ * (1 - z₂) * familyBH n x z₂ := by
        have ht1 : 0 ≤ ((((n : ℝ) + 1) * ((n : ℝ) + 2)) / (n : ℝ) ^ 2) * z₂ ^ 3 :=
          mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) (pow_nonneg (le_of_lt hz2_pos) 3)
        have ht2 : 0 ≤ 3 * (((n : ℝ) + 1) / (n : ℝ)) * z₂ ^ 2 * (1 - z₂) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hbn_pos)) (sq_nonneg _))
            (by linarith)
        have ht3 : 0 ≤ 6 * z₂ * (1 - z₂) * familyBH n x z₂ :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hz2_pos)) (by linarith))
            (le_of_lt hh_pos)
        linarith
      have hy1 : y + 1 ≤ (3 * Δ ^ 2) / (2 * δ) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * δ)]
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (y + 1))).mp hδ_le2
        linarith
      unfold familyBM3
      dsimp only
      linarith
    obtain ⟨z, hz_mem, hzy⟩ :=
      intermediate_value_Icc (le_of_lt hz_star_lt_z2)
        (continuousOn_familyBM3 n x z_star z₂ hz2_lt1) ⟨le_of_lt hy_le, hBM3_z2⟩
    have hz_pos : 0 < z := lt_of_lt_of_le hz_star_pos hz_mem.1
    have hz_lt1 : z < 1 := lt_of_le_of_lt hz_mem.2 hz2_lt1
    have hfeas := hfeas_B z hz_mem.1 hz_lt1
    rw [← hzy]
    exact familyB_unit_realization hn hx_lo hz_pos hz_lt1 hfeas

/-- For `n ≥ 1`, any `u ∈ (0, 1)` satisfies `2 u + ((n + 1) / n) (1 - u)^2 < 2`. -/
private lemma family_feas_lt_two {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * u + ((n + 1 : ℝ) / n) * (1 - u) ^ 2 < 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hbn_le2 : ((n + 1 : ℝ) / n) ≤ 2 := by
    rw [div_le_iff₀ hn_pos]; linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_lt1 : 1 - u < 1 := by linarith
  have hprod_lt2 : ((n + 1 : ℝ) / n) * (1 - u) < 2 := by
    calc
      ((n + 1 : ℝ) / n) * (1 - u) ≤ 2 * (1 - u) :=
        mul_le_mul_of_nonneg_right hbn_le2 (le_of_lt h1u_pos)
      _ < 2 * 1 := mul_lt_mul_of_pos_left h1u_lt1 (by norm_num)
      _ = 2 := mul_one 2
  have hid : 2 - (2 * u + ((n + 1 : ℝ) / n) * (1 - u) ^ 2) =
      (1 - u) * (2 - ((n + 1 : ℝ) / n) * (1 - u)) := by ring
  have hpos : 0 < (1 - u) * (2 - ((n + 1 : ℝ) / n) * (1 - u)) :=
    mul_pos h1u_pos (by linarith)
  linarith

/-- Strict-interior `(n + 1)`-phase atom-free APH realization theorem: for every `n ≥ 1` and
every moment triple `(μ₁, μ₂, μ₃)` with `0 < μ₁`, `((n + 1) / n) μ₁^2 < μ₂`, and
`((n + 2) / (n + 1)) μ₂^2 < μ₁ μ₃`, there exists an atom-free acyclic `(n + 1)`-phase
representation matching `(μ₁, μ₂, μ₃)`. -/
theorem strict_interior_matchesAPH_false_succ {n : ℕ} (hn : 1 ≤ n)
    {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁)
    (hvar : ((n + 1 : ℝ) / n) * μ₁ ^ 2 < μ₂)
    (hrat : ((n + 2 : ℝ) / (n + 1)) * μ₂ ^ 2 < μ₁ * μ₃) :
    MatchesAPH false (n + 1) μ₁ μ₂ μ₃ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  let bn : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  let cn : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1)
  have hcn_pos : 0 < cn := div_pos hn2_pos hn1_pos
  let x : ℝ := μ₂ / μ₁ ^ 2
  let y : ℝ := μ₃ / μ₁ ^ 3
  have hx_gt : bn < x := by
    dsimp [x, bn]
    rw [lt_div_iff₀ (sq_pos_of_pos hμ₁)]
    exact hvar
  have hx_pos : 0 < x := lt_trans (div_pos hn1_pos hn_pos) hx_gt
  have hy_gt : cn * x ^ 2 < y := by
    dsimp [x, y, cn]
    have hpow4 : 0 < μ₁ ^ 4 := pow_pos hμ₁ 4
    have h1 := div_lt_div_of_pos_right hrat hpow4
    have hcl : (((n + 2 : ℝ) / (n + 1)) * μ₂ ^ 2) / μ₁ ^ 4 =
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (μ₂ / μ₁ ^ 2) ^ 2 := by
      have : μ₁ ≠ 0 := ne_of_gt hμ₁
      field_simp
    have hcr : (μ₁ * μ₃) / μ₁ ^ 4 = μ₃ / μ₁ ^ 3 := by
      have : μ₁ ≠ 0 := ne_of_gt hμ₁
      field_simp
    rwa [hcl, hcr] at h1
  have hy_pos : 0 < y := lt_trans (mul_pos hcn_pos (sq_pos_of_pos hx_pos)) hy_gt
  -- Suffices to construct a unit-mean atom-free `APH(n + 1)` matching `(1, x, y)`, then scale by `μ₁`!
  suffices hunit : MatchesAPH false (n + 1) 1 x y by
    rcases hunit with ⟨P, haf, hacyc, h1, h2, h3⟩
    let Q := P.scale μ₁ hμ₁
    have hμ₁_ne : μ₁ ≠ 0 := ne_of_gt hμ₁
    refine ⟨Q, (PHRep.scale_isAtomFree P hμ₁).mpr haf, (PHRep.scale_isAcyclic P hμ₁).mpr hacyc,
      ?_, ?_, ?_⟩
    · rw [PHRep.scale_m1, h1, mul_one]
    · rw [PHRep.scale_m2, h2]; dsimp [x]; field_simp
    · rw [PHRep.scale_m3, h3]; dsimp [y]; field_simp
  -- Three regimes on `x`: `x < 2`, `x = 2`, `x > 2`!
  rcases lt_trichotomy x 2 with hx_lt2 | hx_eq2 | hx_gt2
  · -- Regime 1: `bn < x < 2` -> `familyAB_below_two_from_point` at `b₀ = 0`!
    have h0_m3 : familyAM3 n x 0 = cn * x ^ 2 := by
      unfold familyAM3; dsimp [cn]; ring
    apply familyAB_below_two_from_point hn hx_gt hx_lt2 hy_pos le_rfl zero_lt_one
    · simp only [mul_zero, zero_add, sub_zero, one_pow, mul_one]; exact le_of_lt hx_gt
    · rw [h0_m3]; exact hy_gt
  · -- Regime 2: `x = 2` (note `bn < 2` forces `n ≥ 2` and `4 * cn < 6`)!
    rw [hx_eq2] at hx_gt hy_gt ⊢
    have h4cn_lt6 : 4 * cn < 6 := by
      have hn_gt1 : (1 : ℝ) < n := by
        dsimp [bn] at hx_gt
        rw [div_lt_iff₀ hn_pos] at hx_gt
        linarith
      dsimp [cn]
      rw [mul_div_assoc', div_lt_iff₀ hn1_pos]
      linarith
    rcases lt_trichotomy y 6 with hy_lt6 | hy_eq6 | hy_gt6
    · -- `4 * cn < y < 6`: closed-form linear solution `b = (y - 4 * cn) / (6 - 4 * cn) ∈ (0, 1)`!
      have h4cn_lt_y : 4 * cn < y := by linarith
      let b : ℝ := (y - 4 * cn) / (6 - 4 * cn)
      have hb_pos : 0 < b := div_pos (by linarith) (by linarith)
      have hb_lt1 : b < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hfeas : 2 * b + ((n + 1 : ℝ) / n) * (1 - b) ^ 2 ≤ 2 :=
        le_of_lt (family_feas_lt_two hn hb_pos hb_lt1)
      have hmA_eq : familyAM3 n 2 b = y := by
        have h1b_ne : 1 - b ≠ 0 := ne_of_gt (by linarith : 0 < 1 - b)
        have h6_ne : 6 - 4 * cn ≠ 0 := ne_of_gt (by linarith : 0 < 6 - 4 * cn)
        have hform : familyAM3 n 2 b = 6 * b + 4 * cn * (1 - b) := by
          unfold familyAM3
          change 3 * b * 2 + cn * (2 - 2 * b) ^ 2 / (1 - b) = _
          field_simp; ring
        rw [hform]
        dsimp [b]
        field_simp
        ring
      rw [← hmA_eq]
      exact familyA_unit_realization hn hb_pos hb_lt1 hfeas
    · -- `y = 6`: unit exponential padded to `n + 1` states!
      rw [hy_eq6]
      obtain ⟨he1, he2, he3⟩ := erlangRep_moments 1 le_rfl 1 zero_lt_one
      have h1_match : MatchesAPH false 1 1 2 6 := by
        refine ⟨erlangRep 1 le_rfl 1 zero_lt_one, erlangRep_isAtomFree 1 le_rfl 1 zero_lt_one,
          erlangRep_isAcyclic 1 le_rfl 1 zero_lt_one, he1, ?_, ?_⟩
        · rw [he2]; norm_num
        · rw [he3]; norm_num
      exact matchesAPH_mono (by omega : 1 ≤ n + 1) h1_match
    · -- `y > 6`: Family B on `[0, z₂]` with `familyBM3 n 2 0 = 6 < y ≤ familyBM3 n 2 z₂`!
      have hB0 : familyBM3 n 2 0 = 6 := by
        unfold familyBM3 familyBH; norm_num
      let Δ : ℝ := 2 - bn
      have hΔ_pos : 0 < Δ := sub_pos.mpr hx_gt
      let δ : ℝ := min (1 / 2) ((3 * Δ ^ 2) / (2 * (y + 1)))
      have hδ_pos : 0 < δ := lt_min (by norm_num)
        (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hΔ_pos)) (by linarith))
      have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ (3 * Δ ^ 2) / (2 * (y + 1)) := min_le_right _ _
      let z₂ : ℝ := 1 - δ
      have hz2_pos : 0 < z₂ := by dsimp [z₂]; linarith
      have hz2_lt1 : z₂ < 1 := by dsimp [z₂]; linarith
      have hBM3_z2 : y ≤ familyBM3 n 2 z₂ := by
        have h1z2 : 1 - z₂ = δ := by dsimp [z₂]; ring
        have hnum_ge : Δ ≤ 2 - 2 * z₂ + (((n : ℝ) - 1) / (n : ℝ)) * z₂ ^ 2 :=
          familyBH_num_ge_delta hn (le_of_lt hz2_pos) (le_of_lt hz2_lt1)
        have hh_ge : Δ / (2 * δ) ≤ familyBH n 2 z₂ := by
          unfold familyBH; rw [h1z2]
          exact div_le_div_of_nonneg_right hnum_ge (by linarith)
        have hh_pos : 0 < familyBH n 2 z₂ :=
          lt_of_lt_of_le (div_pos hΔ_pos (by linarith)) hh_ge
        have h6_ge : (3 * Δ ^ 2) / (2 * δ) ≤ 6 * (1 - z₂) * (familyBH n 2 z₂) ^ 2 := by
          have hsq := pow_le_pow_left₀ (le_of_lt (div_pos hΔ_pos (by linarith))) hh_ge 2
          have hmul := mul_le_mul_of_nonneg_left hsq (by rw [h1z2]; linarith : (0 : ℝ) ≤ 6 * (1 - z₂))
          have hcl : 6 * (1 - z₂) * (Δ / (2 * δ)) ^ 2 = (3 * Δ ^ 2) / (2 * δ) := by
            rw [h1z2]; have : δ ≠ 0 := ne_of_gt hδ_pos; field_simp; ring
          rwa [hcl] at hmul
        have hrest_nonneg : 0 ≤
            ((((n : ℝ) + 1) * ((n : ℝ) + 2)) / (n : ℝ) ^ 2) * z₂ ^ 3 +
              3 * (((n : ℝ) + 1) / (n : ℝ)) * z₂ ^ 2 * (1 - z₂) +
              6 * z₂ * (1 - z₂) * familyBH n 2 z₂ := by
          have ht1 : 0 ≤ ((((n : ℝ) + 1) * ((n : ℝ) + 2)) / (n : ℝ) ^ 2) * z₂ ^ 3 :=
            mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) (pow_nonneg (le_of_lt hz2_pos) 3)
          have ht2 : 0 ≤ 3 * (((n : ℝ) + 1) / (n : ℝ)) * z₂ ^ 2 * (1 - z₂) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (le_of_lt hn1_pos) (le_of_lt hn_pos)))
              (sq_nonneg _)) (by linarith)
          have ht3 : 0 ≤ 6 * z₂ * (1 - z₂) * familyBH n 2 z₂ :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hz2_pos)) (by linarith))
              (le_of_lt hh_pos)
          linarith
        have hy1 : y + 1 ≤ (3 * Δ ^ 2) / (2 * δ) := by
          rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * δ)]
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (y + 1))).mp hδ_le2
          linarith
        unfold familyBM3; dsimp only; linarith
      obtain ⟨z, hz_mem, hzy⟩ :=
        intermediate_value_Icc (le_of_lt hz2_pos) (continuousOn_familyBM3 n 2 0 z₂ hz2_lt1)
          ⟨by rw [hB0]; exact le_of_lt hy_gt6, hBM3_z2⟩
      have hz_ne0 : z ≠ 0 := by intro h0; subst h0; rw [hB0] at hzy; linarith
      have hz_pos : 0 < z := lt_of_le_of_ne hz_mem.1 (Ne.symm hz_ne0)
      have hz_lt1 : z < 1 := lt_of_le_of_lt hz_mem.2 hz2_lt1
      have hfeas : 2 * (1 - z) + ((n + 1 : ℝ) / n) * z ^ 2 ≤ 2 := by
        have hlt := family_feas_lt_two hn (u := 1 - z) (by linarith) (by linarith)
        have : 1 - (1 - z) = z := by ring
        rw [this] at hlt
        exact le_of_lt hlt
      rw [← hzy]
      exact familyB_unit_realization hn hx_gt hz_pos hz_lt1 hfeas
  · -- Regime 3: `x > 2`: Family A is feasible on ALL of `(0, 1)`, and `M_A(0) = cn * x^2 < y`
    -- while `M_A(b₂) > y` for `b₂ = 1 - δ`!
    have hA0 : familyAM3 n x 0 = cn * x ^ 2 := by
      unfold familyAM3; dsimp [cn]; ring
    let δ : ℝ := min (1 / 2) ((cn * (x - 2) ^ 2) / (y + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num)
      (div_pos (mul_pos hcn_pos (sq_pos_of_pos (by linarith))) (by linarith))
    have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ (cn * (x - 2) ^ 2) / (y + 1) := min_le_right _ _
    let b₂ : ℝ := 1 - δ
    have hb2_pos : 0 < b₂ := by dsimp [b₂]; linarith
    have hb2_lt1 : b₂ < 1 := by dsimp [b₂]; linarith
    have hAM3_b2 : y ≤ familyAM3 n x b₂ := by
      unfold familyAM3
      have h1b2 : 1 - b₂ = δ := by dsimp [b₂]; ring
      have hxb2 : x - 2 ≤ x - 2 * b₂ := by linarith
      have hsq : (x - 2) ^ 2 ≤ (x - 2 * b₂) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hxb2 2
      have hdiv : (cn * (x - 2) ^ 2) / δ ≤
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (x - 2 * b₂) ^ 2 / (1 - b₂) := by
        rw [h1b2]; dsimp [cn]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (le_of_lt hcn_pos)) (le_of_lt hδ_pos)
      have hy1 : y + 1 ≤ (cn * (x - 2) ^ 2) / δ := by
        rw [le_div_iff₀ hδ_pos]
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < y + 1)).mp hδ_le2
        linarith
      have h3bx : 0 ≤ 3 * b₂ * x :=
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hb2_pos)) (le_of_lt hx_pos)
      linarith
    obtain ⟨b, hb_mem, hby⟩ :=
      intermediate_value_Icc (le_of_lt hb2_pos) (continuousOn_familyAM3 n x 0 b₂ hb2_lt1)
        ⟨by rw [hA0]; exact le_of_lt hy_gt, hAM3_b2⟩
    have hb_ne0 : b ≠ 0 := by intro h0; subst h0; rw [hA0] at hby; linarith
    have hb_pos : 0 < b := lt_of_le_of_ne hb_mem.1 (Ne.symm hb_ne0)
    have hb_lt1 : b < 1 := lt_of_le_of_lt hb_mem.2 hb2_lt1
    have hfeas : 2 * b + ((n + 1 : ℝ) / n) * (1 - b) ^ 2 ≤ x :=
      le_of_lt (lt_trans (family_feas_lt_two hn hb_pos hb_lt1) hx_gt2)
    rw [← hby]
    exact familyA_unit_realization hn hb_pos hb_lt1 hfeas

/-- Universal `(n + 1)`-phase acyclic moment-matching theorem under either consistent initial-atom
convention (`allowAtom = false` or `allowAtom = true`): every positive-mean `PH(n)` moment triple
(`n ≥ 1`) admits an exact `APH(n + 1)` match under the same atom convention. -/
theorem ph_matches_aph_succ (allowAtom : Bool) {n : ℕ} (hn : 1 ≤ n)
    {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁)
    (hph : MatchesPH allowAtom n μ₁ μ₂ μ₃) :
    MatchesAPH allowAtom (n + 1) μ₁ μ₂ μ₃ := by
  rcases hph with ⟨P, hadm, rfl, rfl, rfl⟩
  have hvar := ph_variance_bound hn P hμ₁
  have hrat := ph_ratio_bound hn P hμ₁
  rcases eq_or_lt_of_le hvar with hvar_eq | hvar_lt
  · have haph_n : MatchesAPH false n P.m1 P.m2 P.m3 :=
      (ph_variance_eq_matchesAPH hn P hμ₁ hvar_eq.symm).2
    have haph_n1 : MatchesAPH false (n + 1) P.m1 P.m2 P.m3 :=
      matchesAPH_mono (by omega : n ≤ n + 1) haph_n
    cases allowAtom
    · exact haph_n1
    · exact matchesAPH_false_imp_true haph_n1
  · rcases eq_or_lt_of_le hrat with hrat_eq | hrat_lt
    · obtain ⟨haph_true, haf_imp⟩ := ph_ratio_eq_matchesAPH hn P hμ₁ hrat_eq.symm
      cases allowAtom
      · change P.IsAtomFree at hadm
        exact matchesAPH_mono (by omega : n ≤ n + 1) (haf_imp hadm).2
      · exact matchesAPH_mono (by omega : n ≤ n + 1) haph_true
    · have haph_false := strict_interior_matchesAPH_false_succ hn hμ₁ hvar_lt hrat_lt
      cases allowAtom
      · exact haph_false
      · exact matchesAPH_false_imp_true haph_false

/-- Under either consistent initial-atom convention, a moment triple of minimal PH order `n ≥ 1`
has minimal APH order equal to either `n` or `n + 1`. -/
theorem minAPHOrder_eq_or_succ (allowAtom : Bool) {n : ℕ} (hn : 1 ≤ n)
    {μ₁ μ₂ μ₃ : ℝ} (hmin : IsMinPHOrder allowAtom n μ₁ μ₂ μ₃) :
    IsMinAPHOrder allowAtom n μ₁ μ₂ μ₃ ∨ IsMinAPHOrder allowAtom (n + 1) μ₁ μ₂ μ₃ := by
  rcases hmin with ⟨hμ₁, hph_n, hno_lt⟩
  by_cases haph_n : MatchesAPH allowAtom n μ₁ μ₂ μ₃
  · left
    refine ⟨hμ₁, haph_n, fun m hm haph_m => hno_lt m hm (matchesAPH_imp_matchesPH haph_m)⟩
  · right
    refine ⟨hμ₁, ph_matches_aph_succ allowAtom hn hμ₁ hph_n, ?_⟩
    intro m hm haph_m
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt_n | rfl
    · exact hno_lt m hlt_n (matchesAPH_imp_matchesPH haph_m)
    · exact haph_n haph_m


/-! ### Cyclic `n`-Phase Feedback Loop Witnesses (`n ≥ 3`) -/

/-- Cyclic `n`-phase feedback loop representation (`n ≥ 3`, `0 < p < 1`): starts in state `0`,
traverses `n` serial rate-`1` phases `0 → 1 → … → n - 1`, and from `n - 1` returns to `0` with
probability `p` (absorbing with probability `1 - p`). -/
def feedbackLoopRep (n : ℕ) (hn : 3 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : PHRep n := by
  refine
    { α := fun i => if i.1 = 0 then 1 else 0
      T := fun i j =>
        if i = j then -1
        else if i.1 + 1 < n then (if j.1 = i.1 + 1 then 1 else 0)
        else (if j.1 = 0 then p else 0)
      α_nonneg := fun i => by split_ifs <;> norm_num
      α_sum_le_one := ?_
      subgen := ?_ }
  · have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ h0]
    have hrest :
        ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (if x.1 = 0 then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
      have hv : x.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [hv]
    simp [hrest]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i j hij
      simp only [hij, ite_false]
      split_ifs <;> linarith
    · intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true]
      by_cases hlast : i.1 + 1 < n
      · let nxt : Fin n := ⟨i.1 + 1, hlast⟩
        have hnxt_ne : nxt ≠ i := by
          intro h; have hv : nxt.1 = i.1 := congrArg Fin.val h; dsimp [nxt] at hv; omega
        have hnxt_mem : nxt ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hnxt_ne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hnxt_mem]
        have hzero : ∑ x ∈ (Finset.univ.erase i).erase nxt,
            (if i = x then (-1 : ℝ)
             else if i.1 + 1 < n then (if x.1 = i.1 + 1 then 1 else 0)
             else (if x.1 = 0 then p else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hne1 : x ≠ nxt := (Finset.mem_erase.mp hx).1
          have hne2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hv1 : x.1 ≠ i.1 + 1 := fun h => hne1 (Fin.ext h)
          simp [Ne.symm hne2, hlast, hv1]
        have hval : (if i = nxt then (-1 : ℝ)
            else if i.1 + 1 < n then (if nxt.1 = i.1 + 1 then 1 else 0)
            else (if nxt.1 = 0 then p else 0)) = 1 := by
          simp [Ne.symm hnxt_ne, hlast, nxt]
        rw [hval, hzero]
        norm_num
      · let z0 : Fin n := ⟨0, by omega⟩
        have hz0_ne : z0 ≠ i := by
          intro h; have hv : z0.1 = i.1 := congrArg Fin.val h; dsimp [z0] at hv; omega
        have hz0_mem : z0 ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hz0_ne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hz0_mem]
        have hzero : ∑ x ∈ (Finset.univ.erase i).erase z0,
            (if i = x then (-1 : ℝ)
             else if i.1 + 1 < n then (if x.1 = i.1 + 1 then 1 else 0)
             else (if x.1 = 0 then p else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hne1 : x ≠ z0 := (Finset.mem_erase.mp hx).1
          have hne2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hv0 : x.1 ≠ 0 := fun h => hne1 (Fin.ext h)
          simp [Ne.symm hne2, hlast, hv0]
        have hval : (if i = z0 then (-1 : ℝ)
            else if i.1 + 1 < n then (if z0.1 = i.1 + 1 then 1 else 0)
            else (if z0.1 = 0 then p else 0)) = p := by
          simp [Ne.symm hz0_ne, hlast, z0]
        rw [hval, hzero, add_zero]
        linarith
    · intro C hC
      let lastIdx : Fin n := ⟨n - 1, by omega⟩
      by_cases hlastC : lastIdx ∈ C
      · refine ⟨lastIdx, hlastC, Or.inl ?_⟩
        have hnot_lt : ¬ (lastIdx.1 + 1 < n) := by dsimp [lastIdx]; omega
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx)]
        simp only [ite_true]
        let z0 : Fin n := ⟨0, by omega⟩
        have hz0_ne : z0 ≠ lastIdx := by
          intro h; have hv : z0.1 = lastIdx.1 := congrArg Fin.val h; dsimp [z0, lastIdx] at hv; omega
        have hz0_mem : z0 ∈ Finset.univ.erase lastIdx :=
          Finset.mem_erase.mpr ⟨hz0_ne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase lastIdx) _ hz0_mem]
        have hzero : ∑ x ∈ (Finset.univ.erase lastIdx).erase z0,
            (if lastIdx = x then (-1 : ℝ)
             else if lastIdx.1 + 1 < n then (if x.1 = lastIdx.1 + 1 then 1 else 0)
             else (if x.1 = 0 then p else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hne1 : x ≠ z0 := (Finset.mem_erase.mp hx).1
          have hne2 : x ≠ lastIdx := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hv0 : x.1 ≠ 0 := fun h => hne1 (Fin.ext h)
          simp [Ne.symm hne2, hnot_lt, hv0]
        have hval : (if lastIdx = z0 then (-1 : ℝ)
            else if lastIdx.1 + 1 < n then (if z0.1 = lastIdx.1 + 1 then 1 else 0)
            else (if z0.1 = 0 then p else 0)) = p := by
          simp [Ne.symm hz0_ne, hnot_lt, z0]
        rw [hval, hzero, add_zero]
        linarith
      · obtain ⟨i_max, hi_maxC, hmax⟩ := Finset.exists_max_image C Fin.val hC
        have hi_ne : i_max ≠ lastIdx := fun h => hlastC (h ▸ hi_maxC)
        have hlt : i_max.1 + 1 < n := by
          have hv : i_max.1 ≠ n - 1 := fun h => hi_ne (Fin.ext h)
          omega
        let nxt : Fin n := ⟨i_max.1 + 1, hlt⟩
        have hnot : nxt ∉ C := by
          intro hmem
          have := hmax nxt hmem
          dsimp [nxt] at this; omega
        have hne : i_max ≠ nxt := by
          intro h; have hv : i_max.1 = nxt.1 := congrArg Fin.val h; dsimp [nxt] at hv; omega
        refine ⟨i_max, hi_maxC, Or.inr ⟨nxt, hnot, ?_⟩⟩
        simp [hne, hlt, nxt]

lemma feedbackLoopRep_isAtomFree (n : ℕ) (hn : 3 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (feedbackLoopRep n hn p hp0 hp1).IsAtomFree := by
  unfold PHRep.IsAtomFree feedbackLoopRep
  dsimp only
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
  have hrest :
      ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (if x.1 = 0 then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
    have hv : x.1 ≠ 0 := fun h => hne (Fin.ext h)
    simp [hv]
  simp [hrest]

private lemma feedbackLoop_neg_mulVec_row (n : ℕ) (hn : 3 ≤ n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (v : Fin n → ℝ) (i : Fin n) :
    ((-(feedbackLoopRep n hn p hp0 hp1).T) *ᵥ v) i =
      v i - if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else p * v ⟨0, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply]
  simp only [feedbackLoopRep]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true, neg_neg, one_mul]
  by_cases hlast : i.1 + 1 < n
  · let nxt : Fin n := ⟨i.1 + 1, hlast⟩
    have hnxt_ne : nxt ≠ i := by
      intro h; have hv : nxt.1 = i.1 := congrArg Fin.val h; dsimp [nxt] at hv; omega
    have hnxt_mem : nxt ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hnxt_ne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hnxt_mem]
    have hzero : ∑ x ∈ (Finset.univ.erase i).erase nxt,
        -(if i = x then (-1 : ℝ)
          else if i.1 + 1 < n then (if x.1 = i.1 + 1 then 1 else 0)
          else (if x.1 = 0 then p else 0)) * v x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne1 : x ≠ nxt := (Finset.mem_erase.mp hx).1
      have hne2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hv1 : x.1 ≠ i.1 + 1 := fun h => hne1 (Fin.ext h)
      simp [Ne.symm hne2, hlast, hv1]
    rw [hzero, add_zero]
    simp only [hlast, dite_true, Ne.symm hnxt_ne, ite_false]
    have hvn : nxt.1 = i.1 + 1 := rfl
    simp only [hvn, ite_true]
    dsimp [nxt]
    ring
  · let z0 : Fin n := ⟨0, by omega⟩
    have hz0_ne : z0 ≠ i := by
      intro h; have hv : z0.1 = i.1 := congrArg Fin.val h; dsimp [z0] at hv; omega
    have hz0_mem : z0 ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hz0_ne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hz0_mem]
    have hzero : ∑ x ∈ (Finset.univ.erase i).erase z0,
        -(if i = x then (-1 : ℝ)
          else if i.1 + 1 < n then (if x.1 = i.1 + 1 then 1 else 0)
          else (if x.1 = 0 then p else 0)) * v x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne1 : x ≠ z0 := (Finset.mem_erase.mp hx).1
      have hne2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hv0 : x.1 ≠ 0 := fun h => hne1 (Fin.ext h)
      simp [Ne.symm hne2, hlast, hv0]
    rw [hzero, add_zero]
    simp only [hlast, dite_false, Ne.symm hz0_ne, ite_false]
    have hvz : z0.1 = 0 := rfl
    simp only [hvz, ite_true]
    dsimp [z0]
    ring

/-- Closed-form first three raw moments of `feedbackLoopRep n hn p hp0 hp1`. -/
lemma feedbackLoopRep_moments (n : ℕ) (hn : 3 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let W := feedbackLoopRep n hn p hp0 hp1
    W.m1 = (n : ℝ) / (1 - p) ∧
    W.m2 = (n : ℝ) * (((n : ℝ) + 1) + ((n : ℝ) - 1) * p) / (1 - p) ^ 2 ∧
    W.m3 = ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * (1 - p) ^ 2 +
      3 * p * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 - p) +
      3 * p * (n : ℝ) ^ 2 * (((n : ℝ) + 1) + ((n : ℝ) - 1) * p)) / (1 - p) ^ 3 := by
  let W := feedbackLoopRep n hn p hp0 hp1
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_ne : 1 - p ≠ 0 := ne_of_gt h1p_pos
  let μ1 : ℝ := (n : ℝ) / (1 - p)
  let μ2 : ℝ := (n : ℝ) * (((n : ℝ) + 1) + ((n : ℝ) - 1) * p) / (1 - p) ^ 2
  let μ3 : ℝ := ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * (1 - p) ^ 2 +
    3 * p * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 - p) +
    3 * p * (n : ℝ) ^ 2 * (((n : ℝ) + 1) + ((n : ℝ) - 1) * p)) / (1 - p) ^ 3
  let v1 : Fin n → ℝ := fun i => ((n - i.1 : ℕ) : ℝ) + p * μ1
  let v2 : Fin n → ℝ := fun i =>
    ((n - i.1 : ℕ) : ℝ) * (((n - i.1 : ℕ) : ℝ) + 1) + 2 * p * μ1 * ((n - i.1 : ℕ) : ℝ) + p * μ2
  let v3 : Fin n → ℝ := fun i =>
    ((n - i.1 : ℕ) : ℝ) * (((n - i.1 : ℕ) : ℝ) + 1) * (((n - i.1 : ℕ) : ℝ) + 2) +
      3 * p * μ1 * ((n - i.1 : ℕ) : ℝ) * (((n - i.1 : ℕ) : ℝ) + 1) +
      3 * p * μ2 * ((n - i.1 : ℕ) : ℝ) + p * μ3
  have hv1_0 : v1 ⟨0, by omega⟩ = μ1 := by
    simp only [v1, Nat.sub_zero]; dsimp [μ1]; field_simp; ring
  have hv2_0 : v2 ⟨0, by omega⟩ = μ2 := by
    simp only [v2, Nat.sub_zero]; dsimp [μ1, μ2]; field_simp; ring
  have hv3_0 : v3 ⟨0, by omega⟩ = μ3 := by
    simp only [v3, Nat.sub_zero]; dsimp [μ1, μ2, μ3]; field_simp; ring
  have hv1 : PHRep.momentVec W.T 1 = v1 := by
    apply sub_eq_zero.mp
    apply W.subgen.eq_zero_of_neg_mulVec_eq_zero
    rw [Matrix.mulVec_sub, PHRep.neg_mulVec_momentVec W.subgen 0]
    ext i
    rw [Pi.sub_apply, Pi.zero_apply, feedbackLoop_neg_mulVec_row]
    simp only [PHRep.momentVec, onesVec, Pi.smul_apply, smul_eq_mul, Nat.cast_zero, zero_add,
      one_mul]
    by_cases h : i.1 + 1 < n
    · have hcast : ((n - i.1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) + 1 := by
        have : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      simp only [h, dite_true, v1, hcast]
      ring
    · have hlast : n - i.1 = 1 := by omega
      simp only [h, dite_false, hv1_0]
      simp only [v1, hlast, Nat.cast_one]
      ring
  have hv2 : PHRep.momentVec W.T 2 = v2 := by
    apply sub_eq_zero.mp
    apply W.subgen.eq_zero_of_neg_mulVec_eq_zero
    rw [Matrix.mulVec_sub, PHRep.neg_mulVec_momentVec W.subgen 1, hv1]
    ext i
    rw [Pi.sub_apply, Pi.zero_apply, feedbackLoop_neg_mulVec_row]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_one]
    by_cases h : i.1 + 1 < n
    · have hcast : ((n - i.1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) + 1 := by
        have : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      simp only [h, dite_true, v1, v2, hcast]
      ring
    · have hlast : n - i.1 = 1 := by omega
      simp only [h, dite_false, hv2_0]
      simp only [v1, v2, hlast, Nat.cast_one]
      ring
  have hv3 : PHRep.momentVec W.T 3 = v3 := by
    apply sub_eq_zero.mp
    apply W.subgen.eq_zero_of_neg_mulVec_eq_zero
    rw [Matrix.mulVec_sub, PHRep.neg_mulVec_momentVec W.subgen 2, hv2]
    ext i
    rw [Pi.sub_apply, Pi.zero_apply, feedbackLoop_neg_mulVec_row]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases h : i.1 + 1 < n
    · have hcast : ((n - i.1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) + 1 := by
        have : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      simp only [h, dite_true, v2, v3, hcast]
      ring
    · have hlast : n - i.1 = 1 := by omega
      simp only [h, dite_false, hv3_0]
      simp only [v2, v3, hlast, Nat.cast_one]
      ring
  have hdot : ∀ w : Fin n → ℝ, W.α ⬝ᵥ w = w ⟨0, by omega⟩ := by
    intro w
    unfold dotProduct
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have hrest : ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), W.α x * w x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
      have hv : x.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [W, feedbackLoopRep, hv]
    rw [hrest, add_zero]
    simp [W, feedbackLoopRep]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change W.α ⬝ᵥ PHRep.momentVec W.T 1 = μ1
    rw [hdot, hv1, hv1_0]
  · change W.α ⬝ᵥ PHRep.momentVec W.T 2 = μ2
    rw [hdot, hv2, hv2_0]
  · change W.α ⬝ᵥ PHRep.momentVec W.T 3 = μ3
    rw [hdot, hv3, hv3_0]

/-- Main cyclic witness separation theorem in every order `n ≥ 3`: for `0 < t ≤ 1 / (n - 1)` and
`p = t^2`, `W = feedbackLoopRep n hn p _ _` exceeds the sharp `APH(n)` compact-strip cap by
`((n - 1)(n - 2) / n^2) p (1 - t)^2 > 0`, and therefore has **minimal PH order `n`** and
**minimal APH order `n + 1`** under BOTH initial-atom conventions (`allowAtom = false` and
`allowAtom = true`). -/
theorem feedbackLoop_min_orders {n : ℕ} (hn : 3 ≤ n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / ((n : ℝ) - 1)) :
    let hp0 : 0 < t ^ 2 := sq_pos_of_pos ht0
    let hp1 : t ^ 2 < 1 := by
      have hn_ge3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      have ht_le_half : t ≤ 1 / 2 := by
        have : 1 / ((n : ℝ) - 1) ≤ (1 / 2 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        exact le_trans ht1 this
      nlinarith
    let W := feedbackLoopRep n hn (t ^ 2) hp0 hp1
    (W.m3 / W.m1 ^ 3 - aphCapNum n (aphStripT n (W.m2 / W.m1 ^ 2)) / (n : ℝ) ^ 2 =
      (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2) * t ^ 2 * (1 - t) ^ 2) ∧
    (0 < W.m3 / W.m1 ^ 3 - aphCapNum n (aphStripT n (W.m2 / W.m1 ^ 2)) / (n : ℝ) ^ 2) ∧
    IsMinPHOrder false n W.m1 W.m2 W.m3 ∧
    IsMinPHOrder true n W.m1 W.m2 W.m3 ∧
    IsMinAPHOrder false (n + 1) W.m1 W.m2 W.m3 ∧
    IsMinAPHOrder true (n + 1) W.m1 W.m2 W.m3 := by
  have hn_ge3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have ht_le_half : t ≤ 1 / 2 := by
    have : 1 / ((n : ℝ) - 1) ≤ (1 / 2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact le_trans ht1 this
  have ht_lt1 : t < 1 := by linarith
  have hp0 : 0 < t ^ 2 := sq_pos_of_pos ht0
  have hp1 : t ^ 2 < 1 := by nlinarith
  have h1p_pos : 0 < 1 - t ^ 2 := by linarith
  have h1p_ne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1p_pos
  let W := feedbackLoopRep n hn (t ^ 2) hp0 hp1
  have hW_af : W.IsAtomFree := feedbackLoopRep_isAtomFree n hn (t ^ 2) hp0 hp1
  obtain ⟨hm1, hm2, hm3⟩ := feedbackLoopRep_moments n hn (t ^ 2) hp0 hp1
  change W.m1 = _ at hm1
  change W.m2 = _ at hm2
  change W.m3 = _ at hm3
  have hWm1_pos : 0 < W.m1 := by rw [hm1]; exact div_pos hn_pos h1p_pos
  have hx_val : W.m2 / W.m1 ^ 2 = (((n : ℝ) + 1) + ((n : ℝ) - 1) * t ^ 2) / (n : ℝ) := by
    rw [hm1, hm2]; field_simp
  have hx_upper : W.m2 / W.m1 ^ 2 ≤ (n : ℝ) / ((n : ℝ) - 1) := by
    rw [hx_val, div_le_div_iff₀ hn_pos hn1_pos]
    have hbt2 : ((n : ℝ) - 1) * t ^ 2 ≤ 1 / ((n : ℝ) - 1) := by
      have hsq : t ^ 2 ≤ (1 / ((n : ℝ) - 1)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt ht0) ht1 2
      have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hn1_pos)
      have hrhs : ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1)) ^ 2 = 1 / ((n : ℝ) - 1) := by
        field_simp
      rwa [hrhs] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hbt2 (le_of_lt hn1_pos)
    have hrhs2 : (1 / ((n : ℝ) - 1)) * ((n : ℝ) - 1) = 1 := div_mul_cancel₀ 1 hn1_ne
    rw [hrhs2] at hmul2
    nlinarith
  have ht_strip : aphStripT n (W.m2 / W.m1 ^ 2) = t := by
    rw [hx_val]
    unfold aphStripT
    have hrad : 1 + (n : ℝ) * ((((n : ℝ) + 1 + ((n : ℝ) - 1) * t ^ 2) / (n : ℝ)) - 2) /
        ((n : ℝ) - 1) = t ^ 2 := by
      field_simp; ring
    rw [hrad, Real.sqrt_sq (le_of_lt ht0)]
  have hexcess : W.m3 / W.m1 ^ 3 - aphCapNum n (aphStripT n (W.m2 / W.m1 ^ 2)) / (n : ℝ) ^ 2 =
      (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2) * t ^ 2 * (1 - t) ^ 2 := by
    rw [ht_strip, hm1, hm3]
    unfold aphCapNum
    field_simp
    ring
  have hexcess_pos :
      0 < W.m3 / W.m1 ^ 3 - aphCapNum n (aphStripT n (W.m2 / W.m1 ^ 2)) / (n : ℝ) ^ 2 := by
    rw [hexcess]
    exact mul_pos (mul_pos (div_pos (mul_pos hn1_pos hn2_pos) (sq_pos_of_pos hn_pos)) hp0)
      (sq_pos_of_pos (by linarith))
  -- Therefore NO `APH(n)` (even with an initial atom!) can match `(W.m1, W.m2, W.m3)`!
  have hno_aph_true_n : ¬ MatchesAPH true n W.m1 W.m2 W.m3 := by
    rintro ⟨Q, _, hacyc, hQ1, hQ2, hQ3⟩
    have hQm1 : 0 < Q.m1 := by rwa [hQ1]
    have hQx_hi : Q.m2 / Q.m1 ^ 2 ≤ (n : ℝ) / ((n : ℝ) - 1) := by
      rw [hQ1, hQ2]; exact hx_upper
    have hcap := aph_compact_strip_upper_bound (by omega : 2 ≤ n) Q hacyc hQm1 hQx_hi
    rw [hQ1, hQ2, hQ3] at hcap
    linarith
  -- Moreover NO `PH(m)` with `m < n` (even with an initial atom!) can match `(W.m1, W.m2, W.m3)`!
  have hno_ph_true_lt : ∀ m < n, ¬ MatchesPH true m W.m1 W.m2 W.m3 := by
    intro m hm hph_m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rcases hph_m with ⟨Q, _, hQ1, _, _⟩
      have h0 : Q.m1 = 0 := by simp [PHRep.m1, PHRep.rawMoment, dotProduct]
      linarith
    · -- Lift `Q` by `matchesPH_mono` to order `n - 1` (`1 ≤ m ≤ n - 1`, `2 ≤ n - 1`):
      have hph_nm1 : MatchesPH true (n - 1) W.m1 W.m2 W.m3 :=
        matchesPH_mono (by omega : m ≤ n - 1) hph_m
      rcases hph_nm1 with ⟨Q, _, hQ1, hQ2, hQ3⟩
      have hnm1_ge1 : 1 ≤ n - 1 := by omega
      have hQm1 : 0 < Q.m1 := by rwa [hQ1]
      have hvar_nm1 := ph_variance_bound hnm1_ge1 Q hQm1
      have hb_nm1 : (((n - 1 : ℕ) + 1 : ℝ) / (n - 1 : ℕ)) = (n : ℝ) / ((n : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      rw [hb_nm1, hQ1, hQ2] at hvar_nm1
      have hvar_le : W.m2 ≤ ((n : ℝ) / ((n : ℝ) - 1)) * W.m1 ^ 2 := by
        have := (div_le_iff₀ (sq_pos_of_pos hWm1_pos)).mp hx_upper
        linarith
      have hvar_eq : Q.m2 = (((n - 1 : ℕ) + 1 : ℝ) / (n - 1 : ℕ)) * Q.m1 ^ 2 := by
        rw [hb_nm1, hQ1, hQ2]
        exact le_antisymm hvar_le hvar_nm1
      have haph_nm1 : MatchesAPH false (n - 1) Q.m1 Q.m2 Q.m3 :=
        (ph_variance_eq_matchesAPH hnm1_ge1 Q hQm1 hvar_eq).2
      rw [hQ1, hQ2, hQ3] at haph_nm1
      exact hno_aph_true_n
        (matchesAPH_false_imp_true (matchesAPH_mono (by omega : n - 1 ≤ n) haph_nm1))
  have hph_false_n : MatchesPH false n W.m1 W.m2 W.m3 := ⟨W, hW_af, rfl, rfl, rfl⟩
  have hph_true_n : MatchesPH true n W.m1 W.m2 W.m3 := matchesPH_false_imp_true hph_false_n
  have hmin_ph_false : IsMinPHOrder false n W.m1 W.m2 W.m3 :=
    ⟨hWm1_pos, hph_false_n, fun m hm h => hno_ph_true_lt m hm (matchesPH_false_imp_true h)⟩
  have hmin_ph_true : IsMinPHOrder true n W.m1 W.m2 W.m3 :=
    ⟨hWm1_pos, hph_true_n, hno_ph_true_lt⟩
  have haph_false_succ : MatchesAPH false (n + 1) W.m1 W.m2 W.m3 :=
    ph_matches_aph_succ false (by omega : 1 ≤ n) hWm1_pos hph_false_n
  have haph_true_succ : MatchesAPH true (n + 1) W.m1 W.m2 W.m3 :=
    matchesAPH_false_imp_true haph_false_succ
  have hno_aph_true_lt_succ : ∀ m < n + 1, ¬ MatchesAPH true m W.m1 W.m2 W.m3 := by
    intro m hm haph_m
    exact hno_aph_true_n (matchesAPH_mono (by omega : m ≤ n) haph_m)
  have hmin_aph_false : IsMinAPHOrder false (n + 1) W.m1 W.m2 W.m3 :=
    ⟨hWm1_pos, haph_false_succ,
      fun m hm h => hno_aph_true_lt_succ m hm (matchesAPH_false_imp_true h)⟩
  have hmin_aph_true : IsMinAPHOrder true (n + 1) W.m1 W.m2 W.m3 :=
    ⟨hWm1_pos, haph_true_succ, hno_aph_true_lt_succ⟩
  exact ⟨hexcess, hexcess_pos, hmin_ph_false, hmin_ph_true, hmin_aph_false, hmin_aph_true⟩

/-- Concrete rational separation at `(n, p) = (3, 1 / 4)` (`t = 1 / 2`): raw moments `(4, 24, 200)`
have minimal PH order `3` and minimal APH order `4` under both atom conventions, while every
3-phase acyclic PH matching `(4, 24)` satisfies `m₃ ≤ 1792 / 9`. -/
theorem witness_three_quarter_separation :
    IsMinPHOrder false 3 4 24 200 ∧
    IsMinPHOrder true 3 4 24 200 ∧
    IsMinAPHOrder false 4 4 24 200 ∧
    IsMinAPHOrder true 4 4 24 200 ∧
    (∀ Q : PHRep 3, IsAcyclic Q.T → Q.m1 = 4 → Q.m2 = 24 → Q.m3 ≤ 1792 / 9) := by
  have ht0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ht1 : (1 / 2 : ℝ) ≤ 1 / (((3 : ℕ) : ℝ) - 1) := by norm_num
  obtain ⟨_, _, hph_f, hph_t, haph_f, haph_t⟩ :=
    feedbackLoop_min_orders (by decide : 3 ≤ 3) ht0 ht1
  obtain ⟨hm1, hm2, hm3⟩ :=
    feedbackLoopRep_moments 3 (by decide) ((1 / 2 : ℝ) ^ 2) (by norm_num) (by norm_num)
  have hv1 : (feedbackLoopRep 3 (by decide) ((1 / 2 : ℝ) ^ 2) (by norm_num) (by norm_num)).m1 = 4 := by
    rw [hm1]; norm_num
  have hv2 : (feedbackLoopRep 3 (by decide) ((1 / 2 : ℝ) ^ 2) (by norm_num) (by norm_num)).m2 = 24 := by
    rw [hm2]; norm_num
  have hv3 : (feedbackLoopRep 3 (by decide) ((1 / 2 : ℝ) ^ 2) (by norm_num) (by norm_num)).m3 = 200 := by
    rw [hm3]; norm_num
  rw [hv1, hv2, hv3] at hph_f hph_t haph_f haph_t
  exact ⟨hph_f, hph_t, haph_f, haph_t, aph3_cap_at_4_24⟩

/-! ### Mixed-Convention Atom Removal (`PH(n)` with Atom → Atom-Free `APH`) -/

/-- Universal `(n + 2)`-phase atom-removal theorem: every positive-mean `PH(n)` moment triple
(`n ≥ 1`, initial atom allowed) admits an exact **atom-free** acyclic `(n + 2)`-phase match. -/
theorem ph_with_atom_matches_atomFree_aph_add_two {n : ℕ} (hn : 1 ≤ n)
    {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁)
    (hph : MatchesPH true n μ₁ μ₂ μ₃) :
    MatchesAPH false (n + 2) μ₁ μ₂ μ₃ := by
  rcases hph with ⟨P, _, rfl, rfl, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hvar_n := ph_variance_bound hn P hμ₁
  have hrat_n := ph_ratio_bound hn P hμ₁
  have hb_strict : (((n + 1 : ℕ) + 1 : ℝ) / (n + 1 : ℕ)) < ((n + 1 : ℝ) / n) := by
    push_cast
    rw [div_lt_div_iff₀ hn1_pos hn_pos]
    nlinarith
  have hc_strict : (((n + 1 : ℕ) + 2 : ℝ) / ((n + 1 : ℕ) + 1)) < ((n + 2 : ℝ) / (n + 1)) := by
    push_cast
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1 + 1) hn1_pos]
    nlinarith
  have hPm2_pos : 0 < P.m2 :=
    lt_of_lt_of_le (mul_pos (div_pos hn1_pos hn_pos) (sq_pos_of_pos hμ₁)) hvar_n
  have hvar_succ : (((n + 1 : ℕ) + 1 : ℝ) / (n + 1 : ℕ)) * P.m1 ^ 2 < P.m2 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hb_strict (sq_pos_of_pos hμ₁)) hvar_n
  have hrat_succ : (((n + 1 : ℕ) + 2 : ℝ) / ((n + 1 : ℕ) + 1)) * P.m2 ^ 2 < P.m1 * P.m3 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hc_strict (sq_pos_of_pos hPm2_pos)) hrat_n
  exact strict_interior_matchesAPH_false_succ (by omega : 1 ≤ n + 1) hμ₁ hvar_succ hrat_succ

/-- Sharp boundary crossover theorem for initial-atom removal on `r = (n + 2) / (n + 1)` with
`x = μ₂ / μ₁^2 > (n + 1) / n` (`n ≥ 1`):
1. `(μ₁, μ₂, μ₃)` has minimal PH order `n` when an initial atom is allowed (`IsMinPHOrder true n`),
2. If `x < (n + 5) / (n + 2)`, its minimal **atom-free** APH order is **`n + 1`**,
3. If `x ≥ (n + 5) / (n + 2)`, its minimal **atom-free** APH order is **`n + 2`**. -/
theorem mixed_boundary_min_atomFree_aph_order {n : ℕ} (hn : 1 ≤ n)
    {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁)
    (hx_gt : ((n + 1 : ℝ) / n) < μ₂ / μ₁ ^ 2)
    (hrat_eq : μ₁ * μ₃ = ((n + 2 : ℝ) / (n + 1)) * μ₂ ^ 2) :
    IsMinPHOrder true n μ₁ μ₂ μ₃ ∧
    (μ₂ / μ₁ ^ 2 < ((n + 5 : ℝ) / (n + 2)) → IsMinAPHOrder false (n + 1) μ₁ μ₂ μ₃) ∧
    (((n + 5 : ℝ) / (n + 2)) ≤ μ₂ / μ₁ ^ 2 → IsMinAPHOrder false (n + 2) μ₁ μ₂ μ₃) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn2_pos
  have hμ₁_ne : μ₁ ≠ 0 := ne_of_gt hμ₁
  let bn : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  let cn : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1)
  let xstar : ℝ := ((n : ℝ) + 5) / ((n : ℝ) + 2)
  let x : ℝ := μ₂ / μ₁ ^ 2
  have hbn_pos : 0 < bn := div_pos hn1_pos hn_pos
  have hcn_pos : 0 < cn := div_pos hn2_pos hn1_pos
  have hx_pos : 0 < x := lt_trans hbn_pos hx_gt
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hμ₂_eq : μ₂ = x * μ₁ ^ 2 := by dsimp [x]; field_simp
  have hμ₂_pos : 0 < μ₂ := by rw [hμ₂_eq]; exact mul_pos hx_pos (sq_pos_of_pos hμ₁)
  -- 1. Realize `(μ₁, μ₂, μ₃)` in `PH(n)` with initial atom by `s`-thinned `n`-phase Erlang!
  let s : ℝ := bn / x
  have hs_pos : 0 < s := div_pos hbn_pos hx_pos
  have hs_lt1 : s < 1 := (div_lt_one hx_pos).mpr hx_gt
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  let L : ℝ := μ₁ / s
  have hL_pos : 0 < L := div_pos hμ₁ hs_pos
  obtain ⟨he1, he2, he3⟩ := erlangRep_moments n hn L hL_pos
  let E := (erlangRep n hn L hL_pos).thin s (le_of_lt hs_pos) (le_of_lt hs_lt1)
  have hE1 : E.m1 = μ₁ := by
    rw [PHRep.m1, PHRep.thin_rawMoment_succ]
    change s * (erlangRep n hn L hL_pos).m1 = μ₁
    rw [he1]; dsimp [L]; field_simp
  have hE2 : E.m2 = μ₂ := by
    rw [PHRep.m2, PHRep.thin_rawMoment_succ]
    change s * (erlangRep n hn L hL_pos).m2 = μ₂
    rw [he2, hμ₂_eq]; dsimp [L, s, bn]; field_simp
  have hE3 : E.m3 = μ₃ := by
    rw [PHRep.m3, PHRep.thin_rawMoment_succ]
    change s * (erlangRep n hn L hL_pos).m3 = μ₃
    have hμ₃_eq : μ₃ = cn * μ₂ ^ 2 / μ₁ := by
      have : μ₃ * μ₁ = cn * μ₂ ^ 2 := by dsimp [cn]; linarith
      rw [← this]; field_simp
    rw [he3, hμ₃_eq, hμ₂_eq]; dsimp [L, s, bn, cn]; field_simp
  have hph_true_n : MatchesPH true n μ₁ μ₂ μ₃ := ⟨E, trivial, hE1, hE2, hE3⟩
  have hmin_ph_true : IsMinPHOrder true n μ₁ μ₂ μ₃ := by
    refine ⟨hμ₁, hph_true_n, ?_⟩
    intro m hm hph_m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rcases hph_m with ⟨Q, _, hQ1, _, _⟩
      have h0 : Q.m1 = 0 := by simp [PHRep.m1, PHRep.rawMoment, dotProduct]
      linarith
    · rcases hph_m with ⟨Q, _, hQ1, hQ2, hQ3⟩
      have hQm1 : 0 < Q.m1 := by rwa [hQ1]
      have hrat_m := ph_ratio_bound hm_pos Q hQm1
      rw [hQ1, hQ2, hQ3, hrat_eq] at hrat_m
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlt_m : (m : ℝ) < n := Nat.cast_lt.mpr hm
      have hc_strict : ((n + 2 : ℝ) / (n + 1)) < ((m + 2 : ℝ) / (m + 1)) := by
        rw [div_lt_div_iff₀ hn1_pos hm1_pos]; nlinarith
      have : ((n + 2 : ℝ) / (n + 1)) * μ₂ ^ 2 < ((m + 2 : ℝ) / (m + 1)) * μ₂ ^ 2 :=
        mul_lt_mul_of_pos_right hc_strict (sq_pos_of_pos hμ₂_pos)
      linarith
  -- Also no atom-free `PH(m)` (`m ≤ n`) can match `(μ₁, μ₂, μ₃)`:
  have hno_af_le_n : ∀ m ≤ n, ¬ MatchesAPH false m μ₁ μ₂ μ₃ := by
    intro m hm haph_m
    have haph_n := matchesAPH_mono hm haph_m
    rcases haph_n with ⟨Q, hQ_af, _, hQ1, hQ2, hQ3⟩
    change Q.IsAtomFree at hQ_af
    have hQm1 : 0 < Q.m1 := by rwa [hQ1]
    have hQrat : Q.m1 * Q.m3 = ((n + 2 : ℝ) / (n + 1)) * Q.m2 ^ 2 := by
      rw [hQ1, hQ2, hQ3]; exact hrat_eq
    have hQvar_eq := ((ph_ratio_eq_matchesAPH hn Q hQm1 hQrat).2 hQ_af).1
    rw [hQ1, hQ2] at hQvar_eq
    have : x = bn := by dsimp [x, bn]; rw [hQvar_eq]; field_simp
    linarith
  refine ⟨hmin_ph_true, ?_, ?_⟩
  · -- 2. Below crossover `x < (n + 5) / (n + 2)`: minimal atom-free APH order is `n + 1`!
    intro hx_lt_star
    change x < xstar at hx_lt_star
    have hxstar_le2 : xstar ≤ 2 := by
      dsimp [xstar]
      rw [div_le_iff₀ hn2_pos]
      have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
    have hx_lt2 : x < 2 := lt_of_lt_of_le hx_lt_star hxstar_le2
    -- Construct explicit `b₁ ∈ (0, 1 / 2]` with `f_n(b₁) ≤ x` and `familyAM3 n x b₁ < cn * x^2`!
    let b₁ : ℝ :=
      min (1 / 2) (min ((x - bn) / 2) ((x * (xstar - x)) / (4 * ((x - 2) ^ 2 + 1))))
    have hb₁_pos : 0 < b₁ := by
      apply lt_min (by norm_num)
      apply lt_min (by linarith)
      exact div_pos (mul_pos hx_pos (by linarith)) (by positivity)
    have hb₁_le_half : b₁ ≤ 1 / 2 := min_le_left _ _
    have hb₁_le_xbn : b₁ ≤ (x - bn) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hb₁_le_rat : b₁ ≤ (x * (xstar - x)) / (4 * ((x - 2) ^ 2 + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hb₁_lt1 : b₁ < 1 := by linarith
    have hb₁_feas : 2 * b₁ + ((n + 1 : ℝ) / n) * (1 - b₁) ^ 2 ≤ x := by
      change 2 * b₁ + bn * (1 - b₁) ^ 2 ≤ x
      have hdiff : (bn + 2 * b₁) - (2 * b₁ + bn * (1 - b₁) ^ 2) = bn * b₁ * (2 - b₁) := by ring
      have hpos : 0 < bn * b₁ * (2 - b₁) :=
        mul_pos (mul_pos hbn_pos hb₁_pos) (by linarith)
      linarith
    have hb₁_m3 : familyAM3 n x b₁ < cn * x ^ 2 := by
      have h1b_pos : 0 < 1 - b₁ := by linarith
      have h1b_ne : 1 - b₁ ≠ 0 := ne_of_gt h1b_pos
      have hid : (1 - b₁) * (familyAM3 n x b₁ - cn * x ^ 2) =
          b₁ * cn * (b₁ * (x - 2) ^ 2 - (1 - b₁) * x * (xstar - x)) := by
        unfold familyAM3
        dsimp [cn, xstar]
        field_simp
        ring
      have h1 : b₁ * (x - 2) ^ 2 < b₁ * ((x - 2) ^ 2 + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hb₁_pos
      have h2 : b₁ * ((x - 2) ^ 2 + 1) ≤ (x * (xstar - x)) / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((x - 2) ^ 2 + 1))).mp hb₁_le_rat
        linarith
      have h3 : (x * (xstar - x)) / 4 < (1 - b₁) * x * (xstar - x) := by
        have hxx_pos : 0 < x * (xstar - x) := mul_pos hx_pos (by linarith)
        have hhalf : (1 / 4 : ℝ) < 1 - b₁ := by linarith
        have := mul_lt_mul_of_pos_right hhalf hxx_pos
        linarith
      have hneg : b₁ * cn * (b₁ * (x - 2) ^ 2 - (1 - b₁) * x * (xstar - x)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hb₁_pos hcn_pos) (by linarith)
      rw [← hid] at hneg
      have : familyAM3 n x b₁ - cn * x ^ 2 < 0 := neg_of_mul_neg_right hneg (le_of_lt h1b_pos)
      linarith
    have hunit : MatchesAPH false (n + 1) 1 x (cn * x ^ 2) :=
      familyAB_below_two_from_point hn hx_gt hx_lt2
        (mul_pos hcn_pos (sq_pos_of_pos hx_pos))
        (le_of_lt hb₁_pos) hb₁_lt1 hb₁_feas hb₁_m3
    rcases hunit with ⟨P, haf, hacyc, hP1, hP2, hP3⟩
    let Q := P.scale μ₁ hμ₁
    have haph_succ : MatchesAPH false (n + 1) μ₁ μ₂ μ₃ := by
      refine ⟨Q, (PHRep.scale_isAtomFree P hμ₁).mpr haf,
        (PHRep.scale_isAcyclic P hμ₁).mpr hacyc, ?_, ?_, ?_⟩
      · rw [PHRep.scale_m1, hP1, mul_one]
      · rw [PHRep.scale_m2, hP2, hμ₂_eq]; ring
      · rw [PHRep.scale_m3, hP3]
        have hμ₃_val : μ₃ = μ₁ ^ 3 * (cn * x ^ 2) := by
          have : μ₁ * μ₃ = cn * (x * μ₁ ^ 2) ^ 2 := by rw [← hμ₂_eq]; exact hrat_eq
          have h1 : μ₁ * (μ₃ - μ₁ ^ 3 * (cn * x ^ 2)) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hμ₁_ne)
        rw [hμ₃_val]
    exact ⟨hμ₁, haph_succ, fun m hm => hno_af_le_n m (by omega)⟩
  · -- 3. At or above crossover `x ≥ (n + 5) / (n + 2)`: minimal atom-free APH order is `n + 2`!
    intro hx_ge_star
    have haph_add2 : MatchesAPH false (n + 2) μ₁ μ₂ μ₃ :=
      ph_with_atom_matches_atomFree_aph_add_two hn hμ₁ hph_true_n
    refine ⟨hμ₁, haph_add2, ?_⟩
    intro m hm haph_m
    have haph_succ : MatchesAPH false (n + 1) μ₁ μ₂ μ₃ :=
      matchesAPH_mono (by omega : m ≤ n + 1) haph_m
    rcases haph_succ with ⟨Q, hQ_af, hQ_acyc, hQ1, hQ2, hQ3⟩
    change Q.IsAtomFree at hQ_af
    have hQ_gt : ((n + 1 : ℝ) / n) < Q.m2 / Q.m1 ^ 2 := by rw [hQ1, hQ2]; exact hx_gt
    have hQ_ge : ((n + 5 : ℝ) / (n + 2)) ≤ Q.m2 / Q.m1 ^ 2 := by rw [hQ1, hQ2]; exact hx_ge_star
    have hstrict := atomFree_aph_succ_boundary_obstruction hn Q hQ_af hQ_acyc hQ_gt hQ_ge
    rw [hQ1, hQ2, hQ3] at hstrict
    linarith

/-- Explicit mixed-convention gap-`2` witness in every order `n ≥ 1`: the boundary triple
`(1, 4, 16 * (n + 2) / (n + 1))` has minimal PH order `n` when an initial atom is allowed and
minimal atom-free APH order `n + 2`. -/
theorem mixed_gap_two_witness_every_order (n : ℕ) (hn : 1 ≤ n) :
    let μ₃ : ℝ := ((n + 2 : ℝ) / (n + 1)) * 16
    IsMinPHOrder true n 1 4 μ₃ ∧ IsMinAPHOrder false (n + 2) 1 4 μ₃ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hx_gt : ((n + 1 : ℝ) / n) < (4 : ℝ) / (1 : ℝ) ^ 2 := by
    rw [one_pow, div_one, div_lt_iff₀ hn_pos]; linarith
  have hx_ge_star : ((n + 5 : ℝ) / (n + 2)) ≤ (4 : ℝ) / (1 : ℝ) ^ 2 := by
    rw [one_pow, div_one, div_le_iff₀ hn2_pos]; linarith
  have hrat_eq : (1 : ℝ) * (((n + 2 : ℝ) / (n + 1)) * 16) =
      ((n + 2 : ℝ) / (n + 1)) * (4 : ℝ) ^ 2 := by ring
  obtain ⟨hph, _, haph2⟩ :=
    mixed_boundary_min_atomFree_aph_order hn zero_lt_one hx_gt hrat_eq
  exact ⟨hph, haph2 hx_ge_star⟩

theorem cyclicPhaseThreeMomentOrderGap_aux : Claim.cyclicPhaseThreeMomentOrderGap := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro allowAtom n hn μ₁ μ₂ μ₃ hmin
    exact minAPHOrder_eq_or_succ allowAtom hn hmin
  · intro allowAtom μ₁ μ₂ μ₃
    exact ⟨matchesAPH_iff_matchesPH_one allowAtom μ₁ μ₂ μ₃,
      matchesAPH_iff_matchesPH_two allowAtom μ₁ μ₂ μ₃⟩
  · intro n hn
    have hn_ge3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    let t : ℝ := 1 / ((n : ℝ) - 1)
    have ht0 : 0 < t := div_pos one_pos hn1_pos
    obtain ⟨_, _, h1, h2, h3, h4⟩ := feedbackLoop_min_orders hn ht0 le_rfl
    exact ⟨_, _, _, h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4, _⟩ := witness_three_quarter_separation
    exact ⟨h1, h2, h3, h4⟩

theorem acyclicPhaseCompactStripUpperBound_aux : Claim.acyclicPhaseCompactStripUpperBound :=
  fun _ hn P hacyc hm1 hx => aph_compact_strip_upper_bound hn P hacyc hm1 hx

theorem phaseTypeAtomRemovalOrderCrossover_aux : Claim.phaseTypeAtomRemovalOrderCrossover := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn μ₁ μ₂ μ₃ hμ₁ hph
    exact ph_with_atom_matches_atomFree_aph_add_two hn hμ₁ hph
  · intro n hn μ₁ μ₂ μ₃ hμ₁ hx hrat
    exact mixed_boundary_min_atomFree_aph_order hn hμ₁ hx hrat
  · intro n hn
    obtain ⟨h1, h2⟩ := mixed_gap_two_witness_every_order n hn
    exact ⟨1, 4, ((n + 2 : ℝ) / (n + 1)) * 16, h1, h2⟩

end TruthMines.Results.CyclicPhaseMomentMatching

