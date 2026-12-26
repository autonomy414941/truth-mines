/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FrobeniusJordanCrossingWires.FrobeniusJordanAlgebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Hamming-Slice Multilinear Dimension over `𝔽₂` via `ZMod 2` Ballot Monomials and Pascal Recurrence

Proves two self-contained combinatorial/linear-algebraic pillars for `Claim 1.1`:
1. **`finrank_sliceSpace`**: On the Hamming slice `{Z ⊆ Fin m | |Z| = δ}`, the `𝔽₂`-span
   `sliceSpace m δ κ` of all multilinear monomials `Z ↦ [S ⊆ Z]` of degree `|S| ≤ κ` has exact
   dimension `m.choose κ` whenever `κ ≤ δ ≤ m - κ`.
   - *Upper bound (`≤ m.choose κ`)*: Pascal count `|ballotSet m κ| = m.choose κ` combined with an
     explicit `ZMod 2` binomial-difference reduction (`choose_sub_eq_sum_zmod2`) expanding every
     non-ballot monomial into monomials of strictly smaller `(card, -∑ i)` measure.
   - *Lower bound (`≥ m.choose κ`)*: Rank-nullity Pascal induction on `m` along the hyperplane
     restriction `Fin.last m' ∉ Z`, anchored at `κ = 0`, `δ = κ`, and `δ = m - κ` (via `Z ↦ Zᶜ`).
2. **`sum_filtration_blocks_eq_choose_sum`**: Exact `2`-step Pascal induction on `b` proving
   `∑_{k = 0}^r C(b, k) 2^k ∑_{δ = 0}^{r - k} C(b - k, min(δ, r - k - δ)) = ∑_{j = 0}^r C(2b + 1, j)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FrobeniusJordanCrossingWires

open scoped BigOperators

/-! ## `ZMod 2` Newton Binomial Difference Identity -/

/-- Over `ZMod 2`, `C(M - Y, ℓ) = ∑_{k = 0}^ℓ C(M - k, ℓ - k) · C(Y, k)` for all `ℓ ≤ M` and
`Y ≤ M`. -/
lemma choose_sub_eq_sum_zmod2 :
    ∀ (Y M ℓ : ℕ), ℓ ≤ M → Y ≤ M →
      (((M - Y).choose ℓ : ℕ) : ZMod 2) =
        ∑ k ∈ Finset.range (ℓ + 1),
          (((M - k).choose (ℓ - k) : ℕ) : ZMod 2) * ((Y.choose k : ℕ) : ZMod 2)
  | 0, M, ℓ, _, _ => by
      rw [Nat.sub_zero, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        cases k with
        | zero => exact False.elim (hk0 rfl)
        | succ k' => simp [Nat.choose_zero_succ]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ)))
  | Y + 1, M, 0, _, _ => by
      simp
  | Y + 1, M, ℓ' + 1, hℓ, hY => by
      have hYM : Y ≤ M := Nat.le_of_succ_le hY
      have hYM1 : Y ≤ M - 1 := by omega
      have hℓM1 : ℓ' ≤ M - 1 := by omega
      have ih1 := choose_sub_eq_sum_zmod2 Y M (ℓ' + 1) hℓ hYM
      have ih2 := choose_sub_eq_sum_zmod2 Y (M - 1) ℓ' hℓM1 hYM1
      -- Relate LHS via Pascal: C(M - Y, ℓ' + 1) = C(M - 1 - Y, ℓ' + 1) + C(M - 1 - Y, ℓ')
      have hsubEq : M - Y = (M - (Y + 1)) + 1 := by omega
      have hsub1 : M - 1 - Y = M - (Y + 1) := by omega
      have hPascalNat :
          (M - Y).choose (ℓ' + 1) =
            (M - (Y + 1)).choose (ℓ' + 1) + (M - (Y + 1)).choose ℓ' := by
        rw [hsubEq, Nat.choose_succ_succ, add_comm]
      have hLHS :
          (((M - (Y + 1)).choose (ℓ' + 1) : ℕ) : ZMod 2) =
            (((M - Y).choose (ℓ' + 1) : ℕ) : ZMod 2) +
              (((M - 1 - Y).choose ℓ' : ℕ) : ZMod 2) := by
        rw [hsub1, hPascalNat]
        push_cast
        rw [add_assoc, zmod2_add_self, add_zero]
      rw [hLHS, ih1, ih2]
      -- Combine the two sums by peeling k = 0 from both LHS (ih1) and RHS
      rw [Finset.sum_range_succ' _ (ℓ' + 1),
        Finset.sum_range_succ' (fun k => (((M - k).choose (ℓ' + 1 - k) : ℕ) : ZMod 2) *
          (((Y + 1).choose k : ℕ) : ZMod 2)) (ℓ' + 1)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [add_right_comm]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < ℓ' + 1 := Finset.mem_range.mp hj
      have hMk : M - 1 - j = M - (j + 1) := by omega
      have hℓk : ℓ' + 1 - (j + 1) = ℓ' - j := by omega
      rw [hMk, hℓk, ← mul_add]
      congr 1
      rw [← Nat.cast_add, add_comm, ← Nat.choose_succ_succ]

/-! ## Ballot Family and Pascal Cardinality `|ballotSet m κ| = C(m, κ)` -/

/-- A subset `S ⊆ Fin m` is `(m, κ)`-ballot when `|S| ≤ κ` and every prefix `{0, …, p}` contains at
most `(p + 1) / 2` elements of `S`. -/
def isBallot (m κ : ℕ) (S : Finset (Fin m)) : Prop :=
  S.card ≤ κ ∧ ∀ p : Fin m, 2 * (S.filter (fun i => i ≤ p)).card ≤ p.1 + 1

instance decidableIsBallot (m κ : ℕ) (S : Finset (Fin m)) : Decidable (isBallot m κ S) := by
  unfold isBallot
  infer_instance

/-- Finite set of all `(m, κ)`-ballot subsets of `Fin m`. -/
def ballotSet (m κ : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (isBallot m κ)

private lemma restrictInit_card {m : ℕ} (S : Finset (Fin (m + 1))) :
    S.card =
      ((Finset.univ : Finset (Fin m)).filter (fun i => i.castSucc ∈ S)).card +
        (if Fin.last m ∈ S then 1 else 0) := by
  let S₀ := S.filter (fun j => j ≠ Fin.last m)
  have hsplit : S.card = S₀.card + (S.filter (fun j => j = Fin.last m)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, S₀]
      by_cases hj : j = Fin.last m <;> simp [hj]
    · rw [Finset.disjoint_filter]
      intro _ _ hne heq
      exact hne heq
  rw [hsplit]
  congr 1
  · refine Finset.card_bij (fun j hj => j.castPred ((Finset.mem_filter.mp hj).2)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred]
      exact (Finset.mem_filter.mp hj).1
    · intro j₁ hj₁ j₂ hj₂ hEq
      have := congrArg Fin.castSucc hEq
      simpa [Fin.castSucc_castPred] using this
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.castSucc, Finset.mem_filter.mpr ⟨hi, Fin.castSucc_ne_last i⟩, ?_⟩
      exact Fin.castPred_castSucc
  · by_cases h : Fin.last m ∈ S
    · have hf : S.filter (fun j => j = Fin.last m) = {Fin.last m} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
      simp [h, hf]
    · have hf : S.filter (fun j => j = Fin.last m) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hj heq
        exact h (heq ▸ hj)
      simp [h, hf]

private lemma prefix_filter_castSucc {m : ℕ} (S : Finset (Fin (m + 1))) (p : Fin m) :
    (S.filter (fun j => j ≤ p.castSucc)).card =
      (((Finset.univ : Finset (Fin m)).filter (fun i => i.castSucc ∈ S)).filter
        (fun i => i ≤ p)).card := by
  refine Finset.card_bij
    (fun j hj =>
      have hjle : j ≤ p.castSucc := (Finset.mem_filter.mp hj).2
      have hjne : j ≠ Fin.last m := ne_of_lt (lt_of_le_of_lt hjle (Fin.castSucc_lt_last p))
      j.castPred hjne) ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjS, hjle⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred]
    exact ⟨hjS, Fin.castSucc_le_castSucc_iff.mp (by simpa [Fin.castSucc_castPred] using hjle)⟩
  · intro j₁ _ j₂ _ hEq
    have := congrArg Fin.castSucc hEq
    simpa [Fin.castSucc_castPred] using this
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi1, hile⟩
    have hiS : i.castSucc ∈ S := (Finset.mem_filter.mp hi1).2
    refine ⟨i.castSucc,
      Finset.mem_filter.mpr ⟨hiS, Fin.castSucc_le_castSucc_iff.mpr hile⟩, ?_⟩
    exact Fin.castPred_castSucc

lemma card_ballotSet : ∀ (m κ : ℕ), 2 * κ ≤ m → (ballotSet m κ).card = m.choose κ
  | m, 0, _ => by
      have hEq : ballotSet m 0 = {∅} := by
        ext S
        simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          isBallot, Nat.le_zero, Finset.card_eq_zero]
        constructor
        · exact fun h => h.1
        · rintro rfl
          exact ⟨rfl, fun _ => by simp⟩
      simp [hEq]
  | 0, κ + 1, h => by omega
  | m + 1, κ + 1, h => by
      -- Partition ballotSet (m + 1) (κ + 1) by Fin.last m ∉ S vs Fin.last m ∈ S
      let B0 := (ballotSet (m + 1) (κ + 1)).filter (fun S => Fin.last m ∉ S)
      let B1 := (ballotSet (m + 1) (κ + 1)).filter (fun S => Fin.last m ∈ S)
      have hpart : (ballotSet (m + 1) (κ + 1)).card = B0.card + B1.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext S
          simp only [Finset.mem_union, Finset.mem_filter, B0, B1]
          by_cases hL : Fin.last m ∈ S <;> simp [hL]
        · rw [Finset.disjoint_filter]
          intro _ _ hnot hin
          exact hnot hin
      -- Helper equivalence between {S ⊆ Fin (m+1) | last ∉ S} and Finset (Fin m)
      have hB1 : B1.card = m.choose κ := by
        have ih1 := card_ballotSet m κ (by omega)
        rw [← ih1]
        refine Finset.card_bij
          (fun S _ => (Finset.univ : Finset (Fin m)).filter (fun i => i.castSucc ∈ S)) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSb, hL⟩
          rcases (Finset.mem_filter.mp hSb).2 with ⟨hcard, hpref⟩
          have hrc := restrictInit_card S
          simp only [hL, ↓reduceIte] at hrc
          simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and, isBallot]
          refine ⟨by omega, fun p => ?_⟩
          rw [← prefix_filter_castSucc S p]
          exact hpref p.castSucc
        · intro S₁ hS₁ S₂ hS₂ hEq
          have hL₁ : Fin.last m ∈ S₁ := (Finset.mem_filter.mp hS₁).2
          have hL₂ : Fin.last m ∈ S₂ := (Finset.mem_filter.mp hS₂).2
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp [hL₁, hL₂]
          · intro i
            have := Finset.ext_iff.mp hEq i
            simpa using this
        · intro T hT
          rcases (Finset.mem_filter.mp hT).2 with ⟨hTcard, hTpref⟩
          let S : Finset (Fin (m + 1)) := insert (Fin.last m) (T.image Fin.castSucc)
          have hL : Fin.last m ∈ S := Finset.mem_insert_self _ _
          have hproj : (Finset.univ : Finset (Fin m)).filter (fun i => i.castSucc ∈ S) = T := by
            ext i
            simp [S, Fin.castSucc_ne_last]
          refine ⟨S, Finset.mem_filter.mpr ⟨?_, hL⟩, hproj⟩
          simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and, isBallot]
          have hScard : S.card = T.card + 1 := by
            have hrc := restrictInit_card S
            simp only [hL, ↓reduceIte, hproj] at hrc
            exact hrc
          refine ⟨by omega, fun p => ?_⟩
          refine Fin.lastCases ?_ ?_ p
          · have hall : S.filter (fun j => j ≤ Fin.last m) = S := by
              ext j; simp [Fin.le_last]
            rw [hall, Fin.val_last, hScard]
            omega
          · intro i
            rw [prefix_filter_castSucc S i, hproj]
            exact hTpref i
      -- For B0: either 2*(κ + 1) ≤ m (bijection with ballotSet m (κ + 1)) or m = 2*κ + 1
      -- (every ballot set on Fin (2*κ + 1) automatically has card ≤ κ, so bijection with ballotSet m κ!)
      have hB0 : B0.card = m.choose (κ + 1) := by
        by_cases hm : 2 * (κ + 1) ≤ m
        · rw [← card_ballotSet m (κ + 1) hm]
          refine Finset.card_bij
            (fun S _ => (Finset.univ : Finset (Fin m)).filter (fun i => i.castSucc ∈ S)) ?_ ?_ ?_
          · intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSb, hL⟩
            rcases (Finset.mem_filter.mp hSb).2 with ⟨hcard, hpref⟩
            have hrc := restrictInit_card S
            simp only [hL, ↓reduceIte, add_zero] at hrc
            simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and, isBallot]
            refine ⟨by omega, fun p => ?_⟩
            rw [← prefix_filter_castSucc S p]
            exact hpref p.castSucc
          · intro S₁ hS₁ S₂ hS₂ hEq
            have hL₁ : Fin.last m ∉ S₁ := (Finset.mem_filter.mp hS₁).2
            have hL₂ : Fin.last m ∉ S₂ := (Finset.mem_filter.mp hS₂).2
            ext j
            refine Fin.lastCases ?_ ?_ j
            · simp [hL₁, hL₂]
            · intro i
              have := Finset.ext_iff.mp hEq i
              simpa using this
          · intro T hT
            rcases (Finset.mem_filter.mp hT).2 with ⟨hTcard, hTpref⟩
            let S : Finset (Fin (m + 1)) := T.image Fin.castSucc
            have hL : Fin.last m ∉ S := by
              simp [S, Fin.castSucc_ne_last]
            have hproj : (Finset.univ : Finset (Fin m)).filter (fun i => i.castSucc ∈ S) = T := by
              ext i; simp [S]
            refine ⟨S, Finset.mem_filter.mpr ⟨?_, hL⟩, hproj⟩
            simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and, isBallot]
            have hScard : S.card = T.card := by
              have hrc := restrictInit_card S
              simp only [hL, ↓reduceIte, add_zero, hproj] at hrc
              exact hrc
            refine ⟨by omega, fun p => ?_⟩
            refine Fin.lastCases ?_ ?_ p
            · have hall : S.filter (fun j => j ≤ Fin.last m) = S := by
                ext j; simp [Fin.le_last]
              rw [hall, Fin.val_last, hScard]
              omega
            · intro i
              rw [prefix_filter_castSucc S i, hproj]
              exact hTpref i
        · have hmEq : m = 2 * κ + 1 := by omega
          have hsymm : m.choose (κ + 1) = m.choose κ := by
            subst hmEq
            have hsub : 2 * κ + 1 - (κ + 1) = κ := by omega
            rw [← Nat.choose_symm (by omega : κ + 1 ≤ 2 * κ + 1), hsub]
          rw [hsymm, ← card_ballotSet m κ (by omega)]
          refine Finset.card_bij
            (fun S _ => (Finset.univ : Finset (Fin m)).filter (fun i => i.castSucc ∈ S)) ?_ ?_ ?_
          · intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSb, hL⟩
            rcases (Finset.mem_filter.mp hSb).2 with ⟨_, hpref⟩
            let T := (Finset.univ : Finset (Fin m)).filter (fun i => i.castSucc ∈ S)
            have hTpref : ∀ p : Fin m, 2 * (T.filter (fun i => i ≤ p)).card ≤ p.1 + 1 := by
              intro p
              dsimp [T]
              rw [← prefix_filter_castSucc S p]
              exact hpref p.castSucc
            -- At p = Fin.last (2*κ), 2 * T.card ≤ 2*κ + 1, so T.card ≤ κ!
            have hmpos : 0 < m := by omega
            let pLast : Fin m := ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩
            have hallT : T.filter (fun i => i ≤ pLast) = T := by
              ext i
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro _
              change i.1 ≤ m - 1
              omega
            have hlast := hTpref pLast
            rw [hallT] at hlast
            change 2 * T.card ≤ (m - 1) + 1 at hlast
            have hTcard_le : T.card ≤ κ := by omega
            simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and, isBallot]
            exact ⟨hTcard_le, hTpref⟩
          · intro S₁ hS₁ S₂ hS₂ hEq
            have hL₁ : Fin.last m ∉ S₁ := (Finset.mem_filter.mp hS₁).2
            have hL₂ : Fin.last m ∉ S₂ := (Finset.mem_filter.mp hS₂).2
            ext j
            refine Fin.lastCases ?_ ?_ j
            · simp [hL₁, hL₂]
            · intro i
              have := Finset.ext_iff.mp hEq i
              simpa using this
          · intro T hT
            rcases (Finset.mem_filter.mp hT).2 with ⟨hTcard, hTpref⟩
            let S : Finset (Fin (m + 1)) := T.image Fin.castSucc
            have hL : Fin.last m ∉ S := by
              simp [S, Fin.castSucc_ne_last]
            have hproj : (Finset.univ : Finset (Fin m)).filter (fun i => i.castSucc ∈ S) = T := by
              ext i; simp [S]
            refine ⟨S, Finset.mem_filter.mpr ⟨?_, hL⟩, hproj⟩
            simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and, isBallot]
            have hScard : S.card = T.card := by
              have hrc := restrictInit_card S
              simp only [hL, ↓reduceIte, add_zero, hproj] at hrc
              exact hrc
            refine ⟨by omega, fun p => ?_⟩
            refine Fin.lastCases ?_ ?_ p
            · have hall : S.filter (fun j => j ≤ Fin.last m) = S := by
                ext j; simp [Fin.le_last]
              rw [hall, Fin.val_last, hScard]
              omega
            · intro i
              rw [prefix_filter_castSucc S i, hproj]
              exact hTpref i
      rw [hpart, hB0, hB1, add_comm, Nat.choose_succ_succ]

/-! ## Hamming-Slice Multilinear Subspace `sliceSpace m δ κ` -/

/-- The Hamming slice `{Z ⊆ Fin m | |Z| = δ}`. -/
abbrev HammingSlice (m δ : ℕ) : Type :=
  {Z : Finset (Fin m) // Z.card = δ}

/-- Degree-`|S|` multilinear monomial `Z ↦ [S ⊆ Z]` on `HammingSlice m δ`. -/
def sliceMonomial (m δ : ℕ) (S : Finset (Fin m)) : HammingSlice m δ → ZMod 2 :=
  fun Z => if S ⊆ Z.1 then 1 else 0

/-- `𝔽₂`-subspace of `HammingSlice m δ → ZMod 2` spanned by all monomials `sliceMonomial m δ S`
with `|S| ≤ κ`. -/
def sliceSpace (m δ κ : ℕ) : Submodule (ZMod 2) (HammingSlice m δ → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.image (sliceMonomial m δ) {S : Finset (Fin m) | S.card ≤ κ})

private lemma choose_inter_eq_sum_powersetCard {m : ℕ} (B Z : Finset (Fin m)) (k : ℕ) :
    (((Z ∩ B).card.choose k : ℕ) : ZMod 2) =
      ∑ W ∈ B.powersetCard k, (if W ⊆ Z then (1 : ZMod 2) else 0) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.card_powersetCard]
  congr 2
  ext W
  simp [Finset.mem_powersetCard, Finset.subset_inter_iff, and_assoc, and_comm]

/-- Direct `ZMod 2` Ballot Spanning: every monomial of degree `≤ κ` on `HammingSlice m δ`
(`κ ≤ δ ≤ m - κ`) lies in the `𝔽₂`-span of `{sliceMonomial m δ B | B ∈ ballotSet m κ}`. -/
lemma sliceSpace_le_span_ballot (m δ κ : ℕ) (hκ : κ ≤ δ) (_hδ : δ ≤ m - κ) :
    sliceSpace m δ κ ≤
      Submodule.span (ZMod 2)
        ((ballotSet m κ).image (sliceMonomial m δ) : Set (HammingSlice m δ → ZMod 2)) := by
  let BSpan := Submodule.span (ZMod 2)
    ((ballotSet m κ).image (sliceMonomial m δ) : Set (HammingSlice m δ → ZMod 2))
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hScard, rfl⟩
  change S.card ≤ κ at hScard
  -- Strong induction on μ(S) = S.card * (m * m + 1) + (m * m - ∑ s ∈ S, s.1)
  let weight (T : Finset (Fin m)) : ℕ := ∑ s ∈ T, s.1
  have hweight_le : ∀ T : Finset (Fin m), weight T ≤ m * m := by
    intro T
    calc
      ∑ s ∈ T, s.1 ≤ ∑ _s ∈ T, m := Finset.sum_le_sum fun s _ => Nat.le_of_lt s.2
      _ = T.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m (by simpa using Finset.card_le_univ T)
  let measure (T : Finset (Fin m)) : ℕ :=
    T.card * (m * m + 1) + (m * m - weight T)
  suffices hmain : ∀ μ : ℕ, ∀ T : Finset (Fin m),
      measure T = μ → T.card ≤ κ → sliceMonomial m δ T ∈ BSpan by
    exact hmain (measure S) S rfl hScard
  intro μ
  induction μ using Nat.strong_induction_on with
  | h μ ih =>
    intro T hμ hTcard
    by_cases hbal : isBallot m κ T
    · apply Submodule.subset_span
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T,
        Finset.mem_filter.mpr ⟨Finset.mem_univ T, hbal⟩, rfl⟩)
    · -- Non-ballot: find the LEAST p : Fin m violating 2 * |T ∩ {≤ p}| ≤ p.1 + 1
      have hex : ∃ n < m, ¬ (2 * (T.filter (fun i => i.1 ≤ n)).card ≤ n + 1) := by
        simp only [isBallot, hTcard, true_and, not_forall] at hbal
        rcases hbal with ⟨p, hp⟩
        exact ⟨p.1, p.2, hp⟩
      let pVal := Nat.find hex
      have hp_lt : pVal < m := (Nat.find_spec hex).1
      have hp_bad : ¬ (2 * (T.filter (fun i => i.1 ≤ pVal)).card ≤ pVal + 1) :=
        (Nat.find_spec hex).2
      let p : Fin m := ⟨pVal, hp_lt⟩
      let P : Finset (Fin m) := Finset.univ.filter (fun i => i.1 ≤ pVal)
      let A : Finset (Fin m) := T.filter (fun i => i.1 ≤ pVal)
      let U : Finset (Fin m) := P \ A
      let R : Finset (Fin m) := T.filter (fun i => ¬ (i.1 ≤ pVal))
      let V : Finset (Fin m) := (Finset.univ \ P) \ R
      have hP_card : P.card = pVal + 1 := by
        have hEq : P = (Finset.range (pVal + 1)).attach.image
            (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hp_lt⟩) := by
          ext i
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and]
          constructor
          · intro hle
            exact ⟨⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hle)⟩, rfl⟩
          · rintro ⟨⟨x, hx⟩, hEq⟩
            have hxlt : x < pVal + 1 := Finset.mem_range.mp hx
            have : i.1 = x := congrArg Fin.val hEq.symm
            omega
        rw [hEq, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro x y h
          exact Subtype.ext (congrArg Fin.val h)
      -- Minimality of pVal implies 2 * A.card = pVal + 2 (so U.card = A.card - 1)
      have hA_prev : 2 * (T.filter (fun i => i.1 < pVal)).card ≤ pVal := by
        by_cases hp0 : pVal = 0
        · rw [hp0]; simp
        · have hppos : 1 ≤ pVal := Nat.pos_of_ne_zero hp0
          have hprev_lt : pVal - 1 < pVal := Nat.sub_lt hppos Nat.zero_lt_one
          have hok : ¬ (pVal - 1 < m ∧
              ¬ (2 * (T.filter (fun i => i.1 ≤ pVal - 1)).card ≤ (pVal - 1) + 1)) :=
            Nat.find_min hex hprev_lt
          have hle : 2 * (T.filter (fun i => i.1 ≤ pVal - 1)).card ≤ (pVal - 1) + 1 := by
            by_contra hnot
            exact hok ⟨lt_trans hprev_lt hp_lt, hnot⟩
          have hsub1 : (pVal - 1) + 1 = pVal := Nat.sub_add_cancel hppos
          have hfEq : T.filter (fun i => i.1 < pVal) = T.filter (fun i => i.1 ≤ pVal - 1) := by
            ext i
            simp only [Finset.mem_filter]
            constructor <;> intro ⟨hi, hcmp⟩ <;> refine ⟨hi, ?_⟩
            · rw [← hsub1] at hcmp; omega
            · rw [← hsub1]; omega
          rw [hfEq]
          omega
      have hA_split : A.card ≤ (T.filter (fun i => i.1 < pVal)).card + 1 := by
        have hsub : A ⊆ insert p (T.filter (fun i => i.1 < pVal)) := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiT, hile⟩
          by_cases hieq : i.1 = pVal
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hieq))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hiT, by omega⟩))
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      let ℓ := A.card
      have hp_badA : ¬ (2 * A.card ≤ pVal + 1) := hp_bad
      have h2ℓ : 2 * ℓ = pVal + 2 := by
        change 2 * A.card = pVal + 2
        omega
      have hℓ_pos : 1 ≤ ℓ := by omega
      have hA_sub_P : A ⊆ P := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
      have hU_card : U.card = ℓ - 1 := by
        dsimp [U]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub_P, hP_card]
        change (pVal + 1) - A.card = A.card - 1
        have : 2 * A.card = pVal + 2 := h2ℓ
        omega
      have hTAR : T = A ∪ R := by
        ext i
        simp only [A, R, Finset.mem_union, Finset.mem_filter]
        by_cases hle : i.1 ≤ pVal <;> simp [hle]
      have hdisj_AR : Disjoint A R := by
        rw [Finset.disjoint_filter]
        intro _ _ h1 h2; exact h2 h1
      have hTcard_eq : T.card = ℓ + R.card := by
        rw [hTAR, Finset.card_union_of_disjoint hdisj_AR]
      let M := δ - R.card
      have hℓ_le_M : ℓ ≤ M := by
        dsimp [M]; omega
      have hdisj_AV : Disjoint A V := by
        rw [Finset.disjoint_iff_ne]
        intro a ha v hv
        have haP : a ∈ P := hA_sub_P ha
        have hvnotP : v ∉ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
        intro hEq; exact hvnotP (hEq ▸ haP)
      have hdisj_AVR : Disjoint (A ∪ V) R := by
        rw [Finset.disjoint_union_left]
        refine ⟨hdisj_AR, ?_⟩
        rw [Finset.disjoint_iff_ne]
        intro v hv r hr hEq
        exact (Finset.mem_sdiff.mp hv).2 (hEq ▸ hr)
      -- Establish the pointwise identity on HammingSlice m δ in ZMod 2:
      have hpoint :
          sliceMonomial m δ T =
            (∑ W ∈ ((A ∪ V).powersetCard ℓ).erase A, sliceMonomial m δ (W ∪ R)) +
              ∑ k ∈ Finset.range ℓ,
                (((M - k).choose (ℓ - k) : ℕ) : ZMod 2) •
                  ∑ W ∈ (A ∪ V).powersetCard k, sliceMonomial m δ (W ∪ R) := by
        ext Z
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sliceMonomial]
        by_cases hRZ : R ⊆ Z.1
        · -- Partition Z.1 into (Z.1 ∩ R) ⊔ (Z.1 ∩ U) ⊔ (Z.1 ∩ (A ∪ V))
          have huniv : (Finset.univ : Finset (Fin m)) = R ∪ (U ∪ (A ∪ V)) := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_union, R, U, A, V, P, Finset.mem_sdiff,
              Finset.mem_filter, true_and, true_iff]
            by_cases hiP : i.1 ≤ pVal <;> by_cases hiT : i ∈ T <;> simp [hiP, hiT]
          have hdisj_U_AV : Disjoint U (A ∪ V) := by
            rw [Finset.disjoint_union_right]
            refine ⟨Finset.sdiff_disjoint, ?_⟩
            rw [Finset.disjoint_iff_ne]
            intro u hu v hv hEq
            have huP : u ∈ P := (Finset.mem_sdiff.mp hu).1
            have hvnotP : v ∉ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
            exact hvnotP (hEq ▸ huP)
          have hdisj_R_UAV : Disjoint R (U ∪ (A ∪ V)) := by
            rw [Finset.disjoint_union_right]
            refine ⟨?_, hdisj_AVR.symm⟩
            rw [Finset.disjoint_iff_ne]
            intro r hr u hu hEq
            have huP : u.1 ≤ pVal := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
            have hrnotP : ¬ (r.1 ≤ pVal) := (Finset.mem_filter.mp hr).2
            exact hrnotP (hEq ▸ huP)
          have hZ_part :
              Z.1.card = (Z.1 ∩ R).card + ((Z.1 ∩ U).card + (Z.1 ∩ (A ∪ V)).card) := by
            conv_lhs => rw [← Finset.inter_univ Z.1, huniv]
            rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint,
              Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
            · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_U_AV
            · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_R_UAV
          have hZR_card : (Z.1 ∩ R).card = R.card := by
            rw [Finset.inter_eq_right.mpr hRZ]
          let Y := (Z.1 ∩ (A ∪ V)).card
          have hZU_eq : (Z.1 ∩ U).card = M - Y := by
            have hZδ := Z.2
            dsimp [M, Y]
            omega
          have hY_le_M : Y ≤ M := by
            have hZδ := Z.2
            dsimp [M, Y]
            omega
          have hZU_lt : (Z.1 ∩ U).card < ℓ := by
            calc
              (Z.1 ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
              _ = ℓ - 1 := hU_card
              _ < ℓ := Nat.sub_lt hℓ_pos Nat.zero_lt_one
          have hzero : (((M - Y).choose ℓ : ℕ) : ZMod 2) = 0 := by
            rw [← hZU_eq, Nat.choose_eq_zero_of_lt hZU_lt, Nat.cast_zero]
          have hnewton := choose_sub_eq_sum_zmod2 Y M ℓ hℓ_le_M hY_le_M
          rw [hzero] at hnewton
          -- Split k = ℓ from Finset.range (ℓ + 1)
          rw [Finset.sum_range_succ] at hnewton
          simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul] at hnewton
          -- Express each Y.choose k as sum over powersetCard k of (A ∪ V)
          have hWR_iff : ∀ W : Finset (Fin m), (W ∪ R ⊆ Z.1) ↔ (W ⊆ Z.1) := by
            intro W
            rw [Finset.union_subset_iff]
            exact ⟨fun h => h.1, fun h => ⟨h, hRZ⟩⟩
          simp_rw [hWR_iff]
          have htop : ((Y.choose ℓ : ℕ) : ZMod 2) =
              (if A ⊆ Z.1 then (1 : ZMod 2) else 0) +
                ∑ W ∈ ((A ∪ V).powersetCard ℓ).erase A, (if W ⊆ Z.1 then (1 : ZMod 2) else 0) := by
            dsimp [Y]
            rw [choose_inter_eq_sum_powersetCard (A ∪ V) Z.1 ℓ]
            have hA_mem : A ∈ (A ∪ V).powersetCard ℓ :=
              Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, rfl⟩
            rw [← Finset.add_sum_erase _ _ hA_mem]
          have hlow :
              (∑ x ∈ Finset.range ℓ,
                  (((M - x).choose (ℓ - x) : ℕ) : ZMod 2) *
                    ∑ i ∈ (A ∪ V).powersetCard x, (if i ⊆ Z.1 then (1 : ZMod 2) else 0)) =
                ∑ k ∈ Finset.range ℓ,
                  (((M - k).choose (ℓ - k) : ℕ) : ZMod 2) * ((Y.choose k : ℕ) : ZMod 2) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            exact (choose_inter_eq_sum_powersetCard (A ∪ V) Z.1 k).symm
          rw [hlow]
          rw [htop] at hnewton
          -- hnewton : 0 = low + ([A ⊆ Z] + erase_sum), so [A ⊆ Z] = erase_sum + low in ZMod 2!
          have hTZ : (T ⊆ Z.1) ↔ (A ⊆ Z.1) := by
            rw [hTAR, hWR_iff]
          simp only [hTZ]
          apply zmod2_eq_of_add_eq_zero
          calc
            (if A ⊆ Z.1 then (1 : ZMod 2) else 0) +
                ((∑ W ∈ ((A ∪ V).powersetCard ℓ).erase A, if W ⊆ Z.1 then 1 else 0) +
                  ∑ k ∈ Finset.range ℓ,
                    (((M - k).choose (ℓ - k) : ℕ) : ZMod 2) * ((Y.choose k : ℕ) : ZMod 2))
                = (∑ k ∈ Finset.range ℓ,
                    (((M - k).choose (ℓ - k) : ℕ) : ZMod 2) * ((Y.choose k : ℕ) : ZMod 2)) +
                  ((if A ⊆ Z.1 then 1 else 0) +
                    ∑ W ∈ ((A ∪ V).powersetCard ℓ).erase A, if W ⊆ Z.1 then 1 else 0) := by ring
            _ = 0 := hnewton.symm
        · -- R is not a subset of Z.1: both LHS and every term on RHS vanish!
          have hTnot : ¬ (T ⊆ Z.1) := fun h => hRZ (by rw [hTAR] at h; exact (Finset.union_subset_iff.mp h).2)
          rw [ite_eq_right_of_eq_false (1 : ZMod 2) 0 (eq_false hTnot)]
          have hWnot : ∀ W : Finset (Fin m), ¬ (W ∪ R ⊆ Z.1) :=
            fun W h => hRZ (Finset.union_subset_iff.mp h).2
          have hs1 : (∑ W ∈ ((A ∪ V).powersetCard ℓ).erase A,
              (if W ∪ R ⊆ Z.1 then (1 : ZMod 2) else 0)) = 0 :=
            Finset.sum_eq_zero fun W _ => ite_eq_right_of_eq_false (1 : ZMod 2) 0 (eq_false (hWnot W))
          have hs2 : (∑ x ∈ Finset.range ℓ,
              (((M - x).choose (ℓ - x) : ℕ) : ZMod 2) *
                ∑ W ∈ (A ∪ V).powersetCard x,
                  (if W ∪ R ⊆ Z.1 then (1 : ZMod 2) else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            rw [Finset.sum_eq_zero fun W _ => ite_eq_right_of_eq_false (1 : ZMod 2) 0 (eq_false (hWnot W)),
              mul_zero]
          rw [hs1, hs2, add_zero]
      -- Now apply the strong induction hypothesis ih to every term on the RHS of hpoint!
      rw [hpoint]
      refine Submodule.add_mem BSpan ?_ ?_
      · refine Submodule.sum_mem BSpan fun W hW => ?_
        have hWne : W ≠ A := (Finset.mem_erase.mp hW).1
        rcases Finset.mem_powersetCard.mp (Finset.mem_erase.mp hW).2 with ⟨hWsub, hWcard⟩
        have hdisj_WR : Disjoint W R := Disjoint.mono_left hWsub hdisj_AVR
        have hWR_card : (W ∪ R).card = T.card := by
          rw [Finset.card_union_of_disjoint hdisj_WR, hWcard, hTcard_eq]
        -- Since W ⊆ A ∪ V, |W| = |A|, and W ≠ A, W picks at least one element of V (> pVal)
        -- in place of an element of A (≤ pVal), so weight W > weight A!
        have hnotWsubA : ¬ (W ⊆ A) := fun hsub =>
          hWne (Finset.eq_of_subset_of_card_le hsub (by rw [hWcard]))
        have hcard_inter : (W ∩ A).card < ℓ := by
          by_contra hge
          push Not at hge
          have hEqA : W ∩ A = W :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hWcard]; exact hge)
          exact hnotWsubA (hEqA ▸ Finset.inter_subset_right)
        have hW_split : W = (W ∩ A) ∪ (W ∩ V) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hWsub]
        have hA_splitW : A = (W ∩ A) ∪ (A \ W) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hxW : x ∈ W <;> simp [hxW]
        have hdisj1 : Disjoint (W ∩ A) (W ∩ V) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_AV
        have hdisj2 : Disjoint (W ∩ A) (A \ W) := by
          rw [Finset.disjoint_iff_ne]
          intro x hx y hy hEq
          exact (Finset.mem_sdiff.mp hy).2 (hEq ▸ (Finset.mem_inter.mp hx).1)
        have hWV_card : (W ∩ V).card = (A \ W).card := by
          have hc1 : W.card = (W ∩ A).card + (W ∩ V).card := by
            conv_lhs => rw [hW_split]
            exact Finset.card_union_of_disjoint hdisj1
          have hc2 : A.card = (W ∩ A).card + (A \ W).card := by
            conv_lhs => rw [hA_splitW]
            exact Finset.card_union_of_disjoint hdisj2
          have : W.card = A.card := hWcard
          omega
        have hWV_pos : 0 < (W ∩ V).card := by
          have hc1 : W.card = (W ∩ A).card + (W ∩ V).card := by
            conv_lhs => rw [hW_split]
            exact Finset.card_union_of_disjoint hdisj1
          omega
        have hwt_lt : weight A < weight W := by
          have hwW : weight W = weight (W ∩ A) + weight (W ∩ V) := by
            dsimp [weight]
            conv_lhs => rw [hW_split]
            exact Finset.sum_union hdisj1
          have hwA : weight A = weight (W ∩ A) + weight (A \ W) := by
            dsimp [weight]
            conv_lhs => rw [hA_splitW]
            exact Finset.sum_union hdisj2
          have hboundA : weight (A \ W) ≤ (A \ W).card * pVal := by
            calc
              ∑ s ∈ A \ W, s.1 ≤ ∑ _s ∈ A \ W, pVal :=
                Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
              _ = (A \ W).card * pVal := by rw [Finset.sum_const, smul_eq_mul]
          have hboundV : (W ∩ V).card * (pVal + 1) ≤ weight (W ∩ V) := by
            calc
              (W ∩ V).card * (pVal + 1) = ∑ _s ∈ W ∩ V, (pVal + 1) := by
                rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ s ∈ W ∩ V, s.1 := by
                refine Finset.sum_le_sum fun s hs => ?_
                have hsnotP : s ∉ P :=
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs).2).1).2
                have hgt : ¬ (s.1 ≤ pVal) := fun hle =>
                  hsnotP (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hle⟩)
                omega
          rw [hwA, hwW, ← hWV_card] at *
          have : (W ∩ V).card * pVal < (W ∩ V).card * (pVal + 1) := by
            nlinarith
          omega
        have hwt_WR : weight T < weight (W ∪ R) := by
          have hwT : weight T = weight A + weight R := by
            dsimp [weight]; rw [hTAR, Finset.sum_union hdisj_AR]
          have hwWR : weight (W ∪ R) = weight W + weight R := by
            dsimp [weight]; rw [Finset.sum_union hdisj_WR]
          omega
        have hmeas_lt : measure (W ∪ R) < μ := by
          rw [← hμ]
          dsimp [measure]
          have h1 := hweight_le (W ∪ R)
          have h2 := hweight_le T
          rw [hWR_card]
          omega
        exact ih (measure (W ∪ R)) hmeas_lt (W ∪ R) rfl (hWR_card ▸ hTcard)
      · refine Submodule.sum_mem BSpan fun k hk => ?_
        refine Submodule.smul_mem BSpan _ (Submodule.sum_mem BSpan fun W hW => ?_)
        have hklt : k < ℓ := Finset.mem_range.mp hk
        rcases Finset.mem_powersetCard.mp hW with ⟨_, hWcard⟩
        have hWR_lt : (W ∪ R).card < T.card := by
          calc
            (W ∪ R).card ≤ W.card + R.card := Finset.card_union_le W R
            _ = k + R.card := by rw [hWcard]
            _ < ℓ + R.card := by omega
            _ = T.card := hTcard_eq.symm
        have hmeas_lt : measure (W ∪ R) < μ := by
          rw [← hμ]
          dsimp [measure]
          calc
            (W ∪ R).card * (m * m + 1) + (m * m - weight (W ∪ R))
                ≤ (W ∪ R).card * (m * m + 1) + m * m :=
                  Nat.add_le_add_left (Nat.sub_le _ _) _
            _ < ((W ∪ R).card + 1) * (m * m + 1) := by ring_nf; omega
            _ ≤ T.card * (m * m + 1) :=
                  Nat.mul_le_mul_right (m * m + 1) (Nat.succ_le_of_lt hWR_lt)
            _ ≤ T.card * (m * m + 1) + (m * m - weight T) := Nat.le_add_right _ _
        exact ih (measure (W ∪ R)) hmeas_lt (W ∪ R) rfl ((le_of_lt hWR_lt).trans hTcard)

lemma finrank_sliceSpace_le (m δ κ : ℕ) (hκ : κ ≤ δ) (hδ : δ ≤ m - κ) :
    Module.finrank (ZMod 2) (sliceSpace m δ κ) ≤ m.choose κ := by
  have h2κ : 2 * κ ≤ m := by omega
  calc
    Module.finrank (ZMod 2) (sliceSpace m δ κ)
        ≤ Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2)
              ((ballotSet m κ).image (sliceMonomial m δ) : Set (HammingSlice m δ → ZMod 2))) :=
          Submodule.finrank_mono (sliceSpace_le_span_ballot m δ κ hκ hδ)
    _ ≤ (((ballotSet m κ).image (sliceMonomial m δ) : Set (HammingSlice m δ → ZMod 2)).toFinset).card :=
          finrank_span_le_card _
    _ = ((ballotSet m κ).image (sliceMonomial m δ)).card := by rw [Finset.toFinset_coe]
    _ ≤ (ballotSet m κ).card := Finset.card_image_le
    _ = m.choose κ := card_ballotSet m κ h2κ

/-! ## Rank-Nullity Pascal Lower Bound `C(m, κ) ≤ finrank (sliceSpace m δ κ)` -/

private lemma card_hammingSlice (m δ : ℕ) :
    Fintype.card (HammingSlice m δ) = m.choose δ := by
  have hEq : (Finset.univ : Finset (Finset (Fin m))).filter (fun Z => Z.card = δ) =
      (Finset.univ : Finset (Fin m)).powersetCard δ := by
    ext Z; simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact equality `sliceSpace m κ κ = ⊤` on `HammingSlice m κ` (every singleton indicator is a
degree-`κ` monomial). -/
private lemma sliceSpace_top_of_eq (m κ : ℕ) : sliceSpace m κ κ = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ Z : HammingSlice m κ, f Z • sliceMonomial m κ Z.1 := by
    ext W
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sliceMonomial]
    rw [Finset.sum_eq_single W]
    · have hsub : W.1 ⊆ W.1 := Finset.Subset.refl W.1
      simp only [hsub, ↓reduceIte, mul_one]
    · intro Z _ hne
      have hnsub : ¬ (Z.1 ⊆ W.1) := fun hsub =>
        hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [Z.2, W.2])))
      rw [ite_eq_right_of_eq_false (1 : ZMod 2) 0 (eq_false hnsub), mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ W))
  rw [hf]
  refine Submodule.sum_mem _ fun Z _ => Submodule.smul_mem _ _ ?_
  apply Submodule.subset_span
  exact ⟨Z.1, le_of_eq Z.2, rfl⟩

/-- Complementation `Z ↦ Zᶜ` induces a linear equivalence between `sliceSpace m (m - δ) κ` and
`sliceSpace m δ κ` whenever `δ ≤ m`. -/
private lemma finrank_sliceSpace_compl (m δ κ : ℕ) (hδ : δ ≤ m) :
    Module.finrank (ZMod 2) (sliceSpace m (m - δ) κ) =
      Module.finrank (ZMod 2) (sliceSpace m δ κ) := by
  have hsub : m - (m - δ) = δ := by omega
  let eSlice : HammingSlice m δ ≃ HammingSlice m (m - δ) :=
    { toFun := fun Z => ⟨Z.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, Z.2]⟩
      invFun := fun W => ⟨W.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, W.2, hsub]⟩
      left_inv := fun Z => Subtype.ext (compl_compl Z.1)
      right_inv := fun W => Subtype.ext (compl_compl W.1) }
  let Φ : (HammingSlice m (m - δ) → ZMod 2) ≃ₗ[ZMod 2] (HammingSlice m δ → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eSlice
  -- Show Φ (sliceMonomial m (m - δ) S) = ∑_{T ⊆ S} sliceMonomial m δ T!
  have hmono : ∀ (d₁ d₂ : ℕ) (e : HammingSlice m d₁ ≃ HammingSlice m d₂)
      (he : ∀ Z, (e Z).1 = Z.1ᶜ) (S : Finset (Fin m)),
      (fun Z : HammingSlice m d₁ => sliceMonomial m d₂ S (e Z)) =
        ∑ T ∈ S.powerset, sliceMonomial m d₁ T := by
    intro d₁ d₂ e he S
    ext Z
    simp only [Finset.sum_apply, sliceMonomial, he]
    -- ∑_{T ⊆ S} [T ⊆ Z] = ∑_{T ⊆ S ∩ Z} 1 = [S ∩ Z = ∅] = [S ⊆ Zᶜ]
    have hpow : (∑ x ∈ S.powerset, if x ⊆ Z.1 then (1 : ZMod 2) else 0) =
        ∑ _x ∈ (S ∩ Z.1).powerset, (1 : ZMod 2) := by
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp [Finset.subset_inter_iff]
    rw [hpow, sum_powerset_one_zmod2]
    have hiff : (S ⊆ Z.1ᶜ) ↔ (S ∩ Z.1 = ∅) := by
      constructor
      · intro hsub
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨hxS, hxZ⟩
        exact (Finset.mem_compl.mp (hsub hxS)) hxZ
      · intro hemp x hxS
        rw [Finset.mem_compl]
        intro hxZ
        have : x ∈ S ∩ Z.1 := Finset.mem_inter.mpr ⟨hxS, hxZ⟩
        rw [hemp] at this
        exact Finset.notMem_empty x this
    by_cases h : S ⊆ Z.1ᶜ
    · simp [h, hiff.mp h]
    · have h2 : S ∩ Z.1 ≠ ∅ := fun h0 => h (hiff.mpr h0)
      simp [h, h2]
  have himg : Submodule.map (Φ : (HammingSlice m (m - δ) → ZMod 2) →ₗ[ZMod 2] _)
      (sliceSpace m (m - δ) κ) = sliceSpace m δ κ := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, sliceSpace, Submodule.span_le]
      rintro _ ⟨S, hScard, rfl⟩
      change Φ (sliceMonomial m (m - δ) S) ∈ sliceSpace m δ κ
      change (fun Z => sliceMonomial m (m - δ) S (eSlice Z)) ∈ sliceSpace m δ κ
      rw [hmono δ (m - δ) eSlice (fun _ => rfl) S]
      refine Submodule.sum_mem _ fun T hT => ?_
      apply Submodule.subset_span
      exact ⟨T, (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hScard, rfl⟩
    · rw [sliceSpace, Submodule.span_le]
      rintro _ ⟨S, hScard, rfl⟩
      -- Apply Φ.symm to sliceMonomial m δ S
      have hsymm_in : Φ.symm (sliceMonomial m δ S) ∈ sliceSpace m (m - δ) κ := by
        change (fun W => sliceMonomial m δ S (eSlice.symm W)) ∈ sliceSpace m (m - δ) κ
        rw [hmono (m - δ) δ eSlice.symm (fun _ => rfl) S]
        refine Submodule.sum_mem _ fun T hT => ?_
        apply Submodule.subset_span
        exact ⟨T, (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hScard, rfl⟩
      exact ⟨Φ.symm (sliceMonomial m δ S), hsymm_in, Φ.apply_symm_apply _⟩
  rw [← himg]
  exact (LinearEquiv.finrank_map_eq Φ (sliceSpace m (m - δ) κ)).symm

lemma choose_le_finrank_sliceSpace :
    ∀ (m δ κ : ℕ), κ ≤ δ → δ ≤ m - κ →
      m.choose κ ≤ Module.finrank (ZMod 2) (sliceSpace m δ κ)
  | m, δ, 0, _, hδ => by
      simp only [Nat.sub_zero] at hδ
      rw [Nat.choose_zero_right]
      rcases Finset.exists_subset_card_eq
        (by rw [Finset.card_univ, Fintype.card_fin]; exact hδ :
          δ ≤ (Finset.univ : Finset (Fin m)).card) with ⟨Z₀, _, hZ₀⟩
      have hne0 : sliceMonomial m δ ∅ ≠ 0 := by
        intro h0
        have := congrFun h0 ⟨Z₀, hZ₀⟩
        simp [sliceMonomial] at this
      have hmem : sliceMonomial m δ ∅ ∈ sliceSpace m δ 0 :=
        Submodule.subset_span ⟨∅, by simp, rfl⟩
      have hpos : 0 < Module.finrank (ZMod 2) (sliceSpace m δ 0) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨sliceMonomial m δ ∅, hmem⟩,
          fun h => hne0 (congrArg Subtype.val h)⟩
      omega
  | 0, δ, κ + 1, hκ, hδ => by omega
  | m' + 1, δ, κ + 1, hκ, hδ => by
      by_cases h1 : δ = κ + 1
      · subst h1
        rw [sliceSpace_top_of_eq, finrank_top, Module.finrank_fintype_fun_eq_card,
          card_hammingSlice]
      · by_cases h2 : δ = (m' + 1) - (κ + 1)
        · subst h2
          rw [finrank_sliceSpace_compl (m' + 1) (κ + 1) (κ + 1) (by omega),
            sliceSpace_top_of_eq, finrank_top, Module.finrank_fintype_fun_eq_card,
            card_hammingSlice]
        · -- Strict interior: κ + 1 < δ < (m' + 1) - (κ + 1), so both (m', δ, κ+1) and (m', δ-1, κ) apply!
          have hδ_pos : 1 ≤ δ := by omega
          have ih0 := choose_le_finrank_sliceSpace m' δ (κ + 1) (by omega) (by omega)
          have ih1 := choose_le_finrank_sliceSpace m' (δ - 1) κ (by omega) (by omega)
          -- Restriction map π₀ : sliceSpace (m'+1) δ (κ+1) →ₗ (HammingSlice m' δ → ZMod 2)
          let emb0 (Z : HammingSlice m' δ) : HammingSlice (m' + 1) δ :=
            ⟨Z.1.image Fin.castSucc, by
              rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m'), Z.2]⟩
          let emb1 (Z : HammingSlice m' (δ - 1)) : HammingSlice (m' + 1) δ :=
            ⟨insert (Fin.last m') (Z.1.image Fin.castSucc), by
              rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _
                (Fin.castSucc_injective m'), Z.2]
              · omega
              · simp [Fin.castSucc_ne_last]⟩
          let π₀ : sliceSpace (m' + 1) δ (κ + 1) →ₗ[ZMod 2] (HammingSlice m' δ → ZMod 2) :=
            { toFun := fun f Z => f.1 (emb0 Z)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          -- 1. sliceSpace m' δ (κ + 1) ≤ LinearMap.range π₀
          have hrange : sliceSpace m' δ (κ + 1) ≤ LinearMap.range π₀ := by
            rw [sliceSpace, Submodule.span_le]
            rintro _ ⟨S, hScard, rfl⟩
            let S' : Finset (Fin (m' + 1)) := S.image Fin.castSucc
            have hS'mem : sliceMonomial (m' + 1) δ S' ∈ sliceSpace (m' + 1) δ (κ + 1) := by
              apply Submodule.subset_span
              refine ⟨S', ?_, rfl⟩
              change S'.card ≤ κ + 1
              dsimp [S']
              rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m')]
              exact hScard
            refine ⟨⟨sliceMonomial (m' + 1) δ S', hS'mem⟩, ?_⟩
            ext Z
            change sliceMonomial (m' + 1) δ S' (emb0 Z) = sliceMonomial m' δ S Z
            simp only [sliceMonomial, emb0, S']
            have hiff : (S.image Fin.castSucc ⊆ Z.1.image Fin.castSucc) ↔ (S ⊆ Z.1) :=
              Finset.image_subset_image_iff (Fin.castSucc_injective m')
            by_cases h : S ⊆ Z.1 <;> simp [h, hiff]
          -- 2. Map LinearMap.ker π₀ onto a super-space of sliceSpace m' (δ - 1) κ via emb1!
          let π₁ : LinearMap.ker π₀ →ₗ[ZMod 2] (HammingSlice m' (δ - 1) → ZMod 2) :=
            { toFun := fun f Z => f.1.1 (emb1 Z)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hker_range : sliceSpace m' (δ - 1) κ ≤ LinearMap.range π₁ := by
            rw [sliceSpace, Submodule.span_le]
            rintro _ ⟨T, hTcard, rfl⟩
            let T' : Finset (Fin (m' + 1)) := insert (Fin.last m') (T.image Fin.castSucc)
            have hT'mem : sliceMonomial (m' + 1) δ T' ∈ sliceSpace (m' + 1) δ (κ + 1) := by
              apply Submodule.subset_span
              refine ⟨T', ?_, rfl⟩
              change T'.card ≤ κ + 1
              have hle1 : T'.card ≤ (T.image Fin.castSucc).card + 1 := Finset.card_insert_le _ _
              rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m')] at hle1
              have : T.card ≤ κ := hTcard
              omega
            have hT'ker : (⟨sliceMonomial (m' + 1) δ T', hT'mem⟩ : sliceSpace (m' + 1) δ (κ + 1)) ∈
                LinearMap.ker π₀ := by
              rw [LinearMap.mem_ker]
              ext Z
              change sliceMonomial (m' + 1) δ T' (emb0 Z) = 0
              simp only [sliceMonomial, emb0, T']
              have hnsub : ¬ (insert (Fin.last m') (T.image Fin.castSucc) ⊆
                  Z.1.image Fin.castSucc) := by
                intro hsub
                have hmem := hsub (Finset.mem_insert_self (Fin.last m') _)
                simp [Fin.castSucc_ne_last] at hmem
              exact ite_eq_right_of_eq_false (1 : ZMod 2) 0 (eq_false hnsub)
            refine ⟨⟨⟨sliceMonomial (m' + 1) δ T', hT'mem⟩, hT'ker⟩, ?_⟩
            ext Z
            change sliceMonomial (m' + 1) δ T' (emb1 Z) = sliceMonomial m' (δ - 1) T Z
            simp only [sliceMonomial, emb1, T']
            have hiff : (insert (Fin.last m') (T.image Fin.castSucc) ⊆
                insert (Fin.last m') (Z.1.image Fin.castSucc)) ↔ (T ⊆ Z.1) := by
              constructor
              · intro hsub x hxT
                have hxmem : x.castSucc ∈ insert (Fin.last m') (Z.1.image Fin.castSucc) :=
                  hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxT))
                rcases Finset.mem_insert.mp hxmem with hEq | himg
                · exact False.elim (Fin.castSucc_ne_last x hEq)
                · rcases Finset.mem_image.mp himg with ⟨y, hyZ, hyx⟩
                  exact (Fin.castSucc_injective m' hyx) ▸ hyZ
              · intro hsub
                exact Finset.insert_subset_insert _ (Finset.image_subset_image hsub)
            by_cases h : T ⊆ Z.1 <;> simp [h, hiff]
          have hrn := LinearMap.finrank_range_add_finrank_ker π₀
          have hker_le : Module.finrank (ZMod 2) (LinearMap.range π₁) ≤
              Module.finrank (ZMod 2) (LinearMap.ker π₀) :=
            LinearMap.finrank_range_le π₁
          have h1_le := Submodule.finrank_mono hrange
          have h2_le := Submodule.finrank_mono hker_range
          rw [Nat.choose_succ_succ m' κ]
          change m'.choose κ + m'.choose (κ + 1) ≤ _
          omega

/-- Exact `𝔽₂`-dimension of `sliceSpace m δ κ` for `κ ≤ δ ≤ m - κ`. -/
theorem finrank_sliceSpace (m δ κ : ℕ) (hκ : κ ≤ δ) (hδ : δ ≤ m - κ) :
    Module.finrank (ZMod 2) (sliceSpace m δ κ) = m.choose κ :=
  le_antisymm (finrank_sliceSpace_le m δ κ hκ hδ) (choose_le_finrank_sliceSpace m δ κ hκ hδ)

/-! ## `2`-Step Pascal Recurrence for the Filtration Block Sum -/

/-- Auxiliary inner sum `∑_{u = 0}^t C(m, u / 2)`. -/
def halfChooseSum (m t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (t + 1), m.choose (u / 2)

lemma sum_min_choose_eq_halfChooseSum (m t : ℕ) :
    (∑ δ ∈ Finset.range (t + 1), m.choose (min δ (t - δ))) = halfChooseSum m t := by
  dsimp [halfChooseSum]
  refine Finset.sum_bij
    (fun δ _ => if 2 * δ < t then 2 * δ + 1 else 2 * (t - δ)) ?_ ?_ ?_ ?_
  · intro δ hδ
    have hlt : δ < t + 1 := Finset.mem_range.mp hδ
    rw [Finset.mem_range]
    by_cases h : 2 * δ < t
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  · intro δ₁ hδ₁ δ₂ hδ₂ hEq
    have h₁ : δ₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ₁)
    have h₂ : δ₂ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ₂)
    by_cases hc₁ : 2 * δ₁ < t <;> by_cases hc₂ : 2 * δ₂ < t <;> simp [hc₁, hc₂] at hEq <;> omega
  · intro u hu
    have hult : u ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    by_cases hodd : u % 2 = 1
    · refine ⟨u / 2, Finset.mem_range.mpr (by omega), ?_⟩
      have h2 : 2 * (u / 2) < t := by omega
      simp only [h2, ↓reduceIte]
      omega
    · refine ⟨t - u / 2, Finset.mem_range.mpr (by omega), ?_⟩
      have h2 : ¬ (2 * (t - u / 2) < t) := by omega
      simp only [h2, ↓reduceIte]
      omega
  · intro δ hδ
    have hle : δ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    by_cases h : 2 * δ < t
    · simp only [h, ↓reduceIte]
      congr 1; omega
    · simp only [h, ↓reduceIte]
      congr 1; omega

private lemma halfChooseSum_succ :
    ∀ (m t : ℕ),
      halfChooseSum (m + 1) t =
        halfChooseSum m t + (if 2 ≤ t then halfChooseSum m (t - 2) else 0)
  | m, 0 => by simp [halfChooseSum]
  | m, 1 => by simp [halfChooseSum, Finset.sum_range_succ]
  | m, t + 2 => by
      have ih := halfChooseSum_succ m (t + 1)
      simp only [(by omega : 2 ≤ t + 2), ↓reduceIte, (by omega : t + 2 - 2 = t)]
      have hstepL : halfChooseSum (m + 1) (t + 2) =
          halfChooseSum (m + 1) (t + 1) + (m + 1).choose ((t + 2) / 2) := by
        dsimp [halfChooseSum]
        exact Finset.sum_range_succ _ (t + 2)
      have hstepR : halfChooseSum m (t + 2) =
          halfChooseSum m (t + 1) + m.choose ((t + 2) / 2) := by
        dsimp [halfChooseSum]
        exact Finset.sum_range_succ _ (t + 2)
      have hdiv : (t + 2) / 2 = t / 2 + 1 := by omega
      have hch : (m + 1).choose ((t + 2) / 2) = m.choose (t / 2) + m.choose ((t + 2) / 2) := by
        rw [hdiv, Nat.choose_succ_succ m (t / 2)]
      rw [hstepL, hstepR, ih, hch]
      cases t with
      | zero =>
        have hnot2 : ¬ (2 ≤ 0 + 1) := by decide
        simp only [hnot2, ↓reduceIte, add_zero]
        have h0 : halfChooseSum m 0 = m.choose (0 / 2) := by simp [halfChooseSum]
        rw [h0]
        ring
      | succ t' =>
        have h2 : 2 ≤ t' + 1 + 1 := by omega
        have hsub : t' + 1 + 1 - 2 = t' := by omega
        simp only [h2, ↓reduceIte, hsub]
        have hstepT : halfChooseSum m (t' + 1) =
            halfChooseSum m t' + m.choose ((t' + 1) / 2) := by
          dsimp [halfChooseSum]
          exact Finset.sum_range_succ _ (t' + 1)
        rw [hstepT]
        ac_rfl

private lemma chooseSum_two_succ :
    ∀ (b r : ℕ),
      (∑ j ∈ Finset.range (r + 1), (2 * (b + 1) + 1).choose j) =
        (∑ j ∈ Finset.range (r + 1), (2 * b + 1).choose j) +
          (if 1 ≤ r then 2 * ∑ j ∈ Finset.range r, (2 * b + 1).choose j else 0) +
          (if 2 ≤ r then ∑ j ∈ Finset.range (r - 1), (2 * b + 1).choose j else 0)
  | b, 0 => by simp
  | b, 1 => by
      have hnot2 : ¬ (2 ≤ 1) := by decide
      simp only [hnot2, le_refl, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, add_zero, Nat.choose_zero_right, Nat.choose_one_right]
      omega
  | b, r + 2 => by
      have ih := chooseSum_two_succ b (r + 1)
      simp only [(by omega : 1 ≤ r + 1), ↓reduceIte, (by omega : r + 1 - 1 = r)] at ih
      simp only [(by omega : 1 ≤ r + 2), (by omega : 2 ≤ r + 2), ↓reduceIte,
        (by omega : r + 2 - 1 = r + 1)]
      rw [Finset.sum_range_succ _ (r + 2), ih,
        Finset.sum_range_succ (fun j => (2 * b + 1).choose j) (r + 2),
        Finset.sum_range_succ (fun j => (2 * b + 1).choose j) (r + 1)]
      have h2step :
          (2 * (b + 1) + 1).choose (r + 2) =
            (2 * b + 1).choose (r + 2) + 2 * (2 * b + 1).choose (r + 1) + (2 * b + 1).choose r := by
        have hEq : 2 * (b + 1) + 1 = (2 * b + 1) + 1 + 1 := by omega
        rw [hEq, Nat.choose_succ_succ ((2 * b + 1) + 1) (r + 1),
          Nat.choose_succ_succ (2 * b + 1) (r + 1),
          Nat.choose_succ_succ (2 * b + 1) r]
        simp only [Nat.succ_eq_add_one]
        have hr2 : r + 1 + 1 = r + 2 := rfl
        rw [hr2]
        omega
      rw [h2step]
      cases r with
      | zero =>
        have hnot2 : ¬ (2 ≤ 0 + 1) := by decide
        simp only [hnot2, ↓reduceIte, add_zero, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add]
        omega
      | succ r' =>
        have h2 : 2 ≤ r' + 1 + 1 := by omega
        simp only [h2, ↓reduceIte]
        rw [Finset.sum_range_succ (fun j => (2 * b + 1).choose j) (r' + 1)]
        omega

/-- Exact combinatorial identity equating the Jordan outer/inner filtration block sum to
`∑_{j = 0}^r C(2b + 1, j)`. -/
theorem sum_filtration_blocks_eq_choose_sum :
    ∀ (b r : ℕ),
      (∑ k ∈ Finset.range (r + 1), b.choose k * 2 ^ k * halfChooseSum (b - k) (r - k)) =
        ∑ j ∈ Finset.range (r + 1), (2 * b + 1).choose j
  | 0, 0 => by simp [halfChooseSum]
  | 0, r + 1 => by
      rw [Finset.sum_range_succ']
      have h0 : (∑ k ∈ Finset.range (r + 1),
          (0 : ℕ).choose (k + 1) * 2 ^ (k + 1) * halfChooseSum (0 - (k + 1)) (r + 1 - (k + 1))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [Nat.choose_zero_succ]
      rw [h0, zero_add]
      simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero]
      have hL : halfChooseSum 0 (r + 1) = 2 := by
        dsimp [halfChooseSum]
        rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ r]
        have hz : (∑ x ∈ Finset.range r, (0 : ℕ).choose ((x + 2) / 2)) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          have : (x + 2) / 2 = x / 2 + 1 := by omega
          rw [this, Nat.choose_zero_succ]
        rw [hz]
        simp
      have hR : (∑ j ∈ Finset.range (r + 2), (1 : ℕ).choose j) = 2 := by
        rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ r]
        have hz : (∑ x ∈ Finset.range r, (1 : ℕ).choose (x + 2)) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          exact Nat.choose_eq_zero_of_lt (by omega)
        rw [hz]
        simp
      rw [hL, hR]
  | b + 1, r => by
      rw [chooseSum_two_succ b r]
      cases r with
      | zero => simp [halfChooseSum]
      | succ r₁ =>
        -- Split k = 0 from range (r₁ + 2), apply C(b+1, k+1) = C(b, k+1) + C(b, k)
        have hLHS_split :
            (∑ k ∈ Finset.range (r₁ + 2),
                (b + 1).choose k * 2 ^ k * halfChooseSum (b + 1 - k) (r₁ + 1 - k)) =
              (∑ k ∈ Finset.range (r₁ + 2),
                b.choose k * 2 ^ k * halfChooseSum (b + 1 - k) (r₁ + 1 - k)) +
              2 * ∑ k ∈ Finset.range (r₁ + 1),
                b.choose k * 2 ^ k * halfChooseSum (b - k) (r₁ - k) := by
          rw [Finset.sum_range_succ' _ (r₁ + 1),
            Finset.sum_range_succ' (fun k => b.choose k * 2 ^ k * _) (r₁ + 1)]
          simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero]
          have hstep : ∀ k ∈ Finset.range (r₁ + 1),
              (b + 1).choose (k + 1) * 2 ^ (k + 1) *
                  halfChooseSum (b + 1 - (k + 1)) (r₁ + 1 - (k + 1)) =
                b.choose (k + 1) * 2 ^ (k + 1) *
                    halfChooseSum (b + 1 - (k + 1)) (r₁ + 1 - (k + 1)) +
                  2 * (b.choose k * 2 ^ k * halfChooseSum (b - k) (r₁ - k)) := by
            intro k _
            rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub,
              pow_succ]
            ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        rw [hLHS_split, sum_filtration_blocks_eq_choose_sum b r₁]
        -- Now evaluate ∑_{k=0}^{r₁+1} b.choose k * 2^k * halfChooseSum (b + 1 - k) (r₁ + 1 - k)
        -- Notice for k > b, b.choose k = 0! For k ≤ b, b + 1 - k = (b - k) + 1, so halfChooseSum_succ applies!
        have hterm0 :
            (∑ k ∈ Finset.range (r₁ + 2),
                b.choose k * 2 ^ k * halfChooseSum (b + 1 - k) (r₁ + 1 - k)) =
              (∑ k ∈ Finset.range (r₁ + 2),
                b.choose k * 2 ^ k * halfChooseSum (b - k) (r₁ + 1 - k)) +
              (if 2 ≤ r₁ + 1 then
                ∑ k ∈ Finset.range r₁, b.choose k * 2 ^ k * halfChooseSum (b - k) (r₁ - 1 - k)
              else 0) := by
          have hpw : ∀ k ∈ Finset.range (r₁ + 2),
              b.choose k * 2 ^ k * halfChooseSum (b + 1 - k) (r₁ + 1 - k) =
                b.choose k * 2 ^ k * halfChooseSum (b - k) (r₁ + 1 - k) +
                  b.choose k * 2 ^ k *
                    (if 2 ≤ r₁ + 1 - k then halfChooseSum (b - k) (r₁ + 1 - k - 2) else 0) := by
            intro k _
            by_cases hkb : k ≤ b
            · have hsub : b + 1 - k = (b - k) + 1 := by omega
              rw [hsub, halfChooseSum_succ, mul_add]
            · have hcz : b.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
              simp [hcz]
          rw [Finset.sum_congr rfl hpw, Finset.sum_add_distrib]
          congr 1
          cases r₁ with
          | zero =>
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (2 ≤ 0 + 1)))]
            apply Finset.sum_eq_zero
            intro k hk
            have hk2 : k < 2 := Finset.mem_range.mp hk
            have hnot : ¬ (2 ≤ 0 + 1 - k) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
          | succ r₂ =>
            rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 ≤ r₂ + 1 + 1))]
            rw [Finset.sum_range_succ _ (r₂ + 2), Finset.sum_range_succ _ (r₂ + 1)]
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (2 ≤ r₂ + 1 + 1 - (r₂ + 2)))),
              ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (2 ≤ r₂ + 1 + 1 - (r₂ + 1)))),
              mul_zero, mul_zero, add_zero, add_zero]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hklt : k < r₂ + 1 := Finset.mem_range.mp hk
            rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 ≤ r₂ + 1 + 1 - k))]
            have hsubEq : r₂ + 1 + 1 - k - 2 = r₂ + 1 - 1 - k := by omega
            rw [hsubEq]
        rw [hterm0, sum_filtration_blocks_eq_choose_sum b (r₁ + 1)]
        cases r₁ with
        | zero =>
          have h1 : 1 ≤ 0 + 1 := by decide
          have hn2 : ¬ (2 ≤ 0 + 1) := by decide
          simp only [h1, hn2, ↓reduceIte, add_zero]
        | succ r₂ =>
          simp only [(by omega : 1 ≤ r₂ + 2), (by omega : 2 ≤ r₂ + 2), ↓reduceIte,
            Nat.add_sub_cancel]
          rw [sum_filtration_blocks_eq_choose_sum b r₂]
          omega

end TruthMines.Results.FrobeniusJordanCrossingWires
