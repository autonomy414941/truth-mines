/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fintype.Perm
public import TruthMines.Core.GameTheory.CooperativeGames.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The Shapley Value: Canonical Formulas and Axiomatic Characterizations

This module develops the Shapley value for finite cooperative TU games on an arbitrary finite
player set `N` and proves its three equivalent canonical formulas together with two classical
axiomatic characterizations:

1. **Marginal vectors and initial segments**:
   - `initialSegment σ k`, `predecessors σ i`, `marginalVector v σ`.
   - `sum_marginalVector_initialSegment`, `sum_marginalVector`: telescoping efficiency of every
     marginal vector.
2. **Three canonical characterizations of `shapleyValue`**:
   - Primary definition: coalition-size weighted average of marginal contributions.
   - `shapleyValue_eq_avg_marginalVector`: uniform average of `marginalVector v σ` over all
     orderings `σ : Fin (Fintype.card N) ≃ N`.
   - `shapleyValue_eq_sum_harsanyiDividend`: equal division of each Harsanyi dividend among the
     members of its coalition (Harsanyi 1959).
3. **Shapley's Axiomatization Theorem** (`shapley_axiomatization`; Shapley 1953; Peleg &
   Sudhölter 2007, Theorem 8.1.3; Maschler, Solan & Zamir 2013, Chapter 18):
   A value `ψ : TUGame N → (N → ℝ)` satisfies Efficiency, Symmetry, Null-Player, and Additivity
   if and only if `ψ = shapleyValue`.
4. **Young's Axiomatization Theorems** (`young_axiomatization_marginality`,
   `young_axiomatization_strongMonotonicity`; Young 1985; Peleg & Sudhölter 2007, Chapter 8):
   A value `ψ` satisfies Efficiency, Symmetry, and Marginality (equivalently, Strong Monotonicity)
   if and only if `ψ = shapleyValue` — without assuming Additivity.

## References

* L. S. Shapley, *A value for n-person games*, in Contributions to the Theory of Games II,
  Ann. of Math. Stud. 28 (1953), 307–317.
* J. C. Harsanyi, *A bargaining model for the cooperative n-person game*, in Contributions to the
  Theory of Games IV, Ann. of Math. Stud. 40 (1959), 325–355.
* H. P. Young, *Monotonic solutions of cooperative games*, Internat. J. Game Theory 14 (1985),
  65–72.
* B. Peleg and P. Sudhölter, *Introduction to the Theory of Cooperative Games*, 2nd ed.,
  Springer (2007), Chapter 8 (Theorem 8.1.3).
* M. Maschler, E. Solan, and S. Zamir, *Game Theory*, Cambridge University Press (2013),
  Chapter 18.
-/

@[expose] public section

namespace TruthMines.Core.GameTheory.CooperativeGames

section MarginalVectors

variable {N : Type*} [Fintype N]

/-- The initial segment of the first `k` players under an ordering `σ : Fin (Fintype.card N) ≃ N`. -/
def initialSegment (σ : Fin (Fintype.card N) ≃ N) (k : ℕ) : Finset N :=
  Finset.univ.filter fun j => (σ.symm j : ℕ) < k

/-- The set of players preceding `i` under an ordering `σ : Fin (Fintype.card N) ≃ N`. -/
def predecessors (σ : Fin (Fintype.card N) ≃ N) (i : N) : Finset N :=
  Finset.univ.filter fun j => σ.symm j < σ.symm i

@[simp]
theorem mem_initialSegment {σ : Fin (Fintype.card N) ≃ N} {k : ℕ} {j : N} :
    j ∈ initialSegment σ k ↔ (σ.symm j : ℕ) < k := by
  simp [initialSegment]

@[simp]
theorem mem_predecessors {σ : Fin (Fintype.card N) ≃ N} {i j : N} :
    j ∈ predecessors σ i ↔ σ.symm j < σ.symm i := by
  simp [predecessors]

@[simp]
theorem notMem_predecessors (σ : Fin (Fintype.card N) ≃ N) (i : N) :
    i ∉ predecessors σ i := by
  simp [predecessors]

@[simp]
theorem initialSegment_zero (σ : Fin (Fintype.card N) ≃ N) :
    initialSegment σ 0 = ∅ := by
  ext j
  simp [initialSegment]

@[simp]
theorem initialSegment_card (σ : Fin (Fintype.card N) ≃ N) :
    initialSegment σ (Fintype.card N) = Finset.univ := by
  ext j
  simp [initialSegment]

theorem predecessors_apply (σ : Fin (Fintype.card N) ≃ N) (k : Fin (Fintype.card N)) :
    predecessors σ (σ k) = initialSegment σ k.1 := by
  ext j
  simp only [mem_predecessors, mem_initialSegment, Equiv.symm_apply_apply]
  exact Fin.lt_def

theorem notMem_initialSegment_apply (σ : Fin (Fintype.card N) ≃ N) (k : Fin (Fintype.card N)) :
    σ k ∉ initialSegment σ k.1 := by
  simp [initialSegment]

variable [DecidableEq N]

/-- The marginal contribution vector of a TU game `v` associated with an ordering
`σ : Fin (Fintype.card N) ≃ N`. -/
def marginalVector (v : TUGame N) (σ : Fin (Fintype.card N) ≃ N) (i : N) : ℝ :=
  v (insert i (predecessors σ i)) - v (predecessors σ i)

theorem insert_initialSegment (σ : Fin (Fintype.card N) ≃ N) (k : Fin (Fintype.card N)) :
    insert (σ k) (initialSegment σ k.1) = initialSegment σ (k.1 + 1) := by
  ext j
  simp only [Finset.mem_insert, mem_initialSegment]
  constructor
  · rintro (rfl | hj)
    · simp
    · omega
  · intro hj
    by_cases hEq : (σ.symm j : ℕ) = k.1
    · left
      have hfin : σ.symm j = k := Fin.ext hEq
      have := congr_arg σ hfin
      simpa using this
    · right
      omega

theorem marginalVector_apply (v : TUGame N) (σ : Fin (Fintype.card N) ≃ N)
    (k : Fin (Fintype.card N)) :
    marginalVector v σ (σ k) =
      v (initialSegment σ (k.1 + 1)) - v (initialSegment σ k.1) := by
  rw [marginalVector, predecessors_apply, insert_initialSegment]

/-- Telescoping sum of a marginal vector over any initial segment of `σ`. -/
theorem sum_marginalVector_initialSegment (v : TUGame N) (σ : Fin (Fintype.card N) ≃ N)
    {m : ℕ} (hm : m ≤ Fintype.card N) :
    ∑ i ∈ initialSegment σ m, marginalVector v σ i = v (initialSegment σ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmLt : m < Fintype.card N := Nat.lt_of_succ_le hm
    let k : Fin (Fintype.card N) := ⟨m, hmLt⟩
    have hins : initialSegment σ (m + 1) = insert (σ k) (initialSegment σ m) :=
      (insert_initialSegment σ k).symm
    have hmv : marginalVector v σ (σ k) =
        v (initialSegment σ (m + 1)) - v (initialSegment σ m) :=
      marginalVector_apply v σ k
    rw [hins, Finset.sum_insert (notMem_initialSegment_apply σ k),
      ih (Nat.le_of_lt hmLt), hmv, ← hins]
    ring

/-- Every marginal contribution vector is efficient: its entries sum to `v Finset.univ`. -/
theorem sum_marginalVector (v : TUGame N) (σ : Fin (Fintype.card N) ≃ N) :
    ∑ i : N, marginalVector v σ i = v Finset.univ := by
  rw [← initialSegment_card σ, sum_marginalVector_initialSegment v σ le_rfl]

end MarginalVectors

section ShapleyValueDef

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The Shapley value of player `i` in a finite cooperative TU game `v`, defined via its
coalition-size weighted marginal contribution formula. -/
noncomputable def shapleyValue (v : TUGame N) (i : N) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    ((S.card.factorial * (Fintype.card N - S.card - 1).factorial : ℕ) : ℝ) /
      ((Fintype.card N).factorial : ℝ) * (v (insert i S) - v S)

@[simp]
theorem shapleyValue_zero (i : N) : shapleyValue (0 : TUGame N) i = 0 := by
  simp [shapleyValue]

theorem shapleyValue_add (v w : TUGame N) (i : N) :
    shapleyValue (v + w) i = shapleyValue v i + shapleyValue w i := by
  simp only [shapleyValue, TUGame.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

theorem shapleyValue_smul (c : ℝ) (v : TUGame N) (i : N) :
    shapleyValue (c • v) i = c * shapleyValue v i := by
  simp only [shapleyValue, TUGame.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

theorem shapleyValue_sum {ι : Type*} (s : Finset ι) (f : ι → TUGame N) (i : N) :
    shapleyValue (∑ k ∈ s, f k) i = ∑ k ∈ s, shapleyValue (f k) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, shapleyValue_add, ih]

omit [DecidableEq N] in
private theorem card_predecessors_eq_val (σ : Fin (Fintype.card N) ≃ N) (i : N) :
    (predecessors σ i).card = (σ.symm i : ℕ) := by
  have hbij :
      (predecessors σ i).card = (Finset.univ : Finset (Fin (σ.symm i : ℕ))).card := by
    refine Finset.card_bij
      (fun j hj => ⟨(σ.symm j : ℕ), Fin.lt_def.mp (mem_predecessors.mp hj)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro j₁ _ j₂ _ h
      have hval : (σ.symm j₁ : ℕ) = (σ.symm j₂ : ℕ) := by
        simpa using congr_arg Fin.val h
      exact σ.symm.injective (Fin.ext hval)
    · intro m _
      refine ⟨σ ⟨m.1, lt_trans m.2 (σ.symm i).isLt⟩, ?_, ?_⟩
      · rw [mem_predecessors, Equiv.symm_apply_apply, Fin.lt_def]
        exact m.2
      · ext; simp
  simpa using hbij

private theorem card_equiv_fin_of_card {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : Fintype.card α = k) :
    Fintype.card (Fin k ≃ α) = k.factorial := by
  have e : Fin k ≃ α := Fintype.equivOfCardEq (by simp [hk])
  have ePerm : (Fin k ≃ α) ≃ Equiv.Perm (Fin k) :=
    Equiv.equivCongr (Equiv.refl (Fin k)) e.symm
  rw [Fintype.card_congr ePerm, Fintype.card_perm, Fintype.card_fin]

private def splitOrdering {i : N} {S : Finset N}
    (hS : S ⊆ Finset.univ.erase i)
    (σ : Fin (Fintype.card N) ≃ N) (hσ : predecessors σ i = S) :
    (Fin S.card ≃ {x // x ∈ S}) ×
      (Fin (Fintype.card N - S.card - 1) ≃ {x // x ∈ (Finset.univ.erase i) \ S}) :=
  have hidx : (σ.symm i : ℕ) = S.card := by
    rw [← card_predecessors_eq_val σ i, hσ]
  have hmemS : ∀ x : N, x ∈ S ↔ (σ.symm x : ℕ) < S.card := fun x => by
    rw [← hσ, mem_predecessors, Fin.lt_def, hidx, hσ]
  have hmemT : ∀ x : N, x ∈ (Finset.univ.erase i) \ S ↔ S.card < (σ.symm x : ℕ) := fun x => by
    rw [Finset.mem_sdiff, Finset.mem_erase, hmemS]
    constructor
    · rintro ⟨⟨hne, _⟩, hnotlt⟩
      have hne' : (σ.symm x : ℕ) ≠ S.card := fun hEq =>
        hne (σ.symm.injective (Fin.ext (hEq.trans hidx.symm)))
      omega
    · intro hgt
      refine ⟨⟨fun hEq => ?_, Finset.mem_univ x⟩, by omega⟩
      subst hEq; omega
  have hle : S.card + 1 ≤ Fintype.card N := by
    have h1 := Finset.card_le_card hS
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h1
    have hpos : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  let e₁ : Fin S.card ≃ {x // x ∈ S} :=
    { toFun := fun m => ⟨σ ⟨m.1, by omega⟩, (hmemS _).mpr (by simp)⟩
      invFun := fun x => ⟨(σ.symm x.1).1, (hmemS x.1).mp x.2⟩
      left_inv := fun m => by ext; simp
      right_inv := fun x => by ext; simp }
  let e₂ : Fin (Fintype.card N - S.card - 1) ≃ {x // x ∈ (Finset.univ.erase i) \ S} :=
    { toFun := fun m =>
        ⟨σ ⟨S.card + 1 + m.1, by omega⟩, (hmemT _).mpr (by simp; omega)⟩
      invFun := fun x =>
        ⟨(σ.symm x.1).1 - S.card - 1, by
          have := (hmemT x.1).mp x.2
          have := (σ.symm x.1).isLt
          omega⟩
      left_inv := fun m => by ext; simp only [Equiv.symm_apply_apply]; omega
      right_inv := fun x => by
        ext
        dsimp only
        have hgt := (hmemT x.1).mp x.2
        have hfin : (⟨S.card + 1 + ((σ.symm x.1 : ℕ) - S.card - 1), by omega⟩ :
            Fin (Fintype.card N)) = σ.symm x.1 := by apply Fin.ext; dsimp only; omega
        rw [hfin, Equiv.apply_symm_apply] }
  (e₁, e₂)

private def joinOrdering {i : N} {S : Finset N}
    (hS : S ⊆ Finset.univ.erase i)
    (e₁ : Fin S.card ≃ {x // x ∈ S})
    (e₂ : Fin (Fintype.card N - S.card - 1) ≃ {x // x ∈ (Finset.univ.erase i) \ S}) :
    Fin (Fintype.card N) ≃ N :=
  have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  have hle : S.card + 1 ≤ Fintype.card N := by
    have h1 := Finset.card_le_card hS
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h1
    have hpos : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  { toFun := fun m =>
      if h1 : m.1 < S.card then (e₁ ⟨m.1, h1⟩).1
      else if h2 : m.1 = S.card then i
      else (e₂ ⟨m.1 - S.card - 1, by omega⟩).1
    invFun := fun x =>
      if h1 : x ∈ S then ⟨(e₁.symm ⟨x, h1⟩).1, by omega⟩
      else if h2 : x = i then ⟨S.card, by omega⟩
      else
        ⟨S.card + 1 +
          (e₂.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2, Finset.mem_univ x⟩, h1⟩⟩).1,
          by omega⟩
    left_inv := fun m => by
      apply Fin.ext
      dsimp only
      by_cases h1 : m.1 < S.card
      · have hm : (e₁ ⟨m.1, h1⟩).1 ∈ S := (e₁ ⟨m.1, h1⟩).2
        simp [h1, hm]
      · by_cases h2 : m.1 = S.card
        · simp [h2, hiS]
        · have hmT := (e₂ ⟨m.1 - S.card - 1, by omega⟩).2
          have hnotS : (e₂ ⟨m.1 - S.card - 1, by omega⟩).1 ∉ S := (Finset.mem_sdiff.mp hmT).2
          have hne : (e₂ ⟨m.1 - S.card - 1, by omega⟩).1 ≠ i :=
            (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmT).1).1
          simp only [h1, h2, hnotS, hne, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          omega
    right_inv := fun x => by
      dsimp only
      by_cases h1 : x ∈ S
      · have hlt : (e₁.symm ⟨x, h1⟩).1 < S.card := (e₁.symm ⟨x, h1⟩).isLt
        simp [h1, hlt]
      · by_cases h2 : x = i
        · subst h2
          simp [h1]
        · simp only [h1, h2, ↓reduceDIte]
          have hgt : ¬ S.card + 1 +
              (e₂.symm ⟨x, Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨h2, Finset.mem_univ x⟩, h1⟩⟩).1 < S.card := by omega
          have hne : S.card + 1 +
              (e₂.symm ⟨x, Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨h2, Finset.mem_univ x⟩, h1⟩⟩).1 ≠ S.card := by omega
          simp only [hgt, hne, ↓reduceDIte]
          have hsub :
              (⟨S.card + 1 +
                (e₂.symm ⟨x, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨h2, Finset.mem_univ x⟩, h1⟩⟩).1 - S.card - 1,
                by omega⟩ : Fin (Fintype.card N - S.card - 1)) =
              e₂.symm ⟨x, Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨h2, Finset.mem_univ x⟩, h1⟩⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hsub, Equiv.apply_symm_apply] }

private theorem predecessors_joinOrdering {i : N} {S : Finset N}
    (hS : S ⊆ Finset.univ.erase i)
    (e₁ : Fin S.card ≃ {x // x ∈ S})
    (e₂ : Fin (Fintype.card N - S.card - 1) ≃ {x // x ∈ (Finset.univ.erase i) \ S}) :
    predecessors (joinOrdering hS e₁ e₂) i = S := by
  have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  ext j
  simp only [mem_predecessors, Fin.lt_def]
  have hσi : ((joinOrdering hS e₁ e₂).symm i : ℕ) = S.card := by
    simp [joinOrdering, hiS]
  rw [hσi]
  simp only [joinOrdering, Equiv.coe_fn_symm_mk]
  split_ifs with h1 h2
  · simp [h1, (e₁.symm ⟨j, h1⟩).isLt]
  · simp [h1]
  · simp only [h1, iff_false]
    omega

private theorem card_orderings_with_predecessors (i : N) {S : Finset N}
    (hS : S ∈ (Finset.univ.erase i).powerset) :
    Fintype.card {σ : Fin (Fintype.card N) ≃ N // predecessors σ i = S} =
      S.card.factorial * (Fintype.card N - S.card - 1).factorial := by
  have hSsub : S ⊆ Finset.univ.erase i := Finset.mem_powerset.mp hS
  have hT_card : ((Finset.univ.erase i) \ S).card = Fintype.card N - S.card - 1 := by
    rw [Finset.card_sdiff_of_subset hSsub, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
    omega
  let φ :
      {σ : Fin (Fintype.card N) ≃ N // predecessors σ i = S} ≃
        (Fin S.card ≃ {x // x ∈ S}) ×
          (Fin (Fintype.card N - S.card - 1) ≃ {x // x ∈ (Finset.univ.erase i) \ S}) :=
    { toFun := fun p => splitOrdering hSsub p.1 p.2
      invFun := fun q => ⟨joinOrdering hSsub q.1 q.2, predecessors_joinOrdering hSsub q.1 q.2⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        ext m
        have hidx : (σ.symm i : ℕ) = S.card := by
          rw [← card_predecessors_eq_val σ i, hσ]
        simp only [joinOrdering, splitOrdering, Equiv.coe_fn_mk]
        split_ifs with h1 h2
        · rfl
        · have hfin : m = σ.symm i := Fin.ext (h2.trans hidx.symm)
          rw [hfin, Equiv.apply_symm_apply]
        · have hfin : (⟨S.card + 1 + (m.1 - S.card - 1), by omega⟩ :
              Fin (Fintype.card N)) = m := by apply Fin.ext; dsimp only; omega
          rw [hfin]
      right_inv := fun ⟨e₁, e₂⟩ => by
        apply Prod.ext
        · ext m
          simp [splitOrdering, joinOrdering]
        · ext m
          simp only [splitOrdering, joinOrdering, Equiv.coe_fn_mk]
          split_ifs with h1 h2
          · omega
          · omega
          · have hfin : (⟨S.card + 1 + m.1 - S.card - 1, by omega⟩ :
                Fin (Fintype.card N - S.card - 1)) = m := by
              apply Fin.ext
              dsimp only
              omega
            rw [hfin] }
  rw [Fintype.card_congr φ, Fintype.card_prod]
  rw [card_equiv_fin_of_card (Fintype.card_coe S),
    card_equiv_fin_of_card (by rw [Fintype.card_coe]; exact hT_card)]

/-- **Uniform-ordering characterization of the Shapley value**: `shapleyValue v i` equals the
uniform average of player `i`'s marginal contribution over all `|N|!` player orderings. -/
theorem shapleyValue_eq_avg_marginalVector (v : TUGame N) (i : N) :
    shapleyValue v i =
      (1 / ((Fintype.card N).factorial : ℝ)) *
        ∑ σ : Fin (Fintype.card N) ≃ N, marginalVector v σ i := by
  classical
  have hpart :
      ∑ σ : Fin (Fintype.card N) ≃ N, marginalVector v σ i =
        ∑ S ∈ (Finset.univ.erase i).powerset,
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin (Fintype.card N) ≃ N => predecessors σ i = S),
            marginalVector v σ i := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : Fin (Fintype.card N) ≃ N => predecessors σ i)]
    intro σ _
    rw [Finset.mem_powerset]
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun hEq => notMem_predecessors σ i (hEq ▸ hj), Finset.mem_univ j⟩
  rw [hpart, shapleyValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hinner :
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin (Fintype.card N) ≃ N => predecessors σ i = S),
          marginalVector v σ i =
        ((S.card.factorial * (Fintype.card N - S.card - 1).factorial : ℕ) : ℝ) *
          (v (insert i S) - v S) := by
    have hconst :
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin (Fintype.card N) ≃ N => predecessors σ i = S),
            marginalVector v σ i =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Fin (Fintype.card N) ≃ N => predecessors σ i = S),
            (v (insert i S) - v S) := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [marginalVector, (Finset.mem_filter.mp hσ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard :
        (Finset.univ.filter (fun σ : Fin (Fintype.card N) ≃ N => predecessors σ i = S)).card =
          S.card.factorial * (Fintype.card N - S.card - 1).factorial := by
      rw [← Fintype.card_subtype, card_orderings_with_predecessors i hS]
    rw [hcard]
  rw [hinner]
  ring

end ShapleyValueDef

section AxiomsAndCharacterizations

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Efficiency axiom: a value `ψ` distributes the full worth `v Finset.univ` among all players. -/
def IsEfficient (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v : TUGame N, ∑ i : N, ψ v i = v Finset.univ

/-- Two players `i` and `j` are symmetric in `v` if they make identical marginal contributions to
every coalition containing neither of them. -/
def AreSymmetricPlayers (v : TUGame N) (i j : N) : Prop :=
  ∀ S : Finset N, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)

/-- Symmetry (equal treatment of equals) axiom: symmetric players receive equal payoffs. -/
def IsSymmetric (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v : TUGame N, ∀ i j : N, AreSymmetricPlayers v i j → ψ v i = ψ v j

/-- A player `i` is a null player in `v` if `i` adds zero marginal worth to every coalition. -/
def IsNullPlayer (v : TUGame N) (i : N) : Prop :=
  ∀ S : Finset N, i ∉ S → v (insert i S) = v S

/-- Null-player axiom: every null player receives payoff `0`. -/
def SatisfiesNullPlayer (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v : TUGame N, ∀ i : N, IsNullPlayer v i → ψ v i = 0

/-- Additivity axiom: `ψ (v + w) = ψ v + ψ w` for all TU games `v` and `w`. -/
def IsAdditive (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v w : TUGame N, ψ (v + w) = ψ v + ψ w

/-- Marginality axiom (Young 1985): if player `i` has the same marginal contributions in `v` and
`w`, then `ψ v i = ψ w i`. -/
def SatisfiesMarginality (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v w : TUGame N, ∀ i : N,
    (∀ S : Finset N, i ∉ S → v (insert i S) - v S = w (insert i S) - w S) →
    ψ v i = ψ w i

/-- Strong monotonicity axiom (Young 1985): if player `i`'s marginal contributions in `w` dominate
those in `v` for every coalition, then `ψ v i ≤ ψ w i`. -/
def IsStronglyMonotone (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v w : TUGame N, ∀ i : N,
    (∀ S : Finset N, i ∉ S → v (insert i S) - v S ≤ w (insert i S) - w S) →
    ψ v i ≤ ψ w i

theorem satisfiesMarginality_of_isStronglyMonotone {ψ : TUGame N → (N → ℝ)}
    (h : IsStronglyMonotone ψ) : SatisfiesMarginality ψ := by
  intro v w i hEq
  exact le_antisymm (h v w i fun S hS => le_of_eq (hEq S hS))
    (h w v i fun S hS => le_of_eq (hEq S hS).symm)

theorem isEfficient_shapleyValue : IsEfficient (shapleyValue (N := N)) := by
  intro v
  by_cases hN : IsEmpty N
  · simp
  · rw [not_isEmpty_iff] at hN
    have hsum :
        ∑ i : N, shapleyValue v i =
          (1 / ((Fintype.card N).factorial : ℝ)) *
            ∑ σ : Fin (Fintype.card N) ≃ N, ∑ i : N, marginalVector v σ i := by
      simp_rw [shapleyValue_eq_avg_marginalVector]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hsum]
    simp_rw [sum_marginalVector]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_equiv_fin_of_card rfl]
    have hne : ((Fintype.card N).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hne]

theorem isSymmetric_shapleyValue : IsSymmetric (shapleyValue (N := N)) := by
  intro v i j hsym
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [shapleyValue]
    refine Finset.sum_bij (fun S _ => if j ∈ S then insert i (S.erase j) else S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset]
      split_ifs with hjS
      · intro x hx
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ x⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hij
        · exact (Finset.mem_erase.mp hx').1
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hjS (h ▸ hx), Finset.mem_univ x⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hi₁ : i ∉ S₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS₁ h)).1 rfl
      have hi₂ : i ∉ S₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS₂ h)).1 rfl
      split_ifs at hEq with hj₁ hj₂ hj₂
      · have h1 := congr_arg (fun W => insert j (W.erase i)) hEq
        have hiE₁ : i ∉ S₁.erase j := fun h => hi₁ (Finset.mem_of_mem_erase h)
        have hiE₂ : i ∉ S₂.erase j := fun h => hi₂ (Finset.mem_of_mem_erase h)
        simpa [Finset.erase_insert hiE₁, Finset.erase_insert hiE₂,
          Finset.insert_erase hj₁, Finset.insert_erase hj₂] using h1
      · exfalso
        have : i ∈ S₂ := hEq ▸ Finset.mem_insert_self i _
        exact hi₂ this
      · exfalso
        have : i ∈ S₁ := hEq.symm ▸ Finset.mem_insert_self i _
        exact hi₁ this
      · exact hEq
    · intro T hT
      have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
      by_cases hiT : i ∈ T
      · refine ⟨insert j (T.erase i), ?_, ?_⟩
        · rw [Finset.mem_powerset]
          intro x hx
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Ne.symm hij
          · exact (Finset.mem_erase.mp hx').1
        · have hjE : j ∉ T.erase i := fun h => hjT (Finset.mem_of_mem_erase h)
          simp [Finset.erase_insert hjE, Finset.insert_erase hiT]
      · refine ⟨T, ?_, by simp [hjT]⟩
        rw [Finset.mem_powerset]
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hiT (h ▸ hx), Finset.mem_univ x⟩
    · intro S hS
      have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      split_ifs with hjS
      · have hiE : i ∉ S.erase j := fun h => hiS (Finset.mem_of_mem_erase h)
        have hjE : j ∉ S.erase j := Finset.notMem_erase j S
        have hcard : (insert i (S.erase j)).card = S.card := by
          rw [Finset.card_insert_of_notMem hiE, Finset.card_erase_add_one hjS]
        have hins : insert j (insert i (S.erase j)) = insert i S := by
          rw [Finset.insert_comm, Finset.insert_erase hjS]
        have hval : v (insert i (S.erase j)) = v S := by
          rw [hsym (S.erase j) hiE hjE, Finset.insert_erase hjS]
        rw [hcard, hins, hval]
      · rw [hsym S hiS hjS]

theorem satisfiesNullPlayer_shapleyValue : SatisfiesNullPlayer (shapleyValue (N := N)) := by
  intro v i hnull
  simp only [shapleyValue]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
  rw [hnull S hiS, sub_self, mul_zero]

theorem isAdditive_shapleyValue : IsAdditive (shapleyValue (N := N)) := by
  intro v w
  funext i
  exact shapleyValue_add v w i

theorem isStronglyMonotone_shapleyValue : IsStronglyMonotone (shapleyValue (N := N)) := by
  intro v w i hle
  simp only [shapleyValue]
  refine Finset.sum_le_sum fun S hS => ?_
  have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
  exact mul_le_mul_of_nonneg_left (hle S hiS) (by positivity)

theorem satisfiesMarginality_shapleyValue : SatisfiesMarginality (shapleyValue (N := N)) :=
  satisfiesMarginality_of_isStronglyMonotone isStronglyMonotone_shapleyValue

private theorem isNullPlayer_unanimityGame_of_notMem {T : Finset N} {i : N} (hi : i ∉ T) :
    IsNullPlayer (unanimityGame T) i := by
  intro S _
  by_cases hT : T.Nonempty
  · rw [unanimityGame_apply_of_nonempty hT, unanimityGame_apply_of_nonempty hT]
    have hiff : T ⊆ insert i S ↔ T ⊆ S := by
      constructor
      · intro h x hx
        rcases Finset.mem_insert.mp (h hx) with rfl | hxS
        · exact absurd hx hi
        · exact hxS
      · intro h
        exact h.trans (Finset.subset_insert i S)
    simp [hiff]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp

private theorem areSymmetricPlayers_unanimityGame {T : Finset N} {i j : N}
    (hi : i ∈ T) (hj : j ∈ T) :
    AreSymmetricPlayers (unanimityGame T) i j := by
  intro S hiS hjS
  by_cases hij : i = j
  · subst hij; rfl
  · have hT : T.Nonempty := ⟨i, hi⟩
    rw [unanimityGame_apply_of_nonempty hT, unanimityGame_apply_of_nonempty hT]
    have h1 : ¬ T ⊆ insert i S := fun h => by
      rcases Finset.mem_insert.mp (h hj) with hEq | hj'
      · exact hij hEq.symm
      · exact hjS hj'
    have h2 : ¬ T ⊆ insert j S := fun h => by
      rcases Finset.mem_insert.mp (h hi) with hEq | hi'
      · exact hij hEq
      · exact hiS hi'
    simp [h1, h2]

/-- On a nonempty unanimity game `u_T`, the Shapley value divides the worth `1` equally among the
players in `T` and gives `0` to players outside `T`. -/
theorem shapleyValue_unanimityGame {T : Finset N} (hT : T.Nonempty) (i : N) :
    shapleyValue (unanimityGame T) i = if i ∈ T then 1 / (T.card : ℝ) else 0 := by
  split_ifs with hiT
  · have hconst : ∀ j ∈ T, shapleyValue (unanimityGame T) j = shapleyValue (unanimityGame T) i :=
      fun j hj => isSymmetric_shapleyValue (unanimityGame T) j i
        (areSymmetricPlayers_unanimityGame hj hiT)
    have hsum : ∑ j : N, shapleyValue (unanimityGame T) j = 1 := by
      rw [isEfficient_shapleyValue, unanimityGame_apply_of_nonempty hT]
      simp
    have hrestrict :
        ∑ j : N, shapleyValue (unanimityGame T) j =
          ∑ j ∈ T, shapleyValue (unanimityGame T) j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
      exact satisfiesNullPlayer_shapleyValue (unanimityGame T) j
        (isNullPlayer_unanimityGame_of_notMem hj)
    rw [hrestrict, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
    field_simp [hcard_pos.ne']
    linarith
  · exact satisfiesNullPlayer_shapleyValue (unanimityGame T) i
      (isNullPlayer_unanimityGame_of_notMem hiT)

/-- **Harsanyi dividend formula for the Shapley value** (Harsanyi 1959): player `i`'s Shapley
value is the sum over all coalitions containing `i` of their Harsanyi dividends divided equally
among their members. -/
theorem shapleyValue_eq_sum_harsanyiDividend (v : TUGame N) (i : N) :
    shapleyValue v i =
      ∑ T ∈ Finset.univ.filter (i ∈ ·), harsanyiDividend v T / (T.card : ℝ) := by
  conv_lhs => rw [eq_sum_harsanyiDividend_smul_unanimityGame v]
  rw [shapleyValue_sum]
  have h1 :
      ∑ T ∈ Finset.univ.filter Finset.Nonempty,
          shapleyValue (harsanyiDividend v T • unanimityGame T) i =
        ∑ T ∈ Finset.univ.filter Finset.Nonempty,
          if i ∈ T then harsanyiDividend v T / (T.card : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [shapleyValue_smul, shapleyValue_unanimityGame (Finset.mem_filter.mp hT).2 i]
    split_ifs <;> ring
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun hi => ⟨⟨i, hi⟩, hi⟩⟩

private theorem value_smul_unanimityGame_eq {ψ : TUGame N → (N → ℝ)}
    (heff : IsEfficient ψ) (hsym : IsSymmetric ψ) (hnull : SatisfiesNullPlayer ψ)
    (c : ℝ) {T : Finset N} (hT : T.Nonempty) :
    ψ (c • unanimityGame T) = shapleyValue (c • unanimityGame T) := by
  funext i
  rw [shapleyValue_smul, shapleyValue_unanimityGame hT i]
  have hnull_smul : ∀ j, j ∉ T → ψ (c • unanimityGame T) j = 0 := by
    intro j hj
    refine hnull (c • unanimityGame T) j fun S hS => ?_
    simp [isNullPlayer_unanimityGame_of_notMem hj S hS]
  have hsym_smul : ∀ j₁ ∈ T, ∀ j₂ ∈ T, ψ (c • unanimityGame T) j₁ = ψ (c • unanimityGame T) j₂ := by
    intro j₁ hj₁ j₂ hj₂
    refine hsym (c • unanimityGame T) j₁ j₂ fun S h₁ h₂ => ?_
    simp [areSymmetricPlayers_unanimityGame hj₁ hj₂ S h₁ h₂]
  split_ifs with hiT
  · have hsum : ∑ j : N, ψ (c • unanimityGame T) j = c := by
      rw [heff, TUGame.smul_apply, unanimityGame_apply_of_nonempty hT]
      simp
    have hrestrict :
        ∑ j : N, ψ (c • unanimityGame T) j = ∑ j ∈ T, ψ (c • unanimityGame T) j := by
      symm
      exact Finset.sum_subset (Finset.subset_univ T) fun j _ hj => hnull_smul j hj
    rw [hrestrict,
      Finset.sum_congr rfl fun j hj => hsym_smul j hj i hiT,
      Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
    field_simp [hcard_pos.ne']
    linarith
  · rw [hnull_smul i hiT, mul_zero]

private theorem value_zero_of_isAdditive {ψ : TUGame N → (N → ℝ)} (hadd : IsAdditive ψ) :
    ψ 0 = 0 := by
  have h := hadd 0 0
  rw [add_zero] at h
  funext i
  have hi := congr_fun h i
  simp only [Pi.add_apply] at hi
  simp only [Pi.zero_apply]
  linarith

private theorem value_sum_of_isAdditive {ψ : TUGame N → (N → ℝ)} (hadd : IsAdditive ψ)
    {ι : Type*} (s : Finset ι) (f : ι → TUGame N) :
    ψ (∑ k ∈ s, f k) = ∑ k ∈ s, ψ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using value_zero_of_isAdditive hadd
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]

/-- **Shapley's Axiomatization Theorem** (Shapley 1953; Peleg & Sudhölter 2007, Theorem 8.1.3):
a value `ψ : TUGame N → (N → ℝ)` satisfies Efficiency, Symmetry, Null-Player, and Additivity if
and only if `ψ = shapleyValue`. -/
theorem shapley_axiomatization (ψ : TUGame N → (N → ℝ)) :
    (IsEfficient ψ ∧ IsSymmetric ψ ∧ SatisfiesNullPlayer ψ ∧ IsAdditive ψ) ↔
      ψ = shapleyValue := by
  constructor
  · rintro ⟨heff, hsym, hnull, hadd⟩
    funext v
    conv_lhs => rw [eq_sum_harsanyiDividend_smul_unanimityGame v]
    conv_rhs => rw [eq_sum_harsanyiDividend_smul_unanimityGame v]
    rw [value_sum_of_isAdditive hadd, value_sum_of_isAdditive isAdditive_shapleyValue]
    refine Finset.sum_congr rfl fun T hT => ?_
    exact value_smul_unanimityGame_eq heff hsym hnull (harsanyiDividend v T)
      (Finset.mem_filter.mp hT).2
  · rintro rfl
    exact ⟨isEfficient_shapleyValue, isSymmetric_shapleyValue,
      satisfiesNullPlayer_shapleyValue, isAdditive_shapleyValue⟩

/-- **Young's Axiomatization Theorem (Marginality form)** (Young 1985; Peleg & Sudhölter 2007,
Ch. 8): a value `ψ : TUGame N → (N → ℝ)` satisfies Efficiency, Symmetry, and Marginality if and
only if `ψ = shapleyValue`. -/
theorem young_axiomatization_marginality (ψ : TUGame N → (N → ℝ)) :
    (IsEfficient ψ ∧ IsSymmetric ψ ∧ SatisfiesMarginality ψ) ↔ ψ = shapleyValue := by
  classical
  constructor
  · rintro ⟨heff, hsym, hmarg⟩
    let supp : TUGame N → Finset (Finset N) :=
      fun v => Finset.univ.filter fun T => T.Nonempty ∧ harsanyiDividend v T ≠ 0
    have hmain : ∀ k : ℕ, ∀ v : TUGame N, (supp v).card = k → ψ v = shapleyValue v := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro v hvcard
        let I : Finset N := Finset.univ.filter fun i => ∀ T ∈ supp v, i ∈ T
        have hEq_of_notMem : ∀ i : N, i ∉ I → ψ v i = shapleyValue v i := by
          intro i hiI
          have hex : ∃ T₀ ∈ supp v, i ∉ T₀ := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiI
            push Not at hiI
            exact hiI
          rcases hex with ⟨T₀, hT₀_supp, hiT₀⟩
          have hT₀_ne : T₀.Nonempty := (Finset.mem_filter.mp hT₀_supp).2.1
          let w : TUGame N := v - harsanyiDividend v T₀ • unanimityGame T₀
          have hdiv_w : ∀ T : Finset N,
              harsanyiDividend w T = if T = T₀ then 0 else harsanyiDividend v T := by
            intro T
            simp only [w, harsanyiDividend_sub, harsanyiDividend_smul,
              harsanyiDividend_unanimityGame hT₀_ne]
            split_ifs with hEq
            · subst hEq; ring
            · ring
          have hsupp_w : supp w = (supp v).erase T₀ := by
            ext T
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              hdiv_w]
            by_cases hEq : T = T₀ <;> simp [hEq]
          have hcard_lt : (supp w).card < k := by
            rw [hsupp_w, ← hvcard]
            exact Finset.card_erase_lt_of_mem hT₀_supp
          have hIH : ψ w = shapleyValue w := ih (supp w).card hcard_lt w rfl
          have hsame_marg : ∀ S : Finset N, i ∉ S →
              v (insert i S) - v S = w (insert i S) - w S := by
            intro S hS
            have hnull := isNullPlayer_unanimityGame_of_notMem hiT₀ S hS
            simp [w, hnull]
          calc
            ψ v i = ψ w i := hmarg v w i hsame_marg
            _ = shapleyValue w i := congr_fun hIH i
            _ = shapleyValue v i := (satisfiesMarginality_shapleyValue v w i hsame_marg).symm
        have hsym_I : ∀ i ∈ I, ∀ j ∈ I, AreSymmetricPlayers v i j := by
          intro i hiI j hjI S hiS hjS
          have hv_supp : ∀ U : Finset N,
              v U = ∑ T ∈ supp v, harsanyiDividend v T * unanimityGame T U := by
            intro U
            conv_lhs => rw [eq_sum_harsanyiDividend_smul_unanimityGame v]
            rw [TUGame.sum_apply]
            symm
            refine Finset.sum_subset ?_ ?_
            · intro T hT
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, (Finset.mem_filter.mp hT).2.1⟩
            · intro T hT hNot
              have hTne : T.Nonempty := (Finset.mem_filter.mp hT).2
              have hzero : harsanyiDividend v T = 0 := by
                by_contra hne
                exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne, hne⟩)
              simp [hzero]
          rw [hv_supp (insert i S), hv_supp (insert j S)]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hiT : i ∈ T := (Finset.mem_filter.mp hiI).2 T hT
          have hjT : j ∈ T := (Finset.mem_filter.mp hjI).2 T hT
          rw [areSymmetricPlayers_unanimityGame hiT hjT S hiS hjS]
        funext i
        by_cases hiI : i ∈ I
        · have hsum_eq : ∑ j ∈ I, ψ v j = ∑ j ∈ I, shapleyValue v j := by
            have h1 := heff v
            have h2 := isEfficient_shapleyValue v
            rw [← Finset.sum_add_sum_compl I (ψ v)] at h1
            rw [← Finset.sum_add_sum_compl I (shapleyValue v)] at h2
            have hcompl : ∑ j ∈ Iᶜ, ψ v j = ∑ j ∈ Iᶜ, shapleyValue v j :=
              Finset.sum_congr rfl fun j hj => hEq_of_notMem j (Finset.mem_compl.mp hj)
            linarith
          have hconst₁ : ∀ j ∈ I, ψ v j = ψ v i :=
            fun j hj => hsym v j i (hsym_I j hj i hiI)
          have hconst₂ : ∀ j ∈ I, shapleyValue v j = shapleyValue v i :=
            fun j hj => isSymmetric_shapleyValue v j i (hsym_I j hj i hiI)
          rw [Finset.sum_congr rfl hconst₁, Finset.sum_congr rfl hconst₂,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum_eq
          have hIpos : (0 : ℝ) < (I.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨i, hiI⟩
          exact mul_left_cancel₀ hIpos.ne' hsum_eq
        · exact hEq_of_notMem i hiI
    funext v
    exact hmain (supp v).card v rfl
  · rintro rfl
    exact ⟨isEfficient_shapleyValue, isSymmetric_shapleyValue, satisfiesMarginality_shapleyValue⟩

/-- **Young's Axiomatization Theorem (Strong Monotonicity form)** (Young 1985):
a value `ψ : TUGame N → (N → ℝ)` satisfies Efficiency, Symmetry, and Strong Monotonicity if and
only if `ψ = shapleyValue`. -/
theorem young_axiomatization_strongMonotonicity (ψ : TUGame N → (N → ℝ)) :
    (IsEfficient ψ ∧ IsSymmetric ψ ∧ IsStronglyMonotone ψ) ↔ ψ = shapleyValue := by
  constructor
  · rintro ⟨heff, hsym, hmono⟩
    exact (young_axiomatization_marginality ψ).mp
      ⟨heff, hsym, satisfiesMarginality_of_isStronglyMonotone hmono⟩
  · rintro rfl
    exact ⟨isEfficient_shapleyValue, isSymmetric_shapleyValue, isStronglyMonotone_shapleyValue⟩

end AxiomsAndCharacterizations

end TruthMines.Core.GameTheory.CooperativeGames
