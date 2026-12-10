import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Definitions for Triple Coverings and Fractional Support Families on Thirteen Labels

Let `C(v, k, 3)` (`coveringNumber3 v k`) denote the minimum number `b` of `k`-element subsets of
`Fin v` such that every `3`-element subset of `Fin v` is contained in at least one block.

When `b ≤ 13`, encoding each point of `Fin v` by the subset of `Fin 13` indexing the blocks that
contain it produces a `3`-wise intersecting support family `S : Finset (Finset (Fin 13))` together
with a nonnegative weight function `w : Finset (Fin 13) → ℝ` of total weight `v` and per-label
capacity at most `k`.
-/

namespace TruthMines.ThirteenBlockTripleCoverings

open Finset

/-- A family of `b` blocks of size `k` in `Fin v` covers all triples when every block has
cardinality `k` and every `3`-element subset of `Fin v` lies in at least one block. -/
def IsTripleCovering (v k b : ℕ) (blocks : Fin b → Finset (Fin v)) : Prop :=
  (∀ j : Fin b, (blocks j).card = k) ∧
    ∀ T : Finset (Fin v), T.card = 3 → ∃ j : Fin b, T ⊆ blocks j

/-- The covering number `C(v, k, 3)`: the least `b` admitting a triple covering of `Fin v`
by `k`-element blocks. -/
noncomputable def coveringNumber3 (v k : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ blocks : Fin b → Finset (Fin v), IsTripleCovering v k b blocks}

theorem coveringNumber3_le_of_exists {v k b : ℕ} {blocks : Fin b → Finset (Fin v)}
    (h : IsTripleCovering v k b blocks) :
    coveringNumber3 v k ≤ b :=
  Nat.sInf_le ⟨blocks, h⟩

theorem le_coveringNumber3_of_forall_not {v k m : ℕ}
    (hex : ∃ b : ℕ, ∃ blocks : Fin b → Finset (Fin v), IsTripleCovering v k b blocks)
    (hnot : ∀ b < m, ∀ blocks : Fin b → Finset (Fin v), ¬ IsTripleCovering v k b blocks) :
    m ≤ coveringNumber3 v k := by
  rcases hex with ⟨b₀, blocks₀, h₀⟩
  have hne : ({b : ℕ | ∃ blocks : Fin b → Finset (Fin v), IsTripleCovering v k b blocks}).Nonempty :=
    ⟨b₀, blocks₀, h₀⟩
  apply le_csInf hne
  rintro b ⟨blocks, hb⟩
  by_contra hlt
  exact hnot b (Nat.lt_of_not_ge hlt) blocks hb

/-- A family `S` of subsets of `Fin 13` is three-wise intersecting if every three (not necessarily
distinct) members of `S` share a common label in `Fin 13`. -/
def IsThreeWiseIntersecting (S : Finset (Finset (Fin 13))) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (a ∩ b ∩ c).Nonempty

theorem mem_nonempty_of_threeWise {S : Finset (Finset (Fin 13))}
    (hS : IsThreeWiseIntersecting S) {a : Finset (Fin 13)} (ha : a ∈ S) :
    a.Nonempty := by
  simpa using hS a ha a ha a ha

theorem inter_nonempty_of_threeWise {S : Finset (Finset (Fin 13))}
    (hS : IsThreeWiseIntersecting S) {a b : Finset (Fin 13)} (ha : a ∈ S) (hb : b ∈ S) :
    (a ∩ b).Nonempty := by
  simpa [inter_assoc] using hS a ha b hb b hb

/-- The total weight assigned to supports in `S` that contain label `i`. -/
def labelLoad (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) (i : Fin 13) : ℝ :=
  ∑ s ∈ S.filter (i ∈ ·), w s

/-- A weighting `w` on `S` is feasible at capacity `K` if all weights on `S` are nonnegative and
each of the thirteen labels has total load at most `K`. -/
def IsFeasibleWeighting (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) (K : ℝ) : Prop :=
  (∀ s ∈ S, 0 ≤ w s) ∧ ∀ i : Fin 13, labelLoad S w i ≤ K

/-- The support of a point `x : Fin v` in a `b`-block family (`b ≤ 13`), embedded into `Fin 13`. -/
def pointSupport {v b : ℕ} (blocks : Fin b → Finset (Fin v)) (x : Fin v) : Finset (Fin 13) :=
  univ.filter fun i : Fin 13 => ∃ h : i.val < b, x ∈ blocks ⟨i.val, h⟩

/-- Every subset `A ⊆ Fin v` of cardinality at most `3` extends to a `3`-element subset
when `3 ≤ v`. -/
lemma exists_superset_card_three {v : ℕ} (hv : 3 ≤ v) (A : Finset (Fin v)) (hA : A.card ≤ 3) :
    ∃ T : Finset (Fin v), A ⊆ T ∧ T.card = 3 :=
  exists_superset_card_eq hA (by simpa using hv)

/-- Any triple covering of `Fin v` by `b ≤ 13` blocks of size `k` (`3 ≤ k ≤ v`) induces a
three-wise intersecting support family on `Fin 13` of total weight `v` and capacity `k`. -/
theorem tripleCovering_induces_feasibleWeighting {v k b : ℕ}
    (hk : 3 ≤ k) (hkv : k ≤ v) (hb : b ≤ 13)
    {blocks : Fin b → Finset (Fin v)} (hcov : IsTripleCovering v k b blocks) :
    ∃ (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ),
      IsThreeWiseIntersecting S ∧
      IsFeasibleWeighting S w (k : ℝ) ∧
      ∑ s ∈ S, w s = (v : ℝ) := by
  have hv : 3 ≤ v := le_trans hk hkv
  let supp : Fin v → Finset (Fin 13) := pointSupport blocks
  let S : Finset (Finset (Fin 13)) := univ.image supp
  let w : Finset (Fin 13) → ℝ := fun s => ((univ.filter fun x : Fin v => supp x = s).card : ℝ)
  refine ⟨S, w, ?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ s₃ hs₃
    rcases mem_image.mp hs₁ with ⟨x₁, -, rfl⟩
    rcases mem_image.mp hs₂ with ⟨x₂, -, rfl⟩
    rcases mem_image.mp hs₃ with ⟨x₃, -, rfl⟩
    let A : Finset (Fin v) := {x₁, x₂, x₃}
    have hA_card : A.card ≤ 3 :=
      le_trans (card_insert_le _ _) (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))
    rcases exists_superset_card_three hv A hA_card with ⟨T, hAT, hT3⟩
    rcases hcov.2 T hT3 with ⟨j, hTj⟩
    have hj13 : j.val < 13 := Nat.lt_of_lt_of_le j.isLt hb
    refine ⟨⟨j.val, hj13⟩, ?_⟩
    have hx₁ : x₁ ∈ blocks j := hTj (hAT (by simp [A]))
    have hx₂ : x₂ ∈ blocks j := hTj (hAT (by simp [A]))
    have hx₃ : x₃ ∈ blocks j := hTj (hAT (by simp [A]))
    have hmem1 : ⟨j.val, hj13⟩ ∈ supp x₁ := by
      simp only [supp, pointSupport, mem_filter, mem_univ, true_and]
      exact ⟨j.isLt, hx₁⟩
    have hmem2 : ⟨j.val, hj13⟩ ∈ supp x₂ := by
      simp only [supp, pointSupport, mem_filter, mem_univ, true_and]
      exact ⟨j.isLt, hx₂⟩
    have hmem3 : ⟨j.val, hj13⟩ ∈ supp x₃ := by
      simp only [supp, pointSupport, mem_filter, mem_univ, true_and]
      exact ⟨j.isLt, hx₃⟩
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hmem1, hmem2⟩, hmem3⟩
  · constructor
    · intro s _
      exact Nat.cast_nonneg _
    · intro i
      dsimp [labelLoad, w]
      by_cases hi : i.val < b
      · have hsum_nat :
            (∑ s ∈ S.filter (i ∈ ·), (univ.filter fun x : Fin v => supp x = s).card) =
              (univ.filter fun x : Fin v => i ∈ supp x).card := by
          rw [← card_biUnion]
          · congr 1
            ext x
            simp only [mem_biUnion, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨s, ⟨_, his⟩, hxs⟩
              simpa [hxs] using his
            · intro hix
              exact ⟨supp x, ⟨mem_image_of_mem supp (mem_univ x), hix⟩, rfl⟩
          · intro s₁ _ s₂ _ hne
            exact disjoint_filter.mpr (fun _ _ h₁ h₂ => hne (h₁.symm.trans h₂))
        have hcast :
            (∑ s ∈ S.filter (i ∈ ·), ((univ.filter fun x : Fin v => supp x = s).card : ℝ)) =
              ((univ.filter fun x : Fin v => i ∈ supp x).card : ℝ) := by
          exact_mod_cast hsum_nat
        rw [hcast]
        have hsub : (univ.filter fun x : Fin v => i ∈ supp x) ⊆ blocks ⟨i.val, hi⟩ := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and, supp, pointSupport] at hx
          rcases hx with ⟨hi', hmem⟩
          convert hmem
        exact Nat.cast_le.mpr ((card_le_card hsub).trans (le_of_eq (hcov.1 ⟨i.val, hi⟩)))
      · have hemp : S.filter (i ∈ ·) = ∅ := by
          rw [filter_eq_empty_iff]
          intro s hs hmem
          rcases mem_image.mp hs with ⟨x, -, rfl⟩
          simp only [supp, pointSupport, mem_filter, mem_univ, true_and] at hmem
          exact hi hmem.1
        rw [hemp, sum_empty]
        exact Nat.cast_nonneg k
  · have htot : (∑ s ∈ S, (univ.filter fun x : Fin v => supp x = s).card) = v := by
      calc
        (∑ s ∈ S, (univ.filter fun x : Fin v => supp x = s).card) =
            (S.biUnion fun s => univ.filter fun x : Fin v => supp x = s).card := by
          rw [card_biUnion]
          intro s₁ _ s₂ _ hne
          exact disjoint_filter.mpr (fun _ _ h₁ h₂ => hne (h₁.symm.trans h₂))
        _ = (univ : Finset (Fin v)).card := by
          congr 1
          ext x
          simp only [mem_biUnion, mem_filter, mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => ⟨supp x, mem_image_of_mem supp (mem_univ x), rfl⟩⟩
        _ = v := by simp
    dsimp [w]
    exact_mod_cast htot

end TruthMines.ThirteenBlockTripleCoverings
