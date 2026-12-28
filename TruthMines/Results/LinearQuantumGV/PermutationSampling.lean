module
public import TruthMines.Results.LinearQuantumGV.FiniteCounting
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Precomposition with a transposition is a bijection of all permutations. -/
def permSwapEquiv (i j : I) : Equiv.Perm I ≃ Equiv.Perm I where
  toFun σ := (Equiv.swap i j).trans σ
  invFun σ := (Equiv.swap i j).trans σ
  left_inv σ := by ext x; simp
  right_inv σ := by ext x; simp

def mapsFinsetInto (S T : Finset I) (σ : Equiv.Perm I) : Prop :=
  ∀ i ∈ S, σ i ∈ T

theorem mapsFinsetInto_card_le {S T : Finset I} {σ : Equiv.Perm I}
    (h : mapsFinsetInto S T σ) : S.card ≤ T.card := by
  have hsub : S.map σ.toEmbedding ⊆ T := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact h i hi
  simpa using Finset.card_le_card hsub

theorem fraction_perm_add_event_equal (S T : Finset I) {i j : I}
    (hi : i ∉ S) (hj : j ∉ S) :
    fraction (fun σ : Equiv.Perm I => mapsFinsetInto S T σ ∧ σ i ∈ T) =
      fraction (fun σ : Equiv.Perm I => mapsFinsetInto S T σ ∧ σ j ∈ T) := by
  classical
  let e := permSwapEquiv i j
  have eapply (σ : Equiv.Perm I) (k : I) : e σ k = σ (Equiv.swap i j k) := rfl
  have heq : ∀ σ : Equiv.Perm I,
      (mapsFinsetInto S T σ ∧ σ i ∈ T) ↔
        (mapsFinsetInto S T (e σ) ∧ e σ j ∈ T) := by
    intro σ
    have hs : mapsFinsetInto S T σ ↔ mapsFinsetInto S T (e σ) := by
      constructor <;> intro h k hk
      · have hki : k ≠ i := fun h => hi (h ▸ hk)
        have hkj : k ≠ j := fun h => hj (h ▸ hk)
        rw [eapply,Equiv.swap_apply_of_ne_of_ne hki hkj]
        exact h k hk
      · have hki : k ≠ i := fun h => hi (h ▸ hk)
        have hkj : k ≠ j := fun h => hj (h ▸ hk)
        have h' := h k hk
        rw [eapply,Equiv.swap_apply_of_ne_of_ne hki hkj] at h'
        exact h'
    rw [hs,eapply,Equiv.swap_apply_right]
  calc
    _ = fraction ((fun σ : Equiv.Perm I => mapsFinsetInto S T σ ∧ σ j ∈ T) ∘ e) :=
      fraction_congr heq
    _ = _ := fraction_equiv e _

/-- Counting the unused targets under a permutation with a prescribed set
of already successful positions. -/
theorem card_remaining_perm_targets (S T : Finset I) (σ : Equiv.Perm I)
    (h : mapsFinsetInto S T σ) :
    #{i ∈ Sᶜ | σ i ∈ T} = T.card - S.card := by
  classical
  let U := T.map σ.symm.toEmbedding
  have hU : ∀ i : I, i ∈ U ↔ σ i ∈ T := by
    intro i
    simp [U,Finset.mem_map]
  have hsub : S ⊆ U := fun i hi => (hU i).2 (h i hi)
  have heq : {i ∈ Sᶜ | σ i ∈ T} = U \ S := by
    ext i
    simp [hU,and_comm]
  rw [heq,Finset.card_sdiff_of_subset hsub]
  simp [U]

theorem fraction_perm_step (S T : Finset I) {i : I} (hi : i ∉ S) :
    (Fintype.card I - S.card : ℝ) *
      fraction (fun σ : Equiv.Perm I => mapsFinsetInto S T σ ∧ σ i ∈ T) =
      fraction (mapsFinsetInto S T) * (↑(T.card-S.card) : ℝ) := by
  classical
  let r (j : I) := fraction (fun σ : Equiv.Perm I => mapsFinsetInto S T σ ∧ σ j ∈ T)
  have hconst : (∑ j ∈ Sᶜ, r j) = (Fintype.card I - S.card : ℝ) * r i := by
    calc
      _ = ∑ _j ∈ Sᶜ, r i := by
        apply Finset.sum_congr rfl
        intro j hj
        exact fraction_perm_add_event_equal S T (Finset.mem_compl.mp hj) hi
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
  rw [← hconst]
  dsimp [r]
  simp only [fraction_eq_filter]
  rw [← Finset.sum_div]
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  have hsum : (∑ σ : Equiv.Perm I, ∑ j ∈ Sᶜ,
      (if mapsFinsetInto S T σ ∧ σ j ∈ T then (1 : ℝ) else 0)) =
      ∑ σ : Equiv.Perm I,
        (if mapsFinsetInto S T σ then (↑(T.card-S.card) : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : mapsFinsetInto S T σ
    · simp only [h,true_and,if_true]
      exact_mod_cast (show (∑ j ∈ Sᶜ, if σ j ∈ T then (1 : ℕ) else 0) =
          T.card-S.card from by rw [← Finset.card_filter]; exact card_remaining_perm_targets S T σ h)
    · simp [h]
  rw [hsum]
  have hm : (∑ σ : Equiv.Perm I, if mapsFinsetInto S T σ then (↑(T.card-S.card) : ℝ) else 0) =
      (∑ σ : Equiv.Perm I, if mapsFinsetInto S T σ then (1 : ℝ) else 0) *
        (↑(T.card-S.card) : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> simp
  rw [hm]
  ring

theorem fraction_perm_image_subset [Nonempty I] (S T : Finset I) :
    fraction (mapsFinsetInto S T) ≤ (T.card / (Fintype.card I : ℝ))^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : ∀ σ : Equiv.Perm I, mapsFinsetInto ∅ T σ := by simp [mapsFinsetInto]
    rw [fraction_eq_one_of_forall h]
    simp
  | @insert i S hi ih =>
    have heq : ∀ σ : Equiv.Perm I, mapsFinsetInto (insert i S) T σ ↔
        mapsFinsetInto S T σ ∧ σ i ∈ T := by
      intro σ
      simp [mapsFinsetInto,and_comm]
    rw [fraction_congr heq,Finset.card_insert_of_notMem hi,pow_succ]
    have hremain : 0 < (Fintype.card I : ℝ) - S.card := by
      have hlt : S.card < Fintype.card I := by
        have he : (insert i S).card ≤ Fintype.card I := Finset.card_le_univ _
        simpa [Finset.card_insert_of_notMem hi] using he
      exact sub_pos.mpr (by exact_mod_cast hlt)
    have hstep := fraction_perm_step S T hi
    by_cases hST : S.card ≤ T.card
    · have hrat : (↑(T.card-S.card) : ℝ) / ((Fintype.card I : ℝ) - S.card) ≤
          T.card / (Fintype.card I : ℝ) := by
        rw [Nat.cast_sub hST]
        have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
        apply (div_le_div_iff₀ hremain hn).2
        have hT : (T.card : ℝ) ≤ Fintype.card I := by exact_mod_cast Finset.card_le_univ T
        nlinarith [mul_nonneg (show 0 ≤ (S.card : ℝ) by positivity)
          (sub_nonneg.mpr hT)]
      calc
        _ = fraction (mapsFinsetInto S T) *
            ((↑(T.card-S.card) : ℝ) / ((Fintype.card I : ℝ)-S.card)) := by
          have h' := (eq_div_iff (ne_of_gt hremain)).2
            (show fraction (fun σ : Equiv.Perm I => mapsFinsetInto S T σ ∧ σ i ∈ T) *
              ((Fintype.card I : ℝ)-S.card) = fraction (mapsFinsetInto S T) * ↑(T.card-S.card) by
              rw [mul_comm]; exact hstep)
          rw [h']
          ring
        _ ≤ (T.card / (Fintype.card I : ℝ))^S.card *
            (T.card / (Fintype.card I : ℝ)) := by
          exact mul_le_mul ih hrat (by positivity) (by positivity)
    · have hzero : fraction (fun σ : Equiv.Perm I =>
          mapsFinsetInto S T σ ∧ σ i ∈ T) = 0 := by
        rw [fraction_eq_filter]
        have : (univ.filter fun σ : Equiv.Perm I =>
            mapsFinsetInto S T σ ∧ σ i ∈ T) = ∅ := by
          ext σ
          simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
          exact fun hh => hST (mapsFinsetInto_card_le hh.1)
        rw [this]
        simp
      rw [hzero]
      positivity

end TruthMines.Results.LinearQuantumGV
