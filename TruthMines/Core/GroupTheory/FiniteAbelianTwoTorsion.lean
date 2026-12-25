module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Involutions in finite abelian groups

The sum of all elements is nonzero exactly when the group has a unique involution.
In that case the group has a cyclic quotient of 2-power order with odd kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.GroupTheory.FiniteAbelianTwoTorsion

open scoped BigOperators

/-- In any finite additive commutative group `H`, `|H| • h = 0` for every `h : H`. -/
theorem card_nsmul_eq_zero_of_addCommGroup {H : Type} [AddCommGroup H] [Fintype H] (h : H) :
    Fintype.card H • h = 0 := by
  have hsum : (∑ x : H, (x + h)) = ∑ x : H, x :=
    Equiv.sum_comp (Equiv.addRight h) (fun x : H => x)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hsum
  exact add_left_cancel (hsum.trans (add_zero (∑ x : H, x)).symm)

/-- Twice the sum of all elements in any finite additive commutative group vanishes. -/
theorem two_nsmul_sum_univ_eq_zero {H : Type} [AddCommGroup H] [Fintype H] :
    2 • (∑ x : H, x) = 0 := by
  have hneg : (∑ x : H, -x) = ∑ x : H, x :=
    Equiv.sum_comp (Equiv.neg H) (fun x : H => x)
  rw [Finset.sum_neg_distrib] at hneg
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.mpr hneg.symm

/-- The `2`-torsion subset `{h : H | 2 • h = 0}` of a finite additive commutative group `H`. -/
def twoTorsion (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] : Finset H :=
  Finset.univ.filter fun h => 2 • h = 0

/-- Elements outside `twoTorsion H` cancel in `{x, -x}` pairs, so `∑ x : H, x = ∑ x ∈ H[2], x`. -/
theorem sum_univ_eq_sum_twoTorsion {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] :
    (∑ x : H, x) = ∑ x ∈ twoTorsion H, x := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset H)
    (fun h : H => 2 • h = 0) (fun x : H => x)).symm
  have hrest : (∑ x ∈ Finset.univ.filter (fun h : H => ¬ 2 • h = 0), x) = 0 := by
    refine Finset.sum_involution (fun x _ => -x) ?_ ?_ ?_ ?_
    · intro x _
      exact add_neg_cancel x
    · intro x hx _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      intro heq
      apply hx
      rw [two_nsmul]
      exact add_eq_zero_iff_neg_eq.mpr heq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [smul_neg, neg_eq_zero]
    · intro x _
      exact neg_neg x
  rw [hrest, add_zero] at hsplit
  exact hsplit

/-- Four-element `{c, c + w₁, c + w₂, c + w₁ + w₂}` cancellation inside `2`-torsion sets. -/
private theorem sum_closed_twoTorsion_eq_zero {H : Type} [AddCommGroup H] [DecidableEq H]
    {w₁ w₂ : H} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hne : w₁ ≠ w₂)
    (h2w₁ : 2 • w₁ = 0) (h2w₂ : 2 • w₂ = 0) :
    ∀ (k : ℕ) (S : Finset H), S.card = k →
      (∀ x ∈ S, 2 • x = 0) →
      (∀ x ∈ S, x + w₁ ∈ S) →
      (∀ x ∈ S, x + w₂ ∈ S) →
      (∑ x ∈ S, x) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard h2 hadd₁ hadd₂
    by_cases hneS : S.Nonempty
    · obtain ⟨c, hc⟩ := hneS
      have h2c : 2 • c = 0 := h2 c hc
      have hneg : ∀ u : H, 2 • u = 0 → -u = u := fun u hu => by
        symm
        apply eq_neg_of_add_eq_zero_left
        rwa [← two_nsmul]
      have hcw₁ : c + w₁ ∈ S := hadd₁ c hc
      have hcw₂ : c + w₂ ∈ S := hadd₂ c hc
      have hcw₁₂ : c + w₁ + w₂ ∈ S := hadd₂ (c + w₁) hcw₁
      let K : Finset H := {c, c + w₁, c + w₂, c + w₁ + w₂}
      have hK_sub : K ⊆ S := by
        intro x hx
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hd₁ : c ≠ c + w₁ := fun h =>
        hw₁ (add_left_cancel (a := c) (h.symm.trans (add_zero c).symm))
      have hd₂ : c ≠ c + w₂ := fun h =>
        hw₂ (add_left_cancel (a := c) (h.symm.trans (add_zero c).symm))
      have hd₃ : c ≠ c + w₁ + w₂ := by
        intro h
        have hw12 : w₁ + w₂ = 0 := add_left_cancel (a := c) (by
          calc c + (w₁ + w₂) = c + w₁ + w₂ := (add_assoc c w₁ w₂).symm
            _ = c := h.symm
            _ = c + 0 := (add_zero c).symm)
        have : w₁ = -w₂ := eq_neg_of_add_eq_zero_left hw12
        rw [hneg w₂ h2w₂] at this
        exact hne this
      have hd₄ : c + w₁ ≠ c + w₂ := fun h => hne (add_left_cancel h)
      have hd₅ : c + w₁ ≠ c + w₁ + w₂ := fun h =>
        hw₂ (add_left_cancel (a := c + w₁) (h.symm.trans (add_zero (c + w₁)).symm))
      have hd₆ : c + w₂ ≠ c + w₁ + w₂ := by
        intro h
        have : c + w₂ + 0 = c + w₂ + w₁ := by
          calc c + w₂ + 0 = c + w₂ := add_zero _
            _ = c + w₁ + w₂ := h
            _ = c + w₂ + w₁ := by abel
        exact hw₁ (add_left_cancel this).symm
      have hsumK : (∑ x ∈ K, x) = 0 := by
        dsimp [K]
        rw [Finset.sum_insert (by simp [hd₁, hd₂, hd₃]),
          Finset.sum_insert (by simp [hd₄, hd₅]),
          Finset.sum_insert (by simp [hd₆]),
          Finset.sum_singleton]
        have hcalc : c + (c + w₁ + (c + w₂ + (c + w₁ + w₂))) =
            2 • c + 2 • c + 2 • w₁ + 2 • w₂ := by
          simp only [two_nsmul]
          abel
        rw [hcalc, h2c, h2w₁, h2w₂]
        simp
      have hcK : c ∈ K := by simp [K]
      have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨c, hcK⟩
      have hlt : (S \ K).card < k := by
        have htot := Finset.card_sdiff_add_card_eq_card hK_sub
        omega
      have hK_inv₁ : ∀ z : H, z + w₁ ∈ K → z ∈ K := by
        intro z hz
        have hzw : (z + w₁) + w₁ = z := by
          rw [add_assoc, ← two_nsmul, h2w₁, add_zero]
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with h | h | h | h
        · right; left; rw [← hzw, h]
        · left; rw [← hzw, h, add_assoc, ← two_nsmul, h2w₁, add_zero]
        · right; right; right; rw [← hzw, h]; abel
        · right; right; left; rw [← hzw, h]
          have : c + w₁ + w₂ + w₁ = c + w₂ + 2 • w₁ := by simp only [two_nsmul]; abel
          rw [this, h2w₁, add_zero]
      have hK_inv₂ : ∀ z : H, z + w₂ ∈ K → z ∈ K := by
        intro z hz
        have hzw : (z + w₂) + w₂ = z := by
          rw [add_assoc, ← two_nsmul, h2w₂, add_zero]
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with h | h | h | h
        · right; right; left; rw [← hzw, h]
        · right; right; right; rw [← hzw, h]
        · left; rw [← hzw, h, add_assoc, ← two_nsmul, h2w₂, add_zero]
        · right; left; rw [← hzw, h, add_assoc, ← two_nsmul, h2w₂, add_zero]
      have hrest0 : (∑ x ∈ S \ K, x) = 0 :=
        ih (S \ K).card hlt (S \ K) rfl
          (fun x hx => h2 x (Finset.sdiff_subset hx))
          (fun x hx => by
            rw [Finset.mem_sdiff] at hx ⊢
            exact ⟨hadd₁ x hx.1, fun h => hx.2 (hK_inv₁ x h)⟩)
          (fun x hx => by
            rw [Finset.mem_sdiff] at hx ⊢
            exact ⟨hadd₂ x hx.1, fun h => hx.2 (hK_inv₂ x h)⟩)
      rw [← Finset.sum_sdiff hK_sub, hrest0, hsumK, add_zero]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.sum_empty]

/-- In any finite additive commutative group `H`, `∑ x : H, x ≠ 0` if and only if `H` has a unique
element of order `2` (i.e. `|twoTorsion H| = 2`). -/
theorem sum_univ_ne_zero_iff_card_twoTorsion_eq_two
    {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] :
    (∑ x : H, x) ≠ 0 ↔ (twoTorsion H).card = 2 := by
  rw [sum_univ_eq_sum_twoTorsion]
  have h0 : (0 : H) ∈ twoTorsion H := by simp [twoTorsion]
  have hpos : 1 ≤ (twoTorsion H).card := Finset.card_pos.mpr ⟨0, h0⟩
  constructor
  · intro hne
    by_contra hcard
    rcases lt_trichotomy (twoTorsion H).card 2 with hlt | heq | hgt
    · have hc1 : (twoTorsion H).card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      have ha0 : 0 = a := Finset.mem_singleton.mp (ha ▸ h0)
      subst ha0
      rw [ha, Finset.sum_singleton] at hne
      exact hne rfl
    · exact hcard heq
    · have hc_er1 : 2 ≤ ((twoTorsion H).erase 0).card := by
        rw [Finset.card_erase_of_mem h0]; omega
      obtain ⟨w₁, hw₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((twoTorsion H).erase 0).card)
      have hc_er2 : 1 ≤ (((twoTorsion H).erase 0).erase w₁).card := by
        rw [Finset.card_erase_of_mem hw₁_mem]; omega
      obtain ⟨w₂, hw₂_mem⟩ := Finset.card_pos.mp (by omega : 0 < (((twoTorsion H).erase 0).erase w₁).card)
      have hw₁_ne0 : w₁ ≠ 0 := Finset.ne_of_mem_erase hw₁_mem
      have hw₁_in : w₁ ∈ twoTorsion H := Finset.mem_of_mem_erase hw₁_mem
      have hw₂_new₁ : w₂ ≠ w₁ := Finset.ne_of_mem_erase hw₂_mem
      have hw₂_er0 : w₂ ∈ (twoTorsion H).erase 0 := Finset.mem_of_mem_erase hw₂_mem
      have hw₂_ne0 : w₂ ≠ 0 := Finset.ne_of_mem_erase hw₂_er0
      have hw₂_in : w₂ ∈ twoTorsion H := Finset.mem_of_mem_erase hw₂_er0
      have h2w₁ : 2 • w₁ = 0 := (Finset.mem_filter.mp hw₁_in).2
      have h2w₂ : 2 • w₂ = 0 := (Finset.mem_filter.mp hw₂_in).2
      have hzero := sum_closed_twoTorsion_eq_zero hw₁_ne0 hw₂_ne0 hw₂_new₁.symm h2w₁ h2w₂
        (twoTorsion H).card (twoTorsion H) rfl
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx => by
          simp only [twoTorsion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [smul_add, hx, h2w₁, add_zero])
        (fun x hx => by
          simp only [twoTorsion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [smul_add, hx, h2w₂, add_zero])
      exact hne hzero
  · intro hc2
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hc2
    have h0ab : (0 : H) ∈ ({a, b} : Finset H) := hset ▸ h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0ab
    rw [hset, Finset.sum_pair hab]
    rcases h0ab with rfl | rfl
    · rw [zero_add]; exact hab.symm
    · rw [add_zero]; exact hab

/-- Every positive natural number factors as `2 ^ a * M` with `Odd M`. -/
theorem nat_eq_two_pow_mul_odd (N : ℕ) (hN : 1 ≤ N) :
    ∃ a M : ℕ, Odd M ∧ N = 2 ^ a * M := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h2 : 2 ∣ N
    · obtain ⟨N', rfl⟩ := h2
      have hN'_pos : 1 ≤ N' := by omega
      have hN'_lt : N' < 2 * N' := by omega
      obtain ⟨a, M, hOdd, rfl⟩ := ih N' hN'_lt hN'_pos
      refine ⟨a + 1, M, hOdd, ?_⟩
      rw [pow_succ', mul_assoc]
    · refine ⟨0, N, ?_, by simp⟩
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact h2

/-- Any finite set carrying a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_fixed_point_free_involution {α : Type} [DecidableEq α] :
    ∀ (k : ℕ) (A : Finset α), A.card = k →
      ∀ f : α → α, (∀ x ∈ A, f x ∈ A) → (∀ x ∈ A, f (f x) = x) → (∀ x ∈ A, f x ≠ x) →
        Even A.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hcard f hmap hinv hfp
    by_cases hne : A.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hfa : f a ∈ A := hmap a ha
      have hne_fa : f a ≠ a := hfp a ha
      let P : Finset α := {a, f a}
      have hP_sub : P ⊆ A := by
        intro x hx
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hP_card : P.card = 2 := Finset.card_pair hne_fa.symm
      have htot : A.card = (A \ P).card + P.card :=
        (Finset.card_sdiff_add_card_eq_card hP_sub).symm
      have hlt : (A \ P).card < k := by omega
      have hev_rest : Even (A \ P).card :=
        ih (A \ P).card hlt (A \ P) rfl f
          (fun x hx => by
            rw [Finset.mem_sdiff] at hx ⊢
            refine ⟨hmap x hx.1, fun hfx => hx.2 ?_⟩
            simp only [P, Finset.mem_insert, Finset.mem_singleton] at hfx ⊢
            rcases hfx with h | h
            · right; rw [← h, hinv x hx.1]
            · left; rw [← hinv x hx.1, h, hinv a ha])
          (fun x hx => hinv x (Finset.sdiff_subset hx))
          (fun x hx => hfp x (Finset.sdiff_subset hx))
      rw [htot, hP_card]
      exact hev_rest.add ⟨1, rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Even.zero

/-- If `2 ^ k • x = 0`, `Odd M`, and `M • x = 0` in an additive group, then `x = 0`. -/
theorem eq_zero_of_two_pow_nsmul_and_odd_nsmul {H : Type} [AddCommGroup H]
    {M : ℕ} (hOdd : Odd M) :
    ∀ (k : ℕ) {x : H}, 2 ^ k • x = 0 → M • x = 0 → x = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx _
    simpa using hx
  | succ k ih =>
    intro x h2k hM
    have h2y : 2 • (2 ^ k • x) = 0 := by
      rw [← mul_nsmul, ← pow_succ]
      exact h2k
    have hMy : M • (2 ^ k • x) = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, hM, smul_zero]
    have hy0 : 2 ^ k • x = 0 := by
      rcases hOdd with ⟨m, hm⟩
      rw [hm] at hMy
      have hid : (2 * m + 1) • (2 ^ k • x) - m • (2 • (2 ^ k • x)) = 2 ^ k • x := by
        rw [add_nsmul, one_nsmul, ← mul_nsmul (2 ^ k • x) 2 m, add_sub_cancel_left]
      rw [← hid, hMy, h2y, smul_zero, sub_self]
    exact ih hy0 hM

/-- **Cyclic `2`-Primary Quotient Theorem:** If a finite additive commutative group `H` satisfies
`|twoTorsion H| = 2`, then there exist `b ≥ 1`, an odd integer `M' ≥ 1`, and a surjective
homomorphism `proj2 : H →+ ZMod (2 ^ b)` every fiber of which has cardinality `M'` (with
`|H| = 2 ^ b * M'`). -/
theorem exists_surjective_hom_zmod_two_pow_of_card_twoTorsion_eq_two
    {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (hT : (twoTorsion H).card = 2) :
    ∃ (b M' : ℕ) (proj2 : H →+ ZMod (2 ^ b)),
      1 ≤ b ∧ Odd M' ∧ Fintype.card H = 2 ^ b * M' ∧
      ∀ t : ZMod (2 ^ b), (Finset.univ.filter fun h : H => proj2 h = t).card = M' := by
  have h0_mem : (0 : H) ∈ twoTorsion H := by simp [twoTorsion]
  have hcard_er : ((twoTorsion H).erase 0).card = 1 := by
    rw [Finset.card_erase_of_mem h0_mem, hT]
  obtain ⟨e₀, he₀_set⟩ := Finset.card_eq_one.mp hcard_er
  have he₀_er : e₀ ∈ (twoTorsion H).erase 0 := he₀_set ▸ Finset.mem_singleton_self e₀
  have he₀_ne0 : e₀ ≠ 0 := Finset.ne_of_mem_erase he₀_er
  have he₀_2 : 2 • e₀ = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he₀_er)).2
  have htwo_eq : ∀ x : H, 2 • x = 0 → x = 0 ∨ x = e₀ := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · have hxin : x ∈ (twoTorsion H).erase 0 :=
        Finset.mem_erase.mpr ⟨hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      rw [he₀_set, Finset.mem_singleton] at hxin
      exact Or.inr hxin
  -- Factor `|H| = 2 ^ a * M` with `Odd M` and show `a ≥ 1`.
  have hcard_pos : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  obtain ⟨a, M, hOddM, hcardH⟩ := nat_eq_two_pow_mul_odd (Fintype.card H) hcard_pos
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have ha_eq : a = 0 := by omega
    subst ha_eq
    simp only [pow_zero, one_mul] at hcardH
    have hMe₀ : M • e₀ = 0 := by
      rw [← hcardH]
      exact card_nsmul_eq_zero_of_addCommGroup e₀
    exact he₀_ne0 (eq_zero_of_two_pow_nsmul_and_odd_nsmul hOddM 1 (by simpa using he₀_2) hMe₀)
  -- `S₂ = {x : H | 2 ^ a • x = 0}` and `K = {y : H | M • y = 0}`.
  let S₂ : Finset H := Finset.univ.filter fun x : H => 2 ^ a • x = 0
  let K : Finset H := Finset.univ.filter fun y : H => M • y = 0
  have he₀_S₂ : e₀ ∈ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ', mul_nsmul, he₀_2, smul_zero]
  -- Prove `Odd K.card` by fixed-point-free negation on `K.erase 0`.
  have h0_K : (0 : H) ∈ K := by simp [K]
  have hOddK : Odd K.card := by
    have hev : Even (K.erase 0).card :=
      even_card_of_fixed_point_free_involution (K.erase 0).card (K.erase 0) rfl
        (fun y => -y)
        (fun y hy => by
          rw [Finset.mem_erase] at hy ⊢
          refine ⟨neg_ne_zero.mpr hy.1, ?_⟩
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [smul_neg, hy.2, neg_zero])
        (fun y _ => neg_neg y)
        (fun y hy => by
          rw [Finset.mem_erase] at hy
          have hMy : M • y = 0 := (Finset.mem_filter.mp hy.2).2
          intro hneg
          have h2y : 2 • y = 0 := by
            rw [two_nsmul]
            exact add_eq_zero_iff_neg_eq.mpr hneg
          exact hy.1 (eq_zero_of_two_pow_nsmul_and_odd_nsmul hOddM 1 (by simpa using h2y) hMy))
    have hK_eq : K.card = (K.erase 0).card + 1 := by
      have := Finset.card_erase_add_one h0_K
      omega
    rw [hK_eq]
    exact hev.add_one
  -- Find an element `z ∈ S₂` of maximal `2`-power order `2 ^ b` (`1 ≤ b ≤ a`).
  let levels : Finset ℕ :=
    (Finset.Icc 1 a).filter fun k => ∃ x ∈ S₂, 2 ^ k • x = 0 ∧ 2 ^ (k - 1) • x ≠ 0
  have h1_levels : 1 ∈ levels := by
    simp only [levels, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, ha_pos⟩, e₀, he₀_S₂, by simpa using he₀_2, by simpa using he₀_ne0⟩
  let b : ℕ := levels.max' ⟨1, h1_levels⟩
  have hb_mem : b ∈ levels := Finset.max'_mem levels ⟨1, h1_levels⟩
  have hb_pos : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).1
  have hb_le_a : b ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
  obtain ⟨z, hz_S₂, hzb_zero, hzb1_ne⟩ := (Finset.mem_filter.mp hb_mem).2
  have hzb1_eq_e₀ : 2 ^ (b - 1) • z = e₀ := by
    have h2 : 2 • (2 ^ (b - 1) • z) = 0 := by
      rw [← mul_nsmul, ← pow_succ]
      have : b - 1 + 1 = b := by omega
      rwa [this]
    rcases htwo_eq _ h2 with h0 | he
    · exact False.elim (hzb1_ne h0)
    · exact he
  -- Every `x ∈ S₂` satisfies `2 ^ b • x = 0` by maximality of `b`.
  have hS₂_kill_b : ∀ x ∈ S₂, 2 ^ b • x = 0 := by
    intro x hx
    have hxa : 2 ^ a • x = 0 := (Finset.mem_filter.mp hx).2
    -- Prove by downward check on smallest `k ≤ a` killing `x`.
    have hex : ∃ k : ℕ, k ≤ a ∧ 2 ^ k • x = 0 := ⟨a, le_rfl, hxa⟩
    let k₀ := Nat.find hex
    have hk₀_le : k₀ ≤ a := (Nat.find_spec hex).1
    have hk₀_zero : 2 ^ k₀ • x = 0 := (Nat.find_spec hex).2
    by_cases hk₀0 : k₀ = 0
    · rw [hk₀0] at hk₀_zero
      have hx0 : x = 0 := by simpa using hk₀_zero
      simp [hx0]
    · have hk₀_pos : 1 ≤ k₀ := by omega
      have hnot_prev : 2 ^ (k₀ - 1) • x ≠ 0 := by
        intro hprev
        have hlt : k₀ - 1 < k₀ := by omega
        exact Nat.find_min hex hlt ⟨by omega, hprev⟩
      have hk₀_in : k₀ ∈ levels := by
        simp only [levels, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk₀_pos, hk₀_le⟩, x, hx, hk₀_zero, hnot_prev⟩
      have hk₀_le_b : k₀ ≤ b := Finset.le_max' levels k₀ hk₀_in
      have hpow : 2 ^ b = 2 ^ k₀ * 2 ^ (b - k₀) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, mul_nsmul, hk₀_zero, smul_zero]
  -- Every `x ∈ S₂` is a multiple of `z` (`∃ c < 2^b, x = c • z`).
  have hS₂_gen : ∀ (k : ℕ), k ≤ b → ∀ x ∈ S₂, 2 ^ k • x = 0 → ∃ c : ℕ, x = c • z := by
    intro k
    induction k with
    | zero =>
      intro _ x _ hx0
      exact ⟨0, by simpa using hx0⟩
    | succ k ih =>
      intro hkb x hx hxk1
      have h2x_S₂ : 2 • x ∈ S₂ := by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← mul_nsmul, mul_comm, mul_nsmul, hx, smul_zero]
      have h2x_k : 2 ^ k • (2 • x) = 0 := by
        rw [← mul_nsmul, ← pow_succ']
        exact hxk1
      obtain ⟨c, hc⟩ := ih (by omega) (2 • x) h2x_S₂ h2x_k
      have hceven : 2 ∣ c := by
        by_contra hnot2
        have hcodd : Odd c := by
          rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
          exact hnot2
        obtain ⟨d, rfl⟩ := hcodd
        have hmul : 2 ^ (b - 1) • (2 • x) = 2 ^ (b - 1) • ((2 * d + 1) • z) := by rw [hc]
        have hlhs : 2 ^ (b - 1) • (2 • x) = 0 := by
          rw [← mul_nsmul, ← pow_succ', show b - 1 + 1 = b by omega]
          exact hS₂_kill_b x hx
        have hrhs : 2 ^ (b - 1) • ((2 * d + 1) • z) = e₀ := by
          rw [← mul_nsmul]
          have hexp : (2 * d + 1) * 2 ^ (b - 1) = 2 ^ b * d + 2 ^ (b - 1) := by
            have hb_pow : 2 ^ b = 2 ^ (b - 1) * 2 := by
              rw [← pow_succ, show b - 1 + 1 = b by omega]
            rw [hb_pow]
            ring
          rw [hexp, add_nsmul, mul_nsmul, hzb_zero, smul_zero, zero_add, hzb1_eq_e₀]
        rw [hlhs, hrhs] at hmul
        exact he₀_ne0 hmul.symm
      obtain ⟨d, rfl⟩ := hceven
      have hdiff2 : 2 • (x - d • z) = 0 := by
        rw [smul_sub, hc, mul_comm, mul_nsmul, sub_self]
      rcases htwo_eq (x - d • z) hdiff2 with h0 | he
      · exact ⟨d, sub_eq_zero.mp h0⟩
      · refine ⟨d + 2 ^ (b - 1), ?_⟩
        rw [add_nsmul, hzb1_eq_e₀]
        exact eq_add_of_sub_eq' he
  -- Injectivity of `t < 2 ^ b ↦ t • z`.
  have hz_inj_lt : ∀ t < 2 ^ b, t • z = 0 → t = 0 := by
    intro t ht htz
    by_contra ht0
    obtain ⟨r, u, hOddu, rfl⟩ := nat_eq_two_pow_mul_odd t (by omega)
    have hr_lt_b : r < b := by
      by_contra hge
      have h1 : 2 ^ b ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have hu_pos : 1 ≤ u := hOddu.pos
      have h2 : 2 ^ r ≤ 2 ^ r * u := Nat.le_mul_of_pos_right _ hu_pos
      omega
    have hmul : 2 ^ (b - 1 - r) • ((2 ^ r * u) • z) = 0 := by rw [htz, smul_zero]
    have hexp : 2 ^ r * u * 2 ^ (b - 1 - r) = 2 ^ (b - 1) * u := by
      have hpow : 2 ^ r * 2 ^ (b - 1 - r) = 2 ^ (b - 1) := by
        rw [← pow_add, show r + (b - 1 - r) = b - 1 by omega]
      calc 2 ^ r * u * 2 ^ (b - 1 - r) = (2 ^ r * 2 ^ (b - 1 - r)) * u := by ring
        _ = 2 ^ (b - 1) * u := by rw [hpow]
    rw [← mul_nsmul, hexp, mul_nsmul, hzb1_eq_e₀] at hmul
    exact he₀_ne0 (eq_zero_of_two_pow_nsmul_and_odd_nsmul hOddu 1 (by simpa using he₀_2) hmul)
  have : NeZero (2 ^ b) := ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by omega))⟩
  have hz_a : 2 ^ a • z = 0 := (Finset.mem_filter.mp hz_S₂).2
  have hval_S₂ : ∀ t : ZMod (2 ^ b), t.val • z ∈ S₂ := by
    intro t
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mul_nsmul, mul_comm, mul_nsmul, hz_a, smul_zero]
  have hbij_z : Function.Bijective (fun t : ZMod (2 ^ b) => (⟨t.val • z, hval_S₂ t⟩ : {x // x ∈ S₂})) := by
    constructor
    · intro t₁ t₂ heq
      have hsub : t₁.val • z = t₂.val • z := Subtype.mk.inj heq
      have hveq : t₁.val = t₂.val := by
        rcases le_total t₂.val t₁.val with hle | hle
        · have hdiff : (t₁.val - t₂.val) • z = 0 := by
            apply add_right_cancel (b := t₂.val • z)
            rw [← add_nsmul, Nat.sub_add_cancel hle, hsub, zero_add]
          have hlt : t₁.val - t₂.val < 2 ^ b := by
            have := ZMod.val_lt t₁
            omega
          have hz0 := hz_inj_lt _ hlt hdiff
          omega
        · have hdiff : (t₂.val - t₁.val) • z = 0 := by
            apply add_right_cancel (b := t₁.val • z)
            rw [← add_nsmul, Nat.sub_add_cancel hle, hsub, zero_add]
          have hlt : t₂.val - t₁.val < 2 ^ b := by
            have := ZMod.val_lt t₂
            omega
          have hz0 := hz_inj_lt _ hlt hdiff
          omega
      exact ZMod.val_injective (2 ^ b) hveq
    · rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := hS₂_gen b le_rfl x hx (hS₂_kill_b x hx)
      refine ⟨(c : ZMod (2 ^ b)), Subtype.ext ?_⟩
      dsimp
      rw [ZMod.val_natCast]
      have hdiv : c = 2 ^ b * (c / 2 ^ b) + c % 2 ^ b := (Nat.div_add_mod c (2 ^ b)).symm
      conv_rhs => rw [hdiv, add_nsmul, mul_nsmul, hzb_zero, smul_zero, zero_add]
  -- Also `x ∈ S₂ ↦ M • x ∈ S₂` is bijective on `S₂`, splitting `H = S₂ ⊕ K`.
  have hM_into_S₂ : ∀ h : H, M • h ∈ S₂ := by
    intro h
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mul_nsmul, mul_comm, ← hcardH]
    exact card_nsmul_eq_zero_of_addCommGroup h
  have hM_bij_S₂ : Function.Bijective
      (fun x : {x // x ∈ S₂} => (⟨M • x.1, hM_into_S₂ x.1⟩ : {x // x ∈ S₂})) := by
    refine Finite.injective_iff_bijective.mp fun x₁ x₂ heq => Subtype.ext ?_
    have hdiff : M • (x₁.1 - x₂.1) = 0 := by
      rw [smul_sub, Subtype.mk.inj heq, sub_self]
    have h2b : 2 ^ b • (x₁.1 - x₂.1) = 0 := by
      rw [smul_sub, hS₂_kill_b x₁.1 x₁.2, hS₂_kill_b x₂.1 x₂.2, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_two_pow_nsmul_and_odd_nsmul hOddM b h2b hdiff)
  let eZ : ZMod (2 ^ b) ≃ {x // x ∈ S₂} := Equiv.ofBijective _ hbij_z
  let eM : {x // x ∈ S₂} ≃ {x // x ∈ S₂} := Equiv.ofBijective _ hM_bij_S₂
  -- Define `Π : H →+ ZMod (2 ^ b)` by `h ↦ eZ.symm (eM.symm ⟨M • h, _⟩)`.
  have heZ_add : ∀ t₁ t₂ : ZMod (2 ^ b), (eZ (t₁ + t₂)).1 = (eZ t₁).1 + (eZ t₂).1 := by
    intro t₁ t₂
    change (t₁ + t₂).val • z = t₁.val • z + t₂.val • z
    rw [← add_nsmul, ZMod.val_add]
    have hdiv : t₁.val + t₂.val = 2 ^ b * ((t₁.val + t₂.val) / 2 ^ b) + (t₁.val + t₂.val) % 2 ^ b :=
      (Nat.div_add_mod (t₁.val + t₂.val) (2 ^ b)).symm
    conv_rhs => rw [hdiv, add_nsmul, mul_nsmul, hzb_zero, smul_zero, zero_add]
  have heZ_zero : eZ 0 = ⟨0, by simp [S₂]⟩ := by
    ext
    change (0 : ZMod (2 ^ b)).val • z = 0
    simp
  let proj2 : H →+ ZMod (2 ^ b) :=
    { toFun := fun h => eZ.symm (eM.symm ⟨M • h, hM_into_S₂ h⟩)
      map_zero' := by
        apply eZ.injective
        rw [Equiv.apply_symm_apply, heZ_zero]
        apply eM.injective
        rw [Equiv.apply_symm_apply]
        ext
        rfl
      map_add' := fun h₁ h₂ => by
        apply eZ.injective
        rw [Equiv.apply_symm_apply]
        apply eM.injective
        rw [Equiv.apply_symm_apply]
        ext
        change M • (h₁ + h₂) = M • (eZ (eZ.symm (eM.symm ⟨M • h₁, hM_into_S₂ h₁⟩) +
          eZ.symm (eM.symm ⟨M • h₂, hM_into_S₂ h₂⟩))).1
        rw [heZ_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have h1 : M • (eM.symm ⟨M • h₁, hM_into_S₂ h₁⟩).1 = M • h₁ :=
          congrArg Subtype.val (Equiv.apply_symm_apply eM ⟨M • h₁, hM_into_S₂ h₁⟩)
        have h2 : M • (eM.symm ⟨M • h₂, hM_into_S₂ h₂⟩).1 = M • h₂ :=
          congrArg Subtype.val (Equiv.apply_symm_apply eM ⟨M • h₂, hM_into_S₂ h₂⟩)
        rw [smul_add, smul_add, h1, h2] }
  have hproj2_S₂ : ∀ t : ZMod (2 ^ b), proj2 (eZ t).1 = t := by
    intro t
    change eZ.symm (eM.symm ⟨M • (eZ t).1, hM_into_S₂ (eZ t).1⟩) = t
    have hm : (⟨M • (eZ t).1, hM_into_S₂ (eZ t).1⟩ : {x // x ∈ S₂}) = eM (eZ t) := rfl
    rw [hm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hproj2_eq_zero_iff : ∀ h : H, proj2 h = 0 ↔ h ∈ K := by
    intro h
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h0
      have h1 : eM (eZ (proj2 h)) = eM (eZ 0) := by rw [h0]
      have h2 : (eM (eZ (proj2 h))).1 = M • h := by
        change (eM (eZ (eZ.symm (eM.symm ⟨M • h, hM_into_S₂ h⟩)))).1 = M • h
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have h3 : (eM (eZ 0)).1 = 0 := by
        rw [heZ_zero]
        change M • (0 : H) = 0
        simp
      rw [← h2, h1, h3]
    · intro hMh
      change eZ.symm (eM.symm ⟨M • h, hM_into_S₂ h⟩) = 0
      apply eZ.injective
      rw [Equiv.apply_symm_apply, heZ_zero]
      apply eM.injective
      rw [Equiv.apply_symm_apply]
      ext
      change M • h = M • (0 : H)
      rw [hMh, smul_zero]
  have hfiber_card : ∀ t : ZMod (2 ^ b),
      (Finset.univ.filter fun h : H => proj2 h = t).card = K.card := by
    intro t
    symm
    refine Finset.card_bij (fun y _ => (eZ t).1 + y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, hproj2_S₂ t, (hproj2_eq_zero_iff y).mpr hy, add_zero]
    · intro y₁ _ y₂ _ heq
      exact add_left_cancel heq
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      refine ⟨h - (eZ t).1, ?_, by abel⟩
      rw [← hproj2_eq_zero_iff, map_sub, hh, hproj2_S₂ t, sub_self]
  have htot_card : Fintype.card H = 2 ^ b * K.card := by
    have hpart : (Finset.univ : Finset H).card =
        ∑ t : ZMod (2 ^ b), (Finset.univ.filter fun h : H => proj2 h = t).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := fun h : H => proj2 h) (s := (Finset.univ : Finset H))
        (t := (Finset.univ : Finset (ZMod (2 ^ b))))
        (fun h _ => Finset.mem_univ (proj2 h)))
    rw [Finset.card_univ] at hpart
    rw [hpart]
    simp_rw [hfiber_card, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  exact ⟨b, K.card, proj2, hb_pos, hOddK, htot_card, hfiber_card⟩

end TruthMines.Core.GroupTheory.FiniteAbelianTwoTorsion
