/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.Perm.Basic
import TruthMines.Core.Probability.ProbabilisticPolynomials

/-!
# Swap-Coupled Finite-Permutation Bucket Concentration

Proves the measure-free finite-average Azuma–Hoeffding concentration inequality on
`Equiv.Perm (Fin g)` (`exists_perm_bucket_pair_cost_le`), used in `CliqueCompression.lean` to show
that for `g = k * b` (`k ≥ 2`, `b ≥ C_b * Nat.clog 2 k`) and any nonnegative symmetric cost matrix
`κ : Fin g → Fin g → ℝ` bounded by `H` with off-diagonal mean `≤ (ρ - δ) * H`, there exists a
permutation `π : Equiv.Perm (Fin g)` whose `k` balanced `b`-element buckets satisfy
`∑_{u, v : Fin b} κ (π (s*b + u)) (π (t*b + v)) ≤ ρ * b^2 * H` simultaneously for every pair of
distinct buckets `s ≠ t : Fin k`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FrobeniusJordanCrossingWires

open scoped BigOperators

/-! ## Range-Shifted One-Step Finite Hoeffding Lemma -/

private lemma hoeffding_one_range {A : Type} [Fintype A] [Nonempty A]
    (f : A → ℝ) (w : ℝ) (_hw : 0 ≤ w)
    (hrange : ∀ a₁ a₂ : A, f a₁ - f a₂ ≤ w) (t : ℝ) :
    (∑ a : A, Real.exp (t * f a)) / (Fintype.card A : ℝ) ≤
      Real.exp (t * ((∑ a : A, f a) / (Fintype.card A : ℝ)) + t ^ 2 * w ^ 2 / 8) := by
  have hne : (Finset.univ : Finset A).Nonempty := Finset.univ_nonempty
  rcases Finset.exists_min_image Finset.univ f hne with ⟨a₀, _, ha₀⟩
  let g : A → ℝ := fun a => f a - f a₀
  have hg : ∀ a : A, 0 ≤ g a ∧ g a ≤ w := by
    intro a
    refine ⟨sub_nonneg.mpr (ha₀ a (Finset.mem_univ a)), ?_⟩
    exact hrange a a₀
  have h1 := TruthMines.Core.ProbabilisticPolynomials.hoeffding_one g w hg t
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard_ne : (Fintype.card A : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum_f : (∑ a : A, f a) / (Fintype.card A : ℝ) =
      (∑ a : A, g a) / (Fintype.card A : ℝ) + f a₀ := by
    have : ∑ a : A, f a = (∑ a : A, g a) + (Fintype.card A : ℝ) * f a₀ := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [this, add_div, mul_div_cancel_left₀ _ hcard_ne]
  have hexp_f : ∑ a : A, Real.exp (t * f a) =
      Real.exp (t * f a₀) * ∑ a : A, Real.exp (t * g a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Real.exp_add]
    congr 1
    dsimp [g]; ring
  rw [hexp_f, hsum_f]
  have hdiv : (Real.exp (t * f a₀) * ∑ a : A, Real.exp (t * g a)) / (Fintype.card A : ℝ) ≤
      (Real.exp (t * f a₀) *
        ((Fintype.card A : ℝ) *
          Real.exp (t * ((∑ a : A, g a) / (Fintype.card A : ℝ)) + t ^ 2 * w ^ 2 / 8))) /
        (Fintype.card A : ℝ) := by
    gcongr
  refine hdiv.trans (le_of_eq ?_)
  have hcancel :
      (Real.exp (t * f a₀) *
        ((Fintype.card A : ℝ) *
          Real.exp (t * ((∑ a : A, g a) / (Fintype.card A : ℝ)) + t ^ 2 * w ^ 2 / 8))) /
        (Fintype.card A : ℝ) =
      Real.exp (t * f a₀) *
        Real.exp (t * ((∑ a : A, g a) / (Fintype.card A : ℝ)) + t ^ 2 * w ^ 2 / 8) := by
    field_simp
  rw [hcancel, ← Real.exp_add]
  congr 1
  ring

/-! ## `2b`-Prefix Exposure Martingale on `Equiv.Perm (Fin g)` -/

/-- Canonical bucket-pair observable on the first `2 * b` positions of `π : Equiv.Perm (Fin g)`. -/
private def firstTwoBucketCost {g b : ℕ} (hb : 2 * b ≤ g)
    (κ : Fin g → Fin g → ℝ) (π : Equiv.Perm (Fin g)) : ℝ :=
  ∑ u : Fin b, ∑ v : Fin b,
    κ (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩)

/-- Swapping `r₁` and `r₂` on the output of `π` changes `firstTwoBucketCost` by at most `2 * b * H`. -/
private lemma firstTwoBucketCost_swap_sub_le {g b : ℕ} (hb : 2 * b ≤ g)
    {κ : Fin g → Fin g → ℝ} {H : ℝ} (hH0 : 0 ≤ H)
    (hκ0 : ∀ x y, 0 ≤ κ x y) (hκH : ∀ x y, κ x y ≤ H)
    (r₁ r₂ : Fin g) (π : Equiv.Perm (Fin g)) :
    firstTwoBucketCost hb κ π -
      firstTwoBucketCost hb κ (π.trans (Equiv.swap r₁ r₂)) ≤
      2 * (b : ℝ) * H := by
  dsimp [firstTwoBucketCost]
  rw [← Finset.sum_sub_distrib]
  -- Define row indicator hit0 u : π u ∈ ({r₁, r₂} : Finset (Fin g))
  -- and col indicator hit1 v : π (b + v) ∈ ({r₁, r₂} : Finset (Fin g))
  let S : Finset (Fin g) := {r₁, r₂}
  have hS_card : S.card ≤ 2 := Finset.card_le_two
  let U_hit := (Finset.univ : Finset (Fin b)).filter (fun u => π ⟨u.1, by omega⟩ ∈ S)
  let V_hit := (Finset.univ : Finset (Fin b)).filter (fun v => π ⟨b + v.1, by omega⟩ ∈ S)
  -- Notice U_hit and V_hit map injectively into S via disjoint domain slices < b and [b, 2b)!
  have hUV_card : U_hit.card + V_hit.card ≤ 2 := by
    let embU : Fin b → Fin g := fun u => π ⟨u.1, by omega⟩
    let embV : Fin b → Fin g := fun v => π ⟨b + v.1, by omega⟩
    have hinjU : Set.InjOn embU U_hit := by
      intro u₁ _ u₂ _ hEq
      exact Fin.ext (Fin.mk.inj (π.injective hEq))
    have hinjV : Set.InjOn embV V_hit := by
      intro v₁ _ v₂ _ hEq
      have := Fin.mk.inj (π.injective hEq)
      exact Fin.ext (by omega)
    have hdisj : Disjoint (U_hit.image embU) (V_hit.image embV) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      rcases Finset.mem_image.mp hxU with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hxV with ⟨v, _, hEq⟩
      have := Fin.mk.inj (π.injective hEq)
      omega
    have hsub : (U_hit.image embU) ∪ (V_hit.image embV) ⊆ S := by
      refine Finset.union_subset ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.mp hv).2
    have hc1 : U_hit.card = (U_hit.image embU).card := (Finset.card_image_of_injOn hinjU).symm
    have hc2 : V_hit.card = (V_hit.image embV).card := (Finset.card_image_of_injOn hinjV).symm
    rw [hc1, hc2, ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans hS_card
  -- Bound each (u, v) difference by H if u ∈ U_hit ∨ v ∈ V_hit, else 0!
  have hterm_le : ∀ (u v : Fin b),
      κ (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩) -
        κ ((π.trans (Equiv.swap r₁ r₂)) ⟨u.1, by omega⟩)
          ((π.trans (Equiv.swap r₁ r₂)) ⟨b + v.1, by omega⟩) ≤
        (if u ∈ U_hit then H else 0) + (if v ∈ V_hit then H else 0) := by
    intro u v
    by_cases hu : u ∈ U_hit
    · simp only [hu, ↓reduceIte]
      have h1 := hκH (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩)
      have h2 := hκ0 ((π.trans (Equiv.swap r₁ r₂)) ⟨u.1, by omega⟩)
        ((π.trans (Equiv.swap r₁ r₂)) ⟨b + v.1, by omega⟩)
      have h3 : 0 ≤ (if v ∈ V_hit then H else 0) := by split_ifs <;> linarith
      linarith
    · by_cases hv : v ∈ V_hit
      · simp only [hu, hv, ↓reduceIte, zero_add]
        have h1 := hκH (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩)
        have h2 := hκ0 ((π.trans (Equiv.swap r₁ r₂)) ⟨u.1, by omega⟩)
          ((π.trans (Equiv.swap r₁ r₂)) ⟨b + v.1, by omega⟩)
        linarith
      · simp only [hu, hv, ↓reduceIte, add_zero]
        have huS : π ⟨u.1, by omega⟩ ∉ S := fun h =>
          hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        have hvS : π ⟨b + v.1, by omega⟩ ∉ S := fun h =>
          hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        have hsu : Equiv.swap r₁ r₂ (π ⟨u.1, by omega⟩) = π ⟨u.1, by omega⟩ := by
          apply Equiv.swap_apply_of_ne_of_ne
          · exact fun h => huS (by simp [S, h])
          · exact fun h => huS (by simp [S, h])
        have hsv : Equiv.swap r₁ r₂ (π ⟨b + v.1, by omega⟩) = π ⟨b + v.1, by omega⟩ := by
          apply Equiv.swap_apply_of_ne_of_ne
          · exact fun h => hvS (by simp [S, h])
          · exact fun h => hvS (by simp [S, h])
        dsimp [Equiv.trans_apply]
        rw [hsu, hsv, sub_self]
  calc
    (∑ u : Fin b, (∑ v : Fin b, κ (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩) -
        ∑ v : Fin b, κ ((π.trans (Equiv.swap r₁ r₂)) ⟨u.1, by omega⟩)
          ((π.trans (Equiv.swap r₁ r₂)) ⟨b + v.1, by omega⟩)))
        = ∑ u : Fin b, ∑ v : Fin b,
            (κ (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩) -
              κ ((π.trans (Equiv.swap r₁ r₂)) ⟨u.1, by omega⟩)
                ((π.trans (Equiv.swap r₁ r₂)) ⟨b + v.1, by omega⟩)) := by
          refine Finset.sum_congr rfl fun u _ => (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ u : Fin b, ∑ v : Fin b,
          ((if u ∈ U_hit then H else 0) + (if v ∈ V_hit then H else 0)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm_le u v
    _ = ((U_hit.card + V_hit.card : ℕ) : ℝ) * (b : ℝ) * H := by
          have hsU : (∑ u : Fin b, ∑ _v : Fin b, (if u ∈ U_hit then H else 0)) =
              (U_hit.card : ℝ) * (b : ℝ) * H := by
            have h1 : ∀ u : Fin b, (∑ _v : Fin b, (if u ∈ U_hit then H else 0)) =
                if u ∈ U_hit then (b : ℝ) * H else 0 := by
              intro u
              by_cases hu : u ∈ U_hit <;> simp [hu]
            simp_rw [h1, ← Finset.sum_filter]
            have hf : Finset.univ.filter (fun u => u ∈ U_hit) = U_hit := by ext u; simp
            rw [hf, Finset.sum_const, nsmul_eq_mul]
            ring
          have hsV : (∑ _u : Fin b, ∑ v : Fin b, (if v ∈ V_hit then H else 0)) =
              (V_hit.card : ℝ) * (b : ℝ) * H := by
            have h1 : (∑ v : Fin b, (if v ∈ V_hit then H else 0)) = (V_hit.card : ℝ) * H := by
              rw [← Finset.sum_filter]
              have hf : Finset.univ.filter (fun v => v ∈ V_hit) = V_hit := by ext v; simp
              rw [hf, Finset.sum_const, nsmul_eq_mul]
            simp_rw [h1]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          simp_rw [Finset.sum_add_distrib]
          rw [hsU, hsV]
          push_cast; ring
    _ ≤ 2 * (b : ℝ) * H := by
          have hle2 : ((U_hit.card + V_hit.card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hUV_card
          have hbH : 0 ≤ (b : ℝ) * H := mul_nonneg (Nat.cast_nonneg b) hH0
          nlinarith

/-- Injective prefixes assigning values in `Fin g` to the first `m` positions `0, …, m - 1`. -/
private abbrev PermPrefix (g m : ℕ) : Type :=
  Fin m ↪ Fin g

/-- Set of permutations `π : Equiv.Perm (Fin g)` extending `σ : PermPrefix g m` (`m ≤ g`). -/
private def prefixCompletions {g m : ℕ} (hm : m ≤ g) (σ : PermPrefix g m) :
    Finset (Equiv.Perm (Fin g)) :=
  Finset.univ.filter (fun π => ∀ i : Fin m, π ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = σ i)

/-- Remaining unused values `{r : Fin g // ∀ i : Fin m, σ i ≠ r}` for `σ : PermPrefix g m`. -/
private def unusedValues {g m : ℕ} (σ : PermPrefix g m) : Finset (Fin g) :=
  Finset.univ.filter (fun r => ∀ i : Fin m, σ i ≠ r)

private lemma unusedValues_card {g m : ℕ} (_hm : m ≤ g) (σ : PermPrefix g m) :
    (unusedValues σ).card = g - m := by
  have hEq : unusedValues σ = Finset.univ \ (Finset.univ.image σ) := by
    ext r
    simp only [unusedValues, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image, not_exists]
  rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]

/-- Extend `σ : PermPrefix g m` by placing `r ∈ unusedValues σ` at index `m`. -/
private def extendPrefix {g m : ℕ} (σ : PermPrefix g m) (r : Fin g)
    (hr : ∀ i : Fin m, σ i ≠ r) : PermPrefix g (m + 1) where
  toFun j :=
    if h : j.1 < m then σ ⟨j.1, h⟩ else r
  inj' j₁ j₂ hEq := by
    dsimp at hEq
    by_cases h₁ : j₁.1 < m <;> by_cases h₂ : j₂.1 < m
    · rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)] at hEq
      exact Fin.ext (Fin.mk.inj (σ.injective hEq))
    · rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_right_of_eq_false (eq_false h₂)] at hEq
      exact False.elim (hr ⟨j₁.1, h₁⟩ hEq)
    · rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_left_of_eq_true (eq_true h₂)] at hEq
      exact False.elim (hr ⟨j₂.1, h₂⟩ hEq.symm)
    · exact Fin.ext (by omega)

private lemma extendPrefix_apply {g m : ℕ} (σ : PermPrefix g m) (r : Fin g)
    (hr : ∀ i : Fin m, σ i ≠ r) (j : Fin (m + 1)) :
    extendPrefix σ r hr j = if h : j.1 < m then σ ⟨j.1, h⟩ else r := rfl

/-- Post-composing by `Equiv.swap r₁ r₂` maps `prefixCompletions (extendPrefix σ r₁)` bijectively
onto `prefixCompletions (extendPrefix σ r₂)` whenever `r₁, r₂ ∈ unusedValues σ`. -/
private def swapCompletionsEquiv {g m : ℕ} (hm1 : m + 1 ≤ g) (σ : PermPrefix g m)
    (r₁ r₂ : Fin g) (hr₁ : ∀ i : Fin m, σ i ≠ r₁) (hr₂ : ∀ i : Fin m, σ i ≠ r₂) :
    {π : Equiv.Perm (Fin g) // π ∈ prefixCompletions hm1 (extendPrefix σ r₁ hr₁)} ≃
      {π : Equiv.Perm (Fin g) // π ∈ prefixCompletions hm1 (extendPrefix σ r₂ hr₂)} where
  toFun π :=
    ⟨π.1.trans (Equiv.swap r₁ r₂), by
      have hπ := (Finset.mem_filter.mp π.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      dsimp [Equiv.trans_apply]
      rw [extendPrefix_apply]
      have hj1 := hπ j
      rw [extendPrefix_apply] at hj1
      by_cases hj : j.1 < m
      · rw [dite_eq_left_of_eq_true (eq_true hj)] at hj1 ⊢
        rw [hj1]
        exact Equiv.swap_apply_of_ne_of_ne (hr₁ ⟨j.1, hj⟩) (hr₂ ⟨j.1, hj⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hj)] at hj1 ⊢
        rw [hj1, Equiv.swap_apply_left]⟩
  invFun π :=
    ⟨π.1.trans (Equiv.swap r₁ r₂), by
      have hπ := (Finset.mem_filter.mp π.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      dsimp [Equiv.trans_apply]
      rw [extendPrefix_apply]
      have hj1 := hπ j
      rw [extendPrefix_apply] at hj1
      by_cases hj : j.1 < m
      · rw [dite_eq_left_of_eq_true (eq_true hj)] at hj1 ⊢
        rw [hj1]
        exact Equiv.swap_apply_of_ne_of_ne (hr₁ ⟨j.1, hj⟩) (hr₂ ⟨j.1, hj⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hj)] at hj1 ⊢
        rw [hj1, Equiv.swap_apply_right]⟩
  left_inv π := by
    apply Subtype.ext
    ext x
    simp [Equiv.trans_apply]
  right_inv π := by
    apply Subtype.ext
    ext x
    simp [Equiv.trans_apply]

private lemma prefixCompletions_nonempty {g m : ℕ} (hm : m ≤ g) :
    ∀ σ : PermPrefix g m, (prefixCompletions hm σ).Nonempty := by
  -- Induction down from m = 0 up to m? No: downward from σ by constructing one completion,
  -- OR upward induction on d = g - m? Wait: upward induction on m from m = 0!
  induction m with
  | zero =>
    intro σ
    refine ⟨Equiv.refl (Fin g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Fin.elim0 i⟩⟩
  | succ m' ih =>
    intro σ
    -- Restrict σ to σ₀ : PermPrefix g m', pick π₀ ∈ prefixCompletions σ₀, and swap π₀ m' with σ m'!
    let σ₀ : PermPrefix g m' :=
      ⟨fun i => σ ⟨i.1, Nat.lt_succ_of_lt i.2⟩,
       fun i₁ i₂ h => Fin.ext (Fin.mk.inj (σ.injective h))⟩
    rcases ih (Nat.le_of_succ_le hm) σ₀ with ⟨π₀, hπ₀⟩
    have h₀ := (Finset.mem_filter.mp hπ₀).2
    let target := σ ⟨m', Nat.lt_succ_self m'⟩
    let cur := π₀ ⟨m', hm⟩
    let π₁ := π₀.trans (Equiv.swap cur target)
    refine ⟨π₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
    by_cases hj : j.1 < m'
    · have hj₀ := h₀ ⟨j.1, hj⟩
      have hne_cur : π₀ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ≠ cur := by
        intro hEq
        have := Fin.mk.inj (π₀.injective hEq)
        omega
      have hne_tar : π₀ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ≠ target := by
        rw [hj₀]
        intro hEq
        have := Fin.mk.inj (σ.injective hEq)
        omega
      dsimp [π₁, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hne_cur hne_tar, hj₀]
      change σ ⟨j.1, Nat.lt_succ_of_lt hj⟩ = σ j
      congr 1
    · have hjeq : j = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext (by change j.1 = m'; have := j.2; omega)
      subst hjeq
      dsimp [π₁, Equiv.trans_apply, cur, target]
      exact Equiv.swap_apply_left _ _

private lemma prefixCompletions_partition_sum {g m : ℕ} (hm1 : m + 1 ≤ g)
    (σ : PermPrefix g m) (F : Equiv.Perm (Fin g) → ℝ) :
    (∑ π ∈ prefixCompletions (Nat.le_of_succ_le hm1) σ, F π) =
      ∑ r : {r : Fin g // r ∈ unusedValues σ},
        ∑ π ∈ prefixCompletions hm1
          (extendPrefix σ r.1 (Finset.mem_filter.mp r.2).2), F π := by
  let hm := Nat.le_of_succ_le hm1

  -- Cleaner: sum over subtype {r // r ∈ unusedValues σ} directly via Finset.sum_fiberwise_of_maps_to!
  have hmaps : ∀ π ∈ prefixCompletions hm σ, π ⟨m, hm1⟩ ∈ unusedValues σ := by
    intro π hπ
    have h := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hEq => ?_⟩
    have hi : π ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = π ⟨m, hm1⟩ := (h i).trans hEq
    have := Fin.mk.inj (π.injective hi)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  rw [← Finset.sum_coe_sort (unusedValues σ)]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  ext π
  simp only [Finset.mem_filter, prefixCompletions, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hprev, hlast⟩ j
    rw [extendPrefix_apply]
    by_cases hj : j.1 < m
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      exact hprev ⟨j.1, hj⟩
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      have hjeq : (⟨j.1, lt_of_lt_of_le j.2 hm1⟩ : Fin g) = ⟨m, hm1⟩ :=
        Fin.ext (by change j.1 = m; have := j.2; omega)
      rw [hjeq, hlast]
  · intro hall
    refine ⟨fun i => ?_, ?_⟩
    · have hi := hall ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      rw [extendPrefix_apply] at hi
      rwa [dite_eq_left_of_eq_true (eq_true i.2)] at hi
    · have hm_eq := hall ⟨m, Nat.lt_succ_self m⟩
      rw [extendPrefix_apply] at hm_eq
      rwa [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl m))] at hm_eq

/-- Inductive `d`-step exponential moment bound over `prefixCompletions` when `m + d = 2 * b`. -/
private lemma mgf_prefixCompletions_le {g b : ℕ} (_hb1 : 1 ≤ b) (hb : 2 * b ≤ g)
    {κ : Fin g → Fin g → ℝ} {H : ℝ} (hH0 : 0 ≤ H)
    (hκ0 : ∀ x y, 0 ≤ κ x y) (hκH : ∀ x y, κ x y ≤ H)
    {t : ℝ} (_ht : 0 ≤ t) :
    ∀ (d m : ℕ), m + d = 2 * b → ∀ (hm : m ≤ g) (σ : PermPrefix g m),
      (∑ π ∈ prefixCompletions hm σ, Real.exp (t * firstTwoBucketCost hb κ π)) /
          ((prefixCompletions hm σ).card : ℝ) ≤
        Real.exp (t * ((∑ π ∈ prefixCompletions hm σ, firstTwoBucketCost hb κ π) /
            ((prefixCompletions hm σ).card : ℝ)) +
          (d : ℝ) * (t ^ 2 * (2 * (b : ℝ) * H) ^ 2 / 8)) := by
  intro d
  induction d with
  | zero =>
      intro m hdm hm σ
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hC_ne : (prefixCompletions hm σ).Nonempty := prefixCompletions_nonempty hm σ
      have hC_pos : (0 : ℝ) < ((prefixCompletions hm σ).card : ℝ) := by
        exact_mod_cast hC_ne.card_pos
      have hC_ne0 : ((prefixCompletions hm σ).card : ℝ) ≠ 0 := ne_of_gt hC_pos
      let val₀ : ℝ :=
        ∑ u : Fin b, ∑ v : Fin b,
          κ (σ ⟨u.1, by omega⟩) (σ ⟨b + v.1, by omega⟩)
      have hZ_const : ∀ π ∈ prefixCompletions hm σ, firstTwoBucketCost hb κ π = val₀ := by
        intro π hπ
        have h := (Finset.mem_filter.mp hπ).2
        dsimp [firstTwoBucketCost, val₀]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [h ⟨u.1, by omega⟩, h ⟨b + v.1, by omega⟩]
      have hsumZ :
          (∑ π ∈ prefixCompletions hm σ, firstTwoBucketCost hb κ π) /
              ((prefixCompletions hm σ).card : ℝ) = val₀ := by
        rw [Finset.sum_congr rfl hZ_const, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hC_ne0]
      have hsumExp :
          (∑ π ∈ prefixCompletions hm σ, Real.exp (t * firstTwoBucketCost hb κ π)) /
              ((prefixCompletions hm σ).card : ℝ) = Real.exp (t * val₀) := by
        have hc : ∀ π ∈ prefixCompletions hm σ,
            Real.exp (t * firstTwoBucketCost hb κ π) = Real.exp (t * val₀) :=
          fun π hπ => by rw [hZ_const π hπ]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hC_ne0]
      rw [hsumZ, hsumExp]
  | succ d' ih =>
      intro m hdm hm σ
      have hdm' : (m + 1) + d' = 2 * b := by omega
      have hm1 : m + 1 ≤ g := by omega
      have hw0 : 0 ≤ 2 * (b : ℝ) * H := by positivity
      let U := {r : Fin g // r ∈ unusedValues σ}
      have hU_card : Fintype.card U = g - m := by
        rw [Fintype.card_coe, unusedValues_card hm σ]
      have hU_pos : 0 < Fintype.card U := by rw [hU_card]; omega
      have _hU_ne : Nonempty U := Fintype.card_pos_iff.mp hU_pos
      let C_of (r : U) : Finset (Equiv.Perm (Fin g)) :=
        prefixCompletions hm1 (extendPrefix σ r.1 (Finset.mem_filter.mp r.2).2)
      let r₀ : U := Classical.arbitrary U
      let c_sub := (C_of r₀).card
      have hc_sub_pos : (0 : ℝ) < (c_sub : ℝ) := by
        have hne := prefixCompletions_nonempty hm1
          (extendPrefix σ r₀.1 (Finset.mem_filter.mp r₀.2).2)
        exact_mod_cast hne.card_pos
      have hc_sub_ne : (c_sub : ℝ) ≠ 0 := ne_of_gt hc_sub_pos
      have hcard_eq : ∀ r : U, (C_of r).card = c_sub := by
        intro r
        have heq := Fintype.card_congr (swapCompletionsEquiv hm1 σ r.1 r₀.1
          (Finset.mem_filter.mp r.2).2 (Finset.mem_filter.mp r₀.2).2)
        simpa [Fintype.card_coe, C_of, c_sub] using heq
      have hC_card : (prefixCompletions hm σ).card = Fintype.card U * c_sub := by
        have h1 := prefixCompletions_partition_sum hm1 σ (fun _ => (1 : ℝ))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        have h1_nat : ((prefixCompletions hm σ).card : ℝ) =
            ∑ r : U, ((C_of r).card : ℝ) := h1
        simp_rw [hcard_eq] at h1_nat
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1_nat
        exact_mod_cast h1_nat
      let μ_sub (r : U) : ℝ :=
        (∑ π ∈ C_of r, firstTwoBucketCost hb κ π) / (c_sub : ℝ)
      let M_sub (r : U) : ℝ :=
        (∑ π ∈ C_of r, Real.exp (t * firstTwoBucketCost hb κ π)) / (c_sub : ℝ)
      have hU_ne0 : (Fintype.card U : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hU_pos)
      have havg_Z :
          (∑ π ∈ prefixCompletions hm σ, firstTwoBucketCost hb κ π) /
              ((prefixCompletions hm σ).card : ℝ) =
            (∑ r : U, μ_sub r) / (Fintype.card U : ℝ) := by
        have h1 : (∑ π ∈ prefixCompletions hm σ, firstTwoBucketCost hb κ π) =
            ∑ r : U, ∑ π ∈ C_of r, firstTwoBucketCost hb κ π :=
          prefixCompletions_partition_sum hm1 σ (firstTwoBucketCost hb κ)
        have h2 : (∑ r : U, μ_sub r) =
            (∑ r : U, ∑ π ∈ C_of r, firstTwoBucketCost hb κ π) / (c_sub : ℝ) := by
          dsimp only [μ_sub]
          rw [← Finset.sum_div]
        rw [h1, h2, hC_card, Nat.cast_mul, div_div, mul_comm (c_sub : ℝ)]
      have havg_M :
          (∑ π ∈ prefixCompletions hm σ, Real.exp (t * firstTwoBucketCost hb κ π)) /
              ((prefixCompletions hm σ).card : ℝ) =
            (∑ r : U, M_sub r) / (Fintype.card U : ℝ) := by
        have h1 :
            (∑ π ∈ prefixCompletions hm σ, Real.exp (t * firstTwoBucketCost hb κ π)) =
              ∑ r : U, ∑ π ∈ C_of r, Real.exp (t * firstTwoBucketCost hb κ π) :=
          prefixCompletions_partition_sum hm1 σ (fun π => Real.exp (t * firstTwoBucketCost hb κ π))
        have h2 : (∑ r : U, M_sub r) =
            (∑ r : U, ∑ π ∈ C_of r, Real.exp (t * firstTwoBucketCost hb κ π)) / (c_sub : ℝ) := by
          dsimp only [M_sub]
          rw [← Finset.sum_div]
        rw [h1, h2, hC_card, Nat.cast_mul, div_div, mul_comm (c_sub : ℝ)]
      have hμ_range : ∀ r₁ r₂ : U, μ_sub r₁ - μ_sub r₂ ≤ 2 * (b : ℝ) * H := by
        intro r₁ r₂
        let eSwap := swapCompletionsEquiv hm1 σ r₁.1 r₂.1
          (Finset.mem_filter.mp r₁.2).2 (Finset.mem_filter.mp r₂.2).2
        have hsum2 : (∑ π ∈ C_of r₂, firstTwoBucketCost hb κ π) =
            ∑ π : {π // π ∈ C_of r₁}, firstTwoBucketCost hb κ (eSwap π).1 := by
          rw [← Finset.sum_coe_sort (C_of r₂) (firstTwoBucketCost hb κ)]
          exact (Equiv.sum_comp eSwap (fun x => firstTwoBucketCost hb κ x.1)).symm
        have hsum1 : (∑ π ∈ C_of r₁, firstTwoBucketCost hb κ π) =
            ∑ π : {π // π ∈ C_of r₁}, firstTwoBucketCost hb κ π.1 :=
          (Finset.sum_coe_sort (C_of r₁) (firstTwoBucketCost hb κ)).symm
        have hdiff_sum :
            (∑ π ∈ C_of r₁, firstTwoBucketCost hb κ π) -
                (∑ π ∈ C_of r₂, firstTwoBucketCost hb κ π) ≤
              (c_sub : ℝ) * (2 * (b : ℝ) * H) := by
          rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
          calc
            (∑ π : {π // π ∈ C_of r₁},
                (firstTwoBucketCost hb κ π.1 - firstTwoBucketCost hb κ (eSwap π).1))
                ≤ ∑ _π : {π // π ∈ C_of r₁}, (2 * (b : ℝ) * H) := by
                  refine Finset.sum_le_sum fun π _ => ?_
                  exact firstTwoBucketCost_swap_sub_le hb hH0 hκ0 hκH r₁.1 r₂.1 π.1
            _ = (c_sub : ℝ) * (2 * (b : ℝ) * H) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard_eq r₁,
                    nsmul_eq_mul]
        dsimp only [μ_sub]
        rw [← sub_div]
        exact (div_le_iff₀ hc_sub_pos).mpr (by linarith)
      have hM_le : ∀ r : U,
          M_sub r ≤
            Real.exp (t * μ_sub r + (d' : ℝ) * (t ^ 2 * (2 * (b : ℝ) * H) ^ 2 / 8)) := by
        intro r
        have hih := ih (m + 1) hdm' hm1 (extendPrefix σ r.1 (Finset.mem_filter.mp r.2).2)
        change (∑ π ∈ C_of r, Real.exp (t * firstTwoBucketCost hb κ π)) /
            ((C_of r).card : ℝ) ≤
          Real.exp (t * ((∑ π ∈ C_of r, firstTwoBucketCost hb κ π) / ((C_of r).card : ℝ)) +
            (d' : ℝ) * (t ^ 2 * (2 * (b : ℝ) * H) ^ 2 / 8)) at hih
        rw [hcard_eq r] at hih
        exact hih
      rw [havg_M, havg_Z]
      calc
        (∑ r : U, M_sub r) / (Fintype.card U : ℝ)
            ≤ (∑ r : U,
                Real.exp (t * μ_sub r + (d' : ℝ) * (t ^ 2 * (2 * (b : ℝ) * H) ^ 2 / 8))) /
                (Fintype.card U : ℝ) := by
              gcongr with r _
              exact hM_le r
        _ = Real.exp ((d' : ℝ) * (t ^ 2 * (2 * (b : ℝ) * H) ^ 2 / 8)) *
              ((∑ r : U, Real.exp (t * μ_sub r)) / (Fintype.card U : ℝ)) := by
              simp_rw [Real.exp_add, mul_comm (Real.exp (t * _)), ← Finset.mul_sum]
              ring
        _ ≤ Real.exp ((d' : ℝ) * (t ^ 2 * (2 * (b : ℝ) * H) ^ 2 / 8)) *
              Real.exp (t * ((∑ r : U, μ_sub r) / (Fintype.card U : ℝ)) +
                t ^ 2 * (2 * (b : ℝ) * H) ^ 2 / 8) := by
              gcongr
              exact hoeffding_one_range μ_sub (2 * (b : ℝ) * H) hw0 hμ_range t
        _ = Real.exp (t * ((∑ r : U, μ_sub r) / (Fintype.card U : ℝ)) +
              (((d' + 1 : ℕ) : ℝ) * (t ^ 2 * (2 * (b : ℝ) * H) ^ 2 / 8))) := by
              rw [← Real.exp_add]
              congr 1
              push_cast; ring

/-- Exponential moment bound over `Equiv.Perm (Fin g)` for `firstTwoBucketCost` via `2b`-step
exposure and `hoeffding_one_range`. -/
private lemma mgf_firstTwoBucketCost_le {g b : ℕ} (hb1 : 1 ≤ b) (hb : 2 * b ≤ g)
    {κ : Fin g → Fin g → ℝ} {H : ℝ} (hH0 : 0 ≤ H)
    (hκ0 : ∀ x y, 0 ≤ κ x y) (hκH : ∀ x y, κ x y ≤ H)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ π : Equiv.Perm (Fin g), Real.exp (t * firstTwoBucketCost hb κ π)) /
        (Fintype.card (Equiv.Perm (Fin g)) : ℝ) ≤
      Real.exp (t * ((∑ π : Equiv.Perm (Fin g), firstTwoBucketCost hb κ π) /
          (Fintype.card (Equiv.Perm (Fin g)) : ℝ)) +
        t ^ 2 * (b : ℝ) ^ 3 * H ^ 2) := by
  let σ₀ : PermPrefix g 0 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  have htop := mgf_prefixCompletions_le hb1 hb hH0 hκ0 hκH ht
    (2 * b) 0 (Nat.zero_add (2 * b)) (Nat.zero_le g) σ₀
  have hC_univ : prefixCompletions (Nat.zero_le g) σ₀ = Finset.univ := by
    ext π
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ π, fun i => Fin.elim0 i⟩
  rw [hC_univ, Finset.card_univ] at htop
  refine htop.trans (le_of_eq ?_)
  congr 1
  push_cast
  ring

/-! ## Bucket-Pair Reindexing, Mean Formula, and Existence of Concentrated Permutation -/

lemma bucket_slot_lt {k b g : ℕ} (hg : g = k * b) (s : Fin k) {u : ℕ} (hu : u < b) :
    s.1 * b + u < g := by
  have hs : (s.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt s.2)
  calc
    s.1 * b + u < s.1 * b + b := by omega
    _ = (s.1 + 1) * b := by ring
    _ ≤ g := hg ▸ hs

/-- Bucket-pair inter-cost `Y_{s, t}(π) = ∑_{u, v : Fin b} κ (π (s*b + u)) (π (t*b + v))`. -/
def bucketPairCost {k b g : ℕ} (hg : g = k * b) (κ : Fin g → Fin g → ℝ)
    (s t : Fin k) (π : Equiv.Perm (Fin g)) : ℝ :=
  ∑ u : Fin b, ∑ v : Fin b,
    κ (π ⟨s.1 * b + u.1, bucket_slot_lt hg s u.2⟩)
      (π ⟨t.1 * b + v.1, bucket_slot_lt hg t v.2⟩)

private def bucketSlotEmb {k b g : ℕ} (hg : g = k * b) (s t : Fin k) (j : Fin (2 * b)) : Fin g :=
  if h : j.1 < b then ⟨s.1 * b + j.1, bucket_slot_lt hg s h⟩
  else ⟨t.1 * b + (j.1 - b), bucket_slot_lt hg t (by have := j.2; omega)⟩

private lemma bucketSlotEmb_inj {k b g : ℕ} (hg : g = k * b)
    (s t : Fin k) (hst : s ≠ t) : Function.Injective (bucketSlotEmb hg s t) := by
  intro j₁ j₂ hEq
  unfold bucketSlotEmb at hEq
  by_cases h₁ : j₁.1 < b <;> by_cases h₂ : j₂.1 < b
  · rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)] at hEq
    have hv := Fin.mk.inj hEq
    exact Fin.ext (by omega)
  · rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_right_of_eq_false (eq_false h₂)] at hEq
    have hv := Fin.mk.inj hEq
    have hst_ne : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
    have hlt2 : j₂.1 - b < b := by have := j₂.2; omega
    rcases lt_or_gt_of_ne hst_ne with hlt | hgt
    · have : (s.1 + 1) * b ≤ t.1 * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
      nlinarith
    · have : (t.1 + 1) * b ≤ s.1 * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hgt)
      nlinarith
  · rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_left_of_eq_true (eq_true h₂)] at hEq
    have hv := Fin.mk.inj hEq
    have hst_ne : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
    have hlt1 : j₁.1 - b < b := by have := j₁.2; omega
    rcases lt_or_gt_of_ne hst_ne with hlt | hgt
    · have : (s.1 + 1) * b ≤ t.1 * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
      nlinarith
    · have : (t.1 + 1) * b ≤ s.1 * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hgt)
      nlinarith
  · rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂)] at hEq
    have hv := Fin.mk.inj hEq
    exact Fin.ext (by omega)

/-- Reindexing slots so bucket `s` occupies `0 .. b - 1` and bucket `t` (`s ≠ t`) occupies
`b .. 2 * b - 1` gives an equivalence on `Equiv.Perm (Fin g)` mapping `bucketPairCost` to
`firstTwoBucketCost`. -/
private noncomputable def bucketSlotAlignPerm {k b g : ℕ} (hg : g = k * b)
    (s t : Fin k) (hst : s ≠ t) (hb : 2 * b ≤ g) : Equiv.Perm (Fin g) :=
  let S_in : Finset (Fin g) := (Finset.range (2 * b)).attach.image
    (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hb⟩)
  let S_out : Finset (Fin g) := Finset.univ.image (bucketSlotEmb hg s t)
  have hcard_in : S_in.card = 2 * b := by
    rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro x y h; exact Subtype.ext (Fin.mk.inj h)
  have hcard_out : S_out.card = 2 * b := by
    rw [Finset.card_image_of_injective _ (bucketSlotEmb_inj hg s t hst),
      Finset.card_univ, Fintype.card_fin]
  have hcompl_eq : Fintype.card {x : Fin g // x ∉ S_in} =
      Fintype.card {y : Fin g // y ∉ S_out} := by
    have h1 : (Finset.univ : Finset (Fin g)).filter (fun x => x ∉ S_in) = S_inᶜ := by ext x; simp
    have h2 : (Finset.univ : Finset (Fin g)).filter (fun y => y ∉ S_out) = S_outᶜ := by ext y; simp
    rw [Fintype.card_subtype, Fintype.card_subtype, h1, h2, Finset.card_compl, Finset.card_compl,
      hcard_in, hcard_out]
  let eRest : {x : Fin g // x ∉ S_in} ≃ {y : Fin g // y ∉ S_out} :=
    Fintype.equivOfCardEq hcompl_eq
  Equiv.ofBijective
    (fun x : Fin g =>
      if hx : x.1 < 2 * b then bucketSlotEmb hg s t ⟨x.1, hx⟩
      else (eRest ⟨x, by
        simp only [S_in, Finset.mem_image, Finset.mem_attach, true_and, not_exists]
        rintro ⟨y, hy⟩ hEq
        have : x.1 = y := (Fin.mk.inj hEq).symm
        exact hx (this ▸ Finset.mem_range.mp hy)⟩).1)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun x₁ x₂ hEq => ?_, rfl⟩
      dsimp only at hEq
      by_cases h₁ : x₁.1 < 2 * b <;> by_cases h₂ : x₂.1 < 2 * b
      · rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)] at hEq
        exact Fin.ext (Fin.mk.inj (bucketSlotEmb_inj hg s t hst hEq))
      · rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_right_of_eq_false (eq_false h₂)] at hEq
        have hmem : bucketSlotEmb hg s t ⟨x₁.1, h₁⟩ ∈ S_out :=
          Finset.mem_image_of_mem (bucketSlotEmb hg s t) (Finset.mem_univ _)
        rw [hEq] at hmem
        exact False.elim ((eRest _).2 hmem)
      · rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_left_of_eq_true (eq_true h₂)] at hEq
        have hmem : bucketSlotEmb hg s t ⟨x₂.1, h₂⟩ ∈ S_out :=
          Finset.mem_image_of_mem (bucketSlotEmb hg s t) (Finset.mem_univ _)
        rw [← hEq] at hmem
        exact False.elim ((eRest _).2 hmem)
      · rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂)] at hEq
        exact congrArg Subtype.val (eRest.injective (Subtype.ext hEq)))

private lemma bucketSlotAlignPerm_lt {k b g : ℕ} (hg : g = k * b)
    (s t : Fin k) (hst : s ≠ t) (hb : 2 * b ≤ g) (x : Fin g) (hx : x.1 < 2 * b) :
    bucketSlotAlignPerm hg s t hst hb x = bucketSlotEmb hg s t ⟨x.1, hx⟩ := by
  unfold bucketSlotAlignPerm
  change (if h : x.1 < 2 * b then bucketSlotEmb hg s t ⟨x.1, h⟩ else _) = _
  exact dite_eq_left_of_eq_true (eq_true hx)

private lemma firstTwoBucketCost_align {k b g : ℕ} (hg : g = k * b)
    (κ : Fin g → Fin g → ℝ) (s t : Fin k) (hst : s ≠ t) (hb : 2 * b ≤ g)
    (π : Equiv.Perm (Fin g)) :
    firstTwoBucketCost hb κ ((bucketSlotAlignPerm hg s t hst hb).trans π) =
      bucketPairCost hg κ s t π := by
  dsimp [firstTwoBucketCost, bucketPairCost]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hu_lt2 : u.1 < 2 * b := by omega
  have hu_ltb : u.1 < b := u.2
  have hv_lt2 : b + v.1 < 2 * b := by omega
  have hv_nltb : ¬ (b + v.1 < b) := by omega
  have halign_u :
      bucketSlotAlignPerm hg s t hst hb ⟨u.1, by omega⟩ =
        ⟨s.1 * b + u.1, bucket_slot_lt hg s u.2⟩ := by
    rw [bucketSlotAlignPerm_lt hg s t hst hb ⟨u.1, by omega⟩ hu_lt2]
    unfold bucketSlotEmb
    exact dite_eq_left_of_eq_true (eq_true hu_ltb)
  have halign_v :
      bucketSlotAlignPerm hg s t hst hb ⟨b + v.1, by omega⟩ =
        ⟨t.1 * b + v.1, bucket_slot_lt hg t v.2⟩ := by
    rw [bucketSlotAlignPerm_lt hg s t hst hb ⟨b + v.1, by omega⟩ hv_lt2]
    unfold bucketSlotEmb
    rw [dite_eq_right_of_eq_false (eq_false hv_nltb)]
    exact Fin.ext (congrArg (t.1 * b + ·) (Nat.add_sub_cancel_left b v.1))
  change κ (π (bucketSlotAlignPerm hg s t hst hb ⟨u.1, _⟩))
    (π (bucketSlotAlignPerm hg s t hst hb ⟨b + v.1, _⟩)) = _
  rw [halign_u, halign_v]

/-- Exact uniform expectation of `κ (π i₀) (π j₀)` (`i₀ ≠ j₀`) over `Equiv.Perm (Fin g)` when
`κ r r = 0`. -/
private lemma avg_perm_two_point {g : ℕ} (hg2 : 2 ≤ g)
    (κ : Fin g → Fin g → ℝ) (hdiag : ∀ r : Fin g, κ r r = 0)
    (i₀ j₀ : Fin g) (hij : i₀ ≠ j₀) :
    (∑ π : Equiv.Perm (Fin g), κ (π i₀) (π j₀)) /
        (Fintype.card (Equiv.Perm (Fin g)) : ℝ) =
      (∑ r₁ : Fin g, ∑ r₂ : Fin g, κ r₁ r₂) / ((g : ℝ) * ((g : ℝ) - 1)) := by
  let OffDiag := {p : Fin g × Fin g // p.1 ≠ p.2}
  have hOff_card : Fintype.card OffDiag = g * (g - 1) := by
    have hpart : (Finset.univ : Finset (Fin g × Fin g)).card =
        ((Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 ≠ p.2)).card +
          ((Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 = p.2)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; by_cases h : p.1 = p.2 <;> simp [h]
      · rw [Finset.disjoint_filter]; intro _ _ hne heq; exact hne heq
    have hdiag_card :
        ((Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 = p.2)).card = g := by
      have hEq : (Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 = p.2) =
          (Finset.univ : Finset (Fin g)).image (fun r => (r, r)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨p.1, Prod.ext rfl h⟩, fun ⟨r, hr⟩ => by rw [← hr]⟩
      rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_subtype]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag_card] at hpart
    have : 1 ≤ g := by omega
    zify [this] at hpart ⊢
    nlinarith
  let fiber (p : OffDiag) : Finset (Equiv.Perm (Fin g)) :=
    Finset.univ.filter (fun π => π i₀ = p.1.1 ∧ π j₀ = p.1.2)
  -- Transitivity of Perm (Fin g) on ordered pairs of distinct elements: all fibers have equal card!
  have hfiber_eq : ∀ p q : OffDiag, (fiber p).card = (fiber q).card := by
    intro p q
    let τ₁ := Equiv.swap p.1.1 q.1.1
    have hne_mid : τ₁ p.1.2 ≠ q.1.1 := by
      intro h
      have := τ₁.injective (h.trans (Equiv.swap_apply_left p.1.1 q.1.1).symm)
      exact p.2 this.symm
    let τ₂ := Equiv.swap (τ₁ p.1.2) q.1.2
    have hτ_p1 : τ₂ (τ₁ p.1.1) = q.1.1 := by
      have h1 : τ₁ p.1.1 = q.1.1 := Equiv.swap_apply_left _ _
      rw [h1]
      exact Equiv.swap_apply_of_ne_of_ne hne_mid.symm q.2
    have hτ_p2 : τ₂ (τ₁ p.1.2) = q.1.2 := Equiv.swap_apply_left _ _
    let τ := τ₁.trans τ₂
    refine Finset.card_bij (fun π _ => π.trans τ) ?_ ?_ ?_
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp [τ, Equiv.trans_apply]; rw [h1]; exact hτ_p1
      · dsimp [τ, Equiv.trans_apply]; rw [h2]; exact hτ_p2
    · intro π₁ _ π₂ _ hEq
      ext x
      have hval : (π₁.trans τ) x = (π₂.trans τ) x :=
        congrArg (fun f : Equiv.Perm (Fin g) => f x) hEq
      exact congrArg Fin.val (τ.injective hval)
    · intro π' hπ'
      rcases (Finset.mem_filter.mp hπ').2 with ⟨h1, h2⟩
      refine ⟨π'.trans τ.symm, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp [Equiv.trans_apply]; rw [h1]
          exact τ.symm_apply_eq.mpr hτ_p1.symm
        · dsimp [Equiv.trans_apply]; rw [h2]
          exact τ.symm_apply_eq.mpr hτ_p2.symm
      · ext x; simp [Equiv.trans_apply]
  -- Partition Equiv.Perm (Fin g) across p : OffDiag via π ↦ ⟨(π i₀, π j₀), _⟩
  let mapPair (π : Equiv.Perm (Fin g)) : OffDiag :=
    ⟨(π i₀, π j₀), fun h => hij (π.injective h)⟩
  have hpart_sum : ∀ F : Equiv.Perm (Fin g) → ℝ,
      (∑ π : Equiv.Perm (Fin g), F π) = ∑ p : OffDiag, ∑ π ∈ fiber p, F π := by
    intro F
    have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin g))),
        mapPair π ∈ (Finset.univ : Finset OffDiag) := fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, mapPair]
    constructor
    · intro h
      have h1 := congrArg Subtype.val h
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · rintro ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
  let p₀ : OffDiag := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), fun h => by
    have := Fin.mk.inj h; omega⟩
  let c₀ := (fiber p₀).card
  have hcard_perm : Fintype.card (Equiv.Perm (Fin g)) = (g * (g - 1)) * c₀ := by
    have h1 := hpart_sum (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    have hconst : ∀ p : OffDiag, ((fiber p).card : ℝ) = (c₀ : ℝ) :=
      fun p => by exact_mod_cast hfiber_eq p p₀
    simp_rw [hconst] at h1
    rw [Finset.sum_const, Finset.card_univ, hOff_card, nsmul_eq_mul] at h1
    exact_mod_cast h1
  have hperm_pos : 0 < Fintype.card (Equiv.Perm (Fin g)) := Fintype.card_pos
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by
    have : 0 < c₀ := by nlinarith
    exact_mod_cast this
  have hg_pos : (0 : ℝ) < (g : ℝ) * ((g : ℝ) - 1) := by
    have hg2r : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    nlinarith
  rw [hpart_sum (fun π => κ (π i₀) (π j₀))]
  have hinner : ∀ p : OffDiag,
      (∑ π ∈ fiber p, κ (π i₀) (π j₀)) = (c₀ : ℝ) * κ p.1.1 p.1.2 := by
    intro p
    have hval : ∀ π ∈ fiber p, κ (π i₀) (π j₀) = κ p.1.1 p.1.2 := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
      rw [h1, h2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hfiber_eq p p₀, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum]
  have hoff_sum : (∑ p : OffDiag, κ p.1.1 p.1.2) = ∑ r₁ : Fin g, ∑ r₂ : Fin g, κ r₁ r₂ := by
    rw [← Fintype.sum_prod_type (fun p : Fin g × Fin g => κ p.1 p.2)]
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin g × Fin g)) (fun p => p.1 ≠ p.2)
      (fun p => κ p.1 p.2)).symm
    rw [hsplit]
    have hdiag_zero :
        (∑ p ∈ (Finset.univ : Finset (Fin g × Fin g)).filter (fun p => ¬ (p.1 ≠ p.2)),
            κ p.1 p.2) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have heq : p.1 = p.2 := Decidable.not_not.mp (Finset.mem_filter.mp hp).2
      rw [heq, hdiag p.2]
    rw [hdiag_zero, add_zero]
    rw [← Finset.sum_coe_sort
      ((Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 ≠ p.2))
      (fun p => κ p.1 p.2)]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight (fun p : Fin g × Fin g => by simp))
      (fun p => κ p.1.1 p.1.2)
      (fun p => κ p.1.1 p.1.2)
      (fun _ => rfl)
  rw [hoff_sum, hcard_perm]
  push_cast
  have hgsub : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  rw [hgsub]
  field_simp

private lemma avg_firstTwoBucketCost {g b : ℕ} (hb1 : 1 ≤ b) (hb : 2 * b ≤ g)
    (κ : Fin g → Fin g → ℝ) (hdiag : ∀ r : Fin g, κ r r = 0) :
    (∑ π : Equiv.Perm (Fin g), firstTwoBucketCost hb κ π) /
        (Fintype.card (Equiv.Perm (Fin g)) : ℝ) =
      ((b : ℝ) ^ 2) * ((∑ r₁ : Fin g, ∑ r₂ : Fin g, κ r₁ r₂) / ((g : ℝ) * ((g : ℝ) - 1))) := by
  have hg2 : 2 ≤ g := by omega
  dsimp [firstTwoBucketCost]
  -- Swap ∑ π inside ∑ u, ∑ v
  have hswap :
      (∑ π : Equiv.Perm (Fin g), ∑ u : Fin b, ∑ v : Fin b,
          κ (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩)) =
        ∑ u : Fin b, ∑ v : Fin b, ∑ π : Equiv.Perm (Fin g),
          κ (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [hswap, Finset.sum_div]
  have hterm : ∀ u : Fin b,
      (∑ v : Fin b, ∑ π : Equiv.Perm (Fin g),
          κ (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩)) /
        (Fintype.card (Equiv.Perm (Fin g)) : ℝ) =
      (b : ℝ) * ((∑ r₁ : Fin g, ∑ r₂ : Fin g, κ r₁ r₂) / ((g : ℝ) * ((g : ℝ) - 1))) := by
    intro u
    rw [Finset.sum_div]
    have hv_eq : ∀ v : Fin b,
        (∑ π : Equiv.Perm (Fin g),
            κ (π ⟨u.1, by omega⟩) (π ⟨b + v.1, by omega⟩)) /
          (Fintype.card (Equiv.Perm (Fin g)) : ℝ) =
        (∑ r₁ : Fin g, ∑ r₂ : Fin g, κ r₁ r₂) / ((g : ℝ) * ((g : ℝ) - 1)) := by
      intro v
      apply avg_perm_two_point hg2 κ hdiag
      intro hEq
      have := Fin.mk.inj hEq
      omega
    simp_rw [hv_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Log-free exponential domination `k ^ 2 < exp (2 * Nat.clog 2 k)` for all `k ≥ 2`, proved from
`2 < Real.exp 1` and `k ≤ 2 ^ Nat.clog 2 k`. -/
private lemma sq_lt_exp_two_mul_clog {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 < Real.exp (2 * (Nat.clog 2 k : ℝ)) := by
  let m := Nat.clog 2 k
  have hk_le : k ≤ 2 ^ m := Nat.le_pow_clog (by norm_num : 1 < 2) k
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0] at hk_le
    omega
  have hkr_le : (k : ℝ) ^ 2 ≤ ((4 : ℝ) ^ m) := by
    have h1 : (k : ℝ) ≤ ((2 : ℝ) ^ m) := by exact_mod_cast hk_le
    calc
      (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by gcongr
      _ = (4 : ℝ) ^ m := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h4_lt_e2 : (4 : ℝ) < Real.exp 2 := by
    have hsq : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by gcongr
    have he2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    linarith
  have hpow_lt : (4 : ℝ) ^ m < (Real.exp 2) ^ m :=
    pow_lt_pow_left₀ h4_lt_e2 (by norm_num) (by omega : m ≠ 0)
  have hexp_pow : (Real.exp 2) ^ m = Real.exp (2 * (m : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

/-- **Finite-Permutation Bucket-Pair Concentration Theorem**:
For `k ≥ 2`, `b ≥ 1`, `g = k * b`, `H > 0`, `δ > 0`, and `8 * Nat.clog 2 k ≤ δ ^ 2 * b`, any
symmetric cost matrix `κ : Fin g → Fin g → ℝ` (`κ r r = 0`, `0 ≤ κ r r' ≤ H`) whose off-diagonal
mean satisfies `(∑_{r, r'} κ r r') / (g * (g - 1)) ≤ (ρ - δ) * H` admits a permutation
`π : Equiv.Perm (Fin g)` such that `bucketPairCost hg κ s t π ≤ ρ * b ^ 2 * H` simultaneously for
every pair of distinct buckets `s ≠ t : Fin k`. -/
theorem exists_perm_bucket_pair_cost_le
    {k b g : ℕ} (hk : 2 ≤ k) (hb1 : 1 ≤ b) (hg : g = k * b)
    {κ : Fin g → Fin g → ℝ} {H ρ δ : ℝ}
    (hH : 0 < H) (hδ : 0 < δ)
    (hb_large : 8 * (Nat.clog 2 k : ℝ) ≤ δ ^ 2 * (b : ℝ))
    (hdiag : ∀ r : Fin g, κ r r = 0)
    (hκ0 : ∀ r r' : Fin g, 0 ≤ κ r r')
    (hκH : ∀ r r' : Fin g, κ r r' ≤ H)
    (hmean : (∑ r₁ : Fin g, ∑ r₂ : Fin g, κ r₁ r₂) / ((g : ℝ) * ((g : ℝ) - 1)) ≤ (ρ - δ) * H) :
    ∃ π : Equiv.Perm (Fin g),
      ∀ s t : Fin k, s ≠ t → bucketPairCost hg κ s t π ≤ ρ * (b : ℝ) ^ 2 * H := by
  have hb2 : 2 * b ≤ g := by nlinarith
  let P := (Fintype.card (Equiv.Perm (Fin g)) : ℝ)
  have hP_pos : 0 < P := by dsimp [P]; exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin g))
  let lam : ℝ := δ / (2 * (b : ℝ) * H)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  -- For each s ≠ t, bound the count of bad permutations {π | bucketPairCost s t π > ρ * b^2 * H}
  let badSet (s t : Fin k) : Finset (Equiv.Perm (Fin g)) :=
    Finset.univ.filter (fun π => ρ * (b : ℝ) ^ 2 * H < bucketPairCost hg κ s t π)
  have hbad_le : ∀ s t : Fin k, s ≠ t →
      ((badSet s t).card : ℝ) ≤ P * Real.exp (- (δ ^ 2 * (b : ℝ) / 4)) := by
    intro s t hst
    let align := bucketSlotAlignPerm hg s t hst hb2
    let ePerm : Equiv.Perm (Fin g) ≃ Equiv.Perm (Fin g) :=
      { toFun := fun π => align.trans π
        invFun := fun π => align.symm.trans π
        left_inv := fun π => by ext x; simp [Equiv.trans_apply]
        right_inv := fun π => by ext x; simp [Equiv.trans_apply] }
    have hmgf :
        (∑ π : Equiv.Perm (Fin g), Real.exp (lam * bucketPairCost hg κ s t π)) / P ≤
          Real.exp (lam * ((b : ℝ) ^ 2 * ((ρ - δ) * H)) +
            lam ^ 2 * (b : ℝ) ^ 3 * H ^ 2) := by
      have hreidx :
          (∑ π : Equiv.Perm (Fin g), Real.exp (lam * bucketPairCost hg κ s t π)) =
            ∑ π' : Equiv.Perm (Fin g), Real.exp (lam * firstTwoBucketCost hb2 κ π') := by
        rw [← Equiv.sum_comp ePerm (fun π' => Real.exp (lam * firstTwoBucketCost hb2 κ π'))]
        refine Finset.sum_congr rfl fun π _ => ?_
        dsimp [ePerm]
        rw [firstTwoBucketCost_align]
      rw [hreidx]
      have h1 := mgf_firstTwoBucketCost_le hb1 hb2 (le_of_lt hH) hκ0 hκH (le_of_lt hlam_pos)
      rw [avg_firstTwoBucketCost hb1 hb2 κ hdiag] at h1
      refine h1.trans ?_
      gcongr
    -- Markov inequality on badSet s t
    have hmarkov :
        ((badSet s t).card : ℝ) * Real.exp (lam * (ρ * (b : ℝ) ^ 2 * H)) ≤
          ∑ π : Equiv.Perm (Fin g), Real.exp (lam * bucketPairCost hg κ s t π) := by
      calc
        ((badSet s t).card : ℝ) * Real.exp (lam * (ρ * (b : ℝ) ^ 2 * H))
            = ∑ _π ∈ badSet s t, Real.exp (lam * (ρ * (b : ℝ) ^ 2 * H)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ π ∈ badSet s t, Real.exp (lam * bucketPairCost hg κ s t π) := by
              refine Finset.sum_le_sum fun π hπ => ?_
              have hgt := (Finset.mem_filter.mp hπ).2
              gcongr
        _ ≤ ∑ π : Equiv.Perm (Fin g), Real.exp (lam * bucketPairCost hg κ s t π) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro π _ _; exact le_of_lt (Real.exp_pos _)
    have hsum_le :
        ∑ π : Equiv.Perm (Fin g), Real.exp (lam * bucketPairCost hg κ s t π) ≤
          P * Real.exp (lam * ((b : ℝ) ^ 2 * ((ρ - δ) * H)) +
            lam ^ 2 * (b : ℝ) ^ 3 * H ^ 2) := by
      have := (div_le_iff₀ hP_pos).mp hmgf
      linarith
    have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hb1)
    have hH_ne : H ≠ 0 := ne_of_gt hH
    have hexp_eq :
        Real.exp (lam * ((b : ℝ) ^ 2 * ((ρ - δ) * H)) + lam ^ 2 * (b : ℝ) ^ 3 * H ^ 2 -
            lam * (ρ * (b : ℝ) ^ 2 * H)) =
          Real.exp (- (δ ^ 2 * (b : ℝ) / 4)) := by
      congr 1
      dsimp [lam]
      field_simp
      ring
    calc
      ((badSet s t).card : ℝ)
          = (((badSet s t).card : ℝ) * Real.exp (lam * (ρ * (b : ℝ) ^ 2 * H))) *
              Real.exp (- (lam * (ρ * (b : ℝ) ^ 2 * H))) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (P * Real.exp (lam * ((b : ℝ) ^ 2 * ((ρ - δ) * H)) +
              lam ^ 2 * (b : ℝ) ^ 3 * H ^ 2)) *
            Real.exp (- (lam * (ρ * (b : ℝ) ^ 2 * H))) :=
            mul_le_mul_of_nonneg_right (hmarkov.trans hsum_le) (le_of_lt (Real.exp_pos _))
      _ = P * Real.exp (lam * ((b : ℝ) ^ 2 * ((ρ - δ) * H)) +
              lam ^ 2 * (b : ℝ) ^ 3 * H ^ 2 - lam * (ρ * (b : ℝ) ^ 2 * H)) := by
            rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
      _ = P * Real.exp (- (δ ^ 2 * (b : ℝ) / 4)) := by rw [hexp_eq]
  -- Union bound over all pairs (s, t) ∈ OffPairs := {(s, t) : Fin k × Fin k | s ≠ t} (card ≤ k^2)
  let OffPairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)
  let allBad := OffPairs.biUnion (fun p => badSet p.1 p.2)
  have hallBad_lt : (allBad.card : ℝ) < P := by
    have hcard_ub : (allBad.card : ℝ) ≤
        ∑ p ∈ OffPairs, ((badSet p.1 p.2).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hOff_le : (OffPairs.card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 : OffPairs.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
      have h2 : OffPairs.card ≤ k ^ 2 := by simpa [sq] using h1
      exact_mod_cast h2
    calc
      (allBad.card : ℝ)
          ≤ ∑ p ∈ OffPairs, ((badSet p.1 p.2).card : ℝ) := hcard_ub
      _ ≤ ∑ _p ∈ OffPairs, (P * Real.exp (- (δ ^ 2 * (b : ℝ) / 4))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact hbad_le p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = (OffPairs.card : ℝ) * (P * Real.exp (- (δ ^ 2 * (b : ℝ) / 4))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) ^ 2) * (P * Real.exp (- (δ ^ 2 * (b : ℝ) / 4))) := by gcongr
      _ ≤ ((k : ℝ) ^ 2) * (P * Real.exp (- (2 * (Nat.clog 2 k : ℝ)))) := by
            have hexp_mon : - (δ ^ 2 * (b : ℝ) / 4) ≤ - (2 * (Nat.clog 2 k : ℝ)) := by linarith
            gcongr
      _ = P * (((k : ℝ) ^ 2) * Real.exp (- (2 * (Nat.clog 2 k : ℝ)))) := by ring
      _ < P * 1 := by
            gcongr
            have hlt := sq_lt_exp_two_mul_clog hk
            calc
              ((k : ℝ) ^ 2) * Real.exp (- (2 * (Nat.clog 2 k : ℝ)))
                  < Real.exp (2 * (Nat.clog 2 k : ℝ)) *
                      Real.exp (- (2 * (Nat.clog 2 k : ℝ))) := by gcongr
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = P := mul_one P
  have hallBad_nat : allBad.card < (Finset.univ : Finset (Equiv.Perm (Fin g))).card := by
    rw [Finset.card_univ]
    dsimp [P] at hallBad_lt
    exact_mod_cast hallBad_lt
  have hdiff_pos : 0 < (Finset.univ \ allBad).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ allBad)]
    omega
  rcases Finset.card_pos.mp hdiff_pos with ⟨π₀, hπ₀⟩
  have hnotBad : π₀ ∉ allBad := (Finset.mem_sdiff.mp hπ₀).2
  refine ⟨π₀, fun s t hst => ?_⟩
  by_contra hgt
  push Not at hgt
  apply hnotBad
  refine Finset.mem_biUnion.mpr ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩

end TruthMines.Results.FrobeniusJordanCrossingWires
