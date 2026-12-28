module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.ArcMatrixKernelRigidity.ChowdhuryMatrix

/-!
# Characteristic-3 Matching Collapse and 7-Point Coboundary Obstruction

This module establishes two exact combinatorial phenomena unique to characteristic `3`:

1. **`char_3_matching_collapse`**: over any field `K` of characteristic `3`, for every
   `n ≥ 1`, any finite set `Y` of cardinality `2 * n + 1`, and any function `f : Finset α → K`
   in the boundary kernel `∀ S ⊆ Y, S.card = n - 1 → ∑ i ∈ Y \ S, f (insert i S) = 0`, the
   alternating `n`-matching sum `matchingSum f p` transforms by the exact permutation sign
   `Equiv.Perm.sign π` under every permutation `π` of `Y`. Consequently, **all** `n`-matchings
   in `Y` have the same alternating sum up to `±1`, so vanishing on a single matching forces
   vanishing on all `(2n + 1)! / (2^n n!)` matchings simultaneously.
2. **`char_3_coboundary_obstruction_on_7_points`**: on `7` points in characteristic `3`, the
   5-set weight `fiveSetWeight A f = ∑ T ∈ A.powersetCard 3, f T` (`|A| = 5`) vanishes identically
   on the image of the 2-coboundary operator `coboundary2 g T = ∑ E ∈ T.powersetCard 2, g E`,
   while `fiveSetWeight A (fun _ => 1) = 1 ≠ 0` even though `fun _ => 1` lies in the 3-matching
   kernel.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

open Finset TruthMines.ArcMatrixKernelRigidity

section MatchingCollapse

variable {α : Type*} [DecidableEq α] {K : Type*} [Field K]

/-- Alternating transversal sum of `f` along an `n`-matching `p`. -/
def matchingSum {n : ℕ} (f : Finset α → K) (p : Fin n → α × α) : K :=
  ∑ σ : Fin n → Bool, matchingSign (K := K) σ * f (matchingTransversal p σ)

/-- Action of a bijection `π : Equiv.Perm α` on an `n`-matching `p`. -/
def mapMatching {n : ℕ} (π : Equiv.Perm α) (p : Fin n → α × α) : Fin n → α × α :=
  fun t => (π (p t).1, π (p t).2)

omit [DecidableEq α] in
theorem mapMatching_one {n : ℕ} (p : Fin n → α × α) :
    mapMatching (1 : Equiv.Perm α) p = p := by
  funext t; simp [mapMatching]

omit [DecidableEq α] in
theorem mapMatching_mul {n : ℕ} (π₁ π₂ : Equiv.Perm α) (p : Fin n → α × α) :
    mapMatching (π₁ * π₂) p = mapMatching π₁ (mapMatching π₂ p) := by
  funext t; simp [mapMatching]

theorem isMatchingIn_mapMatching {n : ℕ} {Y : Finset α} {π : Equiv.Perm α}
    (hπY : ∀ y, y ∈ Y → π y ∈ Y) {p : Fin n → α × α} (hp : IsMatchingIn Y p) :
    IsMatchingIn Y (mapMatching π p) := by
  refine ⟨fun t => ⟨hπY _ (hp.1 t).1, hπY _ (hp.1 t).2.1, π.injective.ne (hp.1 t).2.2⟩,
    fun t₁ t₂ ht => ?_⟩
  have h := hp.2 t₁ t₂ ht
  exact ⟨π.injective.ne h.1, π.injective.ne h.2.1, π.injective.ne h.2.2.1, π.injective.ne h.2.2.2⟩

theorem matchingSupport_mapMatching {n : ℕ} (π : Equiv.Perm α) (p : Fin n → α × α) :
    matchingSupport (mapMatching π p) = (matchingSupport p).image π := by
  ext y
  simp only [matchingSupport, mapMatching, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨(p t).1, Or.inl ⟨t, rfl⟩, rfl⟩
    · exact ⟨(p t).2, Or.inr ⟨t, rfl⟩, rfl⟩
  · rintro ⟨x, (⟨t, rfl⟩ | ⟨t, rfl⟩), rfl⟩
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr ⟨t, rfl⟩

/-- Swapping the two endpoints of a single pair `t₀` negates `matchingSum f p`. -/
theorem matchingSum_swap_pair {n : ℕ} (f : Finset α → K) {Y : Finset α}
    {p : Fin n → α × α} (hp : IsMatchingIn Y p) (t₀ : Fin n) :
    matchingSum f (mapMatching (Equiv.swap (p t₀).1 (p t₀).2) p) = -matchingSum f p := by
  let sw := Equiv.swap (p t₀).1 (p t₀).2
  have htrans : ∀ σ : Fin n → Bool,
      matchingTransversal (mapMatching sw p) σ =
        matchingTransversal p (Function.update σ t₀ (!σ t₀)) := by
    intro σ
    ext x
    simp only [matchingTransversal, mapMatching, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      by_cases ht : t = t₀
      · subst ht
        cases h : σ t <;> simp [sw, Function.update_self]
      · have hd := hp.2 t t₀ ht
        cases h : σ t <;>
          simp [sw, h, Function.update_of_ne ht,
            Equiv.swap_apply_of_ne_of_ne hd.1 hd.2.1,
            Equiv.swap_apply_of_ne_of_ne hd.2.2.1 hd.2.2.2]
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      by_cases ht : t = t₀
      · subst ht
        cases h : σ t <;> simp [sw, Function.update_self]
      · have hd := hp.2 t t₀ ht
        cases h : σ t <;>
          simp [sw, h, Function.update_of_ne ht,
            Equiv.swap_apply_of_ne_of_ne hd.1 hd.2.1,
            Equiv.swap_apply_of_ne_of_ne hd.2.2.1 hd.2.2.2]
  -- Reindex sum by the involution `σ ↦ Function.update σ t₀ (!σ t₀)`.
  unfold matchingSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun σ _ => Function.update σ t₀ (!σ t₀))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro σ₁ _ σ₂ _ heq
    funext t
    by_cases ht : t = t₀
    · subst ht
      have := congrFun heq t
      simp only [Function.update_self] at this
      cases h1 : σ₁ t <;> cases h2 : σ₂ t <;> simp [h1, h2] at this ⊢
    · have := congrFun heq t
      simpa [Function.update_of_ne ht] using this
  · intro σ _
    refine ⟨Function.update σ t₀ (!σ t₀), Finset.mem_univ _, ?_⟩
    funext t
    by_cases ht : t = t₀
    · subst ht; simp
    · simp [Function.update_of_ne ht]
  · intro σ _
    rw [htrans σ, matchingSign_update_not (K := K) σ t₀]
    ring

/-- Swapping the second endpoint `(p t₀).2` with the unique leftover element `z ∈ Y \ matchingSupport p`
negates `matchingSum f p` in characteristic `3` whenever `f` lies in the boundary kernel on `Y`. -/
theorem matchingSum_swap_snd_leftover [CharP K 3] {n : ℕ} {Y : Finset α}
    (hY : Y.card = 2 * n + 1) {f : Finset α → K}
    (hbdry : ∀ S ⊆ Y, S.card = n - 1 → ∑ i ∈ Y \ S, f (insert i S) = 0)
    {p : Fin n → α × α} (hp : IsMatchingIn Y p) (t₀ : Fin n)
    {z : α} (hzY : z ∈ Y) (hz_not : z ∉ matchingSupport p) :
    matchingSum f (mapMatching (Equiv.swap (p t₀).2 z) p) = -matchingSum f p := by
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    have h1 : (1 : K) = 0 := by linear_combination h3 - h0
    exact one_ne_zero h1
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hsupp_sub : matchingSupport p ⊆ Y := by
    intro y hy
    simp only [matchingSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (hp.1 t).1
    · exact (hp.1 t).2.1
  have hYcov : ∀ y ∈ Y, y = z ∨ y ∈ matchingSupport p := by
    have hrem : (Y \ matchingSupport p).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsupp_sub, hY, card_matchingSupport hp]; omega
    have hsing : Y \ matchingSupport p = {z} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem
      have hzmem : z ∈ Y \ matchingSupport p := Finset.mem_sdiff.mpr ⟨hzY, hz_not⟩
      rw [hw, Finset.mem_singleton] at hzmem
      rw [hw, hzmem]
    intro y hy
    by_cases hys : y ∈ matchingSupport p
    · exact Or.inr hys
    · left
      have : y ∈ Y \ matchingSupport p := Finset.mem_sdiff.mpr ⟨hy, hys⟩
      rwa [hsing, Finset.mem_singleton] at this
  let a := (p t₀).1
  let b := (p t₀).2
  have hab : a ≠ b := (hp.1 t₀).2.2
  have haz : a ≠ z := fun h => hz_not (h ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₀, Finset.mem_univ t₀, rfl⟩))
  have hbz : b ≠ z := fun h => hz_not (h ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t₀, Finset.mem_univ t₀, rfl⟩))
  -- Filter Boolean vectors with `σ t₀ = false`.
  let F0 : Finset (Fin n → Bool) := Finset.univ.filter (fun σ : Fin n → Bool => σ t₀ = false)
  let Crest : (Fin n → Bool) → Finset α := fun σ =>
    (Finset.univ.erase t₀).image (fun s => if σ s then (p s).2 else (p s).1)
  let g : α → K := fun x => ∑ σ ∈ F0, matchingSign (K := K) σ * f (insert x (Crest σ))
  -- Express `matchingSum f p` and `matchingSum f (mapMatching (swap b z) p)` via `g`.
  have htrans_split : ∀ (q : Fin n → α × α) (hq_other : ∀ s ≠ t₀, q s = p s)
      (σ : Fin n → Bool), σ t₀ = false →
      matchingTransversal q σ = insert (q t₀).1 (Crest σ) ∧
      matchingTransversal q (Function.update σ t₀ true) = insert (q t₀).2 (Crest σ) := by
    intro q hq_other σ hσ0
    constructor
    · ext x
      simp only [matchingTransversal, Crest, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        Finset.mem_erase, true_and, and_true]
      constructor
      · rintro ⟨s, rfl⟩
        by_cases hs : s = t₀
        · subst hs; left; simp [hσ0]
        · right; exact ⟨s, hs, by rw [hq_other s hs]⟩
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · exact ⟨t₀, by simp [hσ0]⟩
        · exact ⟨s, by rw [hq_other s hs]⟩
    · ext x
      simp only [matchingTransversal, Crest, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        Finset.mem_erase, true_and, and_true]
      constructor
      · rintro ⟨s, rfl⟩
        by_cases hs : s = t₀
        · subst hs; left; simp [Function.update_self]
        · right; exact ⟨s, hs, by simp [Function.update_of_ne hs, hq_other s hs]⟩
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · exact ⟨t₀, by simp [Function.update_self]⟩
        · exact ⟨s, by simp [Function.update_of_ne hs, hq_other s hs]⟩
  have hsum_via_g : ∀ (q : Fin n → α × α), (∀ s ≠ t₀, q s = p s) →
      matchingSum f q = g (q t₀).1 - g (q t₀).2 := by
    intro q hq_other
    unfold matchingSum
    have hpart : (Finset.univ : Finset (Fin n → Bool)) =
        F0 ∪ Finset.univ.filter (fun σ : Fin n → Bool => σ t₀ = true) := by
      ext σ; cases h : σ t₀ <;> simp [F0, h]
    have hdisj : Disjoint F0 (Finset.univ.filter (fun σ : Fin n → Bool => σ t₀ = true)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; exact Bool.false_ne_true h2
    rw [hpart, Finset.sum_union hdisj]
    have h0 : ∑ σ ∈ F0, matchingSign (K := K) σ * f (matchingTransversal q σ) = g (q t₀).1 := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ0 := (Finset.mem_filter.mp hσ).2
      rw [(htrans_split q hq_other σ hσ0).1]
    have h1 : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => σ t₀ = true),
        matchingSign (K := K) σ * f (matchingTransversal q σ) = -g (q t₀).2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun σ _ => Function.update σ t₀ false) ?_ ?_ ?_ ?_
      · intro σ _; simp [F0]
      · intro σ₁ h1 σ₂ h2 heq
        funext s
        by_cases hs : s = t₀
        · subst hs
          rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        · have := congrFun heq s; simpa [Function.update_of_ne hs] using this
      · intro σ hσ
        have hσ0 := (Finset.mem_filter.mp hσ).2
        refine ⟨Function.update σ t₀ true, by simp, ?_⟩
        funext s
        by_cases hs : s = t₀
        · subst hs; simp [hσ0]
        · simp [Function.update_of_ne hs]
      · intro σ hσ
        have hσ1 := (Finset.mem_filter.mp hσ).2
        let σ0 := Function.update σ t₀ false
        have hσ0_f : σ0 t₀ = false := by simp [σ0]
        have hσ_eq : σ = Function.update σ0 t₀ true := by
          funext s
          by_cases hs : s = t₀
          · subst hs; simp [hσ1]
          · simp [σ0, Function.update_of_ne hs]
        have hsign : matchingSign (K := K) σ = -matchingSign (K := K) σ0 := by
          have hupd := matchingSign_update_not (K := K) σ0 t₀
          rw [hσ0_f] at hupd
          simpa [← hσ_eq] using hupd
        rw [hσ_eq, (htrans_split q hq_other σ0 hσ0_f).2, ← hσ_eq, hsign]
        ring
    rw [h0, h1, sub_eq_add_neg]
  let sw := Equiv.swap b z
  have hq_other : ∀ s ≠ t₀, mapMatching sw p s = p s := by
    intro s hs
    have hd := hp.2 s t₀ hs
    have hs1z : (p s).1 ≠ z := fun h => hz_not (h ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩))
    have hs2z : (p s).2 ≠ z := fun h => hz_not (h ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩))
    simp only [mapMatching, sw, b, Equiv.swap_apply_of_ne_of_ne hd.2.1 hs1z,
      Equiv.swap_apply_of_ne_of_ne hd.2.2.2 hs2z, Prod.mk.eta]
  have hqt0 : mapMatching sw p t₀ = (a, z) := by
    simp [mapMatching, sw, a, b, Equiv.swap_apply_of_ne_of_ne hab haz]
  have hp_eq : matchingSum f p = g a - g b := hsum_via_g p (fun _ _ => rfl)
  have hq_eq : matchingSum f (mapMatching sw p) = g a - g z := by
    rw [hsum_via_g (mapMatching sw p) hq_other, hqt0]
  -- Prove `g a + g b + g z = 0` from the boundary equation on `Crest σ`!
  have hstep : ∀ σ ∈ F0,
      f (insert a (Crest σ)) + f (insert b (Crest σ)) + f (insert z (Crest σ)) +
        ∑ s ∈ Finset.univ.erase t₀,
          f (insert (if σ s then (p s).1 else (p s).2) (Crest σ)) = 0 := by
    intro σ _
    have hCsub : Crest σ ⊆ Y := by
      intro y hy
      simp only [Crest, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      obtain ⟨s, _, rfl⟩ := hy
      cases h : σ s <;> simp
      · exact (hp.1 s).1
      · exact (hp.1 s).2.1
    have hCcard : (Crest σ).card = n - 1 := by
      unfold Crest
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_fin]
      · intro s₁ _ s₂ _ heq
        by_contra hne
        have hd := hp.2 s₁ s₂ hne
        cases h1 : σ s₁ <;> cases h2 : σ s₂ <;> simp [h1, h2] at heq
        · exact hd.1 heq
        · exact hd.2.1 heq
        · exact hd.2.2.1 heq
        · exact hd.2.2.2 heq
    let opp : Fin n → α := fun s => if σ s then (p s).1 else (p s).2
    have hopp_inj : Set.InjOn opp (Finset.univ.erase t₀) := by
      intro s₁ _ s₂ _ heq
      by_contra hne
      have hd := hp.2 s₁ s₂ hne
      cases h1 : σ s₁ <;> cases h2 : σ s₂ <;> simp [opp, h1, h2] at heq
      · exact hd.2.2.2 heq
      · exact hd.2.2.1 heq
      · exact hd.2.1 heq
      · exact hd.1 heq
    have hYsdiff : Y \ Crest σ =
        insert a (insert b (insert z ((Finset.univ.erase t₀).image opp))) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hyY, hyC⟩
        rcases hYcov y hyY with rfl | hysupp
        · exact Or.inr (Or.inr (Or.inl rfl))
        · simp only [matchingSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and] at hysupp
          rcases hysupp with ⟨s, rfl⟩ | ⟨s, rfl⟩
          · by_cases hs : s = t₀
            · subst hs; exact Or.inl rfl
            · cases hσs : σ s with
              | false =>
                exfalso; apply hyC
                exact Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩,
                  by simp [hσs]⟩
              | true => exact Or.inr (Or.inr (Or.inr ⟨s, hs, by simp [opp, hσs]⟩))
          · by_cases hs : s = t₀
            · subst hs; exact Or.inr (Or.inl rfl)
            · cases hσs : σ s with
              | true =>
                exfalso; apply hyC
                exact Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩,
                  by simp [hσs]⟩
              | false => exact Or.inr (Or.inr (Or.inr ⟨s, hs, by simp [opp, hσs]⟩))
      · rintro (rfl | rfl | rfl | ⟨s, hs, rfl⟩)
        · refine ⟨(hp.1 t₀).1, fun hm => ?_⟩
          simp only [Crest, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
          obtain ⟨s, hs, hse⟩ := hm
          have hd := hp.2 s t₀ hs
          cases hσs : σ s <;> simp [hσs, a] at hse
          · exact hd.1 hse
          · exact hd.2.2.1 hse
        · refine ⟨(hp.1 t₀).2.1, fun hm => ?_⟩
          simp only [Crest, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
          obtain ⟨s, hs, hse⟩ := hm
          have hd := hp.2 s t₀ hs
          cases hσs : σ s <;> simp [hσs, b] at hse
          · exact hd.2.1 hse
          · exact hd.2.2.2 hse
        · refine ⟨hzY, fun hm => hz_not ?_⟩
          simp only [Crest, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
          obtain ⟨s, _, hse⟩ := hm
          rw [← hse]
          cases hσs : σ s <;> simp [matchingSupport]
        · refine ⟨?_, fun hm => ?_⟩
          · cases hσs : σ s <;> simp [opp, hσs]
            · exact (hp.1 s).2.1
            · exact (hp.1 s).1
          · simp only [Crest, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
            obtain ⟨s', hs', hse⟩ := hm
            by_cases hss : s' = s
            · subst hss
              cases hσs : σ s' <;> simp [opp, hσs] at hse
              · exact (hp.1 s').2.2 hse
              · exact (hp.1 s').2.2 hse.symm
            · have hd := hp.2 s' s hss
              cases h1 : σ s' <;> cases h2 : σ s <;> simp [opp, h1, h2] at hse
              · exact hd.2.1 hse
              · exact hd.1 hse
              · exact hd.2.2.2 hse
              · exact hd.2.2.1 hse
    have hz_not_img : z ∉ (Finset.univ.erase t₀).image opp := by
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
      rintro s ⟨_, hse⟩
      apply hz_not
      rw [← hse]
      cases hσs : σ s <;> simp [opp, hσs, matchingSupport]
    have hb_not_img : b ∉ insert z ((Finset.univ.erase t₀).image opp) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        not_or, not_exists]
      refine ⟨hbz, fun s ⟨hs, hse⟩ => ?_⟩
      have hd := hp.2 s t₀ hs
      cases hσs : σ s <;> simp [opp, hσs, b] at hse
      · exact hd.2.2.2 hse
      · exact hd.2.1 hse
    have ha_not_img : a ∉ insert b (insert z ((Finset.univ.erase t₀).image opp)) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        not_or, not_exists]
      refine ⟨hab, haz, fun s ⟨hs, hse⟩ => ?_⟩
      have hd := hp.2 s t₀ hs
      cases hσs : σ s <;> simp [opp, hσs, a] at hse
      · exact hd.2.2.1 hse
      · exact hd.1 hse
    have hb := hbdry (Crest σ) hCsub hCcard
    rw [hYsdiff, Finset.sum_insert ha_not_img, Finset.sum_insert hb_not_img,
      Finset.sum_insert hz_not_img, Finset.sum_image hopp_inj] at hb
    linear_combination hb
  have htotal : g a + g b + g z +
      ∑ s ∈ Finset.univ.erase t₀,
        ∑ σ ∈ F0, matchingSign (K := K) σ *
          f (insert (if σ s then (p s).1 else (p s).2) (Crest σ)) = 0 := by
    have h0 : ∑ σ ∈ F0, matchingSign (K := K) σ *
        (f (insert a (Crest σ)) + f (insert b (Crest σ)) + f (insert z (Crest σ)) +
          ∑ s ∈ Finset.univ.erase t₀,
            f (insert (if σ s then (p s).1 else (p s).2) (Crest σ))) = 0 :=
      Finset.sum_eq_zero fun σ hσ => by rw [hstep σ hσ, mul_zero]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    simpa [g] using h0
  have hcancel : ∀ s ∈ Finset.univ.erase t₀,
      ∑ σ ∈ F0, matchingSign (K := K) σ *
        f (insert (if σ s then (p s).1 else (p s).2) (Crest σ)) = 0 := by
    intro s hs
    have hst : s ≠ t₀ := (Finset.mem_erase.mp hs).1
    let Sval := ∑ σ ∈ F0, matchingSign (K := K) σ *
      f (insert (if σ s then (p s).1 else (p s).2) (Crest σ))
    have hneg : Sval = -Sval := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun σ _ => Function.update σ s (!σ s)) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [Function.update_of_ne hst.symm, hσ]
      · intro σ₁ _ σ₂ _ heq
        funext r
        by_cases hr : r = s
        · subst hr
          have := congrFun heq r
          simp only [Function.update_self] at this
          cases h1 : σ₁ r <;> cases h2 : σ₂ r <;> simp [h1, h2] at this ⊢
        · have := congrFun heq r; simpa [Function.update_of_ne hr] using this
      · intro σ hσ
        refine ⟨Function.update σ s (!σ s), ?_, ?_⟩
        · simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          rw [Function.update_of_ne hst.symm, hσ]
        · funext r
          by_cases hr : r = s
          · subst hr; simp
          · simp [Function.update_of_ne hr]
      · intro σ _
        have hset : insert (if σ s then (p s).1 else (p s).2) (Crest σ) =
            insert (if Function.update σ s (!σ s) s then (p s).1 else (p s).2)
              (Crest (Function.update σ s (!σ s))) := by
          ext x
          simp only [Crest, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, Function.update_self]
          constructor
          · rintro (rfl | ⟨r, hrt, rfl⟩)
            · right; refine ⟨s, hst, ?_⟩
              cases hσs : σ s <;> simp [Function.update_self]
            · by_cases hrs : r = s
              · subst hrs; left
                cases hσs : σ r <;> simp
              · right; refine ⟨r, hrt, ?_⟩
                simp [Function.update_of_ne hrs]
          · rintro (rfl | ⟨r, hrt, rfl⟩)
            · right; refine ⟨s, hst, ?_⟩
              cases hσs : σ s <;> simp
            · by_cases hrs : r = s
              · subst hrs; left
                cases hσs : σ r <;> simp [Function.update_self]
              · right; refine ⟨r, hrt, ?_⟩
                simp [Function.update_of_ne hrs]
        rw [hset, matchingSign_update_not (K := K) σ s]
        ring
    have h2S : (2 : K) * Sval = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2S).resolve_left h2
  rw [Finset.sum_eq_zero hcancel, add_zero] at htotal
  rw [hq_eq, hp_eq]
  linear_combination -htotal + g a * h3

/-- Swapping ANY endpoint `x ∈ matchingSupport p` with the unique leftover element
`z ∈ Y \ matchingSupport p` negates `matchingSum f p` in characteristic `3`. -/
theorem matchingSum_swap_leftover [CharP K 3] {n : ℕ} {Y : Finset α}
    (hY : Y.card = 2 * n + 1) {f : Finset α → K}
    (hbdry : ∀ S ⊆ Y, S.card = n - 1 → ∑ i ∈ Y \ S, f (insert i S) = 0)
    {p : Fin n → α × α} (hp : IsMatchingIn Y p)
    {x z : α} (hx : x ∈ matchingSupport p) (hzY : z ∈ Y) (hz_not : z ∉ matchingSupport p) :
    matchingSum f (mapMatching (Equiv.swap x z) p) = -matchingSum f p := by
  simp only [matchingSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨t₀, rfl⟩ | ⟨t₀, rfl⟩
  · -- Conjugate `swap (p t₀).2 z` by `swap (p t₀).1 (p t₀).2`!
    let a := (p t₀).1
    let b := (p t₀).2
    have hab : a ≠ b := (hp.1 t₀).2.2
    have haz : a ≠ z := fun h => hz_not (h ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₀, Finset.mem_univ t₀, rfl⟩))
    have hbz : b ≠ z := fun h => hz_not (h ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t₀, Finset.mem_univ t₀, rfl⟩))
    let p₁ := mapMatching (Equiv.swap a b) p
    have hp₁ : IsMatchingIn Y p₁ := by
      refine isMatchingIn_mapMatching (fun y hy => ?_) hp
      by_cases hya : y = a
      · subst hya; simp [Equiv.swap_apply_left, b, (hp.1 t₀).2.1]
      · by_cases hyb : y = b
        · subst hyb; simp [Equiv.swap_apply_right, a, (hp.1 t₀).1]
        · simpa [Equiv.swap_apply_of_ne_of_ne hya hyb] using hy
    have hz_not1 : z ∉ matchingSupport p₁ := by
      rw [matchingSupport_mapMatching, Finset.mem_image]
      rintro ⟨y, hy, hyz⟩
      have hza : Equiv.swap a b z = z := Equiv.swap_apply_of_ne_of_ne haz.symm hbz.symm
      have hy_eq : y = z := (Equiv.swap a b).injective (hyz.trans hza.symm)
      exact hz_not (hy_eq ▸ hy)
    have hp₁t₀ : (p₁ t₀).2 = a := by simp [p₁, mapMatching, a, b]
    -- Apply: swap (a,b) -> swap ((p₁ t₀).2 = a, z) -> swap (b, z) = swap (p₂ t₀)
    let p₂ := mapMatching (Equiv.swap (p₁ t₀).2 z) p₁
    have hstep1 : matchingSum f p₁ = -matchingSum f p := matchingSum_swap_pair f hp t₀
    have hstep2 : matchingSum f p₂ = -matchingSum f p₁ :=
      matchingSum_swap_snd_leftover hY hbdry hp₁ t₀ hzY hz_not1
    have hp₂_is : IsMatchingIn Y p₂ := by
      refine isMatchingIn_mapMatching (fun y hy => ?_) hp₁
      rw [hp₁t₀]
      by_cases hya : y = a
      · subst hya; simp [hzY]
      · by_cases hyz : y = z
        · subst hyz; simp [a, (hp.1 t₀).1]
        · simpa [Equiv.swap_apply_of_ne_of_ne hya hyz] using hy
    have hp₂t₀ : p₂ t₀ = (b, z) := by
      simp [p₂, p₁, mapMatching, a, b, Equiv.swap_apply_of_ne_of_ne hab.symm hbz]
    have hstep3 : matchingSum f (mapMatching (Equiv.swap (p₂ t₀).1 (p₂ t₀).2) p₂) = -matchingSum f p₂ :=
      matchingSum_swap_pair f hp₂_is t₀
    have htotal_map : mapMatching (Equiv.swap (p₂ t₀).1 (p₂ t₀).2) p₂ =
        mapMatching (Equiv.swap a z) p := by
      rw [hp₂t₀]
      simp only [p₂, p₁, ← mapMatching_mul, hp₁t₀]
      congr 1
      ext y
      by_cases hya : y = a
      · subst hya; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbz]
      · by_cases hyb : y = b
        · subst hyb; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbz]
        · by_cases hyz : y = z
          · subst hyz
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne haz.symm hbz.symm,
              Equiv.swap_apply_of_ne_of_ne hab haz]
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hya hyb,
              Equiv.swap_apply_of_ne_of_ne hya hyz, Equiv.swap_apply_of_ne_of_ne hyb hyz]
    rw [← htotal_map, hstep3, hstep2, hstep1]
    ring
  · exact matchingSum_swap_snd_leftover hY hbdry hp t₀ hzY hz_not

/-- Swapping ANY two distinct elements `x, y ∈ Y` negates `matchingSum f p` in characteristic `3`. -/
theorem matchingSum_swap_any [CharP K 3] {n : ℕ} {Y : Finset α}
    (hY : Y.card = 2 * n + 1) {f : Finset α → K}
    (hbdry : ∀ S ⊆ Y, S.card = n - 1 → ∑ i ∈ Y \ S, f (insert i S) = 0)
    {p : Fin n → α × α} (hp : IsMatchingIn Y p)
    {x y : α} (hxY : x ∈ Y) (hyY : y ∈ Y) (hxy : x ≠ y) :
    matchingSum f (mapMatching (Equiv.swap x y) p) = -matchingSum f p := by
  have hsupp_sub : matchingSupport p ⊆ Y := by
    intro w hw
    simp only [matchingSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (hp.1 t).1
    · exact (hp.1 t).2.1
  have hrem_card : (Y \ matchingSupport p).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsupp_sub, hY, card_matchingSupport hp]; omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hz_mem : z ∈ Y \ matchingSupport p := by rw [hz_eq]; exact Finset.mem_singleton_self z
  have hzY : z ∈ Y := (Finset.mem_sdiff.mp hz_mem).1
  have hz_not : z ∉ matchingSupport p := (Finset.mem_sdiff.mp hz_mem).2
  have hmem_supp : ∀ w ∈ Y, w ≠ z → w ∈ matchingSupport p := by
    intro w hw hne
    by_contra hnot
    have : w ∈ Y \ matchingSupport p := Finset.mem_sdiff.mpr ⟨hw, hnot⟩
    rw [hz_eq, Finset.mem_singleton] at this
    exact hne this
  by_cases hxz : x = z
  · subst hxz
    rw [Equiv.swap_comm]
    exact matchingSum_swap_leftover hY hbdry hp (hmem_supp y hyY hxy.symm) hzY hz_not
  · by_cases hyz : y = z
    · subst hyz
      exact matchingSum_swap_leftover hY hbdry hp (hmem_supp x hxY hxz) hzY hz_not
    · -- Both `x, y ∈ matchingSupport p`: factor `swap x y = swap y z * swap y x * swap x z`!
      have hx_s : x ∈ matchingSupport p := hmem_supp x hxY hxz
      have hy_s : y ∈ matchingSupport p := hmem_supp y hyY hyz
      let p₁ := mapMatching (Equiv.swap x z) p
      have hswap_pres : ∀ u v : α, u ∈ Y → v ∈ Y → ∀ w ∈ Y, Equiv.swap u v w ∈ Y := by
        intro u v hu hv w hw
        by_cases hwu : w = u
        · subst hwu; simpa using hv
        · by_cases hwv : w = v
          · subst hwv; simpa using hu
          · simpa [Equiv.swap_apply_of_ne_of_ne hwu hwv] using hw
      have hp₁ : IsMatchingIn Y p₁ := isMatchingIn_mapMatching (hswap_pres x z hxY hzY) hp
      have hx_not1 : x ∉ matchingSupport p₁ := by
        rw [matchingSupport_mapMatching, Finset.mem_image]
        rintro ⟨w, hw, hwx⟩
        have hw_eq : w = z := (Equiv.swap x z).injective (hwx.trans (Equiv.swap_apply_right x z).symm)
        exact hz_not (hw_eq ▸ hw)
      have hy_s1 : y ∈ matchingSupport p₁ := by
        rw [matchingSupport_mapMatching, Finset.mem_image]
        exact ⟨y, hy_s, Equiv.swap_apply_of_ne_of_ne hxy.symm hyz⟩
      let p₂ := mapMatching (Equiv.swap y x) p₁
      have hp₂ : IsMatchingIn Y p₂ := isMatchingIn_mapMatching (hswap_pres y x hyY hxY) hp₁
      have hy_not2 : y ∉ matchingSupport p₂ := by
        rw [matchingSupport_mapMatching, Finset.mem_image]
        rintro ⟨w, hw, hwy⟩
        have hw_eq : w = x := (Equiv.swap y x).injective (hwy.trans (Equiv.swap_apply_right y x).symm)
        exact hx_not1 (hw_eq ▸ hw)
      have hz_s2 : z ∈ matchingSupport p₂ := by
        have hz_s1 : z ∈ matchingSupport p₁ := by
          rw [matchingSupport_mapMatching, Finset.mem_image]
          exact ⟨x, hx_s, Equiv.swap_apply_left x z⟩
        rw [matchingSupport_mapMatching, Finset.mem_image]
        exact ⟨z, hz_s1, Equiv.swap_apply_of_ne_of_ne (Ne.symm hyz) (Ne.symm hxz)⟩
      have h1 : matchingSum f p₁ = -matchingSum f p :=
        matchingSum_swap_leftover hY hbdry hp hx_s hzY hz_not
      have h2 : matchingSum f p₂ = -matchingSum f p₁ :=
        matchingSum_swap_leftover hY hbdry hp₁ hy_s1 hxY hx_not1
      have h3 : matchingSum f (mapMatching (Equiv.swap z y) p₂) = -matchingSum f p₂ :=
        matchingSum_swap_leftover hY hbdry hp₂ hz_s2 hyY hy_not2
      have hcomp : mapMatching (Equiv.swap z y) p₂ = mapMatching (Equiv.swap x y) p := by
        simp only [p₂, p₁, ← mapMatching_mul]
        congr 1
        ext w
        by_cases hwx : w = x
        · subst hwx; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hyz) (Ne.symm hxz)]
        · by_cases hwy : w = y
          · subst hwy; simp [Equiv.swap_apply_of_ne_of_ne hxy.symm hyz,
              Equiv.swap_apply_of_ne_of_ne hxz hxy]
          · by_cases hwz : w = z
            · subst hwz; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hxz) (Ne.symm hyz)]
            · simp [Equiv.swap_apply_of_ne_of_ne hwx hwz, Equiv.swap_apply_of_ne_of_ne hwy hwx,
                Equiv.swap_apply_of_ne_of_ne hwz hwy, Equiv.swap_apply_of_ne_of_ne hwx hwy]
      rw [← hcomp, h3, h2, h1]
      ring

/-- **Universal Characteristic-3 Matching Collapse Theorem**:
over any field `K` of characteristic `3`, for every `n ≥ 1`, any finite set `Y` of cardinality
`2 * n + 1`, and any `f : Finset α → K` in the boundary kernel on `Y`, ANY two `n`-matchings
`p, p'` in `Y` satisfy `matchingSum f p' = ± matchingSum f p`. In particular, vanishing on a
single matching implies vanishing on ALL `n`-matchings in `Y`. -/
theorem char_3_matching_collapse [CharP K 3] {n : ℕ} {Y : Finset α}
    (hY : Y.card = 2 * n + 1) {f : Finset α → K}
    (hbdry : ∀ S ⊆ Y, S.card = n - 1 → ∑ i ∈ Y \ S, f (insert i S) = 0)
    {p p' : Fin n → α × α} (hp : IsMatchingIn Y p) (hp' : IsMatchingIn Y p') :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ matchingSum f p' = (s : K) * matchingSum f p := by
  -- Extend any permutation `τ : Equiv.Perm {y // y ∈ Y}` by identity outside `Y`.
  let extPerm : Equiv.Perm {y // y ∈ Y} → Equiv.Perm α := fun τ =>
    { toFun := fun x => if hx : x ∈ Y then (τ ⟨x, hx⟩).val else x
      invFun := fun x => if hx : x ∈ Y then (τ.symm ⟨x, hx⟩).val else x
      left_inv := fun x => by
        by_cases hx : x ∈ Y
        · simp [hx]
        · simp [hx]
      right_inv := fun x => by
        by_cases hx : x ∈ Y
        · simp [hx]
        · simp [hx] }
  have hext_one : extPerm 1 = 1 := by
    ext x; by_cases hx : x ∈ Y <;> simp [extPerm]
  have hext_mul : ∀ τ₁ τ₂ : Equiv.Perm {y // y ∈ Y},
      extPerm (τ₁ * τ₂) = extPerm τ₁ * extPerm τ₂ := by
    intro τ₁ τ₂; ext x; by_cases hx : x ∈ Y <;> simp [extPerm, hx]
  have hext_swap : ∀ u v : {y // y ∈ Y},
      extPerm (Equiv.swap u v) = Equiv.swap u.val v.val := by
    intro u v; ext x
    by_cases hx : x ∈ Y
    · simp only [extPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      by_cases hxu : x = u.val
      · simp [hxu]
      · by_cases hxv : x = v.val
        · simp [hxv]
        · have h1 : (⟨x, hx⟩ : {y // y ∈ Y}) ≠ u := fun h => hxu (congrArg Subtype.val h)
          have h2 : (⟨x, hx⟩ : {y // y ∈ Y}) ≠ v := fun h => hxv (congrArg Subtype.val h)
          simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hxu hxv]
    · have hxu : x ≠ u.val := fun h => hx (h ▸ u.property)
      have hxv : x ≠ v.val := fun h => hx (h ▸ v.property)
      simp [extPerm, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  have hext_pres : ∀ (τ : Equiv.Perm {y // y ∈ Y}) (x : α), x ∈ Y → extPerm τ x ∈ Y := by
    intro τ x hx; simp [extPerm, hx]
  -- Prove by `swap_induction_on` that `matchingSum f (mapMatching (extPerm τ) q) = sign τ * matchingSum f q`.
  have hperm_act : ∀ (τ : Equiv.Perm {y // y ∈ Y}) (q : Fin n → α × α), IsMatchingIn Y q →
      matchingSum f (mapMatching (extPerm τ) q) = ((Equiv.Perm.sign τ : ℤ) : K) * matchingSum f q := by
    intro τ
    refine Equiv.Perm.swap_induction_on τ ?_ ?_
    · intro q _
      rw [hext_one, mapMatching_one, map_one]
      simp
    · intro τ' u v huv ih q hq
      rw [hext_mul, mapMatching_mul, hext_swap, map_mul, Equiv.Perm.sign_swap huv]
      have hq' : IsMatchingIn Y (mapMatching (extPerm τ') q) :=
        isMatchingIn_mapMatching (hext_pres τ') hq
      rw [matchingSum_swap_any hY hbdry hq' u.property v.property (Subtype.coe_ne_coe.mpr huv), ih q hq]
      simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
        Int.cast_one]
      ring
  -- Construct `τ : Equiv.Perm {y // y ∈ Y}` sending `p` to `p'`!
  have hsupp_sub : ∀ q : Fin n → α × α, IsMatchingIn Y q → matchingSupport q ⊆ Y := by
    intro q hq y hy
    simp only [matchingSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (hq.1 t).1
    · exact (hq.1 t).2.1
  have hrem_p : (Y \ matchingSupport p).card = 1 := by
    rw [Finset.card_sdiff_of_subset (hsupp_sub p hp), hY, card_matchingSupport hp]; omega
  have hrem_p' : (Y \ matchingSupport p').card = 1 := by
    rw [Finset.card_sdiff_of_subset (hsupp_sub p' hp'), hY, card_matchingSupport hp']; omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem_p
  obtain ⟨z', hz'_eq⟩ := Finset.card_eq_one.mp hrem_p'
  have hz_mem : z ∈ Y \ matchingSupport p := by rw [hz_eq]; exact Finset.mem_singleton_self z
  have hz'_mem : z' ∈ Y \ matchingSupport p' := by rw [hz'_eq]; exact Finset.mem_singleton_self z'
  -- Build explicit bijections `Fin n × Bool ⊕ Unit ≃ {y // y ∈ Y}` from `p` and `p'`.
  let mkEquiv : ∀ (q : Fin n → α × α) (hq : IsMatchingIn Y q) (w : α),
      (Y \ matchingSupport q = {w}) → (Fin n × Bool ⊕ Unit ≃ {y // y ∈ Y}) :=
    fun q hq w hw =>
      let hw_mem : w ∈ Y \ matchingSupport q := by rw [hw]; exact Finset.mem_singleton_self w
      let g : Fin n × Bool ⊕ Unit → {y // y ∈ Y} := fun x =>
        match x with
        | Sum.inl (t, false) => ⟨(q t).1, (hq.1 t).1⟩
        | Sum.inl (t, true) => ⟨(q t).2, (hq.1 t).2.1⟩
        | Sum.inr () => ⟨w, (Finset.mem_sdiff.mp hw_mem).1⟩
      have hg_inj : Function.Injective g := by
        intro a b hab
        have hval : (g a).val = (g b).val := congrArg Subtype.val hab
        rcases a with ⟨t₁, b₁⟩ | ⟨⟩ <;> rcases b with ⟨t₂, b₂⟩ | ⟨⟩
        · by_cases ht : t₁ = t₂
          · subst ht
            cases b₁ <;> cases b₂ <;> simp [g] at hval ⊢
            · exact ((hq.1 t₁).2.2 hval).elim
            · exact ((hq.1 t₁).2.2 hval.symm).elim
          · have hd := hq.2 t₁ t₂ ht
            cases b₁ <;> cases b₂ <;> simp [g] at hval
            · exact (hd.1 hval).elim
            · exact (hd.2.1 hval).elim
            · exact (hd.2.2.1 hval).elim
            · exact (hd.2.2.2 hval).elim
        · exfalso
          apply (Finset.mem_sdiff.mp hw_mem).2
          cases b₁ <;> simp [g] at hval <;> rw [← hval] <;> simp [matchingSupport]
        · exfalso
          apply (Finset.mem_sdiff.mp hw_mem).2
          cases b₂ <;> simp [g] at hval <;> rw [hval] <;> simp [matchingSupport]
        · rfl
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg_inj, by
          rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
            Fintype.card_unit, Fintype.card_coe, hY]
          ring⟩)
  let e1 := mkEquiv p hp z hz_eq
  let e2 := mkEquiv p' hp' z' hz'_eq
  let τ : Equiv.Perm {y // y ∈ Y} := e1.symm.trans e2
  have hmap_eq : mapMatching (extPerm τ) p = p' := by
    funext t
    have h1 : extPerm τ (p t).1 = (p' t).1 := by
      simp only [extPerm, Equiv.coe_fn_mk, (hp.1 t).1, ↓reduceDIte, τ, Equiv.trans_apply]
      have ha : (⟨(p t).1, (hp.1 t).1⟩ : {y // y ∈ Y}) = e1 (Sum.inl (t, false)) := rfl
      rw [ha, Equiv.symm_apply_apply]; rfl
    have h2 : extPerm τ (p t).2 = (p' t).2 := by
      simp only [extPerm, Equiv.coe_fn_mk, (hp.1 t).2.1, ↓reduceDIte, τ, Equiv.trans_apply]
      have hb : (⟨(p t).2, (hp.1 t).2.1⟩ : {y // y ∈ Y}) = e1 (Sum.inl (t, true)) := rfl
      rw [hb, Equiv.symm_apply_apply]; rfl
    exact Prod.ext h1 h2
  have hsign : (Equiv.Perm.sign τ : ℤ) = 1 ∨ (Equiv.Perm.sign τ : ℤ) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  refine ⟨(Equiv.Perm.sign τ : ℤ), hsign, ?_⟩
  rw [← hmap_eq, hperm_act τ p hp]

/-- Corollary: in characteristic `3`, if `f` lies in the boundary kernel on a `(2n + 1)`-set `Y`
and vanishes on ONE `n`-matching `p₀`, then `f` vanishes on EVERY `n`-matching `p` in `Y`. -/
theorem char_3_matching_zero_of_one [CharP K 3] {n : ℕ} {Y : Finset α}
    (hY : Y.card = 2 * n + 1) {f : Finset α → K}
    (hbdry : ∀ S ⊆ Y, S.card = n - 1 → ∑ i ∈ Y \ S, f (insert i S) = 0)
    {p₀ : Fin n → α × α} (hp₀ : IsMatchingIn Y p₀) (hzero : matchingSum f p₀ = 0) :
    ∀ p : Fin n → α × α, IsMatchingIn Y p → matchingSum f p = 0 := by
  intro p hp
  obtain ⟨s, _, hs⟩ := char_3_matching_collapse hY hbdry hp₀ hp
  rw [hs, hzero, mul_zero]

end MatchingCollapse

section SevenPointCoboundaryObstruction

/-- The 2-coboundary operator on 3-subsets: `(δ₂ g)(T) = ∑_{E ∈ C(T, 2)} g(E)`. -/
def coboundary2 {α K : Type*} [DecidableEq α] [CommRing K]
    (g : Finset α → K) (T : Finset α) : K :=
  ∑ E ∈ T.powersetCard 2, g E

/-- The 5-set weight functional on 3-subsets: `w_A(f) = ∑_{T ∈ C(A, 3)} f(T)`. -/
def fiveSetWeight {α K : Type*} [DecidableEq α] [CommRing K]
    (A : Finset α) (f : Finset α → K) : K :=
  ∑ T ∈ A.powersetCard 3, f T

/-- **Characteristic-3 Coboundary Vanishing**: for any 5-subset `A` and any 2-cochain `g`,
`fiveSetWeight A (coboundary2 g) = 0` over every ring of characteristic `3`. -/
theorem fiveSetWeight_coboundary2_eq_zero {α K : Type*} [DecidableEq α] [CommRing K]
    [CharP K 3] {A : Finset α} (hA : A.card = 5) (g : Finset α → K) :
    fiveSetWeight A (coboundary2 g) = 0 := by
  unfold fiveSetWeight coboundary2
  -- Rewrite as a sum over `E ∈ A.powersetCard 2` of `(count of T ∈ A.powersetCard 3 with E ⊆ T) * g E`.
  have hswap :
      ∑ T ∈ A.powersetCard 3, ∑ E ∈ T.powersetCard 2, g E =
        ∑ E ∈ A.powersetCard 2,
          ((A.powersetCard 3).filter (fun T => E ⊆ T)).card • g E := by
    have h1 : ∀ T ∈ A.powersetCard 3,
        ∑ E ∈ T.powersetCard 2, g E =
          ∑ E ∈ A.powersetCard 2, if E ⊆ T then g E else 0 := by
      intro T hT
      have hTA : T ⊆ A := (Finset.mem_powersetCard.mp hT).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext E
      simp only [Finset.mem_powersetCard, Finset.mem_filter]
      exact ⟨fun ⟨hET, hEc⟩ => ⟨⟨hET.trans hTA, hEc⟩, hET⟩,
        fun ⟨⟨_, hEc⟩, hET⟩ => ⟨hET, hEc⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
  rw [hswap]
  refine Finset.sum_eq_zero fun E hE => ?_
  have hEA : E ⊆ A := (Finset.mem_powersetCard.mp hE).1
  have hEc : E.card = 2 := (Finset.mem_powersetCard.mp hE).2
  have hcount : ((A.powersetCard 3).filter (fun T => E ⊆ T)).card = 3 := by
    have hbij : (A \ E).card = ((A.powersetCard 3).filter (fun T => E ⊆ T)).card := by
      refine Finset.card_bij (fun x _ => insert x E) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxE⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_insert x E⟩
        · exact Finset.insert_subset hxA hEA
        · rw [Finset.card_insert_of_notMem hxE, hEc]
      · intro x₁ hx₁ x₂ hx₂ heq
        have hx₁E : x₁ ∉ E := (Finset.mem_sdiff.mp hx₁).2
        have hx₂E : x₂ ∉ E := (Finset.mem_sdiff.mp hx₂).2
        have hmem : x₁ ∈ insert x₂ E := heq ▸ Finset.mem_insert_self x₁ E
        rcases Finset.mem_insert.mp hmem with rfl | h1
        · rfl
        · exact (hx₁E h1).elim
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hT3, hET⟩
        rcases Finset.mem_powersetCard.mp hT3 with ⟨hTA, hTc⟩
        have hdiff_card : (T \ E).card = 1 := by
          rw [Finset.card_sdiff_of_subset hET, hTc, hEc]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hx_mem : x ∈ T \ E := by rw [hx_eq]; exact Finset.mem_singleton_self x
        rcases Finset.mem_sdiff.mp hx_mem with ⟨hxT, hxE⟩
        refine ⟨x, Finset.mem_sdiff.mpr ⟨hTA hxT, hxE⟩, ?_⟩
        ext y
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hyE)
          · exact hxT
          · exact hET hyE
        · intro hyT
          by_cases hyE : y ∈ E
          · exact Or.inr hyE
          · left
            have : y ∈ T \ E := Finset.mem_sdiff.mpr ⟨hyT, hyE⟩
            rw [hx_eq, Finset.mem_singleton] at this
            exact this
    rw [← hbij, Finset.card_sdiff_of_subset hEA, hA, hEc]
  rw [hcount, nsmul_eq_mul, CharP.cast_eq_zero K 3, zero_mul]

/-- `fiveSetWeight` commutes with any ring homomorphism `φ : F →+* K`. -/
theorem fiveSetWeight_map {α F K : Type*} [DecidableEq α] [CommRing F] [CommRing K]
    (φ : F →+* K) (A : Finset α) (f : Finset α → F) :
    fiveSetWeight A (fun T => φ (f T)) = φ (fiveSetWeight A f) := by
  simp [fiveSetWeight, map_sum]

/-- Every constant function on `n`-subsets (`n ≥ 1`) has vanishing `matchingSum` over any field. -/
theorem matchingSum_const_eq_zero {α K : Type*} [DecidableEq α] [Field K] {n : ℕ} (hn : 1 ≤ n)
    (c : K) (p : Fin n → α × α) :
    matchingSum (fun _ => c) p = 0 := by
  let t₀ : Fin n := ⟨0, hn⟩
  let F0 : Finset (Fin n → Bool) := Finset.univ.filter (fun σ => σ t₀ = false)
  let F1 : Finset (Fin n → Bool) := Finset.univ.filter (fun σ => σ t₀ = true)
  have hsplit : matchingSum (fun _ => c) p =
      (∑ σ ∈ F0, matchingSign (K := K) σ * c) + (∑ σ ∈ F1, matchingSign (K := K) σ * c) := by
    unfold matchingSum
    rw [← Finset.sum_union]
    · congr 1
      ext σ
      simp only [F0, F1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      cases σ t₀ <;> simp
    · rw [Finset.disjoint_left]
      intro σ h0 h1
      simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      rw [h0] at h1
      exact Bool.noConfusion h1
  have hneg : ∑ σ ∈ F1, matchingSign (K := K) σ * c =
      -(∑ σ ∈ F0, matchingSign (K := K) σ * c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun σ _ => Function.update σ t₀ false) ?_ ?_ ?_ ?_
    · intro σ _
      simp [F0]
    · intro σ₁ h₁ σ₂ h₂ heq
      simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      funext r
      by_cases hr : r = t₀
      · subst hr; rw [h₁, h₂]
      · have := congrFun heq r
        simpa [Function.update_of_ne hr] using this
    · intro σ hσ
      simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨Function.update σ t₀ true, by simp [F1], ?_⟩
      funext r
      by_cases hr : r = t₀
      · subst hr; simp [hσ]
      · simp [Function.update_of_ne hr]
    · intro σ hσ
      simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hupd : Function.update σ t₀ false = Function.update σ t₀ (!σ t₀) := by
        simp [hσ]
      rw [hupd, matchingSign_update_not (K := K) σ t₀]
      ring
  rw [hsplit, hneg, add_neg_cancel]

/-- **Exact 7-Point Coboundary Obstruction in Characteristic `3`**:
over any field `K` of characteristic `3`, the constant `1` function on 3-subsets lies in the
kernel of ALL 3-matchings on any 7-set `Y`, yet has `fiveSetWeight A 1 = 1 ≠ 0` on every
5-subset `A ⊆ Y` (and therefore is NOT a 2-coboundary `coboundary2 g` on `A`). -/
theorem const_one_in_matching_kernel_and_not_coboundary {α K : Type*} [DecidableEq α]
    [Field K] [CharP K 3] {Y A : Finset α} (hA : A.card = 5) :
    (∀ p : Fin 3 → α × α, IsMatchingIn Y p → matchingSum (fun _ => (1 : K)) p = 0) ∧
    fiveSetWeight A (fun _ => (1 : K)) = 1 ∧
    ¬ ∃ g : Finset α → K, ∀ T ∈ A.powersetCard 3, coboundary2 g T = (1 : K) := by
  have hw : fiveSetWeight A (fun _ => (1 : K)) = 1 := by
    unfold fiveSetWeight
    rw [Finset.sum_const, Finset.card_powersetCard, hA]
    have hchoose : Nat.choose 5 3 = 10 := by decide
    rw [hchoose, nsmul_eq_mul, mul_one]
    have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
    have h10 : ((10 : ℕ) : K) = (3 : K) * 3 + 1 := by norm_num
    rw [h10, h3]
    ring
  refine ⟨fun p _ => matchingSum_const_eq_zero (by omega) 1 p, hw, ?_⟩
  rintro ⟨g, hg⟩
  have h0 : fiveSetWeight A (coboundary2 g) = 0 := fiveSetWeight_coboundary2_eq_zero hA g
  have heq : fiveSetWeight A (coboundary2 g) = fiveSetWeight A (fun _ => (1 : K)) :=
    Finset.sum_congr rfl fun T hT => hg T hT
  rw [heq, hw] at h0
  exact one_ne_zero h0

end SevenPointCoboundaryObstruction

end TruthMines.FanSubfieldObstruction
