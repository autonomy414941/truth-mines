module

public import TruthMines.Results.ApproxUnionClosed.FrequencyBounds

@[expose] public section

/-!
# Disjoint-Block Extremal Constructions and Upper Bounds for Approximate Union-Closed Constants

This module constructs arbitrary-size finite `c`-approximate (`k`-)union-closed set systems with
small maximum element frequency, proving complementary upper bounds on universal frequency
constants across `c = 1 / m^{k-1}` (`m ≥ 1`):

1. `disjointBlockFamily m 𝒢`: Given `m ≥ 1` and any empty-set-free template family
   `𝒢 : Finset (Finset β)` (`∅ ∉ 𝒢`), tagging `𝒢` across `m` disjoint copies of `β` produces a
   family of size `m |𝒢|` with:
   - `elemFreq (disjointBlockFamily m 𝒢) (r, b) = elemFreq 𝒢 b / m` for every `(r, b)`,
   - `IsApproxKUnionClosed k (c₀ / m^{k - 1}) (disjointBlockFamily m 𝒢)` whenever
     `IsApproxKUnionClosed k c₀ 𝒢` (for `k = 2`: `IsApproxUnionClosed (c₀ / m)`).
2. `nonemptySubsetsFamily d`: The family of all `2^d - 1` nonempty subsets of `Fin d` (`d ≥ 1`)
   is union-closed (`IsUnionClosed`, hence `IsKUnionClosed k` for all `k ≥ 1`) and every element
   has frequency `2^{d - 1} / (2^d - 1) = 1/2 + 1 / (2 (2^d - 1))`.
3. `exists_approxKUnionClosed_max_freq_lt` & `exists_approxUnionClosed_max_freq_lt`:
   For every `m ≥ 1`, `k ≥ 2`, `ε > 0`, and `N : ℕ`, there exists a `(1 / m^{k - 1})`-approximate
   `k`-union-closed family `ℱ` with `N ≤ |ℱ|` whose elements all have frequency `< 1 / (2 m) + ε`.
4. `approxKUnionClosedConst_le_one_div_two_mul` & `approxUnionClosedConst_inv_nat_le`:
   Consequently, `approxKUnionClosedConst k (1 / m^{k - 1}) ≤ 1 / (2 m)` and
   `approxUnionClosedConst (1 / m) ≤ 1 / (2 m)` for every `m ≥ 1`, proving that any universal
   frequency constant for `c`-approximate union-closed families necessarily tends to `0` at least
   as fast as `O(c)` as `c → 0⁺` (and sandwiching the `c = 1/2` constant in `(97/1000, 1/4]`).
-/

set_option autoImplicit false

namespace TruthMines.Results.ApproxUnionClosed

open Real Set

/-! ### Section 1: Disjoint-universe `m`-block amplification -/

/-- Embed `A : Finset β` into the `r`-th disjoint copy `{r} × β`. -/
def tagBlockSet {β : Type*} [DecidableEq β] {m : ℕ} (r : Fin m) (A : Finset β) :
    Finset (Fin m × β) :=
  A.image (fun b => (r, b))

/-- Disjoint `m`-block amplification of a finite set family `𝒢 : Finset (Finset β)`. -/
def disjointBlockFamily {β : Type*} [DecidableEq β] (m : ℕ) (𝒢 : Finset (Finset β)) :
    Finset (Finset (Fin m × β)) :=
  ((Finset.univ : Finset (Fin m)) ×ˢ 𝒢).image (fun p => tagBlockSet p.1 p.2)

lemma mem_tagBlockSet {β : Type*} [DecidableEq β] {m : ℕ}
    {r r' : Fin m} {A : Finset β} {b : β} :
    (r', b) ∈ tagBlockSet r A ↔ r' = r ∧ b ∈ A := by
  simp only [tagBlockSet, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨b', hb', hr, hb⟩
    subst hr hb
    exact ⟨rfl, hb'⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨b, hb, rfl, rfl⟩

lemma tagBlockSet_inj_of_nonempty {β : Type*} [DecidableEq β] {m : ℕ}
    {r₁ r₂ : Fin m} {A₁ A₂ : Finset β} (hA₁ : A₁.Nonempty)
    (heq : tagBlockSet r₁ A₁ = tagBlockSet r₂ A₂) :
    r₁ = r₂ ∧ A₁ = A₂ := by
  rcases hA₁ with ⟨b₀, hb₀⟩
  have hmem₀ : (r₁, b₀) ∈ tagBlockSet r₂ A₂ := by
    rw [← heq, mem_tagBlockSet]
    exact ⟨rfl, hb₀⟩
  have hr : r₁ = r₂ := (mem_tagBlockSet.mp hmem₀).1
  subst hr
  refine ⟨rfl, ?_⟩
  ext b
  have hiff : (r₁, b) ∈ tagBlockSet r₁ A₁ ↔ (r₁, b) ∈ tagBlockSet r₁ A₂ := by rw [heq]
  simpa [mem_tagBlockSet] using hiff

lemma disjointBlockFamily_card {β : Type*} [DecidableEq β] (m : ℕ)
    {𝒢 : Finset (Finset β)} (hno_empty : ∅ ∉ 𝒢) :
    (disjointBlockFamily m 𝒢).card = m * 𝒢.card := by
  unfold disjointBlockFamily
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product]
  · intro p₁ hp₁ p₂ _ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁
    have hne₁ : p₁.2.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hno_empty (h ▸ hp₁.2))
    rcases tagBlockSet_inj_of_nonempty hne₁ heq with ⟨hr, hA⟩
    exact Prod.ext hr hA

lemma disjointBlockFamily_elemFreq {β : Type*} [DecidableEq β] {m : ℕ} (hm : 1 ≤ m)
    {𝒢 : Finset (Finset β)} (hno_empty : ∅ ∉ 𝒢) (r : Fin m) (b : β) :
    elemFreq (disjointBlockFamily m 𝒢) (r, b) = elemFreq 𝒢 b / (m : ℝ) := by
  unfold elemFreq
  rw [disjointBlockFamily_card m hno_empty, Nat.cast_mul]
  have hfilt_card :
      ((disjointBlockFamily m 𝒢).filter (fun F => (r, b) ∈ F)).card =
        (𝒢.filter (fun A => b ∈ A)).card := by
    refine Finset.card_bij (fun (F : Finset (Fin m × β)) _ => F.image Prod.snd) ?_ ?_ ?_
    · intro F hF
      rw [Finset.mem_filter] at hF ⊢
      rcases Finset.mem_image.mp hF.1 with ⟨⟨r', A⟩, hp, rfl⟩
      rw [Finset.mem_product] at hp
      rcases mem_tagBlockSet.mp hF.2 with ⟨rfl, hbA⟩
      have himg : (tagBlockSet r A).image Prod.snd = A := by
        ext x
        simp [tagBlockSet]
      rw [himg]
      exact ⟨hp.2, hbA⟩
    · intro F₁ hF₁ F₂ hF₂ heq_img
      rw [Finset.mem_filter] at hF₁ hF₂
      rcases Finset.mem_image.mp hF₁.1 with ⟨⟨r₁, A₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hF₂.1 with ⟨⟨r₂, A₂⟩, _, rfl⟩
      rcases mem_tagBlockSet.mp hF₁.2 with ⟨rfl, _⟩
      rcases mem_tagBlockSet.mp hF₂.2 with ⟨rfl, _⟩
      have h1 : (tagBlockSet r A₁).image Prod.snd = A₁ := by ext x; simp [tagBlockSet]
      have h2 : (tagBlockSet r A₂).image Prod.snd = A₂ := by ext x; simp [tagBlockSet]
      rw [h1, h2] at heq_img
      rw [heq_img]
    · intro A hA
      rw [Finset.mem_filter] at hA
      refine ⟨tagBlockSet r A, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨(r, A), Finset.mem_product.mpr ⟨Finset.mem_univ r, hA.1⟩, rfl⟩, ?_⟩
        rw [mem_tagBlockSet]
        exact ⟨rfl, hA.2⟩
      · ext x; simp [tagBlockSet]
  rw [hfilt_card]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  by_cases hG0 : (𝒢.card : ℝ) = 0
  · simp [hG0]
  · field_simp [hm_ne, hG0]

lemma tupleUnion_tagBlockSet {β : Type*} [DecidableEq β] {m k : ℕ}
    (r : Fin m) (u : Fin k → Finset β) :
    tupleUnion (fun i => tagBlockSet r (u i)) = tagBlockSet r (tupleUnion u) := by
  ext ⟨r', b⟩
  simp only [tupleUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_tagBlockSet]
  constructor
  · rintro ⟨i, rfl, hbi⟩
    exact ⟨rfl, i, hbi⟩
  · rintro ⟨rfl, i, hbi⟩
    exact ⟨i, rfl, hbi⟩

/-- Disjoint `m`-block amplification preserves approximate `k`-union-closedness with parameter
`c₀ / m^{k - 1}` while dividing all element frequencies by `m`. -/
theorem disjointBlockFamily_isApproxKUnionClosed {β : Type*} [DecidableEq β]
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {c₀ : ℝ}
    {𝒢 : Finset (Finset β)} (hno_empty : ∅ ∉ 𝒢)
    (happrox : IsApproxKUnionClosed k c₀ 𝒢) :
    IsApproxKUnionClosed k (c₀ / (m : ℝ) ^ (k - 1)) (disjointBlockFamily m 𝒢) := by
  unfold IsApproxKUnionClosed at happrox ⊢
  rw [disjointBlockFamily_card m hno_empty, Nat.cast_mul, mul_pow]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hpow_split : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ']
  have hlhs : (c₀ / (m : ℝ) ^ (k - 1)) * ((m : ℝ) ^ k * (𝒢.card : ℝ) ^ k) =
      (m : ℝ) * (c₀ * (𝒢.card : ℝ) ^ k) := by
    rw [hpow_split]
    have hmp_ne : (m : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hm_ne
    field_simp [hmp_ne]
  rw [hlhs]
  have hmul := mul_le_mul_of_nonneg_left happrox (le_of_lt hm_pos)
  refine le_trans hmul ?_
  -- Inject `(Fin m) × {u ∈ 𝒢^k | tupleUnion u ∈ 𝒢}` into `{(F_i) ∈ ℱ^k | tupleUnion F ∈ ℱ}`:
  let goodG := (Fintype.piFinset (fun _ : Fin k => 𝒢)).filter (fun u => tupleUnion u ∈ 𝒢)
  let goodF := (Fintype.piFinset (fun _ : Fin k => disjointBlockFamily m 𝒢)).filter
    (fun v => tupleUnion v ∈ disjointBlockFamily m 𝒢)
  suffices hcard_le : m * goodG.card ≤ goodF.card by
    exact_mod_cast hcard_le
  have hprod_card : ((Finset.univ : Finset (Fin m)) ×ˢ goodG).card = m * goodG.card := by
    simp [Finset.card_product]
  rw [← hprod_card]
  refine Finset.card_le_card_of_injOn
    (fun (p : Fin m × (Fin k → Finset β)) => fun i => tagBlockSet p.1 (p.2 i)) ?_ ?_
  · intro ⟨r, u⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rcases Finset.mem_filter.mp hp.2 with ⟨hu_pi, hu_in⟩
    rw [Fintype.mem_piFinset] at hu_pi
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · intro i
      exact Finset.mem_image.mpr ⟨(r, u i), Finset.mem_product.mpr ⟨Finset.mem_univ r, hu_pi i⟩, rfl⟩
    · rw [tupleUnion_tagBlockSet]
      exact Finset.mem_image.mpr ⟨(r, tupleUnion u),
        Finset.mem_product.mpr ⟨Finset.mem_univ r, hu_in⟩, rfl⟩
  · intro ⟨r₁, u₁⟩ hp₁ ⟨r₂, u₂⟩ _ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁
    rcases Finset.mem_filter.mp hp₁.2 with ⟨hu₁_pi, _⟩
    rw [Fintype.mem_piFinset] at hu₁_pi
    have i₀ : Fin k := ⟨0, by omega⟩
    have hne₀ : (u₁ i₀).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun h => hno_empty (h ▸ hu₁_pi i₀))
    have heq₀ : tagBlockSet r₁ (u₁ i₀) = tagBlockSet r₂ (u₂ i₀) := congrFun heq i₀
    have hr : r₁ = r₂ := (tagBlockSet_inj_of_nonempty hne₀ heq₀).1
    subst hr
    refine Prod.ext rfl (funext ?_)
    intro i
    have hne_i : (u₁ i).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun h => hno_empty (h ▸ hu₁_pi i))
    exact (tagBlockSet_inj_of_nonempty hne_i (congrFun heq i)).2

/-! ### Section 2: Nonempty Boolean subsets template `nonemptySubsetsFamily d` -/

/-- All `2^d - 1` nonempty subsets of `Fin d`. -/
def nonemptySubsetsFamily (d : ℕ) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Finset (Fin d))).erase ∅

lemma empty_notMem_nonemptySubsetsFamily (d : ℕ) :
    ∅ ∉ nonemptySubsetsFamily d :=
  Finset.notMem_erase ∅ _

lemma nonemptySubsetsFamily_isUnionClosed (d : ℕ) :
    IsUnionClosed (nonemptySubsetsFamily d) := by
  intro A hA B _
  rw [nonemptySubsetsFamily, Finset.mem_erase] at hA ⊢
  refine ⟨?_, Finset.mem_univ _⟩
  intro hun
  exact hA.1 (Finset.union_eq_empty.mp hun).1

lemma nonemptySubsetsFamily_card (d : ℕ) :
    (nonemptySubsetsFamily d).card = 2 ^ d - 1 := by
  unfold nonemptySubsetsFamily
  rw [Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

lemma nonemptySubsetsFamily_elemFreq {d : ℕ} (_hd : 1 ≤ d) (b : Fin d) :
    elemFreq (nonemptySubsetsFamily d) b =
      ((2 : ℝ) ^ (d - 1)) / ((2 : ℝ) ^ d - 1) := by
  unfold elemFreq
  have h1_le_pow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  rw [nonemptySubsetsFamily_card d, Nat.cast_sub h1_le_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  congr 1
  -- `{A ∈ nonemptySubsetsFamily d | b ∈ A}` is in bijection with `(Finset.univ.erase b).powerset`:
  have hfilt_eq :
      (nonemptySubsetsFamily d).filter (fun A => b ∈ A) =
        ((Finset.univ : Finset (Fin d)).erase b).powerset.image (insert b) := by
    ext A
    simp only [nonemptySubsetsFamily, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨_, hbA⟩
      refine ⟨A.erase b, ?_, Finset.insert_erase hbA⟩
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxb, _⟩
      exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩
    · rintro ⟨S, _, rfl⟩
      exact ⟨Finset.insert_ne_empty b S, Finset.mem_insert_self b S⟩
  rw [hfilt_eq, Finset.card_image_of_injOn]
  · rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    have hb₁ : b ∉ S₁ := fun hm => (Finset.mem_erase.mp (hS₁ hm)).1 rfl
    have hb₂ : b ∉ S₂ := fun hm => (Finset.mem_erase.mp (hS₂ hm)).1 rfl
    have h1 : (insert b S₁).erase b = S₁ := Finset.erase_insert hb₁
    have h2 : (insert b S₂).erase b = S₂ := Finset.erase_insert hb₂
    rw [← h1, ← h2, heq]

/-! ### Section 3: Arbitrary-size upper-bound constructions and constant bounds -/

/-- For every `m ≥ 1`, `k ≥ 2`, `ε > 0`, and `N : ℕ`, there exists an explicit finite family
`ℱ` of cardinality `≥ N` that is `(1 / m^{k - 1})`-approximate `k`-union-closed and satisfies
`elemFreq ℱ x < 1 / (2 m) + ε` for **every** element `x`. -/
theorem exists_approxKUnionClosed_max_freq_lt (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (α : Type) (_ : DecidableEq α) (ℱ : Finset (Finset α)),
      N ≤ ℱ.card ∧
      IsApproxKUnionClosed k (1 / (m : ℝ) ^ (k - 1)) ℱ ∧
      ∀ x : α, elemFreq ℱ x < 1 / (2 * (m : ℝ)) + ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let T : ℕ := max (N + 1) (Nat.ceil (1 / (2 * (m : ℝ) * ε)) + 2)
  let d : ℕ := T + 1
  have hd1 : 1 ≤ d := by dsimp [d, T]; omega
  -- Note `2^d ≥ d + 1`? In fact `2^n > n` for all `n` (`Nat.lt_two_pow_self`), so `2^d - 1 ≥ T`!
  have h2d_gt : d < 2 ^ d := Nat.lt_two_pow_self
  have hcard_G : T ≤ 2 ^ d - 1 := by omega
  let 𝒢 := nonemptySubsetsFamily d
  let ℱ := disjointBlockFamily m 𝒢
  refine ⟨Fin m × Fin d, inferInstance, ℱ, ?_, ?_, ?_⟩
  · rw [disjointBlockFamily_card m (empty_notMem_nonemptySubsetsFamily d),
      nonemptySubsetsFamily_card d]
    have hNT : N ≤ T := le_trans (Nat.le_succ N) (le_max_left _ _)
    calc N ≤ 1 * T := by simp [hNT]
      _ ≤ m * (2 ^ d - 1) := Nat.mul_le_mul hm hcard_G
  · have huc := (nonemptySubsetsFamily_isUnionClosed d).isKUnionClosed (k := k) (by omega)
    exact disjointBlockFamily_isApproxKUnionClosed hm (by omega)
      (empty_notMem_nonemptySubsetsFamily d) huc.isApproxKUnionClosed_one
  · rintro ⟨r, b⟩
    rw [disjointBlockFamily_elemFreq hm (empty_notMem_nonemptySubsetsFamily d) r b,
      nonemptySubsetsFamily_elemFreq hd1 b]
    have hpow_d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega) with ⟨d', hd'⟩
      rw [hd']
      simp [pow_succ']
    have h2d1_pos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by
      have hT_ge2 : 2 ≤ T := le_trans (Nat.le_add_left 2 _) (le_max_right _ _)
      have : (2 : ℝ) ≤ (2 : ℝ) ^ d - 1 := by
        have hnat : 2 ≤ 2 ^ d - 1 := le_trans hT_ge2 hcard_G
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        have hcast : ((2 ^ d - 1 : ℕ) : ℝ) = (2 : ℝ) ^ d - 1 := by
          rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hnat
      linarith
    have hid : ((2 : ℝ) ^ (d - 1) / ((2 : ℝ) ^ d - 1)) / (m : ℝ) =
        1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ) * ((2 : ℝ) ^ d - 1)) := by
      let D : ℝ := (2 : ℝ) ^ d - 1
      have hD_ne : D ≠ 0 := ne_of_gt h2d1_pos
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hnum : (2 : ℝ) ^ (d - 1) = (D + 1) / 2 := by dsimp [D]; linarith [hpow_d]
      change ((2 : ℝ) ^ (d - 1) / D) / (m : ℝ) = 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ) * D)
      rw [hnum]
      field_simp [hm_ne, hD_ne]
    rw [hid]
    suffices hrem : 1 / (2 * (m : ℝ) * ((2 : ℝ) ^ d - 1)) < ε by linarith
    rw [div_lt_iff₀ (by positivity)]
    have hceil_lt : 1 / (2 * (m : ℝ) * ε) < ((2 : ℝ) ^ d - 1) := by
      have h1 : 1 / (2 * (m : ℝ) * ε) ≤ (Nat.ceil (1 / (2 * (m : ℝ) * ε)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / (2 * (m : ℝ) * ε)) + 1 < 2 ^ d - 1 :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hcard_G)
      have h1_pow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have hcast : ((2 ^ d - 1 : ℕ) : ℝ) = (2 : ℝ) ^ d - 1 := by
        rw [Nat.cast_sub h1_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [← hcast]
      have h2_cast : ((Nat.ceil (1 / (2 * (m : ℝ) * ε)) : ℝ) + 1) < ((2 ^ d - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2
      linarith
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * (m : ℝ) * ε)).mp hceil_lt
    nlinarith

/-- Specialization to `k = 2`: for every `m ≥ 1`, `ε > 0`, and `N : ℕ`, there exists a
`(1 / m)`-approximate union-closed family of size `≥ N` with all element frequencies
`< 1 / (2 m) + ε`. -/
theorem exists_approxUnionClosed_max_freq_lt (m : ℕ) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (α : Type) (_ : DecidableEq α) (ℱ : Finset (Finset α)),
      N ≤ ℱ.card ∧
      IsApproxUnionClosed (1 / (m : ℝ)) ℱ ∧
      ∀ x : α, elemFreq ℱ x < 1 / (2 * (m : ℝ)) + ε := by
  rcases exists_approxKUnionClosed_max_freq_lt m 2 hm (by decide) hε N with
    ⟨α, hdec, ℱ, hcard, happrox, hfreq⟩
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at happrox
  exact ⟨α, hdec, ℱ, hcard, (isApproxKUnionClosed_two_iff _ ℱ).mp happrox, hfreq⟩

/-- Upper bound on the entropy constant: `approxKUnionClosedConst k (1 / m^{k - 1}) ≤ 1 / (2 m)`
for every `m ≥ 1` and `k ≥ 2`. -/
theorem approxKUnionClosedConst_le_one_div_two_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    approxKUnionClosedConst k (1 / (m : ℝ) ^ (k - 1)) ≤ 1 / (2 * (m : ℝ)) := by
  by_contra hgt
  have hgt' : 1 / (2 * (m : ℝ)) < approxKUnionClosedConst k (1 / (m : ℝ) ^ (k - 1)) :=
    lt_of_not_ge hgt
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc0 : 0 < 1 / (m : ℝ) ^ (k - 1) := by positivity
  have hc1 : 1 / (m : ℝ) ^ (k - 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hm_ge1
  let ε : ℝ := (approxKUnionClosedConst k (1 / (m : ℝ) ^ (k - 1)) - 1 / (2 * (m : ℝ))) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  rcases exists_card_threshold_approxKUnionClosed hk hc0 hc1 hε with ⟨N₀, hN₀⟩
  rcases exists_approxKUnionClosed_max_freq_lt m k hm hk hε N₀ with
    ⟨α, hdec, ℱ, hcard, happrox, hfreq_ub⟩
  rcases @hN₀ α hdec ℱ happrox hcard with ⟨a, _, hfreq_lb⟩
  have hub_a := hfreq_ub a
  dsimp [ε] at hfreq_lb hub_a
  linarith

/-- Specialization to `k = 2`: `approxUnionClosedConst (1 / m) ≤ 1 / (2 m)` for all `m ≥ 1`. -/
theorem approxUnionClosedConst_inv_nat_le {m : ℕ} (hm : 1 ≤ m) :
    approxUnionClosedConst (1 / (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
  simpa using approxKUnionClosedConst_le_one_div_two_mul (m := m) (k := 2) hm (by decide)

/-- Quantitative two-sided sandwich at `c = 1/2`:
`97 / 1000 < approxUnionClosedConst (1 / 2) ≤ 1 / 4`. -/
theorem approxUnionClosedConst_1_div_2_sandwich :
    (97 : ℝ) / 1000 < approxUnionClosedConst (1 / 2) ∧
      approxUnionClosedConst (1 / 2) ≤ 1 / 4 := by
  refine ⟨approxUnionClosedConst_1_div_2_gt, ?_⟩
  have h := approxUnionClosedConst_inv_nat_le (m := 2) (by decide)
  norm_num at h ⊢
  exact h

end TruthMines.Results.ApproxUnionClosed
