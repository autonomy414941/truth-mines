module

public import TruthMines.Results.IdentityFreeDimension.Defs
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Identity-free commutative algebras: counting labellings

Relations between the two labelling counts of `Defs.lean`.

* `wc_eq_sum_sc`: `wc L` is the zeta transform of `sc` over the subsets of `L`.
* `sc_eq_alternating_sum`: Möbius inversion of the previous identity on the Boolean lattice.
* `wc_eq_zero_of_letter_notMem`: a tree with a letter outside `L` has no labelling by `L`.
* `exists_compress`: the label set can be renumbered order-preservingly onto an initial segment,
  so that `wc L` becomes `wc (range k)` of the relabelled tree.
-/

namespace TruthMines.Results.IdentityFreeDimension

open Finset

/-! ### Zeta transform -/

/-- Enlarging the summation ranges of a triple sum whose summand is supported on `K`. -/
private lemma sum_triple_extend {K L : Finset ℕ} (hK : K ⊆ L) (ρ : ℕ)
    (f : ℕ → Finset ℕ → Finset ℕ → ℤ)
    (hf : ∀ l A B, ¬(l ∈ K ∧ A ⊆ K ∧ B ⊆ K) → f l A B = 0) :
    ∑ l ∈ K with ρ ≤ l, ∑ A ∈ K.powerset, ∑ B ∈ K.powerset, f l A B =
      ∑ l ∈ L with ρ ≤ l, ∑ A ∈ L.powerset, ∑ B ∈ L.powerset, f l A B := by
  have hP : K.powerset ⊆ L.powerset := Finset.powerset_mono.2 hK
  have hF : K.filter (ρ ≤ ·) ⊆ L.filter (ρ ≤ ·) := Finset.filter_subset_filter _ hK
  calc ∑ l ∈ K with ρ ≤ l, ∑ A ∈ K.powerset, ∑ B ∈ K.powerset, f l A B
      = ∑ l ∈ K with ρ ≤ l, ∑ A ∈ K.powerset, ∑ B ∈ L.powerset, f l A B := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun A _ =>
          Finset.sum_subset hP ?_
        intro B _ hB
        exact hf l A B fun h => hB (Finset.mem_powerset.2 h.2.2)
    _ = ∑ l ∈ K with ρ ≤ l, ∑ A ∈ L.powerset, ∑ B ∈ L.powerset, f l A B := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_subset hP ?_
        intro A _ hA
        exact Finset.sum_eq_zero fun B _ => hf l A B fun h => hA (Finset.mem_powerset.2 h.2.1)
    _ = ∑ l ∈ L with ρ ≤ l, ∑ A ∈ L.powerset, ∑ B ∈ L.powerset, f l A B := by
        refine Finset.sum_subset hF ?_
        intro l hl hlK
        exact Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => hf l A B fun h =>
          hlK (Finset.mem_filter.2 ⟨h.1, (Finset.mem_filter.1 hl).2⟩)

/-- zeta transform -/
theorem wc_eq_sum_sc (L : Finset ℕ) (t : FreeMagma ℕ) (ρ : ℕ) :
    wc L t ρ = ∑ K ∈ L.powerset, sc t K ρ := by
  induction t using FreeMagma.rec generalizing ρ with
  | of a =>
    simp only [wc, sc]
    by_cases h : a = ρ
    · simp [h]
    · simp [h]
  | mul x y ihx ihy =>
    have key : ∀ K ∈ L.powerset, sc (FreeMagma.mul x y) K ρ =
        ∑ l ∈ L with ρ ≤ l, ∑ A ∈ L.powerset, ∑ B ∈ L.powerset,
          if A ∪ B ∪ {l} = K then sc x A l * sc y B l else 0 := by
      intro K hK
      rw [sc]
      refine sum_triple_extend (Finset.mem_powerset.1 hK) ρ
        (fun l A B => if A ∪ B ∪ {l} = K then sc x A l * sc y B l else 0) ?_
      intro l A B h
      show (if A ∪ B ∪ {l} = K then sc x A l * sc y B l else 0) = 0
      rw [ite_eq_right]
      intro hK'
      apply h
      rw [← hK']
      exact ⟨Finset.mem_union_right _ (Finset.mem_singleton_self l),
        Finset.subset_union_left.trans Finset.subset_union_left,
        Finset.subset_union_right.trans Finset.subset_union_left⟩
    rw [Finset.sum_congr rfl key, wc]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [ihx, ihy, Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Finset.sum_ite_eq, ite_eq_left]
    rw [Finset.mem_powerset] at hA hB ⊢
    exact Finset.union_subset (Finset.union_subset hA hB)
      (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 hl).1)

/-! ### Möbius inversion -/

private lemma neg_one_pow_sub_eq {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1) ^ a * (-1) ^ b := by
  have hb : (-1 : ℤ) ^ b * (-1) ^ b = 1 := by rw [← mul_pow]; simp
  have ha : (-1 : ℤ) ^ a = (-1) ^ (a - b) * (-1) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [ha, mul_assoc, hb, mul_one]

/-- The alternating sum over an interval of the Boolean lattice. -/
private lemma sum_interval_neg_one_pow {K' K : Finset ℕ} (h : K' ⊆ K) :
    ∑ L ∈ K.powerset with K' ⊆ L, (-1 : ℤ) ^ (K.card - L.card) = if K' = K then 1 else 0 := by
  have himg : K.powerset.filter (K' ⊆ ·) = (K \ K').powerset.image (K' ∪ ·) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hLK, hK'L⟩
      exact ⟨L \ K', Finset.sdiff_subset_sdiff hLK (Finset.Subset.refl _),
        Finset.union_sdiff_of_subset hK'L⟩
    · rintro ⟨M, hM, rfl⟩
      exact ⟨Finset.union_subset h (hM.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  have hdisj : ∀ M ∈ (K \ K').powerset, Disjoint K' M := fun M hM =>
    Finset.disjoint_of_subset_right (Finset.mem_powerset.1 hM) Finset.disjoint_sdiff
  have hinj : Set.InjOn (K' ∪ ·) ((K \ K').powerset : Set (Finset ℕ)) := by
    intro M hM N hN hMN
    have hMN' : K' ∪ M = K' ∪ N := hMN
    rw [← Finset.union_sdiff_cancel_left (hdisj M (Finset.mem_coe.1 hM)), hMN',
      Finset.union_sdiff_cancel_left (hdisj N (Finset.mem_coe.1 hN))]
  have hterm : ∀ M ∈ (K \ K').powerset,
      (-1 : ℤ) ^ (K.card - (K' ∪ M).card) = (-1) ^ (K \ K').card * (-1) ^ M.card := by
    intro M hM
    have h1 : (K \ K').card = K.card - K'.card := Finset.card_sdiff_of_subset h
    have h2 : M.card ≤ (K \ K').card := Finset.card_le_card (Finset.mem_powerset.1 hM)
    have h3 : K'.card ≤ K.card := Finset.card_le_card h
    rw [Finset.card_union_of_disjoint (hdisj M hM), ← neg_one_pow_sub_eq h2]
    congr 1
    omega
  rw [himg, Finset.sum_image hinj]
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
  by_cases hKK : K' = K
  · subst hKK
    simp
  · rw [ite_eq_right hKK, ite_eq_right, mul_zero]
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact fun hsub => hKK (Finset.Subset.antisymm h hsub)

/-- Möbius inversion on the Boolean lattice -/
theorem sc_eq_alternating_sum (K : Finset ℕ) (t : FreeMagma ℕ) (ρ : ℕ) :
    sc t K ρ = ∑ L ∈ K.powerset, (-1 : ℤ) ^ (K.card - L.card) * wc L t ρ := by
  calc sc t K ρ
      = (∑ L ∈ K.powerset with K ⊆ L, (-1 : ℤ) ^ (K.card - L.card)) * sc t K ρ := by
        rw [sum_interval_neg_one_pow (Finset.Subset.refl K), ite_eq_left rfl, one_mul]
    _ = ∑ K' ∈ K.powerset,
          (∑ L ∈ K.powerset with K' ⊆ L, (-1 : ℤ) ^ (K.card - L.card)) * sc t K' ρ := by
        symm
        refine Finset.sum_eq_single K ?_ ?_
        · intro K' hK' hne
          rw [sum_interval_neg_one_pow (Finset.mem_powerset.1 hK'), ite_eq_right hne, zero_mul]
        · intro h
          exact absurd (Finset.mem_powerset_self K) h
    _ = ∑ K' ∈ K.powerset, ∑ L ∈ K.powerset with K' ⊆ L,
          (-1 : ℤ) ^ (K.card - L.card) * sc t K' ρ := by
        refine Finset.sum_congr rfl fun K' _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ L ∈ K.powerset, ∑ K' ∈ L.powerset, (-1 : ℤ) ^ (K.card - L.card) * sc t K' ρ := by
        symm
        refine Finset.sum_comm' ?_
        intro L K'
        simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun ⟨hL, hK'⟩ => ⟨⟨hL, hK'⟩, hK'.trans hL⟩, fun ⟨⟨hL, hK'⟩, _⟩ => ⟨hL, hK'⟩⟩
    _ = ∑ L ∈ K.powerset, (-1 : ℤ) ^ (K.card - L.card) * wc L t ρ := by
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [wc_eq_sum_sc, Finset.mul_sum]

/-! ### Letters outside the label set -/

private lemma wc_eq_zero_of_notMem_aux (L : Finset ℕ) (a : ℕ) (haL : a ∉ L) :
    ∀ t : FreeMagma ℕ, a ∈ leaves t → ∀ l ∈ L, wc L t l = 0 := by
  intro t
  induction t using FreeMagma.rec with
  | of b =>
    intro ha l hl
    rw [leaves, Multiset.mem_singleton] at ha
    rw [wc, ite_eq_right]
    intro hbl
    exact haL (by rw [ha, hbl]; exact hl)
  | mul x y ihx ihy =>
    intro ha l hl
    rw [leaves, Multiset.mem_add] at ha
    rw [wc]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases ha with ha | ha
    · rw [ihx ha j (Finset.mem_filter.1 hj).1, zero_mul]
    · rw [ihy ha j (Finset.mem_filter.1 hj).1, mul_zero]

/-- a letter outside `L` kills the count -/
theorem wc_eq_zero_of_letter_notMem (L : Finset ℕ) (x y : FreeMagma ℕ) (ρ a : ℕ)
    (ha : a ∈ leaves (FreeMagma.mul x y)) (haL : a ∉ L) : wc L (FreeMagma.mul x y) ρ = 0 := by
  rw [leaves, Multiset.mem_add] at ha
  rw [wc]
  refine Finset.sum_eq_zero fun j hj => ?_
  rcases ha with ha | ha
  · rw [wc_eq_zero_of_notMem_aux L a haL x ha j (Finset.mem_filter.1 hj).1, zero_mul]
  · rw [wc_eq_zero_of_notMem_aux L a haL y ha j (Finset.mem_filter.1 hj).1, mul_zero]

/-! ### Compressing the label set -/

/-- Rank of `a` inside `L` (number of smaller elements of `L`); zero outside `L`. -/
private def rk (L : Finset ℕ) (a : ℕ) : ℕ :=
  if a ∈ L then (L.filter (· < a)).card else 0

private lemma rk_lt_card {L : Finset ℕ} {a : ℕ} (ha : a ∈ L) : rk L a < L.card := by
  rw [rk, ite_eq_left ha]
  exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨a, ha, lt_irrefl a⟩)

private lemma rk_lt_rk {L : Finset ℕ} {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hab : a < b) :
    rk L a < rk L b := by
  have hsub : L.filter (· < a) ⊆ L.filter (· < b) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans hab⟩
  have hss : L.filter (· < a) ⊂ L.filter (· < b) :=
    (Finset.ssubset_iff_of_subset hsub).2
      ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩, fun h => lt_irrefl a (Finset.mem_filter.1 h).2⟩
  have hcard := Finset.card_lt_card hss
  rw [rk, ite_eq_left ha]
  rw [rk, ite_eq_left hb]
  exact hcard

private lemma rk_le_rk_iff {L : Finset ℕ} {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) :
    a ≤ b ↔ rk L a ≤ rk L b := by
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · exact (rk_lt_rk ha hb h).le
  · intro h
    by_contra hab
    exact absurd (rk_lt_rk hb ha (not_le.1 hab)) (not_lt.2 h)

private lemma rk_injOn (L : Finset ℕ) : Set.InjOn (rk L) (L : Set ℕ) := by
  intro a ha b hb hab
  rw [Finset.mem_coe] at ha hb
  exact le_antisymm ((rk_le_rk_iff ha hb).2 hab.le) ((rk_le_rk_iff hb ha).2 hab.ge)

private lemma image_rk (L : Finset ℕ) : L.image (rk L) = Finset.range L.card := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (rk_lt_card ha)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rk_injOn L)]

/-- The node step of the compression: a bijective relabelling of the labels that is compatible
with the thresholds `σ` and `τ`. -/
private lemma wc_mul_compress {L : Finset ℕ} {m : ℕ} {g : ℕ → ℕ}
    (hinj : Set.InjOn g (L : Set ℕ)) (himg : L.image g = Finset.range m)
    {x y : FreeMagma ℕ}
    (hx : ∀ l ∈ L, wc L x l = wc (Finset.range m) (tmap g x) (g l))
    (hy : ∀ l ∈ L, wc L y l = wc (Finset.range m) (tmap g y) (g l))
    {σ τ : ℕ} (hστ : ∀ l ∈ L, σ ≤ l ↔ τ ≤ g l) :
    wc L (FreeMagma.mul x y) σ = wc (Finset.range m) (tmap g (FreeMagma.mul x y)) τ := by
  have hfilt : (Finset.range m).filter (τ ≤ ·) = (L.filter (σ ≤ ·)).image g := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hj, hτ⟩
      have hj' : j ∈ L.image g := by rw [himg]; exact Finset.mem_range.2 hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj'
      exact ⟨l, ⟨hl, (hστ l hl).2 hτ⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hσ⟩, rfl⟩
      have hj' : g l ∈ L.image g := Finset.mem_image_of_mem g hl
      rw [himg] at hj'
      exact ⟨Finset.mem_range.1 hj', (hστ l hl).1 hσ⟩
  have hinj' : Set.InjOn g ((L.filter (σ ≤ ·) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    exact hinj (Finset.mem_coe.2 (Finset.mem_filter.1 ha).1)
      (Finset.mem_coe.2 (Finset.mem_filter.1 hb).1) hab
  simp only [tmap, wc]
  rw [hfilt, Finset.sum_image hinj']
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hx l (Finset.mem_filter.1 hl).1, hy l (Finset.mem_filter.1 hl).1]

private lemma wc_compress_aux {L : Finset ℕ} {m : ℕ} {g : ℕ → ℕ}
    (hinj : Set.InjOn g (L : Set ℕ)) (himg : L.image g = Finset.range m)
    (hmono : ∀ a ∈ L, ∀ b ∈ L, a ≤ b ↔ g a ≤ g b) :
    ∀ t : FreeMagma ℕ, (∀ a ∈ leaves t, a ∈ L) → ∀ σ ∈ L,
      wc L t σ = wc (Finset.range m) (tmap g t) (g σ) := by
  intro t
  induction t using FreeMagma.rec with
  | of a =>
    intro ha σ hσ
    have haL : a ∈ L := ha a (by rw [leaves]; exact Multiset.mem_singleton_self a)
    simp only [tmap, wc]
    by_cases h : a = σ
    · rw [ite_eq_left h, ite_eq_left (congrArg g h)]
    · rw [ite_eq_right h, ite_eq_right]
      exact fun h' => h (hinj (Finset.mem_coe.2 haL) (Finset.mem_coe.2 hσ) h')
  | mul x y ihx ihy =>
    intro ha σ hσ
    have hxL : ∀ a ∈ leaves x, a ∈ L := fun a h =>
      ha a (by rw [leaves]; exact Multiset.mem_add.2 (Or.inl h))
    have hyL : ∀ a ∈ leaves y, a ∈ L := fun a h =>
      ha a (by rw [leaves]; exact Multiset.mem_add.2 (Or.inr h))
    exact wc_mul_compress hinj himg (ihx hxL) (ihy hyL) (fun l hl => hmono σ hσ l hl)

/-- If all letters are `< m`, no labelling has a label `≥ m` at the root. -/
private lemma wc_eq_zero_of_letters_lt (L : Finset ℕ) (m : ℕ) :
    ∀ t : FreeMagma ℕ, (∀ a ∈ leaves t, a < m) → ∀ l, m ≤ l → wc L t l = 0 := by
  intro t
  induction t using FreeMagma.rec with
  | of a =>
    intro ha l hl
    have ham : a < m := ha a (by rw [leaves]; exact Multiset.mem_singleton_self a)
    rw [wc, ite_eq_right]
    omega
  | mul x y ihx _ =>
    intro ha l hl
    rw [wc]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ihx (fun a h => ha a (by rw [leaves]; exact Multiset.mem_add.2 (Or.inl h))) j
      (hl.trans (Finset.mem_filter.1 hj).2), zero_mul]

/-- If all letters are `< m ≤ k`, labels may be taken from `range m` instead of `range k`. -/
private lemma wc_range_mono {m k : ℕ} (hmk : m ≤ k) :
    ∀ t : FreeMagma ℕ, (∀ a ∈ leaves t, a < m) →
      ∀ ρ, wc (Finset.range k) t ρ = wc (Finset.range m) t ρ := by
  intro t
  induction t using FreeMagma.rec with
  | of a =>
    intro _ ρ
    simp only [wc]
  | mul x y ihx ihy =>
    intro ha ρ
    have hx : ∀ a ∈ leaves x, a < m := fun a h =>
      ha a (by rw [leaves]; exact Multiset.mem_add.2 (Or.inl h))
    have hy : ∀ a ∈ leaves y, a < m := fun a h =>
      ha a (by rw [leaves]; exact Multiset.mem_add.2 (Or.inr h))
    have hsub : (Finset.range m).filter (ρ ≤ ·) ⊆ (Finset.range k).filter (ρ ≤ ·) :=
      Finset.filter_subset_filter _ (Finset.range_subset_range.2 hmk)
    simp only [wc]
    calc ∑ l ∈ Finset.range k with ρ ≤ l, wc (Finset.range k) x l * wc (Finset.range k) y l
        = ∑ l ∈ Finset.range m with ρ ≤ l,
            wc (Finset.range k) x l * wc (Finset.range k) y l := by
          symm
          refine Finset.sum_subset hsub ?_
          intro l hl hl'
          have hlm : m ≤ l := by
            by_contra hlt
            exact hl' (Finset.mem_filter.2
              ⟨Finset.mem_range.2 (not_le.1 hlt), (Finset.mem_filter.1 hl).2⟩)
          rw [wc_eq_zero_of_letters_lt (Finset.range k) m x hx l hlm, zero_mul]
      _ = ∑ l ∈ Finset.range m with ρ ≤ l,
            wc (Finset.range m) x l * wc (Finset.range m) y l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [ihx hx l, ihy hy l]

private lemma leaves_tmap_lt {L : Finset ℕ} {m : ℕ} {g : ℕ → ℕ} (hg : ∀ a ∈ L, g a < m) :
    ∀ t : FreeMagma ℕ, (∀ a ∈ leaves t, a ∈ L) → ∀ b ∈ leaves (tmap g t), b < m := by
  intro t
  induction t using FreeMagma.rec with
  | of a =>
    intro ha b hb
    rw [tmap, leaves, Multiset.mem_singleton] at hb
    rw [hb]
    exact hg a (ha a (by rw [leaves]; exact Multiset.mem_singleton_self a))
  | mul x y ihx ihy =>
    intro ha b hb
    rw [tmap, leaves, Multiset.mem_add] at hb
    rcases hb with hb | hb
    · exact ihx (fun a h => ha a (by rw [leaves]; exact Multiset.mem_add.2 (Or.inl h))) b hb
    · exact ihy (fun a h => ha a (by rw [leaves]; exact Multiset.mem_add.2 (Or.inr h))) b hb

/-- order-preserving renumbering of the label set onto an initial segment, inside `range k` -/
theorem exists_compress (L : Finset ℕ) (k : ℕ) (hk : 0 < k) (hL : L ⊆ Finset.range k) :
    ∃ g : ℕ → ℕ, (∀ a, g a < k) ∧ Set.InjOn g (L : Set ℕ) ∧
      ∀ x y : FreeMagma ℕ, (∀ a ∈ leaves (FreeMagma.mul x y), a ∈ L) →
        wc L (FreeMagma.mul x y) 0 = wc (Finset.range k) (tmap g (FreeMagma.mul x y)) 0 := by
  have hmk : L.card ≤ k := by
    have h := Finset.card_le_card hL
    rwa [Finset.card_range] at h
  refine ⟨rk L, ?_, rk_injOn L, ?_⟩
  · intro a
    by_cases ha : a ∈ L
    · exact (rk_lt_card ha).trans_le hmk
    · rw [rk, ite_eq_right ha]
      exact hk
  · intro x y hxy
    have hx : ∀ a ∈ leaves x, a ∈ L := fun a h =>
      hxy a (by rw [leaves]; exact Multiset.mem_add.2 (Or.inl h))
    have hy : ∀ a ∈ leaves y, a ∈ L := fun a h =>
      hxy a (by rw [leaves]; exact Multiset.mem_add.2 (Or.inr h))
    have hmono : ∀ a ∈ L, ∀ b ∈ L, a ≤ b ↔ rk L a ≤ rk L b := fun a ha b hb =>
      rk_le_rk_iff ha hb
    have h1 : wc L (FreeMagma.mul x y) 0 =
        wc (Finset.range L.card) (tmap (rk L) (FreeMagma.mul x y)) 0 :=
      wc_mul_compress (rk_injOn L) (image_rk L)
        (wc_compress_aux (rk_injOn L) (image_rk L) hmono x hx)
        (wc_compress_aux (rk_injOn L) (image_rk L) hmono y hy)
        (fun l _ => ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩)
    rw [h1]
    exact (wc_range_mono hmk _ (leaves_tmap_lt (fun a ha => rk_lt_card ha) _ hxy) 0).symm

end TruthMines.Results.IdentityFreeDimension
