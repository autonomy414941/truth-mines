module

public import TruthMines.Results.CirculantEvenCycles.PathColoring
public import Mathlib.Data.Finset.Sort

/-!
# Rotation Merging and Paired Small-Support Packing for Circulants

This module proves:
- A pigeonhole disjoint-translate lemma in `ZMod n` for a single set and inductively for a finite
  family of sets.
- Translation automorphisms of `circulantGraph` and their action on `classSupport`.
- The colouring form of the general rotation-merging theorem for edge-disjoint circulant
  factors (Lemma 21 of Diko and Mazák, `arXiv:2611.41240v1`).
- The colouring form of the `4r`-regular circulant ecd-index theorem for paired factors with
  small third-class support (generalizing Corollary 24 of `arXiv:2611.41240v1`), together with
  generator-list and `Finset` corollaries.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CirculantEvenCycles

open SimpleGraph

/-! ### Disjoint translate pigeonhole lemmas in `ZMod n` -/

/-- Given two vertex subsets `U, S ⊆ ZMod n` with `|S| * |U| < n`, there exists a translation
shift `δ : ZMod n` making `U` and `S + δ` disjoint. -/
theorem exists_disjoint_translate_single {n : ℕ} [NeZero n]
    (U S : Finset (ZMod n)) (h : S.card * U.card < n) :
    ∃ δ : ZMod n, Disjoint U (S.image (· + δ)) := by
  let bad : Finset (ZMod n) := (U ×ˢ S).image (fun p => p.1 - p.2)
  have hbad_card : bad.card < (Finset.univ : Finset (ZMod n)).card := by
    calc bad.card
        ≤ (U ×ˢ S).card := Finset.card_image_le
      _ = U.card * S.card := Finset.card_product U S
      _ = S.card * U.card := mul_comm _ _
      _ < n := h
      _ = Fintype.card (ZMod n) := (ZMod.card n).symm
      _ = (Finset.univ : Finset (ZMod n)).card := Finset.card_univ.symm
  have hex : ∃ δ : ZMod n, δ ∉ bad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (ZMod n)) ⊆ bad := fun x _ => hall x
    have hle := Finset.card_le_card hsub
    omega
  rcases hex with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  rw [Finset.disjoint_left]
  intro u huU huS
  rw [Finset.mem_image] at huS
  rcases huS with ⟨s, hsS, hsu⟩
  apply hδ
  refine Finset.mem_image.mpr ⟨(u, s), Finset.mem_product.mpr ⟨huU, hsS⟩, ?_⟩
  calc u - s = (s + δ) - s := by rw [hsu]
    _ = δ := by ring

/-- If `r` subsets `S 0, ..., S (r - 1)` of `ZMod n` satisfy `|S i| * ∑_{j < i} |S j| < n` for
every `i`, then there exist shifts `δ : Fin r → ZMod n` making the translates `S i + δ i`
pairwise disjoint. -/
theorem exists_disjoint_translates {n r : ℕ} [NeZero n]
    (S : Fin r → Finset (ZMod n))
    (h : ∀ i : Fin r,
      (S i).card *
        (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), (S j).card) < n) :
    ∃ δ : Fin r → ZMod n,
      ∀ i j : Fin r, i ≠ j → Disjoint ((S i).image (· + δ i)) ((S j).image (· + δ j)) := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ r ih =>
    let S' : Fin r → Finset (ZMod n) := fun i => S i.castSucc
    have h' : ∀ i : Fin r,
        (S' i).card *
          (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), (S' j).card) < n := by
      intro i
      have hsum :
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), (S' j).card =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < i.castSucc.val),
            (S j).card := by
        refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ heq
          exact Fin.castSucc_injective r heq
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjr : j.val < r := lt_trans hj i.isLt
          refine ⟨⟨j.val, hjr⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hj
        · intro _ _
          rfl
      rw [hsum]
      exact h i.castSucc
    rcases ih S' h' with ⟨δ', hδ'⟩
    let U : Finset (ZMod n) :=
      Finset.univ.biUnion (fun j : Fin r => (S j.castSucc).image (· + δ' j))
    have hU_card :
        U.card ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < (Fin.last r).val),
            (S j).card := by
      have hsum_last :
          ∑ j : Fin r, (S j.castSucc).card =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < (Fin.last r).val),
            (S j).card := by
        refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
        · intro j _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_last]
          exact j.isLt
        · intro j₁ _ j₂ _ heq
          exact Fin.castSucc_injective r heq
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _
          rfl
      calc U.card
          ≤ ∑ j : Fin r, ((S j.castSucc).image (· + δ' j)).card := Finset.card_biUnion_le
        _ ≤ ∑ j : Fin r, (S j.castSucc).card :=
            Finset.sum_le_sum fun j _ => Finset.card_image_le
        _ = _ := hsum_last
    have hlast_lt : (S (Fin.last r)).card * U.card < n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hU_card) (h (Fin.last r))
    rcases exists_disjoint_translate_single U (S (Fin.last r)) hlast_lt with ⟨δlast, hδlast⟩
    let δ : Fin (r + 1) → ZMod n := fun i =>
      if hi : i.val < r then δ' ⟨i.val, hi⟩ else δlast
    refine ⟨δ, ?_⟩
    intro i j hne
    by_cases hi : i.val < r
    · by_cases hj : j.val < r
      · have hne' : (⟨i.val, hi⟩ : Fin r) ≠ ⟨j.val, hj⟩ := by
          intro heq
          exact hne (Fin.ext (Fin.mk.inj heq))
        have hi_eq : (⟨i.val, hi⟩ : Fin r).castSucc = i := Fin.ext rfl
        have hj_eq : (⟨j.val, hj⟩ : Fin r).castSucc = j := Fin.ext rfl
        have hdisj := hδ' ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne'
        simp only [S', hi_eq, hj_eq] at hdisj
        simpa only [δ, dite_eq_left hi, dite_eq_left hj] using hdisj
      · have hj_last : j = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hj_last
        have hsub : (S i).image (· + δ i) ⊆ U := by
          intro x hx
          refine Finset.mem_biUnion.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
          have hi_eq : (⟨i.val, hi⟩ : Fin r).castSucc = i := Fin.ext rfl
          simpa only [hi_eq, δ, dite_eq_left hi] using hx
        have hdj : δ (Fin.last r) = δlast := dite_eq_right (by simp)
        rw [hdj]
        exact Disjoint.mono_left hsub hδlast
    · have hi_last : i = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hi_last
      have hj : j.val < r := by
        have hval_ne : j.val ≠ r := fun heq => hne (Fin.ext (by simp only [Fin.val_last]; exact heq.symm))
        omega
      have hsub : (S j).image (· + δ j) ⊆ U := by
        intro x hx
        refine Finset.mem_biUnion.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, ?_⟩
        have hj_eq : (⟨j.val, hj⟩ : Fin r).castSucc = j := Fin.ext rfl
        simpa only [hj_eq, δ, dite_eq_left hj] using hx
      have hdi : δ (Fin.last r) = δlast := dite_eq_right (by simp)
      rw [hdi]
      exact (Disjoint.mono_left hsub hδlast).symm

/-! ### Translation automorphisms of circulant graphs -/

/-- Translation by `δ` is a graph automorphism of `circulantGraph n S`. -/
def circulantGraph_translate_iso (n : ℕ) (S : Finset (ZMod n)) (δ : ZMod n) :
    circulantGraph n S ≃g circulantGraph n S where
  toEquiv := Equiv.addRight δ
  map_rel_iff' := by
    intro u v
    change (u + δ ≠ v + δ ∧ ((v + δ) - (u + δ) ∈ S ∨ (u + δ) - (v + δ) ∈ S)) ↔
      (u ≠ v ∧ (v - u ∈ S ∨ u - v ∈ S))
    have hsub1 : (v + δ) - (u + δ) = v - u := by ring
    have hsub2 : (u + δ) - (v + δ) = u - v := by ring
    rw [hsub1, hsub2, ne_eq, ne_eq, add_left_inj]

/-- Translating a `k`-ecd colouring of `circulantGraph n S` by `δ` produces a `k`-ecd colouring
whose class-`i` support is translated by `δ`. -/
theorem isKEcdColoring_translate_circulant {n k : ℕ} [NeZero n]
    {S : Finset (ZMod n)} {f : Sym2 (ZMod n) → Fin (2 * k)}
    (hf : IsKEcdColoring (circulantGraph n S) k f) (δ : ZMod n) (i : Fin k) :
    ∃ f' : Sym2 (ZMod n) → Fin (2 * k),
      IsKEcdColoring (circulantGraph n S) k f' ∧
      classSupport (circulantGraph n S) f' i =
        (classSupport (circulantGraph n S) f i).image (· + δ) := by
  let e := circulantGraph_translate_iso n S δ
  refine ⟨fun x => f (x.map e.symm), isKEcdColoring_of_iso e hf, ?_⟩
  rw [classSupport_of_iso e f i]
  ext v
  simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, rfl⟩

/-! ### Prefix-sum interval helpers for class remapping -/

private lemma prefixSum_add_le_total {r : ℕ} (w : Fin r → ℕ) (i : Fin r) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), w j) + w i ≤
      ∑ j : Fin r, w j := by
  let A : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j.val < i.val)
  have hiA : i ∉ A := by
    simp [A]
  have hinsert : ∑ j ∈ insert i A, w j = w i + ∑ j ∈ A, w j := Finset.sum_insert hiA
  have hle : ∑ j ∈ insert i A, w j ≤ ∑ j : Fin r, w j :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  dsimp only [A] at hinsert hle
  omega

private lemma prefixSum_add_le_of_lt {r : ℕ} (w : Fin r → ℕ) {i₁ i₂ : Fin r}
    (hlt : i₁.val < i₂.val) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i₁.val), w j) + w i₁ ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i₂.val), w j := by
  let A₁ : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j.val < i₁.val)
  let A₂ : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j.val < i₂.val)
  have hiA₁ : i₁ ∉ A₁ := by
    simp [A₁]
  have hsub : insert i₁ A₁ ⊆ A₂ := by
    intro j hj
    simp only [A₁, A₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact hlt
    · exact lt_trans hj hlt
  have hinsert : ∑ j ∈ insert i₁ A₁, w j = w i₁ + ∑ j ∈ A₁, w j := Finset.sum_insert hiA₁
  have hle : ∑ j ∈ insert i₁ A₁, w j ≤ ∑ j ∈ A₂, w j :=
    Finset.sum_le_sum_of_subset hsub
  dsimp only [A₁, A₂] at hinsert hle
  omega

private lemma exists_prefixSum_interval {r : ℕ} (w : Fin r → ℕ) {x : ℕ}
    (hx : x < ∑ j : Fin r, w j) :
    ∃ i : Fin r,
      (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), w j) ≤ x ∧
      x < (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), w j) + w i := by
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    simp at hx
  let off : Fin r → ℕ := fun i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), w j
  let P : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => x < off i + w i)
  have hP : P.Nonempty := by
    let last : Fin r := ⟨r - 1, by omega⟩
    have huniv :
        insert last (Finset.univ.filter (fun j : Fin r => j.val < last.val)) = Finset.univ := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, last]
      by_cases h : j.val < r - 1
      · exact Or.inr h
      · exact Or.inl (Fin.ext (by dsimp only; omega))
    have hnot : last ∉ Finset.univ.filter (fun j : Fin r => j.val < last.val) := by
      simp
    have hlast_eq : off last + w last = ∑ j : Fin r, w j := by
      have hsum := Finset.sum_insert hnot (f := w)
      rw [huniv] at hsum
      dsimp only [off]
      omega
    refine ⟨last, ?_⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  let i : Fin r := P.min' hP
  have hi_mem : i ∈ P := Finset.min'_mem P hP
  have hi_lt : x < off i + w i := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
    exact hi_mem
  have hi_le : off i ≤ x := by
    by_cases h0 : i.val = 0
    · have hempty : Finset.univ.filter (fun j : Fin r => j.val < i.val) = ∅ := by
        ext j
        simp [h0]
      have hoff0 : off i = 0 := by
        dsimp only [off]
        rw [hempty]
        simp
      rw [hoff0]
      exact Nat.zero_le x
    · let prev : Fin r := ⟨i.val - 1, by omega⟩
      have hprev_lt : prev < i := by
        change prev.val < i.val
        dsimp only [prev]
        omega
      have hprev_not : prev ∉ P := fun hp =>
        not_le_of_gt hprev_lt (Finset.min'_le P prev hp)
      have hprev_le : off prev + w prev ≤ x := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hprev_not
        exact hprev_not
      have hfilt :
          insert prev (Finset.univ.filter (fun j : Fin r => j.val < prev.val)) =
          Finset.univ.filter (fun j : Fin r => j.val < i.val) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, prev]
        constructor
        · rintro (rfl | hj)
          · dsimp only; omega
          · omega
        · intro hj
          by_cases hlt : j.val < i.val - 1
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext (by dsimp only; omega))
      have hnot_prev : prev ∉ Finset.univ.filter (fun j : Fin r => j.val < prev.val) := by
        simp
      have hoff_eq : off prev + w prev = off i := by
        have hsum := Finset.sum_insert hnot_prev (f := w)
        rw [hfilt] at hsum
        dsimp only [off]
        omega
      omega
  exact ⟨i, hi_le, hi_lt⟩

/-! ### General rotation-merging theorem (Lemma 21 of `arXiv:2611.41240v1`) -/

/-- Merge designated classes whenever their supports can be made disjoint by translation. -/
theorem circulant_merging_of_translates {n r : ℕ} [NeZero n]
    (T : Fin r → Finset (ZMod n))
    (hdisj_edge : ∀ i j : Fin r, i ≠ j → ∀ u v : ZMod n,
      ¬ ((circulantGraph n (T i)).Adj u v ∧ (circulantGraph n (T j)).Adj u v))
    (k : Fin r → ℕ)
    (f : ∀ i : Fin r, Sym2 (ZMod n) → Fin (2 * k i))
    (hf : ∀ i, IsKEcdColoring (circulantGraph n (T i)) (k i) (f i))
    (i₀ : ∀ i : Fin r, Fin (k i))
    (hpack : ∃ δ : Fin r → ZMod n, ∀ i j : Fin r, i ≠ j →
      Disjoint ((classSupport (circulantGraph n (T i)) (f i) (i₀ i)).image (· + δ i))
        ((classSupport (circulantGraph n (T j)) (f j) (i₀ j)).image (· + δ j))) :
    HasKEcd (circulantGraph n (Finset.univ.biUnion T)) (1 + ∑ i : Fin r, (k i - 1)) := by
  classical
  let Gi : Fin r → SimpleGraph (ZMod n) := fun i => circulantGraph n (T i)
  let G : SimpleGraph (ZMod n) := circulantGraph n (Finset.univ.biUnion T)
  have hadj_union : ∀ u v : ZMod n, G.Adj u v ↔ ∃ i : Fin r, (Gi i).Adj u v := by
    intro u v
    simp only [G, Gi, circulantGraph, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, ⟨i, hi⟩ | ⟨i, hi⟩⟩
      · exact ⟨i, hne, Or.inl hi⟩
      · exact ⟨i, hne, Or.inr hi⟩
    · rintro ⟨i, hne, hi | hi⟩
      · exact ⟨hne, Or.inl ⟨i, hi⟩⟩
      · exact ⟨hne, Or.inr ⟨i, hi⟩⟩
  obtain ⟨δ, hδ⟩ := hpack
  have htr : ∀ i : Fin r, ∃ f' : Sym2 (ZMod n) → Fin (2 * k i),
      IsKEcdColoring (Gi i) (k i) f' ∧
      classSupport (Gi i) f' (i₀ i) =
        (classSupport (Gi i) (f i) (i₀ i)).image (· + δ i) :=
    fun i => isKEcdColoring_translate_circulant (hf i) (δ i) (i₀ i)
  let f' : ∀ i : Fin r, Sym2 (ZMod n) → Fin (2 * k i) := fun i => (htr i).choose
  have hf' : ∀ i : Fin r, IsKEcdColoring (Gi i) (k i) (f' i) := fun i => (htr i).choose_spec.1
  have hsupp' : ∀ i : Fin r,
      classSupport (Gi i) (f' i) (i₀ i) =
        (classSupport (Gi i) (f i) (i₀ i)).image (· + δ i) :=
    fun i => (htr i).choose_spec.2
  have hsupp_disj : ∀ i j : Fin r, i ≠ j →
      Disjoint (classSupport (Gi i) (f' i) (i₀ i)) (classSupport (Gi j) (f' j) (i₀ j)) := by
    intro i j hne
    rw [hsupp' i, hsupp' j]
    exact hδ i j hne
  -- Remap colour classes: merge all `i₀ i` into class `0`, and keep all remaining classes disjoint.
  let w : Fin r → ℕ := fun i => k i - 1
  let K : ℕ := 1 + ∑ i : Fin r, w i
  let off : Fin r → ℕ := fun i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), w j
  let remapClass : ∀ i : Fin r, Fin (k i) → Fin K := fun i c =>
    if h1 : c.val = (i₀ i).val then
      ⟨0, by omega⟩
    else if h2 : c.val < (i₀ i).val then
      ⟨1 + off i + c.val, by
        have htot := prefixSum_add_le_total w i
        have hi0 := (i₀ i).isLt
        dsimp only [w, K, off] at htot ⊢
        omega⟩
    else
      ⟨1 + off i + (c.val - 1), by
        have htot := prefixSum_add_le_total w i
        have hc := c.isLt
        dsimp only [w, K, off] at htot ⊢
        omega⟩
  have hremap_zero : ∀ (i : Fin r) (c : Fin (k i)),
      (remapClass i c).val = 0 ↔ c = i₀ i := by
    intro i c
    dsimp only [remapClass]
    split_ifs with h1 h2
    · exact ⟨fun _ => Fin.ext h1, fun _ => rfl⟩
    · constructor
      · intro h; dsimp only at h; omega
      · intro h; exact (h1 (congrArg Fin.val h)).elim
    · constructor
      · intro h; dsimp only at h; omega
      · intro h; exact (h1 (congrArg Fin.val h)).elim
  have hremap_bounds : ∀ (i : Fin r) (c : Fin (k i)), c ≠ i₀ i →
      1 + off i ≤ (remapClass i c).val ∧ (remapClass i c).val < 1 + off i + w i := by
    intro i c hne
    have hval_ne : c.val ≠ (i₀ i).val := fun h => hne (Fin.ext h)
    have hc := c.isLt
    have hi0 := (i₀ i).isLt
    dsimp only [remapClass, w]
    rw [dite_eq_right hval_ne]
    split_ifs with hlt <;> dsimp only <;> omega
  have hremap_idx_eq : ∀ (i₁ : Fin r) (c₁ : Fin (k i₁)) (i₂ : Fin r) (c₂ : Fin (k i₂)),
      c₁ ≠ i₀ i₁ → c₂ ≠ i₀ i₂ → remapClass i₁ c₁ = remapClass i₂ c₂ → i₁ = i₂ := by
    intro i₁ c₁ i₂ c₂ hc₁ hc₂ heq
    have hb₁ := hremap_bounds i₁ c₁ hc₁
    have hb₂ := hremap_bounds i₂ c₂ hc₂
    have hval := congrArg Fin.val heq
    by_contra hne
    have hne_val : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hle := prefixSum_add_le_of_lt w hlt
      dsimp only [off] at hb₁ hb₂
      omega
    · have hle := prefixSum_add_le_of_lt w hgt
      dsimp only [off] at hb₁ hb₂
      omega
  have hremap_cls_eq : ∀ (i : Fin r) (c₁ c₂ : Fin (k i)),
      c₁ ≠ i₀ i → c₂ ≠ i₀ i → remapClass i c₁ = remapClass i c₂ → c₁ = c₂ := by
    intro i c₁ c₂ hc₁ hc₂ heq
    have hv₁ : c₁.val ≠ (i₀ i).val := fun h => hc₁ (Fin.ext h)
    have hv₂ : c₂.val ≠ (i₀ i).val := fun h => hc₂ (Fin.ext h)
    have hval := congrArg Fin.val heq
    dsimp only [remapClass] at hval
    rw [dite_eq_right hv₁, dite_eq_right hv₂] at hval
    split_ifs at hval <;> (dsimp only at hval; exact Fin.ext (by omega))
  have hremap_surj : ∀ m : Fin K, m.val ≠ 0 →
      ∃ (i : Fin r) (c : Fin (k i)), c ≠ i₀ i ∧ remapClass i c = m := by
    intro m hm0
    have hx_lt : m.val - 1 < ∑ j : Fin r, w j := by
      have hm := m.isLt
      dsimp only [K] at hm
      omega
    rcases exists_prefixSum_interval w hx_lt with ⟨i, hi_le, hi_lt⟩
    let d : ℕ := m.val - 1 - off i
    have hd_lt : d < w i := by
      dsimp only [d, off] at hi_le hi_lt ⊢
      omega
    by_cases hlt : d < (i₀ i).val
    · let c : Fin (k i) := ⟨d, lt_trans hlt (i₀ i).isLt⟩
      refine ⟨i, c, fun h => by have := congrArg Fin.val h; dsimp only [c] at this; omega, ?_⟩
      apply Fin.ext
      dsimp only [remapClass, c]
      rw [dite_eq_right (by omega), dite_eq_left hlt]
      dsimp only [d, off] at hi_le ⊢
      omega
    · let c : Fin (k i) := ⟨d + 1, by dsimp only [w] at hd_lt; omega⟩
      refine ⟨i, c, fun h => by have := congrArg Fin.val h; dsimp only [c] at this; omega, ?_⟩
      apply Fin.ext
      dsimp only [remapClass, c]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      dsimp only [d, off] at hi_le ⊢
      omega
  let remapColor : ∀ i : Fin r, Fin (2 * k i) → Fin (2 * K) := fun i col =>
    ⟨2 * (remapClass i ⟨col.val / 2, by have := col.isLt; omega⟩).val + col.val % 2,
      by have := (remapClass i ⟨col.val / 2, by have := col.isLt; omega⟩).isLt; omega⟩
  have hremapColor_div : ∀ (i : Fin r) (col : Fin (2 * k i)),
      (remapColor i col).val / 2 =
        (remapClass i ⟨col.val / 2, by have := col.isLt; omega⟩).val := by
    intro i col
    dsimp only [remapColor]
    omega
  have hremapColor_mod : ∀ (i : Fin r) (col : Fin (2 * k i)),
      (remapColor i col).val % 2 = col.val % 2 := by
    intro i col
    dsimp only [remapColor]
    omega
  -- Assemble the merged edge-colouring on `G`.
  let F : Sym2 (ZMod n) → Fin (2 * K) := fun e =>
    if h : ∃ i : Fin r, e ∈ (Gi i).edgeSet then
      remapColor h.choose (f' h.choose e)
    else
      ⟨0, by omega⟩
  have hF_eq : ∀ (i : Fin r) (u v : ZMod n), (Gi i).Adj u v →
      F s(u, v) = remapColor i (f' i s(u, v)) := by
    intro i u v huv
    have hex : ∃ j : Fin r, s(u, v) ∈ (Gi j).edgeSet := ⟨i, huv⟩
    simp only [F, dite_eq_left hex]
    have hji : hex.choose = i := by
      by_contra hne
      exact hdisj_edge hex.choose i hne u v ⟨hex.choose_spec, huv⟩
    have hsubst : ∀ j : Fin r, j = i →
        remapColor j (f' j s(u, v)) = remapColor i (f' i s(u, v)) := by
      rintro j rfl
      rfl
    exact hsubst hex.choose hji
  -- Verify that `F` is a `K`-ecd colouring of `G`.
  have hcol : IsKEcdColoring G K F := by
    intro v m
    by_cases hm0 : m.val = 0
    · -- Merged colour class `0`.
      by_cases hex : ∃ i : Fin r, v ∈ classSupport (Gi i) (f' i) (i₀ i)
      · right
        rcases hex with ⟨i, hi_supp⟩
        have hmem_v : ∃ w, (Gi i).Adj v w ∧ (f' i s(v, w)).val / 2 = (i₀ i).val := by
          simpa only [classSupport, Finset.mem_filter, Finset.mem_univ, true_and] using hi_supp
        rcases hf' i v (i₀ i) with hnone | ⟨h0, h1⟩
        · rcases hmem_v with ⟨w, hvw, hcw⟩
          exact (hnone w hvw hcw).elim
        · have hiff_b : ∀ (b : ℕ), b < 2 → ∀ w : ZMod n,
              (G.Adj v w ∧ (F s(v, w)).val = 2 * m.val + b) ↔
              ((Gi i).Adj v w ∧ (f' i s(v, w)).val = 2 * (i₀ i).val + b) := by
            intro b hb w
            constructor
            · rintro ⟨hvw, hFw⟩
              rcases (hadj_union v w).mp hvw with ⟨j, hjvw⟩
              rw [hF_eq j v w hjvw] at hFw
              have hdiv : (remapClass j ⟨(f' j s(v, w)).val / 2,
                  by have := (f' j s(v, w)).isLt; omega⟩).val = 0 := by
                have := hremapColor_div j (f' j s(v, w))
                omega
              have hcls : (f' j s(v, w)).val / 2 = (i₀ j).val :=
                congrArg Fin.val ((hremap_zero j _).mp hdiv)
              have hj_supp : v ∈ classSupport (Gi j) (f' j) (i₀ j) := by
                simp only [classSupport, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨w, hjvw, hcls⟩
              have hji : j = i := by
                by_contra hne
                exact Finset.disjoint_left.mp (hsupp_disj j i hne) hj_supp hi_supp
              subst hji
              have hmod : (f' j s(v, w)).val % 2 = b := by
                have := hremapColor_mod j (f' j s(v, w))
                omega
              exact ⟨hjvw, by omega⟩
            · rintro ⟨hivw, hfw⟩
              refine ⟨(hadj_union v w).mpr ⟨i, hivw⟩, ?_⟩
              rw [hF_eq i v w hivw]
              have hdiv : (remapColor i (f' i s(v, w))).val / 2 = 0 := by
                rw [hremapColor_div]
                exact (hremap_zero i _).mpr (Fin.ext (by dsimp only; omega))
              have hmod : (remapColor i (f' i s(v, w))).val % 2 = b := by
                rw [hremapColor_mod]
                omega
              omega
          constructor
          · rcases h0 with ⟨w₀, hw₀, huniq₀⟩
            refine ⟨w₀, (hiff_b 0 (by omega) w₀).mpr (by simpa using hw₀), fun w hw => ?_⟩
            exact huniq₀ w (by simpa using (hiff_b 0 (by omega) w).mp hw)
          · rcases h1 with ⟨w₁, hw₁, huniq₁⟩
            refine ⟨w₁, (hiff_b 1 (by omega) w₁).mpr hw₁, fun w hw => ?_⟩
            exact huniq₁ w ((hiff_b 1 (by omega) w).mp hw)
      · left
        push Not at hex
        intro w hvw hFw
        rcases (hadj_union v w).mp hvw with ⟨j, hjvw⟩
        rw [hF_eq j v w hjvw, hremapColor_div] at hFw
        have hcls : (f' j s(v, w)).val / 2 = (i₀ j).val :=
          congrArg Fin.val ((hremap_zero j _).mp (hFw.trans hm0))
        apply hex j
        simp only [classSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, hjvw, hcls⟩
    · -- Nonzero colour class `m`: uniquely owned by a single factor `i` and class `c ≠ i₀ i`.
      rcases hremap_surj m hm0 with ⟨i, c, hc_ne, hremap_ic⟩
      rcases hf' i v c with hnone | ⟨h0, h1⟩
      · left
        intro w hvw hFw
        rcases (hadj_union v w).mp hvw with ⟨j, hjvw⟩
        rw [hF_eq j v w hjvw, hremapColor_div] at hFw
        let c' : Fin (k j) := ⟨(f' j s(v, w)).val / 2, by have := (f' j s(v, w)).isLt; omega⟩
        have hremap_eq : remapClass j c' = remapClass i c :=
          (Fin.ext hFw).trans hremap_ic.symm
        have hc'_ne : c' ≠ i₀ j := by
          intro hzero
          have : (remapClass j c').val = 0 := (hremap_zero j c').mpr hzero
          omega
        have hji : j = i := hremap_idx_eq j c' i c hc'_ne hc_ne hremap_eq
        subst hji
        have hc'c : c' = c := hremap_cls_eq j c' c hc'_ne hc_ne hremap_eq
        exact hnone w hjvw (congrArg Fin.val hc'c)
      · right
        have hiff_b : ∀ (b : ℕ), b < 2 → ∀ w : ZMod n,
            (G.Adj v w ∧ (F s(v, w)).val = 2 * m.val + b) ↔
            ((Gi i).Adj v w ∧ (f' i s(v, w)).val = 2 * c.val + b) := by
          intro b hb w
          constructor
          · rintro ⟨hvw, hFw⟩
            rcases (hadj_union v w).mp hvw with ⟨j, hjvw⟩
            rw [hF_eq j v w hjvw] at hFw
            let c' : Fin (k j) :=
              ⟨(f' j s(v, w)).val / 2, by have := (f' j s(v, w)).isLt; omega⟩
            have hdiv : (remapClass j c').val = m.val := by
              have := hremapColor_div j (f' j s(v, w))
              dsimp only [c']
              omega
            have hremap_eq : remapClass j c' = remapClass i c :=
              (Fin.ext hdiv).trans hremap_ic.symm
            have hc'_ne : c' ≠ i₀ j := by
              intro hzero
              have : (remapClass j c').val = 0 := (hremap_zero j c').mpr hzero
              omega
            have hji : j = i := hremap_idx_eq j c' i c hc'_ne hc_ne hremap_eq
            subst hji
            have hc'c : c' = c := hremap_cls_eq j c' c hc'_ne hc_ne hremap_eq
            have hdiv_c : (f' j s(v, w)).val / 2 = c.val := congrArg Fin.val hc'c
            have hmod : (f' j s(v, w)).val % 2 = b := by
              have := hremapColor_mod j (f' j s(v, w))
              omega
            exact ⟨hjvw, by omega⟩
          · rintro ⟨hivw, hfw⟩
            refine ⟨(hadj_union v w).mpr ⟨i, hivw⟩, ?_⟩
            rw [hF_eq i v w hivw]
            have hc'_eq :
                (⟨(f' i s(v, w)).val / 2, by have := (f' i s(v, w)).isLt; omega⟩ : Fin (k i)) =
                  c :=
              Fin.ext (by dsimp only; omega)
            have hdiv : (remapColor i (f' i s(v, w))).val / 2 = m.val := by
              rw [hremapColor_div, hc'_eq, hremap_ic]
            have hmod : (remapColor i (f' i s(v, w))).val % 2 = b := by
              rw [hremapColor_mod]
              omega
            omega
        constructor
        · rcases h0 with ⟨w₀, hw₀, huniq₀⟩
          refine ⟨w₀, (hiff_b 0 (by omega) w₀).mpr (by simpa using hw₀), fun w hw => ?_⟩
          exact huniq₀ w (by simpa using (hiff_b 0 (by omega) w).mp hw)
        · rcases h1 with ⟨w₁, hw₁, huniq₁⟩
          refine ⟨w₁, (hiff_b 1 (by omega) w₁).mpr hw₁, fun w hw => ?_⟩
          exact huniq₁ w ((hiff_b 1 (by omega) w).mp hw)
  exact isKEcdColoring_imp_hasKEcd hcol

/-- Colouring form of the general rotation-merging theorem for circulants (Lemma 21 of Diko and
Mazák, `arXiv:2611.41240v1`): if edge-disjoint circulant factors `circulantGraph n (T i)` admit
`k i`-ecd colourings whose designated colour classes `i₀ i` satisfy the pigeonhole bound
`|supp_i| * ∑_{j < i} |supp_j| < n`, then the union circulant admits a
`(1 + ∑ i, (k i - 1))`-ecd. -/
theorem circulant_rotation_merging {n r : ℕ} [NeZero n]
    (T : Fin r → Finset (ZMod n))
    (hdisj_edge : ∀ i j : Fin r, i ≠ j → ∀ u v : ZMod n,
      ¬ ((circulantGraph n (T i)).Adj u v ∧ (circulantGraph n (T j)).Adj u v))
    (k : Fin r → ℕ)
    (f : ∀ i : Fin r, Sym2 (ZMod n) → Fin (2 * k i))
    (hf : ∀ i, IsKEcdColoring (circulantGraph n (T i)) (k i) (f i))
    (i₀ : ∀ i : Fin r, Fin (k i))
    (hbound : ∀ i : Fin r,
      (classSupport (circulantGraph n (T i)) (f i) (i₀ i)).card *
        (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val),
          (classSupport (circulantGraph n (T j)) (f j) (i₀ j)).card) < n) :
    HasKEcd (circulantGraph n (Finset.univ.biUnion T)) (1 + ∑ i : Fin r, (k i - 1)) := by
  exact circulant_merging_of_translates T hdisj_edge k f hf i₀
    (exists_disjoint_translates _ hbound)

/-! ### Paired small-support `4r`-regular circulant theorems -/

private lemma natCast_ne_zero_of_pos_lt {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkn, ZMod.val_zero] at hval
  omega

private lemma natCast_ne_neg_of_half {n j k : ℕ} [NeZero n]
    (hj0 : 0 < j) (hj : 2 * j < n) (hk0 : 0 < k) (hk : 2 * k < n) :
    (j : ZMod n) ≠ -(k : ZMod n) := by
  intro h
  have hsum : ((j + k : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, h, neg_add_cancel]
  exact natCast_ne_zero_of_pos_lt (by omega) (by omega) hsum

private lemma natCast_eq_imp_eq_of_lt {n j k : ℕ} [NeZero n]
    (hj : j < n) (hk : k < n) (h : (j : ZMod n) = (k : ZMod n)) : j = k := by
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at hval
  exact hval

/-- Paired factors with jointly packable third classes have the optimal ecd index. -/
theorem circulant_4r_paired_translates_ecdIndex {n r : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n)
    (a b : Fin r → ℕ)
    (hbounds : ∀ t : Fin r, 0 < a t ∧ a t < b t ∧ 2 * b t < n)
    (hdisj_gen : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ →
      a t₁ ≠ a t₂ ∧ a t₁ ≠ b t₂ ∧ b t₁ ≠ a t₂ ∧ b t₁ ≠ b t₂)
    (f : Fin r → Sym2 (ZMod n) → Fin 6)
    (hf : ∀ t, IsKEcdColoring (circulant4 n (a t) (b t)) 3 (f t))
    (hpack : ∃ δ : Fin r → ZMod n, ∀ i j : Fin r, i ≠ j →
      Disjoint ((classSupport (circulant4 n (a i) (b i)) (f i) (2 : Fin 3)).image (· + δ i))
        ((classSupport (circulant4 n (a j) (b j)) (f j) (2 : Fin 3)).image (· + δ j))) :
    ecdIndex (circulantGraph n
      (Finset.univ.biUnion (fun t : Fin r =>
        ({(a t : ZMod n), (b t : ZMod n)} : Finset (ZMod n))))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  classical
  let T : Fin r → Finset (ZMod n) := fun t => {(a t : ZMod n), (b t : ZMod n)}
  let S : Finset (ZMod n) := Finset.univ.biUnion T
  -- Helper extracting a natural-number representative from membership in `T t` (up to sign).
  have hmem_T : ∀ {t : Fin r} {x : ZMod n}, x ∈ T t →
      ∃ g : ℕ, (g = a t ∨ g = b t) ∧ 0 < g ∧ 2 * g < n ∧ x = (g : ZMod n) := by
    intro t x hx
    have hb := hbounds t
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨a t, Or.inl rfl, hb.1, by omega, rfl⟩
    · exact ⟨b t, Or.inr rfl, by omega, hb.2.2, rfl⟩
  have hmem_T_pm : ∀ {t : Fin r} {x : ZMod n}, (x ∈ T t ∨ -x ∈ T t) →
      ∃ g : ℕ, (g = a t ∨ g = b t) ∧ 0 < g ∧ 2 * g < n ∧
        (x = (g : ZMod n) ∨ x = -(g : ZMod n)) := by
    intro t x hx
    rcases hx with hx | hx
    · rcases hmem_T hx with ⟨g, hg, hpos, hhalf, rfl⟩
      exact ⟨g, hg, hpos, hhalf, Or.inl rfl⟩
    · rcases hmem_T hx with ⟨g, hg, hpos, hhalf, hneg⟩
      refine ⟨g, hg, hpos, hhalf, Or.inr ?_⟩
      calc x = -(-x) := (neg_neg x).symm
        _ = -(g : ZMod n) := by rw [hneg]
  have hgen_ne : ∀ {t₁ t₂ : Fin r} {g₁ g₂ : ℕ}, t₁ ≠ t₂ →
      (g₁ = a t₁ ∨ g₁ = b t₁) → (g₂ = a t₂ ∨ g₂ = b t₂) → g₁ ≠ g₂ := by
    intro t₁ t₂ g₁ g₂ hne hg₁ hg₂
    have hd := hdisj_gen t₁ t₂ hne
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · exact hd.1
    · exact hd.2.1
    · exact hd.2.2.1
    · exact hd.2.2.2
  -- Edge disjointness of the paired 4-regular factors.
  have hdisj_edge : ∀ i j : Fin r, i ≠ j → ∀ u v : ZMod n,
      ¬ ((circulantGraph n (T i)).Adj u v ∧ (circulantGraph n (T j)).Adj u v) := by
    intro i j hne u v ⟨hi, hj⟩
    have hsub_neg : u - v = -(v - u) := by ring
    have hi' : v - u ∈ T i ∨ -(v - u) ∈ T i := by
      rw [← hsub_neg]
      exact hi.2
    have hj' : v - u ∈ T j ∨ -(v - u) ∈ T j := by
      rw [← hsub_neg]
      exact hj.2
    rcases hmem_T_pm hi' with ⟨g₁, hg₁, hpos₁, hhalf₁, hx₁⟩
    rcases hmem_T_pm hj' with ⟨g₂, hg₂, hpos₂, hhalf₂, hx₂⟩
    have hg_ne : g₁ ≠ g₂ := hgen_ne hne hg₁ hg₂
    rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
    · exact hg_ne (natCast_eq_imp_eq_of_lt (by omega) (by omega) (hx₁.symm.trans hx₂))
    · exact natCast_ne_neg_of_half hpos₁ hhalf₁ hpos₂ hhalf₂ (hx₁.symm.trans hx₂)
    · exact natCast_ne_neg_of_half hpos₂ hhalf₂ hpos₁ hhalf₁ (hx₂.symm.trans hx₁)
    · exact hg_ne (natCast_eq_imp_eq_of_lt (by omega) (by omega)
        (neg_inj.mp (hx₁.symm.trans hx₂)))
  -- Upper bound via rotation merging.
  have hmerge := circulant_merging_of_translates T hdisj_edge (fun _ => 3)
    f hf (fun _ => ⟨2, by omega⟩) hpack
  have hcount : 1 + ∑ _i : Fin r, (3 - 1) = 2 * r + 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [hcount] at hmerge
  have hub : ecdIndex (circulantGraph n S) ≤ ((2 * r + 1 : ℕ) : ℕ∞) :=
    ecdIndex_le_of_hasKEcd hmerge
  -- Lower bound via `4r`-regularity and odd order.
  have h0 : (0 : ZMod n) ∉ S := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨t, _, ht⟩
    rcases hmem_T ht with ⟨g, _, hpos, hhalf, heq⟩
    exact natCast_ne_zero_of_pos_lt hpos (by omega) heq.symm
  have hdisj_neg : Disjoint S (S.image (fun x => -x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨t₁, _, ht₁⟩
    rcases Finset.mem_image.mp hx2 with ⟨y, hy, hneg⟩
    rcases Finset.mem_biUnion.mp hy with ⟨t₂, _, ht₂⟩
    rcases hmem_T ht₁ with ⟨g₁, _, hpos₁, hhalf₁, rfl⟩
    rcases hmem_T ht₂ with ⟨g₂, _, hpos₂, hhalf₂, rfl⟩
    exact natCast_ne_neg_of_half hpos₁ hhalf₁ hpos₂ hhalf₂ hneg.symm
  have hT_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) T := by
    intro t₁ _ t₂ _ hne
    change Disjoint (T t₁) (T t₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases hmem_T hx₁ with ⟨g₁, hg₁, _, hhalf₁, rfl⟩
    rcases hmem_T hx₂ with ⟨g₂, hg₂, _, hhalf₂, heq⟩
    exact hgen_ne hne hg₁ hg₂ (natCast_eq_imp_eq_of_lt (by omega) (by omega) heq)
  have hT_card : ∀ t : Fin r, (T t).card = 2 := by
    intro t
    have hb := hbounds t
    refine Finset.card_pair ?_
    intro heq
    have := natCast_eq_imp_eq_of_lt (by omega) (by omega) heq
    omega
  have hScard : S.card = 2 * r := by
    calc S.card
        = ∑ t : Fin r, (T t).card := Finset.card_biUnion hT_disj
      _ = ∑ _t : Fin r, 2 := Finset.sum_congr rfl fun t _ => hT_card t
      _ = 2 * r := by simp [mul_comm]
  have hreg : ∀ v : ZMod n, ((circulantGraph n S).neighborFinset v).card = 2 * (2 * r) := by
    intro v
    rw [circulantGraph_regular h0 hdisj_neg v, hScard]
  have hodd_card : Odd (Fintype.card (ZMod n)) := by
    rw [ZMod.card]
    exact hodd
  have hlb : ((2 * r + 1 : ℕ) : ℕ∞) ≤ ecdIndex (circulantGraph n S) :=
    odd_order_2k_regular_ecdIndex_ge (by omega) hodd_card hreg
  exact le_antisymm hub hlb

/-- Colouring form of the paired small-support `4r`-regular circulant ecd-index theorem
(generalizing Corollary 24 of `arXiv:2611.41240v1` to `IsKEcdColoring` factors of arbitrary
support bound `B`): if `n` is odd, `r ≥ 1`, `B * B * (r - 1) < n`, and `r` disjoint pairs
`(a t, b t)` in `(0, n / 2)` each admit a 3-ecd colouring of `circulant4 n (a t) (b t)` whose
third colour class has support at most `B`, then the union `4r`-regular circulant has ecd index
`2 * r + 1`. -/
theorem circulant_4r_paired_small_support_ecdIndex {n r B : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (hnB : B * B * (r - 1) < n)
    (a b : Fin r → ℕ)
    (hbounds : ∀ t : Fin r, 0 < a t ∧ a t < b t ∧ 2 * b t < n)
    (hdisj_gen : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ →
      a t₁ ≠ a t₂ ∧ a t₁ ≠ b t₂ ∧ b t₁ ≠ a t₂ ∧ b t₁ ≠ b t₂)
    (hfactors : ∀ t : Fin r, ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulant4 n (a t) (b t)) 3 F ∧
      (classSupport (circulant4 n (a t) (b t)) F (⟨2, by omega⟩ : Fin 3)).card ≤ B) :
    ecdIndex (circulantGraph n
      (Finset.univ.biUnion (fun t : Fin r =>
        ({(a t : ZMod n), (b t : ZMod n)} : Finset (ZMod n))))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  let T : Fin r → Finset (ZMod n) := fun t => {(a t : ZMod n), (b t : ZMod n)}
  let f : ∀ t : Fin r, Sym2 (ZMod n) → Fin (2 * 3) := fun t => (hfactors t).choose
  have hf : ∀ t : Fin r, IsKEcdColoring (circulantGraph n (T t)) 3 (f t) :=
    fun t => (hfactors t).choose_spec.1
  have hsupp_le : ∀ t : Fin r,
      (classSupport (circulantGraph n (T t)) (f t) ⟨2, by omega⟩).card ≤ B :=
    fun t => (hfactors t).choose_spec.2
  have hbound : ∀ i : Fin r,
      (classSupport (circulantGraph n (T i)) (f i) ⟨2, by omega⟩).card *
        (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val),
          (classSupport (circulantGraph n (T j)) (f j) ⟨2, by omega⟩).card) < n := by
    intro i
    let A : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j.val < i.val)
    have hA_sub : A ⊆ Finset.univ.erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      intro heq
      subst heq
      omega
    have hA_card : A.card ≤ r - 1 := by
      calc A.card
          ≤ (Finset.univ.erase i).card := Finset.card_le_card hA_sub
        _ = (Finset.univ : Finset (Fin r)).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_univ i)
        _ = r - 1 := by simp
    have hsum_le :
        ∑ j ∈ A, (classSupport (circulantGraph n (T j)) (f j) ⟨2, by omega⟩).card ≤
          B * (r - 1) := by
      calc ∑ j ∈ A, (classSupport (circulantGraph n (T j)) (f j) ⟨2, by omega⟩).card
          ≤ ∑ _j ∈ A, B := Finset.sum_le_sum fun j _ => hsupp_le j
        _ = A.card * B := by simp
        _ ≤ (r - 1) * B := Nat.mul_le_mul_right B hA_card
        _ = B * (r - 1) := mul_comm _ _
    calc (classSupport (circulantGraph n (T i)) (f i) ⟨2, by omega⟩).card *
          (∑ j ∈ A, (classSupport (circulantGraph n (T j)) (f j) ⟨2, by omega⟩).card)
        ≤ B * (B * (r - 1)) := Nat.mul_le_mul (hsupp_le i) hsum_le
      _ = B * B * (r - 1) := by ring
      _ < n := hnB
  exact circulant_4r_paired_translates_ecdIndex hr hodd a b hbounds hdisj_gen f hf
    (exists_disjoint_translates _ hbound)

/-- Generator-list version of `circulant_4r_paired_small_support_ecdIndex`: given an injective
list `g : Fin (2 * r) → ℕ` of generators in `(0, n / 2)` such that each consecutive pair
`(g (2 * t), g (2 * t + 1))` admits a 3-ecd colouring with third-class support at most `B`, if
`n` is odd and `B * B * (r - 1) < n` then the `4r`-regular circulant generated by `g` has ecd
index `2 * r + 1`. -/
theorem circulant_4r_gen_list_ecdIndex {n r B : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (hnB : B * B * (r - 1) < n)
    (g : Fin (2 * r) → ℕ)
    (hinj : Function.Injective g)
    (hbounds : ∀ i : Fin (2 * r), 0 < g i ∧ 2 * g i < n)
    (hfactors : ∀ t : Fin r,
      ∃ F : Sym2 (ZMod n) → Fin 6,
        IsKEcdColoring
          (circulant4 n (g ⟨2 * t.val, by omega⟩) (g ⟨2 * t.val + 1, by omega⟩)) 3 F ∧
        (classSupport
          (circulant4 n (g ⟨2 * t.val, by omega⟩) (g ⟨2 * t.val + 1, by omega⟩))
          F (⟨2, by omega⟩ : Fin 3)).card ≤ B) :
    ecdIndex (circulantGraph n (Finset.univ.image (fun i : Fin (2 * r) => (g i : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  let g0 : Fin r → ℕ := fun t => g ⟨2 * t.val, by omega⟩
  let g1 : Fin r → ℕ := fun t => g ⟨2 * t.val + 1, by omega⟩
  let a : Fin r → ℕ := fun t => min (g0 t) (g1 t)
  let b : Fin r → ℕ := fun t => max (g0 t) (g1 t)
  have hpair_ne : ∀ t : Fin r, g0 t ≠ g1 t := by
    intro t heq
    have hidx := hinj heq
    have := congrArg Fin.val hidx
    dsimp only at this
    omega
  have hab_bounds : ∀ t : Fin r, 0 < a t ∧ a t < b t ∧ 2 * b t < n := by
    intro t
    have h0 := hbounds ⟨2 * t.val, by omega⟩
    have h1 := hbounds ⟨2 * t.val + 1, by omega⟩
    have hne := hpair_ne t
    dsimp only [a, b, g0, g1] at hne ⊢
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact ⟨h0.1, hlt, h1.2⟩
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      exact ⟨h1.1, hgt, h0.2⟩
  have hmem_pair : ∀ (t : Fin r) (x : ℕ), (x = a t ∨ x = b t) →
      x = g0 t ∨ x = g1 t := by
    intro t x hx
    dsimp only [a, b] at hx
    rcases le_total (g0 t) (g1 t) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hx
      exact hx
    · rw [min_eq_right hle, max_eq_left hle] at hx
      exact hx.symm
  have hab_disj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ →
      a t₁ ≠ a t₂ ∧ a t₁ ≠ b t₂ ∧ b t₁ ≠ a t₂ ∧ b t₁ ≠ b t₂ := by
    have hneq_of : ∀ {t₁ t₂ : Fin r} {x y : ℕ}, t₁ ≠ t₂ →
        (x = g0 t₁ ∨ x = g1 t₁) → (y = g0 t₂ ∨ y = g1 t₂) → x ≠ y := by
      intro t₁ t₂ x y hne hx hy heq
      have htne : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · have := congrArg Fin.val (hinj heq); dsimp only at this; omega
      · have := congrArg Fin.val (hinj heq); dsimp only at this; omega
      · have := congrArg Fin.val (hinj heq); dsimp only at this; omega
      · have := congrArg Fin.val (hinj heq); dsimp only at this; omega
    intro t₁ t₂ hne
    exact ⟨hneq_of hne (hmem_pair t₁ _ (Or.inl rfl)) (hmem_pair t₂ _ (Or.inl rfl)),
      hneq_of hne (hmem_pair t₁ _ (Or.inl rfl)) (hmem_pair t₂ _ (Or.inr rfl)),
      hneq_of hne (hmem_pair t₁ _ (Or.inr rfl)) (hmem_pair t₂ _ (Or.inl rfl)),
      hneq_of hne (hmem_pair t₁ _ (Or.inr rfl)) (hmem_pair t₂ _ (Or.inr rfl))⟩
  have hab_factors : ∀ t : Fin r, ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulant4 n (a t) (b t)) 3 F ∧
      (classSupport (circulant4 n (a t) (b t)) F (⟨2, by omega⟩ : Fin 3)).card ≤ B := by
    intro t
    have hgraph : circulant4 n (a t) (b t) = circulant4 n (g0 t) (g1 t) := by
      dsimp only [a, b]
      rcases le_total (g0 t) (g1 t) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle]
        exact circulant4_symm n (g1 t) (g0 t)
    rw [hgraph]
    exact hfactors t
  have hset_eq :
      Finset.univ.image (fun i : Fin (2 * r) => (g i : ZMod n)) =
      Finset.univ.biUnion (fun t : Fin r =>
        ({(a t : ZMod n), (b t : ZMod n)} : Finset (ZMod n))) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      let t : Fin r := ⟨i.val / 2, by omega⟩
      refine ⟨t, ?_⟩
      have hpair_set : (g0 t = a t ∨ g0 t = b t) ∧ (g1 t = a t ∨ g1 t = b t) := by
        dsimp only [a, b]
        rcases le_total (g0 t) (g1 t) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]; exact ⟨Or.inl rfl, Or.inr rfl⟩
        · rw [min_eq_right hle, max_eq_left hle]; exact ⟨Or.inr rfl, Or.inl rfl⟩
      by_cases heven : i.val % 2 = 0
      · have hi : i = ⟨2 * t.val, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi]
        rcases hpair_set.1 with h | h
        · exact Or.inl (congrArg (Nat.cast : ℕ → ZMod n) h)
        · exact Or.inr (congrArg (Nat.cast : ℕ → ZMod n) h)
      · have hi : i = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi]
        rcases hpair_set.2 with h | h
        · exact Or.inl (congrArg (Nat.cast : ℕ → ZMod n) h)
        · exact Or.inr (congrArg (Nat.cast : ℕ → ZMod n) h)
    · rintro ⟨t, rfl | rfl⟩
      · rcases hmem_pair t (a t) (Or.inl rfl) with h | h
        · exact ⟨⟨2 * t.val, by omega⟩, congrArg (Nat.cast : ℕ → ZMod n) h.symm⟩
        · exact ⟨⟨2 * t.val + 1, by omega⟩, congrArg (Nat.cast : ℕ → ZMod n) h.symm⟩
      · rcases hmem_pair t (b t) (Or.inr rfl) with h | h
        · exact ⟨⟨2 * t.val, by omega⟩, congrArg (Nat.cast : ℕ → ZMod n) h.symm⟩
        · exact ⟨⟨2 * t.val + 1, by omega⟩, congrArg (Nat.cast : ℕ → ZMod n) h.symm⟩
  rw [hset_eq]
  exact circulant_4r_paired_small_support_ecdIndex hr hodd hnB a b
    hab_bounds hab_disj hab_factors

/-- `Finset`-generator corollary of `circulant_4r_gen_list_ecdIndex`: for an odd order `n`,
`r ≥ 1`, and a set `S : Finset ℕ` of `2 * r` generators in `(0, n / 2)`, if `B * B * (r - 1) < n`
and every ordered pair `a < b` from `S` admits a 3-ecd colouring of `circulant4 n a b` with
third-class support at most `B`, then the `4r`-regular circulant generated by `S` has ecd index
`2 * r + 1`. -/
theorem circulant_4r_finset_ecdIndex {n r B : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (hnB : B * B * (r - 1) < n)
    (S : Finset ℕ) (hcard : S.card = 2 * r)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < n)
    (hpairs : ∀ a ∈ S, ∀ b ∈ S, a < b →
      ∃ F : Sym2 (ZMod n) → Fin 6,
        IsKEcdColoring (circulant4 n a b) 3 F ∧
        (classSupport (circulant4 n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ B) :
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  let e : Fin (2 * r) ↪o ℕ := S.orderEmbOfFin hcard
  have hmem : ∀ i : Fin (2 * r), e i ∈ S := fun i => S.orderEmbOfFin_mem hcard i
  have hset_eq :
      S.image (fun x : ℕ => (x : ZMod n)) =
      Finset.univ.image (fun i : Fin (2 * r) => ((e i : ℕ) : ZMod n)) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      have hrange : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin S hcard]
        exact hxS
      rcases hrange with ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, hmem i, rfl⟩
  rw [hset_eq]
  refine circulant_4r_gen_list_ecdIndex hr hodd hnB (fun i => e i) e.injective
    (fun i => hbounds (e i) (hmem i)) (fun t => ?_)
  have hlt : e ⟨2 * t.val, by omega⟩ < e ⟨2 * t.val + 1, by omega⟩ :=
    e.strictMono (show (⟨2 * t.val, by omega⟩ : Fin (2 * r)) < ⟨2 * t.val + 1, by omega⟩ by
      change 2 * t.val < 2 * t.val + 1; omega)
  exact hpairs _ (hmem _) _ (hmem _) hlt

end TruthMines.Results.CirculantEvenCycles
