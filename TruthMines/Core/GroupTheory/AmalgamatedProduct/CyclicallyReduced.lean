/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Logic.Relation

/-!
# Syllable Length, Cyclically Reduced Words, and Solitar's Conjugacy Theorem

This module extends Mathlib's `Monoid.PushoutI` (the indexed amalgamated free product of groups
`G : ι → Type*` along injective homomorphisms `φ : ∀ i, H →* G i`) with the combinatorial
theory of syllable length, cyclically reduced words, and Solitar's conjugacy theorem
(Lyndon & Schupp, *Combinatorial Group Theory*, Ch. IV §2, Thm. 2.8; Magnus, Karrass, & Solitar,
*Combinatorial Group Theory*, §4.2, Thm. 4.6; Serre, *Trees*, Ch. I §1.3).

## Main Definitions and Results

* `syllableLength`: the normal-form syllable length of an element of `Monoid.PushoutI φ`, proved
  independent of the choice of coset transversal and equal to `w.toList.length` for any Mathlib
  `PushoutI.Reduced` word representing the element.
* `IsCyclicallyReduced`: predicate for a `PushoutI.Reduced` word whose first and last letters
  lie in distinct factors whenever the length is at least `2`.
* `exists_conj_base_or_of_or_cyclicallyReduced`: every element of `Monoid.PushoutI φ` is conjugate either to
  an element of `(base φ).range`, an element of `(PushoutI.of i).range`, or `ofCoprodI w.prod`
  for a cyclically reduced word `w` of length at least `2`.
* `syllableLength_pow_of_cyclicallyReduced`, `not_isOfFinOrder_of_cyclicallyReduced`: for a
  cyclically reduced word `w` of length `L ≥ 2`, `(ofCoprodI w.prod) ^ n` has syllable length
  `n * L` for every `n ≥ 1`, hence `ofCoprodI w.prod` has infinite order.
* `solitar_conjugacy_core`, `not_isConj_of_range_of_cyclicallyReduced`,
  `solitar_conjugacy_cyclicallyReduced_iff` (**Solitar's Conjugacy Theorem**, length `≥ 2` case):
  a cyclically reduced word `w` of length `≥ 2` is never conjugate to an element of any factor
  `(PushoutI.of i).range`, and is conjugate to another cyclically reduced word `v` of length `≥ 2`
  if and only if `ofCoprodI v.prod` is a `(base φ).range`-conjugate of a cyclic permutation of `w`.
* `solitar_conjugacy_factor_not_conj_base`, `solitar_conjugacy_base_of`,
  `solitar_conjugacy_base_iff`: factor-element and amalgam-element conjugacy criteria via finite
  chains of factorwise conjugacies in `H`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.GroupTheory.AmalgamatedProduct

open Monoid Monoid.CoprodI Monoid.PushoutI Monoid.PushoutI.NormalWord

private lemma isChain_append_sigma {ι : Type*} {G : ι → Type*} {l₁ l₂ : List (Σ i, G i)}
    (h₁ : l₁.IsChain (fun a b => a.1 ≠ b.1))
    (h₂ : l₂.IsChain (fun a b => a.1 ≠ b.1))
    (hb : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, a.1 ≠ b.1) :
    (l₁ ++ l₂).IsChain (fun a b => a.1 ≠ b.1) :=
  List.isChain_append.mpr ⟨h₁, h₂, hb⟩

section ReducedAndLength

variable {ι : Type*} {G : ι → Type*} {H : Type*}
  [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

private lemma of_eq_of_eq_fst {a b : Σ i, G i} (h : a.1 = b.1) :
    PushoutI.of (φ := φ) a.1 a.2 = PushoutI.of b.1 (h ▸ a.2) := by
  cases a; cases b; dsimp at h; subst h; rfl

private lemma of_inv_eq_of_eq_fst {a b : Σ i, G i} (h : a.1 = b.1) :
    (PushoutI.of (φ := φ) a.1 a.2)⁻¹ = PushoutI.of b.1 (h ▸ a.2⁻¹) := by
  cases a; cases b; dsimp at h; subst h; simp

/-- Every `NormalWord` is reduced in the sense of `Monoid.PushoutI.Reduced`. -/
lemma normalWord_reduced {d : Transversal φ} (w : NormalWord d) :
    Reduced φ w.toWord := by
  intro g hg hmem
  have hset : g.2 ∈ d.set g.1 := w.normalized g.1 g.2 hg
  have h1 : g.2 ≠ 1 := w.toWord.ne_one g hg
  have heq : ((d.compl g.1).equiv g.2).2 = ⟨1, d.one_mem g.1⟩ :=
    Subtype.ext ((d.compl g.1).coe_equiv_snd_eq_one_iff_mem (d.one_mem g.1) |>.mpr hmem)
  have hself : ((d.compl g.1).equiv g.2).2 = ⟨g.2, hset⟩ :=
    Subtype.ext ((d.compl g.1).equiv_snd_eq_self_iff_mem (one_mem _) |>.mpr hset)
  have : g.2 = 1 := congrArg Subtype.val (hself.symm.trans heq)
  exact h1 this

/-- Every `base φ h * ofCoprodI w.prod` with `w` reduced has a `NormalWord` representative with
the exact same factor-index sequence. -/
lemma exists_normalWord_base_mul_prod_eq (d : Transversal φ) (h : H) {w : Word G}
    (hw : Reduced φ w) :
    ∃ w' : NormalWord d, w'.prod = base φ h * ofCoprodI w.prod ∧
      w'.toList.map Sigma.fst = w.toList.map Sigma.fst := by
  rcases hw.exists_normalWord_prod_eq d with ⟨w', hw'prod, hw'map⟩
  refine ⟨h • w', ?_, ?_⟩
  · rw [prod_base_smul, hw'prod]
  · simpa [base_smul_def'] using hw'map

/-- Uniqueness of the factor-index sequence across all reduced representations of an element of
`Monoid.PushoutI φ`. -/
theorem map_fst_eq_of_base_mul_prod_eq (hφ : ∀ i, Function.Injective (φ i))
    {h₁ h₂ : H} {w₁ w₂ : Word G} (hw₁ : Reduced φ w₁) (hw₂ : Reduced φ w₂)
    (heq : base φ h₁ * ofCoprodI w₁.prod = base φ h₂ * ofCoprodI w₂.prod) :
    w₁.toList.map Sigma.fst = w₂.toList.map Sigma.fst := by
  rcases transversal_nonempty φ hφ with ⟨d⟩
  rcases exists_normalWord_base_mul_prod_eq d h₁ hw₁ with ⟨n₁, hn₁prod, hn₁map⟩
  rcases exists_normalWord_base_mul_prod_eq d h₂ hw₂ with ⟨n₂, hn₂prod, hn₂map⟩
  have hn : n₁ = n₂ := prod_injective (hn₁prod.trans (heq.trans hn₂prod.symm))
  rw [← hn₁map, ← hn₂map, hn]

/-- Uniqueness of the factor-index sequence for two reduced words with equal products. -/
theorem map_fst_eq_of_prod_eq (hφ : ∀ i, Function.Injective (φ i))
    {w₁ w₂ : Word G} (hw₁ : Reduced φ w₁) (hw₂ : Reduced φ w₂)
    (heq : ofCoprodI (φ := φ) w₁.prod = ofCoprodI w₂.prod) :
    w₁.toList.map Sigma.fst = w₂.toList.map Sigma.fst :=
  map_fst_eq_of_base_mul_prod_eq hφ hw₁ hw₂ (h₁ := 1) (h₂ := 1) (by simpa using heq)

/-- The syllable length of an element of `Monoid.PushoutI φ`, defined via a choice of normal-form
transversal and shown below to be independent of that choice. -/
noncomputable def syllableLength (hφ : ∀ i, Function.Injective (φ i)) (x : PushoutI φ) : ℕ :=
  letI := Classical.decEq ι
  letI := fun i => Classical.decEq (G i)
  let d := Classical.choice (transversal_nonempty φ hφ)
  (NormalWord.equiv (d := d) x).toList.length

/-- `syllableLength` is independent of the chosen transversal `d`. -/
theorem syllableLength_eq_normalWord_length {d : Transversal φ} (w : NormalWord d) :
    syllableLength d.injective w.prod = w.toList.length := by
  classical
  unfold syllableLength
  let d₀ := Classical.choice (transversal_nonempty φ d.injective)
  let w₀ : NormalWord d₀ := NormalWord.equiv (d := d₀) w.prod
  have hprod : w₀.prod = w.prod := (NormalWord.equiv (d := d₀)).symm_apply_apply w.prod
  have hmap := map_fst_eq_of_base_mul_prod_eq d.injective
    (normalWord_reduced w₀) (normalWord_reduced w) hprod
  have hlen := congrArg List.length hmap
  simpa using hlen

/-- `syllableLength (base φ h * ofCoprodI w.prod) = w.toList.length` for any reduced word `w`. -/
theorem syllableLength_base_mul_ofCoprodI (hφ : ∀ i, Function.Injective (φ i)) (h : H)
    {w : Word G} (hw : Reduced φ w) :
    syllableLength hφ (base φ h * ofCoprodI w.prod) = w.toList.length := by
  rcases transversal_nonempty φ hφ with ⟨d⟩
  rcases exists_normalWord_base_mul_prod_eq d h hw with ⟨n, hnprod, hnmap⟩
  rw [← hnprod, syllableLength_eq_normalWord_length]
  have hlen := congrArg List.length hnmap
  simpa using hlen

/-- `syllableLength (ofCoprodI w.prod) = w.toList.length` for any reduced word `w`. -/
theorem syllableLength_ofCoprodI (hφ : ∀ i, Function.Injective (φ i))
    {w : Word G} (hw : Reduced φ w) :
    syllableLength hφ (ofCoprodI w.prod) = w.toList.length := by
  simpa using syllableLength_base_mul_ofCoprodI hφ 1 hw

/-- Construct a `CoprodI.Word` from a reduced alternating list of letters. -/
def mkReducedWord (l : List (Σ i, G i))
    (hchain : l.IsChain (fun a b => a.1 ≠ b.1))
    (hred : ∀ g ∈ l, g.2 ∉ (φ g.1).range) : Word G where
  toList := l
  ne_one g hg h1 := hred g hg (h1 ▸ (φ g.1).range.one_mem)
  chain_ne := hchain

@[simp]
lemma mkReducedWord_toList (l : List (Σ i, G i))
    (hchain : l.IsChain (fun a b => a.1 ≠ b.1))
    (hred : ∀ g ∈ l, g.2 ∉ (φ g.1).range) :
    (mkReducedWord l hchain hred).toList = l := rfl

lemma mkReducedWord_reduced (l : List (Σ i, G i))
    (hchain : l.IsChain (fun a b => a.1 ≠ b.1))
    (hred : ∀ g ∈ l, g.2 ∉ (φ g.1).range) :
    Reduced φ (mkReducedWord l hchain hred) := hred

/-- Product of a list of letters in `PushoutI φ`. -/
def listProd (l : List (Σ i, G i)) : PushoutI φ :=
  (l.map fun g => PushoutI.of (φ := φ) g.1 g.2).prod

lemma ofCoprodI_word_prod (w : Word G) :
    ofCoprodI (φ := φ) w.prod = listProd w.toList := by
  simp [Word.prod, listProd, map_list_prod, Function.comp_def]

@[simp] lemma listProd_nil : listProd (φ := φ) [] = 1 := rfl

@[simp] lemma listProd_cons (g : Σ i, G i) (l : List (Σ i, G i)) :
    listProd (φ := φ) (g :: l) = PushoutI.of g.1 g.2 * listProd l := by
  simp [listProd]

@[simp] lemma listProd_append (l₁ l₂ : List (Σ i, G i)) :
    listProd (φ := φ) (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  simp [listProd]

/-- Reverse-inverse of a list of letters. -/
def listInv (l : List (Σ i, G i)) : List (Σ i, G i) :=
  (l.map fun g => (⟨g.1, g.2⁻¹⟩ : Σ i, G i)).reverse

@[simp] lemma listInv_nil : listInv (G := G) [] = [] := rfl

@[simp] lemma listInv_length (l : List (Σ i, G i)) : (listInv l).length = l.length := by
  simp [listInv]

lemma listProd_listInv (l : List (Σ i, G i)) :
    listProd (φ := φ) (listInv l) = (listProd l)⁻¹ := by
  induction l with
  | nil => simp [listInv]
  | cons a t ih =>
    simp only [listInv, List.map_cons, List.reverse_cons, listProd_append, listProd_cons,
      listProd_nil, mul_one, map_inv, mul_inv_rev]
    rw [← listInv, ih]

lemma isChain_listInv {l : List (Σ i, G i)} (hl : l.IsChain (fun a b => a.1 ≠ b.1)) :
    (listInv l).IsChain (fun a b => a.1 ≠ b.1) := by
  unfold listInv
  rw [List.isChain_reverse]
  have hmap : (l.map fun g => (⟨g.1, g.2⁻¹⟩ : Σ i, G i)).IsChain (fun a b => a.1 ≠ b.1) := by
    rw [List.isChain_map]
    exact hl
  exact hmap.imp (fun _ _ h => h.symm)

lemma reduced_listInv {l : List (Σ i, G i)} (hl : ∀ g ∈ l, g.2 ∉ (φ g.1).range) :
    ∀ g ∈ listInv l, g.2 ∉ (φ g.1).range := by
  intro g hg
  simp only [listInv, List.mem_reverse, List.mem_map] at hg
  rcases hg with ⟨a, ha, rfl⟩
  simpa [Subgroup.inv_mem_iff] using hl a ha

/-- Reverse-inverse of a `CoprodI.Word`. -/
def wordInv (w : Word G) : Word G where
  toList := listInv w.toList
  ne_one g hg := by
    simp only [listInv, List.mem_reverse, List.mem_map] at hg
    rcases hg with ⟨a, ha, rfl⟩
    exact inv_ne_one.mpr (w.ne_one a ha)
  chain_ne := isChain_listInv w.chain_ne

@[simp] lemma wordInv_toList (w : Word G) : (wordInv w).toList = listInv w.toList := rfl

lemma wordInv_reduced {w : Word G} (hw : Reduced φ w) : Reduced φ (wordInv w) :=
  reduced_listInv hw

lemma ofCoprodI_wordInv_prod (w : Word G) :
    ofCoprodI (φ := φ) (wordInv w).prod = (ofCoprodI w.prod)⁻¹ := by
  rw [ofCoprodI_word_prod, wordInv_toList, listProd_listInv, ← ofCoprodI_word_prod]

/-- Absorbing `base φ h` on the left into a nonempty reduced word preserves reducedness and
the factor-index sequence. -/
lemma exists_reduced_base_mul_of_nonempty (h : H) {w : Word G} (hw : Reduced φ w)
    (hne : w.toList ≠ []) :
    ∃ w' : Word G, Reduced φ w' ∧
      ofCoprodI w'.prod = base φ h * ofCoprodI w.prod ∧
      w'.toList.map Sigma.fst = w.toList.map Sigma.fst := by
  cases hl : w.toList with
  | nil => exact absurd hl hne
  | cons a t =>
    have hch : (⟨a.1, φ a.1 h * a.2⟩ :: t : List (Σ i, G i)).IsChain (fun x y => x.1 ≠ y.1) := by
      have hwc := w.chain_ne
      rw [hl] at hwc
      rw [List.isChain_cons] at hwc ⊢
      exact ⟨fun b hb => hwc.1 b hb, hwc.2⟩
    have hred : ∀ g ∈ (⟨a.1, φ a.1 h * a.2⟩ :: t : List (Σ i, G i)), g.2 ∉ (φ g.1).range := by
      intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · intro hmem
        have ha : a.2 ∉ (φ a.1).range := hw a (hl ▸ List.mem_cons_self)
        exact ha ((Subgroup.mul_mem_cancel_left (φ a.1).range ⟨h, rfl⟩).mp hmem)
      · exact hw g (hl ▸ List.mem_cons_of_mem _ hg)
    refine ⟨mkReducedWord _ hch hred, mkReducedWord_reduced _ hch hred, ?_, ?_⟩
    · rw [ofCoprodI_word_prod, ofCoprodI_word_prod, mkReducedWord_toList, hl,
        listProd_cons, listProd_cons, map_mul, of_apply_eq_base, mul_assoc]
    · simp [mkReducedWord]

/-- Absorbing `base φ h` on the right into a nonempty reduced word preserves reducedness and
the factor-index sequence. -/
lemma exists_reduced_mul_base_of_nonempty (h : H) {w : Word G} (hw : Reduced φ w)
    (hne : w.toList ≠ []) :
    ∃ w' : Word G, Reduced φ w' ∧
      ofCoprodI w'.prod = ofCoprodI w.prod * base φ h ∧
      w'.toList.map Sigma.fst = w.toList.map Sigma.fst := by
  have hne' : (wordInv w).toList ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp at this
    exact hne this
  rcases exists_reduced_base_mul_of_nonempty h⁻¹ (wordInv_reduced hw) hne' with
    ⟨u, hu, huprod, humap⟩
  refine ⟨wordInv u, wordInv_reduced hu, ?_, ?_⟩
  · rw [ofCoprodI_wordInv_prod, huprod, mul_inv_rev, ofCoprodI_wordInv_prod, inv_inv, ← map_inv,
      inv_inv]
  · have hrev := congrArg List.reverse humap
    simpa [wordInv, listInv, List.map_reverse, List.map_map, Function.comp_def] using hrev

lemma syllableLength_mul_base (hφ : ∀ i, Function.Injective (φ i)) (x : PushoutI φ) (h : H) :
    syllableLength hφ (x * base φ h) = syllableLength hφ x := by
  rcases transversal_nonempty φ hφ with ⟨d⟩
  let _ := Classical.decEq ι
  let _ := fun i => Classical.decEq (G i)
  let n : NormalWord d := NormalWord.equiv (d := d) x
  have hx : n.prod = x := (NormalWord.equiv (d := d)).symm_apply_apply x
  rw [← hx, syllableLength_eq_normalWord_length]
  by_cases hnil : n.toList = []
  · have hprod : n.prod = base φ n.head := by
      simp [NormalWord.prod, Word.prod, hnil]
    rw [hprod, ← map_mul]
    have hempty : syllableLength hφ (base φ (n.head * h)) = 0 := by
      simpa using syllableLength_base_mul_ofCoprodI hφ (n.head * h) (w := .empty) (by simp [Reduced])
    rw [hempty, hnil, List.length_nil]
  · rcases exists_reduced_mul_base_of_nonempty h (normalWord_reduced n) hnil with
      ⟨w', hw', hw'prod, hw'map⟩
    rw [NormalWord.prod, mul_assoc, ← hw'prod, syllableLength_base_mul_ofCoprodI hφ n.head hw']
    have hlen := congrArg List.length hw'map
    simpa using hlen

@[simp]
lemma syllableLength_base (hφ : ∀ i, Function.Injective (φ i)) (h : H) :
    syllableLength hφ (base φ h) = 0 := by
  simpa using syllableLength_base_mul_ofCoprodI hφ h (w := .empty) (by simp [Reduced])

@[simp]
lemma syllableLength_one (hφ : ∀ i, Function.Injective (φ i)) :
    syllableLength hφ (1 : PushoutI φ) = 0 := by
  simpa using syllableLength_base hφ 1

lemma syllableLength_base_mul (hφ : ∀ i, Function.Injective (φ i)) (h : H) (x : PushoutI φ) :
    syllableLength hφ (base φ h * x) = syllableLength hφ x := by
  rcases transversal_nonempty φ hφ with ⟨d⟩
  let _ := Classical.decEq ι
  let _ := fun i => Classical.decEq (G i)
  let n : NormalWord d := NormalWord.equiv (d := d) x
  have hx : n.prod = x := (NormalWord.equiv (d := d)).symm_apply_apply x
  rw [← hx, syllableLength_eq_normalWord_length, NormalWord.prod, ← mul_assoc, ← map_mul,
    syllableLength_base_mul_ofCoprodI hφ _ (normalWord_reduced n)]

lemma syllableLength_inv (hφ : ∀ i, Function.Injective (φ i)) (x : PushoutI φ) :
    syllableLength hφ x⁻¹ = syllableLength hφ x := by
  rcases transversal_nonempty φ hφ with ⟨d⟩
  let _ := Classical.decEq ι
  let _ := fun i => Classical.decEq (G i)
  let n : NormalWord d := NormalWord.equiv (d := d) x
  have hx : n.prod = x := (NormalWord.equiv (d := d)).symm_apply_apply x
  rw [← hx, syllableLength_eq_normalWord_length, NormalWord.prod, mul_inv_rev,
    show (base φ n.head)⁻¹ = base φ n.head⁻¹ from (map_inv (base φ) n.head).symm,
    syllableLength_mul_base, ← ofCoprodI_wordInv_prod,
    syllableLength_ofCoprodI hφ (wordInv_reduced (normalWord_reduced n))]
  simp

theorem syllableLength_eq_zero_iff (hφ : ∀ i, Function.Injective (φ i)) (x : PushoutI φ) :
    syllableLength hφ x = 0 ↔ x ∈ (base φ).range := by
  constructor
  · intro h0
    rcases transversal_nonempty φ hφ with ⟨d⟩
    let _ := Classical.decEq ι
    let _ := fun i => Classical.decEq (G i)
    let n : NormalWord d := NormalWord.equiv (d := d) x
    have hx : n.prod = x := (NormalWord.equiv (d := d)).symm_apply_apply x
    rw [← hx, syllableLength_eq_normalWord_length] at h0
    have hnil : n.toList = [] := List.eq_nil_of_length_eq_zero h0
    refine ⟨n.head, ?_⟩
    rw [← hx, NormalWord.prod]
    simp [Word.prod, hnil]
  · rintro ⟨h, rfl⟩
    exact syllableLength_base hφ h

lemma syllableLength_of_of_not_mem_range (hφ : ∀ i, Function.Injective (φ i))
    {i : ι} {g : G i} (hg : g ∉ (φ i).range) :
    syllableLength hφ (PushoutI.of (φ := φ) i g) = 1 := by
  have hch : ([⟨i, g⟩] : List (Σ i, G i)).IsChain (fun a b => a.1 ≠ b.1) := by simp
  have hred : ∀ a ∈ ([⟨i, g⟩] : List (Σ i, G i)), a.2 ∉ (φ a.1).range := by
    simpa using hg
  let w : Word G := mkReducedWord [⟨i, g⟩] hch hred
  have hw : ofCoprodI (φ := φ) w.prod = PushoutI.of i g := by
    rw [ofCoprodI_word_prod]; simp [w, listProd]
  rw [← hw, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hch hred)]
  rfl

lemma syllableLength_le_one_of (hφ : ∀ i, Function.Injective (φ i)) {i : ι} (g : G i) :
    syllableLength hφ (PushoutI.of (φ := φ) i g) ≤ 1 := by
  by_cases hg : g ∈ (φ i).range
  · rcases hg with ⟨h, rfl⟩
    rw [of_apply_eq_base, syllableLength_base]
    exact Nat.zero_le 1
  · rw [syllableLength_of_of_not_mem_range hφ hg]

/-- Every element of positive syllable length is represented directly by a `Reduced` word
(with no separate `base` prefix). -/
lemma exists_reduced_word_of_pos_length (hφ : ∀ i, Function.Injective (φ i))
    {x : PushoutI φ} (hx : 0 < syllableLength hφ x) :
    ∃ w : Word G, Reduced φ w ∧ ofCoprodI w.prod = x ∧
      w.toList.length = syllableLength hφ x := by
  rcases transversal_nonempty φ hφ with ⟨d⟩
  let _ := Classical.decEq ι
  let _ := fun i => Classical.decEq (G i)
  let n : NormalWord d := NormalWord.equiv (d := d) x
  have hprod : n.prod = x := (NormalWord.equiv (d := d)).symm_apply_apply x
  have hlen : n.toList.length = syllableLength hφ x := by
    rw [← hprod, syllableLength_eq_normalWord_length]
  have hne : n.toList ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  rcases exists_reduced_base_mul_of_nonempty n.head (normalWord_reduced n) hne with
    ⟨w, hw, hwprod, hwmap⟩
  refine ⟨w, hw, hwprod.trans hprod, ?_⟩
  have hwl : w.toList.length = n.toList.length := by
    have := congrArg List.length hwmap
    simpa using this
  exact hwl.trans hlen

theorem syllableLength_eq_one_iff (hφ : ∀ i, Function.Injective (φ i)) (x : PushoutI φ) :
    syllableLength hφ x = 1 ↔ (∃ i, x ∈ (PushoutI.of (φ := φ) i).range) ∧ x ∉ (base φ).range := by
  constructor
  · intro h1
    refine ⟨?_, ?_⟩
    · rcases exists_reduced_word_of_pos_length hφ (x := x) (by omega) with ⟨w, _, hwx, hwlen⟩
      rw [h1] at hwlen
      cases hl : w.toList with
      | nil => simp [hl] at hwlen
      | cons a t =>
        cases t with
        | nil =>
          refine ⟨a.1, a.2, ?_⟩
          rw [← hwx, ofCoprodI_word_prod, hl]
          simp [listProd]
        | cons _ _ => simp [hl] at hwlen
    · rw [← syllableLength_eq_zero_iff hφ]
      omega
  · rintro ⟨⟨i, g, rfl⟩, hnotbase⟩
    have hg : g ∉ (φ i).range := by
      rintro ⟨h, rfl⟩
      exact hnotbase ⟨h, (of_apply_eq_base φ i h).symm⟩
    exact syllableLength_of_of_not_mem_range hφ hg

/-- For a nonempty reduced word `w`, `ofCoprodI w.prod ≠ 1`. -/
lemma Reduced.ofCoprodI_prod_ne_one (hφ : ∀ i, Function.Injective (φ i))
    {w : Word G} (hw : Reduced φ w) (hne : w.toList ≠ []) :
    ofCoprodI (φ := φ) w.prod ≠ 1 := by
  intro heq
  have h0 := syllableLength_ofCoprodI hφ hw
  rw [heq, syllableLength_one] at h0
  exact hne (List.eq_nil_of_length_eq_zero h0.symm)

end ReducedAndLength

/-! ### Cyclically Reduced Words and Powers -/

section CyclicallyReduced

variable {ι : Type*} {G : ι → Type*} {H : Type*}
  [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

/-- A word `w : Word G` is cyclically reduced with respect to `φ` if it is reduced in
`Monoid.PushoutI φ` and whenever it has length at least `2`, its first and last letters lie in
distinct factors. -/
def IsCyclicallyReduced (φ : ∀ i, H →* G i) (w : Word G) : Prop :=
  Reduced φ w ∧
    (w.toList.length ≤ 1 ∨ ∀ a ∈ w.toList.head?, ∀ b ∈ w.toList.getLast?, a.1 ≠ b.1)

lemma IsCyclicallyReduced.reduced {w : Word G} (hw : IsCyclicallyReduced φ w) : Reduced φ w :=
  hw.1

lemma IsCyclicallyReduced.head_fst_ne_last_fst {w : Word G}
    (hw : IsCyclicallyReduced φ w) (hlen : 2 ≤ w.toList.length)
    {a b : Σ i, G i} (ha : a ∈ w.toList.head?) (hb : b ∈ w.toList.getLast?) :
    a.1 ≠ b.1 := by
  rcases hw.2 with h1 | hne
  · omega
  · exact hne a ha b hb

/-- An element `x : PushoutI φ` is cyclically reduced if either `syllableLength hφ x ≤ 1` or it is
represented by a cyclically reduced word of length `≥ 2`. -/
def IsCyclicallyReducedElem (hφ : ∀ i, Function.Injective (φ i)) (x : PushoutI φ) : Prop :=
  syllableLength hφ x ≤ 1 ∨
    ∃ w : Word G, IsCyclicallyReduced φ w ∧ 2 ≤ w.toList.length ∧ ofCoprodI w.prod = x

lemma isCyclicallyReducedElem_of_le_one (hφ : ∀ i, Function.Injective (φ i))
    {x : PushoutI φ} (hx : syllableLength hφ x ≤ 1) : IsCyclicallyReducedElem hφ x :=
  Or.inl hx

lemma isCyclicallyReducedElem_of_word (hφ : ∀ i, Function.Injective (φ i))
    {w : Word G} (hw : IsCyclicallyReduced φ w) :
    IsCyclicallyReducedElem hφ (ofCoprodI w.prod) := by
  by_cases h2 : 2 ≤ w.toList.length
  · exact Or.inr ⟨w, hw, h2, rfl⟩
  · left
    rw [syllableLength_ofCoprodI hφ hw.1]
    omega

/-- No cyclically reduced element can be represented by a reduced word of length `≥ 2` whose first
and last letters lie in the same factor. -/
lemma not_isCyclicallyReducedElem_of_reduced_same_ends (hφ : ∀ i, Function.Injective (φ i))
    {w : Word G} (hw : Reduced φ w) (h2 : 2 ≤ w.toList.length)
    {a b : Σ i, G i} (ha : a ∈ w.toList.head?) (hb : b ∈ w.toList.getLast?)
    (heq : a.1 = b.1) :
    ¬ IsCyclicallyReducedElem hφ (ofCoprodI w.prod) := by
  rintro (h1 | ⟨v, hv, hv2, hvprod⟩)
  · rw [syllableLength_ofCoprodI hφ hw] at h1
    omega
  · have hmap : v.toList.map Sigma.fst = w.toList.map Sigma.fst :=
      map_fst_eq_of_prod_eq hφ hv.1 hw hvprod
    have hvne : v.toList ≠ [] := by
      intro hnil; rw [hnil] at hv2; simp at hv2
    have hhead : v.toList.head?.map Sigma.fst = w.toList.head?.map Sigma.fst := by
      rw [← List.head?_map, hmap, List.head?_map]
    have hlast : v.toList.getLast?.map Sigma.fst = w.toList.getLast?.map Sigma.fst := by
      rw [← List.getLast?_map, hmap, List.getLast?_map]
    rcases Option.ne_none_iff_exists'.mp (List.head?_eq_some_head hvne ▸ Option.some_ne_none _) with
      ⟨va, hva⟩
    rcases Option.ne_none_iff_exists'.mp (List.getLast?_eq_some_getLast hvne ▸ Option.some_ne_none _) with
      ⟨vb, hvb⟩
    rw [Option.mem_def] at ha hb
    rw [hva, ha] at hhead
    rw [hvb, hb] at hlast
    have h1' : va.1 = a.1 := Option.some.inj hhead
    have h2' : vb.1 = b.1 := Option.some.inj hlast
    exact hv.head_fst_ne_last_fst hv2 (Option.mem_def.mpr hva) (Option.mem_def.mpr hvb)
      (h1'.trans (heq.trans h2'.symm))

omit [∀ i, Group (G i)] in
/-- Helper: repeating a cyclically reduced list of length `≥ 2` preserves `IsChain`. -/
lemma isChain_replicate_flatten {l : List (Σ i, G i)}
    (hch : l.IsChain (fun a b => a.1 ≠ b.1))
    (hends : ∀ a ∈ l.head?, ∀ b ∈ l.getLast?, a.1 ≠ b.1) (n : ℕ) :
    ((List.replicate n l).flatten).IsChain (fun a b => a.1 ≠ b.1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    refine isChain_append_sigma hch ih ?_
    intro a ha b hb
    cases k with
    | zero => simp at hb
    | succ m =>
      rw [List.replicate_succ, List.flatten_cons] at hb
      have hlne : l ≠ [] := by
        intro hnil; rw [hnil] at ha; simp at ha
      rw [List.head?_append_of_ne_nil _ hlne] at hb
      exact (hends b hb a ha).symm

private lemma listProd_replicate_flatten (l : List (Σ i, G i)) (n : ℕ) :
    listProd (φ := φ) ((List.replicate n l).flatten) = (listProd l) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, listProd_append, ih, pow_succ']

/-- For a cyclically reduced word `w` of length `L ≥ 2`, `(ofCoprodI w.prod) ^ n` has syllable
length `n * w.toList.length`. -/
theorem syllableLength_pow_of_cyclicallyReduced (hφ : ∀ i, Function.Injective (φ i))
    {w : Word G} (hw : IsCyclicallyReduced φ w) (hlen : 2 ≤ w.toList.length) (n : ℕ) :
    syllableLength hφ ((ofCoprodI (φ := φ) w.prod) ^ n) = n * w.toList.length := by
  have hends : ∀ a ∈ w.toList.head?, ∀ b ∈ w.toList.getLast?, a.1 ≠ b.1 :=
    fun a ha b hb => hw.head_fst_ne_last_fst hlen ha hb
  have hch := isChain_replicate_flatten w.chain_ne hends n
  have hred : ∀ g ∈ (List.replicate n w.toList).flatten, g.2 ∉ (φ g.1).range := by
    intro g hg
    rw [List.mem_flatten] at hg
    rcases hg with ⟨l, hl, hgl⟩
    rw [List.mem_replicate] at hl
    exact hw.1 g (hl.2 ▸ hgl)
  let wn : Word G := mkReducedWord ((List.replicate n w.toList).flatten) hch hred
  have hprod : ofCoprodI (φ := φ) wn.prod = (ofCoprodI w.prod) ^ n := by
    rw [ofCoprodI_word_prod, mkReducedWord_toList, ofCoprodI_word_prod]
    exact listProd_replicate_flatten w.toList n
  rw [← hprod, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hch hred)]
  simp

/-- A cyclically reduced word of length `≥ 2` has infinite order in `Monoid.PushoutI φ`. -/
theorem not_isOfFinOrder_of_cyclicallyReduced (hφ : ∀ i, Function.Injective (φ i))
    {w : Word G} (hw : IsCyclicallyReduced φ w) (hlen : 2 ≤ w.toList.length) :
    ¬ IsOfFinOrder (ofCoprodI (φ := φ) w.prod) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have hlen_pow := syllableLength_pow_of_cyclicallyReduced hφ hw hlen n
  rw [hpow, syllableLength_one] at hlen_pow
  have h2 : 2 ≤ n * w.toList.length := by
    calc 2 = 1 * 2 := (one_mul 2).symm
      _ ≤ n * w.toList.length := Nat.mul_le_mul (Nat.succ_le_of_lt hn) hlen
  omega

/-- Every element of `Monoid.PushoutI φ` is conjugate to a cyclically reduced element. -/
theorem exists_conj_cyclicallyReduced (hφ : ∀ i, Function.Injective (φ i)) (x : PushoutI φ) :
    ∃ y : PushoutI φ, IsConj y x ∧ IsCyclicallyReducedElem hφ y := by
  suffices ∀ n (x : PushoutI φ), syllableLength hφ x = n →
      ∃ y : PushoutI φ, IsConj y x ∧ IsCyclicallyReducedElem hφ y from
    this (syllableLength hφ x) x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hlen
    by_cases hle : n ≤ 1
    · exact ⟨x, IsConj.refl x, Or.inl (hlen ▸ hle)⟩
    · have h2 : 2 ≤ n := by omega
      rcases exists_reduced_word_of_pos_length hφ (x := x) (by omega) with ⟨w, hw, hwx, hwlen⟩
      have hw2 : 2 ≤ w.toList.length := by omega
      by_cases hcr : ∀ a ∈ w.toList.head?, ∀ b ∈ w.toList.getLast?, a.1 ≠ b.1
      · exact ⟨x, IsConj.refl x, Or.inr ⟨w, ⟨hw, Or.inr hcr⟩, hw2, hwx⟩⟩
      · push Not at hcr
        rcases hcr with ⟨a, ha, b, hb, hab⟩
        cases hl : w.toList with
        | nil => rw [hl] at hw2; simp at hw2
        | cons a' t =>
          have ha' : a' = a := by
            rw [hl, List.head?_cons, Option.mem_def] at ha
            exact Option.some.inj ha
          subst a'
          have htne : t ≠ [] := by
            intro hnil; rw [hl, hnil] at hw2; simp at hw2
          have htsplit : t = t.dropLast ++ [t.getLast htne] :=
            (List.dropLast_append_getLast htne).symm
          have hb' : t.getLast htne = b := by
            rw [hl, List.getLast?_cons_of_ne_nil htne, List.getLast?_eq_some_getLast htne,
              Option.mem_def] at hb
            exact Option.some.inj hb
          rw [hb'] at htsplit
          let mid := t.dropLast
          have hwt : w.toList = a :: (mid ++ [b]) := by rw [hl, ← htsplit]
          have hwc : (a :: (mid ++ [b])).IsChain (fun u v => u.1 ≠ v.1) := hwt ▸ w.chain_ne
          let y : PushoutI φ := (PushoutI.of a.1 a.2)⁻¹ * x * PushoutI.of a.1 a.2
          have hconj_yx : IsConj y x := by
            rw [isConj_iff]
            refine ⟨PushoutI.of a.1 a.2, ?_⟩
            simp [y, mul_assoc]
          have hy_eq : y = listProd mid * PushoutI.of b.1 (b.2 * (hab ▸ a.2)) := by
            have hx_eq : x = PushoutI.of a.1 a.2 * (listProd mid * PushoutI.of b.1 b.2) := by
              rw [← hwx, ofCoprodI_word_prod, hwt, listProd_cons, listProd_append]
              simp [listProd]
            have hof : PushoutI.of (φ := φ) a.1 a.2 = PushoutI.of b.1 (hab ▸ a.2) :=
              of_eq_of_eq_fst hab
            simp [y, hx_eq, hof, map_mul, mul_assoc]
          have hmid_ch : mid.IsChain (fun u v => u.1 ≠ v.1) := by
            have h1 : (mid ++ [b]).IsChain (fun u v => u.1 ≠ v.1) := (List.isChain_cons.mp hwc).2
            exact (List.isChain_append.mp h1).1
          have hmid_red : ∀ g ∈ mid, g.2 ∉ (φ g.1).range := fun g hg =>
            hw g (hwt ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hg))
          have hmid_last : ∀ u ∈ mid.getLast?, u.1 ≠ b.1 := by
            have h1 : (mid ++ [b]).IsChain (fun u v => u.1 ≠ v.1) := (List.isChain_cons.mp hwc).2
            have h2' := (List.isChain_append.mp h1).2.2
            intro u hu
            exact h2' u hu b (by simp)
          have hmid_len : mid.length + 2 = n := by
            have := congrArg List.length hwt
            simp only [List.length_cons, List.length_append, List.length_nil] at this
            omega
          have hylen : syllableLength hφ y < n := by
            by_cases hba : b.2 * (hab ▸ a.2) ∈ (φ b.1).range
            · rcases hba with ⟨c, hc⟩
              rw [hy_eq, ← hc, of_apply_eq_base, syllableLength_mul_base]
              let wmid : Word G := mkReducedWord mid hmid_ch hmid_red
              have hmid_prod : ofCoprodI (φ := φ) wmid.prod = listProd mid := by
                rw [ofCoprodI_word_prod]; rfl
              rw [← hmid_prod, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hmid_ch hmid_red)]
              simp only [mkReducedWord_toList]
              omega
            · let lastLetter : Σ i, G i := ⟨b.1, b.2 * (hab ▸ a.2)⟩
              have hch' : (mid ++ [lastLetter]).IsChain (fun u v => u.1 ≠ v.1) :=
                isChain_append_sigma hmid_ch (by simp) (fun u hu v hv => by
                  simp only [List.head?_cons, Option.mem_def] at hv
                  have hv' : lastLetter = v := Option.some.inj hv
                  subst hv'
                  exact hmid_last u hu)
              have hred' : ∀ g ∈ mid ++ [lastLetter], g.2 ∉ (φ g.1).range := by
                intro g hg
                rw [List.mem_append, List.mem_singleton] at hg
                rcases hg with hg | rfl
                · exact hmid_red g hg
                · exact hba
              let w' : Word G := mkReducedWord _ hch' hred'
              have hw'prod : ofCoprodI (φ := φ) w'.prod = y := by
                rw [ofCoprodI_word_prod, mkReducedWord_toList, listProd_append, hy_eq]
                simp [lastLetter, listProd]
              rw [← hw'prod, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hch' hred')]
              simp only [mkReducedWord_toList, List.length_append, List.length_singleton]
              omega
          rcases ih (syllableLength hφ y) hylen y rfl with ⟨z, hzy, hzcr⟩
          exact ⟨z, hzy.trans hconj_yx, hzcr⟩

/-- Corollary of `exists_conj_cyclicallyReduced` classifying the three normal-form conjugacy
types: base element, single-factor element, or cyclically reduced word of length `≥ 2`. -/
theorem exists_conj_base_or_of_or_cyclicallyReduced (hφ : ∀ i, Function.Injective (φ i))
    (x : PushoutI φ) :
    (∃ h : H, IsConj (base φ h) x) ∨
    (∃ (i : ι) (g : G i), IsConj (PushoutI.of (φ := φ) i g) x) ∨
    (∃ w : Word G, IsCyclicallyReduced φ w ∧ 2 ≤ w.toList.length ∧ IsConj (ofCoprodI w.prod) x) := by
  rcases exists_conj_cyclicallyReduced hφ x with ⟨y, hyx, hcr⟩
  rcases hcr with hle | ⟨w, hw, h2, rfl⟩
  · by_cases h0 : syllableLength hφ y = 0
    · rcases (syllableLength_eq_zero_iff hφ y).mp h0 with ⟨h, rfl⟩
      exact Or.inl ⟨h, hyx⟩
    · have h1 : syllableLength hφ y = 1 := by omega
      rcases ((syllableLength_eq_one_iff hφ y).mp h1).1 with ⟨i, g, rfl⟩
      exact Or.inr (Or.inl ⟨i, g, hyx⟩)
  · exact Or.inr (Or.inr ⟨w, hw, h2, hyx⟩)

/-! ### Cyclic Permutations of Cyclically Reduced Words -/

omit [∀ i, Group (G i)] in
private lemma isChain_rotate_one {l : List (Σ i, G i)}
    (hch : l.IsChain (fun a b => a.1 ≠ b.1))
    (hends : ∀ a ∈ l.head?, ∀ b ∈ l.getLast?, a.1 ≠ b.1) :
    (l.rotate 1).IsChain (fun a b => a.1 ≠ b.1) ∧
      (∀ a ∈ (l.rotate 1).head?, ∀ b ∈ (l.rotate 1).getLast?, a.1 ≠ b.1) := by
  cases l with
  | nil => simp
  | cons a t =>
    simp only [List.rotate_cons_succ, List.rotate_zero]
    cases t with
    | nil =>
      simp only [List.nil_append, List.isChain_singleton, true_and]
      intro x hx y hy
      exact hends x (by simpa using hx) y (by simpa using hy)
    | cons b t' =>
      have hct : (b :: t').IsChain (fun u v => u.1 ≠ v.1) := (List.isChain_cons.mp hch).2
      have hab : a.1 ≠ b.1 := (List.isChain_cons.mp hch).1 b (by simp)
      have hlast : ∀ u ∈ (b :: t').getLast?, u.1 ≠ a.1 := by
        intro u hu
        have hu' : u ∈ (a :: b :: t').getLast? := by
          rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil b t')]
        exact (hends a (by simp) u hu').symm
      refine ⟨isChain_append_sigma hct (by simp) (fun u hu v hv => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        subst hv
        exact hlast u hu), ?_⟩
      intro x hx y hy
      have hx' : b = x := by simpa using hx
      have hy' : a = y := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a [])] at hy
        simpa using hy
      subst hx'; subst hy'
      exact hab.symm

omit [∀ i, Group (G i)] in
lemma isChain_rotate {l : List (Σ i, G i)}
    (hch : l.IsChain (fun a b => a.1 ≠ b.1))
    (hends : ∀ a ∈ l.head?, ∀ b ∈ l.getLast?, a.1 ≠ b.1) (k : ℕ) :
    (l.rotate k).IsChain (fun a b => a.1 ≠ b.1) ∧
      (∀ a ∈ (l.rotate k).head?, ∀ b ∈ (l.rotate k).getLast?, a.1 ≠ b.1) := by
  induction k with
  | zero =>
    rw [List.rotate_zero]
    exact ⟨hch, hends⟩
  | succ m ih =>
    rw [← List.rotate_rotate]
    exact isChain_rotate_one ih.1 ih.2

/-- Cyclic rotation of a cyclically reduced word `w` of length `≥ 2` by `k` steps. -/
def cyclicRotate {w : Word G} (hw : IsCyclicallyReduced φ w) (hlen : 2 ≤ w.toList.length)
    (k : ℕ) : Word G :=
  mkReducedWord (w.toList.rotate k)
    (isChain_rotate w.chain_ne (fun _ ha _ hb => hw.head_fst_ne_last_fst hlen ha hb) k).1
    (fun g hg => hw.1 g ((List.mem_rotate.mp hg)))

@[simp]
lemma cyclicRotate_toList {w : Word G} (hw : IsCyclicallyReduced φ w) (hlen : 2 ≤ w.toList.length)
    (k : ℕ) : (cyclicRotate hw hlen k).toList = w.toList.rotate k := rfl

lemma cyclicRotate_isCyclicallyReduced {w : Word G} (hw : IsCyclicallyReduced φ w)
    (hlen : 2 ≤ w.toList.length) (k : ℕ) :
    IsCyclicallyReduced φ (cyclicRotate hw hlen k) :=
  ⟨mkReducedWord_reduced _ _ _, Or.inr
    (isChain_rotate w.chain_ne (fun _ ha _ hb => hw.head_fst_ne_last_fst hlen ha hb) k).2⟩

@[simp]
lemma cyclicRotate_length {w : Word G} (hw : IsCyclicallyReduced φ w)
    (hlen : 2 ≤ w.toList.length) (k : ℕ) :
    (cyclicRotate hw hlen k).toList.length = w.toList.length := by
  simp [cyclicRotate]

lemma cyclicRotate_zero {w : Word G} (hw : IsCyclicallyReduced φ w)
    (hlen : 2 ≤ w.toList.length) :
    cyclicRotate hw hlen 0 = w := by
  ext; simp [cyclicRotate]

lemma cyclicRotate_add {w : Word G} (hw : IsCyclicallyReduced φ w)
    (hlen : 2 ≤ w.toList.length) (k m : ℕ) :
    cyclicRotate (cyclicRotate_isCyclicallyReduced hw hlen k)
      (by simpa using hlen) m = cyclicRotate hw hlen (k + m) := by
  ext; simp [cyclicRotate, List.rotate_rotate]

/-- Rotating a list preserves conjugacy of its `listProd` in `PushoutI φ`. -/
lemma isConj_listProd_rotate (l : List (Σ i, G i)) (k : ℕ) :
    IsConj (listProd (φ := φ) (l.rotate k)) (listProd l) := by
  induction k with
  | zero => simpa only [List.rotate_zero] using IsConj.refl (listProd (φ := φ) l)
  | succ m ih =>
    rw [← List.rotate_rotate]
    refine IsConj.trans ?_ ih
    cases h : l.rotate m with
    | nil => simp
    | cons a t =>
      rw [isConj_iff]
      refine ⟨PushoutI.of a.1 a.2, ?_⟩
      simp [List.rotate_cons_succ, List.rotate_zero, mul_assoc]

lemma isConj_ofCoprodI_cyclicRotate {w : Word G} (hw : IsCyclicallyReduced φ w)
    (hlen : 2 ≤ w.toList.length) (k : ℕ) :
    IsConj (ofCoprodI (φ := φ) (cyclicRotate hw hlen k).prod) (ofCoprodI w.prod) := by
  rw [ofCoprodI_word_prod, ofCoprodI_word_prod, cyclicRotate_toList]
  exact isConj_listProd_rotate w.toList k

/-! ### Solitar's Conjugacy Theorem -/

/-- Helper: given a nonempty list `l`, split off its last element. -/
private lemma list_split_last {α : Type*} {l : List α} (hne : l ≠ []) :
    ∃ (init : List α) (a : α), l = init ++ [a] :=
  ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩

/-- Helper: `listInv (init ++ [a]) = ⟨a.1, a.2⁻¹⟩ :: listInv init`. -/
private lemma listInv_append_singleton (init : List (Σ i, G i)) (a : Σ i, G i) :
    listInv (init ++ [a]) = ⟨a.1, a.2⁻¹⟩ :: listInv init := by
  simp [listInv]

/-- Helper: the first and last indices of `p ++ mid ++ listInv p` coincide whenever `p` is nonempty. -/
private lemma same_end_indices_conj_list {p mid : List (Σ i, G i)} (hp : p ≠ []) :
    ∃ (a b : Σ i, G i), a ∈ (p ++ mid ++ listInv p).head? ∧
      b ∈ (p ++ mid ++ listInv p).getLast? ∧ a.1 = b.1 := by
  cases p with
  | nil => exact absurd rfl hp
  | cons x t =>
    refine ⟨x, ⟨x.1, x.2⁻¹⟩, ?_, ?_, rfl⟩
    · simp
    · have hinv : listInv (x :: t) = listInv t ++ [⟨x.1, x.2⁻¹⟩] := by simp [listInv]
      rw [hinv, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp

/-- **Solitar's Conjugacy Theorem (core cyclically-reduced case)**:
If `w` is cyclically reduced of length `≥ 2` and `y` is cyclically reduced and conjugate to
`ofCoprodI w.prod`, then `y` is a `(base φ).range`-conjugate of
`ofCoprodI (cyclicRotate hw hlen k).prod` for some `k : ℕ`. -/
theorem solitar_conjugacy_core (hφ : ∀ i, Function.Injective (φ i))
    {w : Word G} (hw : IsCyclicallyReduced φ w) (hlen : 2 ≤ w.toList.length)
    {y : PushoutI φ} (hy : IsCyclicallyReducedElem hφ y)
    (hconj : IsConj (ofCoprodI (φ := φ) w.prod) y) :
    ∃ (k : ℕ) (h : H),
      base φ h * ofCoprodI (cyclicRotate hw hlen k).prod * (base φ h)⁻¹ = y := by
  classical
  have hS : ∃ n : ℕ, ∃ (k : ℕ) (u : PushoutI φ),
      syllableLength hφ u = n ∧
      u * ofCoprodI (cyclicRotate hw hlen k).prod * u⁻¹ = y := by
    rw [isConj_iff] at hconj
    rcases hconj with ⟨u, hu⟩
    refine ⟨syllableLength hφ u, 0, u, rfl, ?_⟩
    simpa [cyclicRotate_zero] using hu
  let n := Nat.find hS
  have hn_spec : ∃ (k : ℕ) (u : PushoutI φ),
      syllableLength hφ u = n ∧
      u * ofCoprodI (cyclicRotate hw hlen k).prod * u⁻¹ = y := Nat.find_spec hS
  rcases hn_spec with ⟨k, u, hulen, huy⟩
  by_cases hn0 : n = 0
  · rw [hn0, syllableLength_eq_zero_iff] at hulen
    rcases hulen with ⟨h, rfl⟩
    exact ⟨k, h, huy⟩
  · exfalso
    have hnpos : 0 < syllableLength hφ u := by omega
    rcases exists_reduced_word_of_pos_length hφ hnpos with ⟨p, hp_red, hp_prod, hp_len⟩
    have hp_ne : p.toList ≠ [] := by
      intro hnil; rw [hnil] at hp_len; simp at hp_len; omega
    rcases list_split_last hp_ne with ⟨p₀, lastP, hp_eq⟩
    have hp_ch : (p₀ ++ [lastP]).IsChain (fun u v => u.1 ≠ v.1) := hp_eq ▸ p.chain_ne
    have hp₀_ch : p₀.IsChain (fun u v => u.1 ≠ v.1) := (List.isChain_append.mp hp_ch).1
    have hp₀_last : ∀ a ∈ p₀.getLast?, a.1 ≠ lastP.1 := fun a ha =>
      (List.isChain_append.mp hp_ch).2.2 a ha lastP (by simp)
    have hp₀_red : ∀ g ∈ p₀, g.2 ∉ (φ g.1).range := fun g hg =>
      hp_red g (hp_eq ▸ List.mem_append_left _ hg)
    have hlastP_red : lastP.2 ∉ (φ lastP.1).range :=
      hp_red lastP (hp_eq ▸ List.mem_append_right _ (by simp))
    have hinv_p₀_ch : (listInv p₀).IsChain (fun u v => u.1 ≠ v.1) := isChain_listInv hp₀_ch
    have hinv_p₀_red : ∀ g ∈ listInv p₀, g.2 ∉ (φ g.1).range := reduced_listInv hp₀_red
    have hinv_p₀_head : ∀ a ∈ (listInv p₀).head?, lastP.1 ≠ a.1 := by
      intro a ha
      have hch_inv : (⟨lastP.1, lastP.2⁻¹⟩ :: listInv p₀).IsChain (fun u v => u.1 ≠ v.1) := by
        rw [← listInv_append_singleton, ← hp_eq]
        exact isChain_listInv p.chain_ne
      exact (List.isChain_cons.mp hch_inv).1 a ha
    let w' := cyclicRotate hw hlen k
    have hw'_cr : IsCyclicallyReduced φ w' := cyclicRotate_isCyclicallyReduced hw hlen k
    have hw'_len : 2 ≤ w'.toList.length := by simpa [w'] using hlen
    have hw'_ne : w'.toList ≠ [] := by
      intro hnil; rw [hnil] at hw'_len; simp at hw'_len
    have huy' : u * ofCoprodI w'.prod * u⁻¹ = y := huy
    cases hw'_head_eq : w'.toList with
    | nil => exact hw'_ne hw'_head_eq
    | cons firstW tailW =>
      have htailW_ne : tailW ≠ [] := by
        intro hnil; rw [hw'_head_eq, hnil] at hw'_len; simp at hw'_len
      rcases list_split_last hw'_ne with ⟨initW, lastW, hw'_last_eq⟩
      have hinitW_ne : initW ≠ [] := by
        intro hnil; rw [hw'_last_eq, hnil] at hw'_len; simp at hw'_len
      have hfirst_ne_last : firstW.1 ≠ lastW.1 := by
        apply hw'_cr.head_fst_ne_last_fst hw'_len
        · simp [hw'_head_eq]
        · rw [hw'_last_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp
      have hu_eq : u = listProd p₀ * PushoutI.of lastP.1 lastP.2 := by
        rw [← hp_prod, ofCoprodI_word_prod, hp_eq, listProd_append]
        simp [listProd]
      by_cases h1 : lastP.1 = firstW.1
      · -- Case 2: `lastP.1 = firstW.1`, hence `lastP.1 ≠ lastW.1`
        have hnot2 : lastP.1 ≠ lastW.1 := h1.symm ▸ hfirst_ne_last
        have hprod_eq : lastP.2 * (h1.symm ▸ firstW.2) ∈ (φ lastP.1).range ∨
            lastP.2 * (h1.symm ▸ firstW.2) ∉ (φ lastP.1).range := em _
        rcases hprod_eq with ⟨h, hh⟩ | hnotmem
        · -- Subcase 2b: full cancellation -> strictly shorter conjugator for `cyclicRotate (k+1)`
          have hof_mul :
              PushoutI.of (φ := φ) lastP.1 lastP.2 * PushoutI.of firstW.1 firstW.2 = base φ h := by
            rw [of_eq_of_eq_fst h1.symm, ← map_mul, ← hh, of_apply_eq_base]
          let u' : PushoutI φ := listProd p₀ * base φ h
          have hu'_len : syllableLength hφ u' < n := by
            rw [show u' = listProd p₀ * base φ h from rfl, syllableLength_mul_base]
            let wp₀ : Word G := mkReducedWord p₀ hp₀_ch hp₀_red
            have : ofCoprodI (φ := φ) wp₀.prod = listProd p₀ := by rw [ofCoprodI_word_prod]; rfl
            rw [← this, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hp₀_ch hp₀_red)]
            simp only [mkReducedWord_toList]
            have hplen_eq : p.toList.length = p₀.length + 1 := by
              have := congrArg List.length hp_eq; simpa using this
            omega
          have hrot1 : ofCoprodI (φ := φ) (cyclicRotate hw hlen (k + 1)).prod =
              listProd tailW * PushoutI.of firstW.1 firstW.2 := by
            rw [← cyclicRotate_add hw hlen k 1, ofCoprodI_word_prod, cyclicRotate_toList,
              show (cyclicRotate hw hlen k).toList = firstW :: tailW from hw'_head_eq]
            simp [List.rotate_cons_succ, List.rotate_zero]
          have hconj' : u' * ofCoprodI (cyclicRotate hw hlen (k + 1)).prod * u'⁻¹ = y := by
            rw [← huy', hu_eq, hrot1, ofCoprodI_word_prod w', hw'_head_eq, listProd_cons]
            have hinv_a : (PushoutI.of (φ := φ) lastP.1 lastP.2)⁻¹ =
                PushoutI.of firstW.1 firstW.2 * (base φ h)⁻¹ := by
              rw [eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← hof_mul]
            simp only [u', mul_inv_rev, mul_assoc]
            rw [← mul_assoc (PushoutI.of lastP.1 lastP.2) (PushoutI.of firstW.1 firstW.2), hof_mul]
            simp only [mul_assoc, hinv_a]
          exact Nat.find_min hS hu'_len ⟨k + 1, u', rfl, hconj'⟩
        · -- Subcase 2a: merged letter `⟨lastP.1, lastP.2 * firstW.2⟩` yields reduced word with equal ends
          let merged : Σ i, G i := ⟨lastP.1, lastP.2 * (h1.symm ▸ firstW.2)⟩
          let qList : List (Σ i, G i) :=
            p₀ ++ (merged :: tailW) ++ (⟨lastP.1, lastP.2⁻¹⟩ :: listInv p₀)
          have htailW_ch : tailW.IsChain (fun u v => u.1 ≠ v.1) :=
            (List.isChain_cons.mp (hw'_head_eq ▸ w'.chain_ne)).2
          have htailW_head : ∀ a ∈ tailW.head?, lastP.1 ≠ a.1 := by
            intro a ha
            have := (List.isChain_cons.mp (hw'_head_eq ▸ w'.chain_ne)).1 a ha
            exact h1.symm ▸ this
          have htailW_last : ∀ a ∈ tailW.getLast?, a.1 ≠ lastP.1 := by
            intro a ha
            have ha' : a ∈ w'.toList.getLast? := by
              rw [hw'_head_eq, List.getLast?_cons_of_ne_nil htailW_ne]; exact ha
            have hlastW : lastW ∈ w'.toList.getLast? := by
              rw [hw'_last_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
            rw [Option.mem_def] at ha' hlastW
            have : a = lastW := Option.some.inj (ha'.symm.trans hlastW)
            subst this; exact hnot2.symm
          have hq_ch : qList.IsChain (fun u v => u.1 ≠ v.1) := by
            have hmid_ch : (merged :: tailW).IsChain (fun u v => u.1 ≠ v.1) :=
              List.isChain_cons.mpr ⟨fun a ha => htailW_head a ha, htailW_ch⟩
            have hr_ch : (⟨lastP.1, lastP.2⁻¹⟩ :: listInv p₀).IsChain (fun u v => u.1 ≠ v.1) :=
              List.isChain_cons.mpr ⟨hinv_p₀_head, hinv_p₀_ch⟩
            have hl_ch : (p₀ ++ (merged :: tailW)).IsChain (fun u v => u.1 ≠ v.1) :=
              isChain_append_sigma hp₀_ch hmid_ch (fun a ha b hb => by
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
                subst hb; exact hp₀_last a ha)
            refine isChain_append_sigma hl_ch hr_ch ?_
            intro a ha b hb
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst hb
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil htailW_ne] at ha
            exact htailW_last a ha
          have hq_red : ∀ g ∈ qList, g.2 ∉ (φ g.1).range := by
            intro g hg
            simp only [qList, List.mem_append, List.mem_cons] at hg
            rcases hg with (hg | rfl | hg) | (rfl | hg)
            · exact hp₀_red g hg
            · exact hnotmem
            · exact hw'_cr.1 g (hw'_head_eq ▸ List.mem_cons_of_mem _ hg)
            · simpa [Subgroup.inv_mem_iff] using hlastP_red
            · exact hinv_p₀_red g hg
          let q : Word G := mkReducedWord qList hq_ch hq_red
          have hq_prod : ofCoprodI (φ := φ) q.prod = y := by
            rw [← huy', hu_eq, ofCoprodI_word_prod, ofCoprodI_word_prod, mkReducedWord_toList,
              hw'_head_eq]
            have hof : PushoutI.of (φ := φ) firstW.1 firstW.2 =
                PushoutI.of lastP.1 (h1.symm ▸ firstW.2) := of_eq_of_eq_fst h1.symm
            simp only [qList, merged, listProd_append, listProd_cons, listProd_listInv, hof,
              map_mul, map_inv, mul_inv_rev, mul_assoc]
          have hq_len : 2 ≤ q.toList.length := by
            simp only [q, mkReducedWord_toList, qList, List.length_append, List.length_cons,
              listInv_length]
            omega
          have hq_ends : ∃ a b, a ∈ q.toList.head? ∧ b ∈ q.toList.getLast? ∧ a.1 = b.1 := by
            cases hp₀_nil : p₀ with
            | nil =>
              refine ⟨merged, ⟨lastP.1, lastP.2⁻¹⟩, ?_, ?_, rfl⟩
              · simp [q, qList, hp₀_nil]
              · simp only [q, mkReducedWord_toList, qList, hp₀_nil, List.nil_append, listInv_nil,
                  List.cons_append]
                rw [List.getLast?_cons_of_ne_nil (by simp),
                  List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                simp
            | cons x t =>
              refine ⟨x, ⟨x.1, x.2⁻¹⟩, ?_, ?_, rfl⟩
              · simp [q, qList, hp₀_nil]
              · have hinv : listInv (x :: t) = listInv t ++ [⟨x.1, x.2⁻¹⟩] := by simp [listInv]
                simp only [q, mkReducedWord_toList, qList, hp₀_nil]
                rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                  List.getLast?_cons_of_ne_nil (by simp [hinv]), hinv,
                  List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                simp
          rcases hq_ends with ⟨qa, qb, hqa, hqb, hqab⟩
          exact not_isCyclicallyReducedElem_of_reduced_same_ends hφ
            (mkReducedWord_reduced _ hq_ch hq_red) hq_len hqa hqb hqab (hq_prod.symm ▸ hy)
      · by_cases h2 : lastP.1 = lastW.1
        · -- Case 3: `lastP.1 = lastW.1`, hence `lastP.1 ≠ firstW.1`
          have hprod_eq : lastW.2 * (h2 ▸ lastP.2⁻¹) ∈ (φ lastW.1).range ∨
              lastW.2 * (h2 ▸ lastP.2⁻¹) ∉ (φ lastW.1).range := em _
          rcases hprod_eq with ⟨h, hh⟩ | hnotmem
          · -- Subcase 3b: full cancellation -> strictly shorter conjugator for `cyclicRotate (k + (L - 1))`
            have hof_mul :
                PushoutI.of (φ := φ) lastW.1 lastW.2 * (PushoutI.of lastP.1 lastP.2)⁻¹ = base φ h := by
              rw [of_inv_eq_of_eq_fst h2, ← map_mul, ← hh, of_apply_eq_base]
            let u' : PushoutI φ := listProd p₀ * (base φ h)⁻¹
            have hu'_len : syllableLength hφ u' < n := by
              rw [show u' = listProd p₀ * base φ h⁻¹ by simp [u'], syllableLength_mul_base]
              let wp₀ : Word G := mkReducedWord p₀ hp₀_ch hp₀_red
              have : ofCoprodI (φ := φ) wp₀.prod = listProd p₀ := by rw [ofCoprodI_word_prod]; rfl
              rw [← this, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hp₀_ch hp₀_red)]
              simp only [mkReducedWord_toList]
              have hplen_eq : p.toList.length = p₀.length + 1 := by
                have := congrArg List.length hp_eq; simpa using this
              omega
            let m := w.toList.length - 1
            have hrotm : ofCoprodI (φ := φ) (cyclicRotate hw hlen (k + m)).prod =
                PushoutI.of lastW.1 lastW.2 * listProd initW := by
              rw [← cyclicRotate_add hw hlen k m, ofCoprodI_word_prod, cyclicRotate_toList]
              have hlen_init : initW.length = m := by
                have h1' := congrArg List.length hw'_last_eq
                simp only [List.length_append, List.length_singleton, w', cyclicRotate_length] at h1'
                omega
              have hrot_eq : (cyclicRotate hw hlen k).toList.rotate m = lastW :: initW := by
                change w'.toList.rotate m = lastW :: initW
                rw [hw'_last_eq, ← hlen_init, List.rotate_append_length_eq]
                rfl
              rw [hrot_eq, listProd_cons]
            have hconj' : u' * ofCoprodI (cyclicRotate hw hlen (k + m)).prod * u'⁻¹ = y := by
              rw [← huy', hu_eq, hrotm, ofCoprodI_word_prod w', hw'_last_eq, listProd_append]
              have hof_a : PushoutI.of (φ := φ) lastP.1 lastP.2 =
                  (base φ h)⁻¹ * PushoutI.of lastW.1 lastW.2 := by
                rw [eq_inv_mul_iff_mul_eq, ← eq_mul_inv_iff_mul_eq, eq_comm]
                exact hof_mul
              simp only [u', listProd_cons, listProd_nil, mul_one, mul_inv_rev, inv_inv, mul_assoc]
              rw [hof_a]
              simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
            exact Nat.find_min hS hu'_len ⟨k + m, u', rfl, hconj'⟩
          · -- Subcase 3a: merged letter `⟨lastW.1, lastW.2 * lastP.2⁻¹⟩` yields reduced word with equal ends
            let merged : Σ i, G i := ⟨lastW.1, lastW.2 * (h2 ▸ lastP.2⁻¹)⟩
            let qList : List (Σ i, G i) :=
              p₀ ++ (lastP :: initW) ++ (merged :: listInv p₀)
            have hinitW_ch : initW.IsChain (fun u v => u.1 ≠ v.1) :=
              (List.isChain_append.mp (hw'_last_eq ▸ w'.chain_ne)).1
            have hinitW_head : ∀ a ∈ initW.head?, lastP.1 ≠ a.1 := by
              intro a ha
              have ha' : a ∈ w'.toList.head? := by
                rw [hw'_last_eq, List.head?_append_of_ne_nil _ hinitW_ne]; exact ha
              have hfirstW : firstW ∈ w'.toList.head? := by simp [hw'_head_eq]
              rw [Option.mem_def] at ha' hfirstW
              have : a = firstW := Option.some.inj (ha'.symm.trans hfirstW)
              subst this; exact h1
            have hinitW_last : ∀ a ∈ initW.getLast?, a.1 ≠ lastW.1 := fun a ha =>
              (List.isChain_append.mp (hw'_last_eq ▸ w'.chain_ne)).2.2 a ha lastW (by simp)
            have hq_ch : qList.IsChain (fun u v => u.1 ≠ v.1) := by
              have hmid_ch : (lastP :: initW).IsChain (fun u v => u.1 ≠ v.1) :=
                List.isChain_cons.mpr ⟨hinitW_head, hinitW_ch⟩
              have hr_ch : (merged :: listInv p₀).IsChain (fun u v => u.1 ≠ v.1) :=
                List.isChain_cons.mpr ⟨fun a ha => h2 ▸ hinv_p₀_head a ha, hinv_p₀_ch⟩
              have hl_ch : (p₀ ++ (lastP :: initW)).IsChain (fun u v => u.1 ≠ v.1) :=
                isChain_append_sigma hp₀_ch hmid_ch (fun a ha b hb => by
                  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
                  subst hb; exact hp₀_last a ha)
              refine isChain_append_sigma hl_ch hr_ch ?_
              intro a ha b hb
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              subst hb
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_cons_of_ne_nil hinitW_ne] at ha
              exact hinitW_last a ha
            have hq_red : ∀ g ∈ qList, g.2 ∉ (φ g.1).range := by
              intro g hg
              simp only [qList, List.mem_append, List.mem_cons] at hg
              rcases hg with (hg | rfl | hg) | (rfl | hg)
              · exact hp₀_red g hg
              · exact hlastP_red
              · exact hw'_cr.1 g (hw'_last_eq ▸ List.mem_append_left _ hg)
              · exact hnotmem
              · exact hinv_p₀_red g hg
            let q : Word G := mkReducedWord qList hq_ch hq_red
            have hq_prod : ofCoprodI (φ := φ) q.prod = y := by
              rw [← huy', hu_eq, ofCoprodI_word_prod, ofCoprodI_word_prod, mkReducedWord_toList,
                hw'_last_eq]
              have hof : (PushoutI.of (φ := φ) lastP.1 lastP.2)⁻¹ =
                  PushoutI.of lastW.1 (h2 ▸ lastP.2⁻¹) := of_inv_eq_of_eq_fst h2
              simp only [qList, merged, listProd_append, listProd_cons, listProd_nil, mul_one,
                listProd_listInv, map_mul, ← hof, mul_inv_rev, mul_assoc]
            have hq_len : 2 ≤ q.toList.length := by
              simp only [q, mkReducedWord_toList, qList, List.length_append, List.length_cons,
                listInv_length]
              omega
            have hq_ends : ∃ a b, a ∈ q.toList.head? ∧ b ∈ q.toList.getLast? ∧ a.1 = b.1 := by
              cases hp₀_nil : p₀ with
              | nil =>
                refine ⟨lastP, merged, ?_, ?_, h2⟩
                · simp [q, qList, hp₀_nil]
                · simp only [q, mkReducedWord_toList, qList, hp₀_nil, List.nil_append, listInv_nil,
                    List.cons_append]
                  rw [List.getLast?_cons_of_ne_nil (by simp),
                    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  simp
              | cons x t =>
                refine ⟨x, ⟨x.1, x.2⁻¹⟩, ?_, ?_, rfl⟩
                · simp [q, qList, hp₀_nil]
                · have hinv : listInv (x :: t) = listInv t ++ [⟨x.1, x.2⁻¹⟩] := by simp [listInv]
                  simp only [q, mkReducedWord_toList, qList, hp₀_nil]
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                    List.getLast?_cons_of_ne_nil (by simp [hinv]), hinv,
                    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  simp
            rcases hq_ends with ⟨qa, qb, hqa, hqb, hqab⟩
            exact not_isCyclicallyReducedElem_of_reduced_same_ends hφ
              (mkReducedWord_reduced _ hq_ch hq_red) hq_len hqa hqb hqab (hq_prod.symm ▸ hy)
        · -- Case 1: `lastP.1 ≠ firstW.1` and `lastP.1 ≠ lastW.1` -> no cancellation at all!
          let qList : List (Σ i, G i) := p.toList ++ w'.toList ++ listInv p.toList
          have hq_ch : qList.IsChain (fun u v => u.1 ≠ v.1) := by
            have hl_ch : (p.toList ++ w'.toList).IsChain (fun u v => u.1 ≠ v.1) :=
              isChain_append_sigma p.chain_ne w'.chain_ne (fun a ha b hb => by
                have ha' : lastP = a := by
                  rw [hp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
                  simpa using ha
                have hb' : firstW = b := by
                  rw [hw'_head_eq] at hb; simpa using hb
                subst ha'; subst hb'; exact h1)
            refine isChain_append_sigma hl_ch (isChain_listInv p.chain_ne) ?_
            intro a ha b hb
            rw [List.getLast?_append_of_ne_nil _ hw'_ne] at ha
            have ha' : lastW = a := by
              rw [hw'_last_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
              simpa using ha
            have hb' : ⟨lastP.1, lastP.2⁻¹⟩ = b := by
              rw [hp_eq, listInv_append_singleton] at hb; simpa using hb
            subst ha'; subst hb'; exact Ne.symm h2
          have hq_red : ∀ g ∈ qList, g.2 ∉ (φ g.1).range := by
            intro g hg
            simp only [qList, List.mem_append] at hg
            rcases hg with (hg | hg) | hg
            · exact hp_red g hg
            · exact hw'_cr.1 g hg
            · exact reduced_listInv hp_red g hg
          let q : Word G := mkReducedWord qList hq_ch hq_red
          have hq_prod : ofCoprodI (φ := φ) q.prod = y := by
            rw [← huy', ← hp_prod, ofCoprodI_word_prod, ofCoprodI_word_prod, ofCoprodI_word_prod,
              mkReducedWord_toList]
            simp [qList, listProd_listInv, mul_assoc]
          have hq_len : 2 ≤ q.toList.length := by
            simp only [q, mkReducedWord_toList, qList, List.length_append, listInv_length]
            omega
          rcases same_end_indices_conj_list (mid := w'.toList) hp_ne with ⟨qa, qb, hqa, hqb, hqab⟩
          exact not_isCyclicallyReducedElem_of_reduced_same_ends hφ
            (mkReducedWord_reduced _ hq_ch hq_red) hq_len hqa hqb hqab (hq_prod.symm ▸ hy)

/-- **Solitar's Conjugacy Theorem (Part 1)**: a cyclically reduced word of length `≥ 2` is never
conjugate to an element of any factor `(PushoutI.of i).range`. -/
theorem not_isConj_of_range_of_cyclicallyReduced (hφ : ∀ i, Function.Injective (φ i))
    {w : Word G} (hw : IsCyclicallyReduced φ w) (hlen : 2 ≤ w.toList.length)
    (i : ι) (g : G i) :
    ¬ IsConj (ofCoprodI (φ := φ) w.prod) (PushoutI.of i g) := by
  intro hconj
  rcases solitar_conjugacy_core hφ hw hlen (Or.inl (syllableLength_le_one_of hφ g)) hconj with
    ⟨k, h, heq⟩
  have h1 : syllableLength hφ (PushoutI.of (φ := φ) i g) ≤ 1 := syllableLength_le_one_of hφ g
  rw [← heq, show (base φ h)⁻¹ = base φ h⁻¹ from (map_inv (base φ) h).symm,
    syllableLength_mul_base, syllableLength_base_mul,
    syllableLength_ofCoprodI hφ (cyclicRotate_isCyclicallyReduced hw hlen k).1,
    cyclicRotate_length] at h1
  omega

/-- **Solitar's Conjugacy Theorem (Part 2)**: two cyclically reduced words `w, v` of length `≥ 2`
represent conjugate elements of `Monoid.PushoutI φ` if and only if `ofCoprodI v.prod` is a
`(base φ).range`-conjugate of some cyclic permutation of `w`. -/
theorem solitar_conjugacy_cyclicallyReduced_iff (hφ : ∀ i, Function.Injective (φ i))
    {w v : Word G} (hw : IsCyclicallyReduced φ w) (hv : IsCyclicallyReduced φ v)
    (hw2 : 2 ≤ w.toList.length) (hv2 : 2 ≤ v.toList.length) :
    IsConj (ofCoprodI (φ := φ) w.prod) (ofCoprodI v.prod) ↔
      ∃ (k : ℕ) (h : H),
        base φ h * ofCoprodI (cyclicRotate hw hw2 k).prod * (base φ h)⁻¹ = ofCoprodI v.prod := by
  constructor
  · exact solitar_conjugacy_core hφ hw hw2 (Or.inr ⟨v, hv, hv2, rfl⟩)
  · rintro ⟨k, h, heq⟩
    have h1 : IsConj (ofCoprodI (φ := φ) w.prod) (ofCoprodI (cyclicRotate hw hw2 k).prod) :=
      (isConj_ofCoprodI_cyclicRotate hw hw2 k).symm
    have h2 : IsConj (ofCoprodI (φ := φ) (cyclicRotate hw hw2 k).prod) (ofCoprodI v.prod) := by
      rw [isConj_iff]
      exact ⟨base φ h, heq⟩
    exact h1.trans h2

/-- Conjugate cyclically reduced words of length `≥ 2` have the same syllable length. -/
theorem length_eq_of_isConj_cyclicallyReduced (hφ : ∀ i, Function.Injective (φ i))
    {w v : Word G} (hw : IsCyclicallyReduced φ w) (hv : IsCyclicallyReduced φ v)
    (hw2 : 2 ≤ w.toList.length) (hv2 : 2 ≤ v.toList.length)
    (hconj : IsConj (ofCoprodI (φ := φ) w.prod) (ofCoprodI v.prod)) :
    w.toList.length = v.toList.length := by
  rcases (solitar_conjugacy_cyclicallyReduced_iff hφ hw hv hw2 hv2).mp hconj with ⟨k, h, heq⟩
  have hlen := congrArg (syllableLength hφ) heq
  rw [show (base φ h)⁻¹ = base φ h⁻¹ from (map_inv (base φ) h).symm,
    syllableLength_mul_base, syllableLength_base_mul,
    syllableLength_ofCoprodI hφ (cyclicRotate_isCyclicallyReduced hw hw2 k).1,
    cyclicRotate_length, syllableLength_ofCoprodI hφ hv.1] at hlen
  exact hlen

/-- **Solitar's Conjugacy Theorem (Part 3 — factor element outside conjugates of `H`)**:
if `g : G i` is not conjugate in `G i` to any element of `(φ i).range`, then `PushoutI.of i g` is
conjugate to `PushoutI.of j g'` in `Monoid.PushoutI φ` if and only if `i = j` and `g` is conjugate
to `g'` in `G i`. -/
theorem solitar_conjugacy_factor_not_conj_base (hφ : ∀ i, Function.Injective (φ i))
    {i j : ι} {g : G i} {g' : G j}
    (hnot : ∀ h : H, ¬ IsConj (φ i h) g) :
    IsConj (PushoutI.of (φ := φ) i g) (PushoutI.of j g') ↔ ∃ (e : i = j), IsConj (e ▸ g) g' := by
  constructor
  · intro hconj
    rw [isConj_iff] at hconj
    rcases hconj with ⟨u, hu⟩
    have hg_not_base : g ∉ (φ i).range := by
      rintro ⟨h, rfl⟩; exact hnot h (IsConj.refl _)
    by_cases h0 : syllableLength hφ u = 0
    · rcases (syllableLength_eq_zero_iff hφ u).mp h0 with ⟨h, rfl⟩
      rw [← of_apply_eq_base φ i h, ← map_inv, ← map_mul, ← map_mul] at hu
      by_cases hij : i = j
      · subst hij
        refine ⟨rfl, ?_⟩
        rw [isConj_iff]
        exact ⟨φ i h, of_injective hφ i hu⟩
      · exfalso
        have hmem : PushoutI.of (φ := φ) i (φ i h * g * (φ i h)⁻¹) ∈
            (PushoutI.of i).range ⊓ (PushoutI.of j).range :=
          ⟨⟨_, rfl⟩, ⟨g', hu.symm⟩⟩
        rw [inf_of_range_eq_base_range hφ hij] at hmem
        rcases hmem with ⟨c, hc⟩
        rw [← of_apply_eq_base φ i c] at hc
        have heq : φ i c = φ i h * g * (φ i h)⁻¹ := of_injective hφ i hc
        exact hnot c ((isConj_iff.mpr ⟨φ i h, heq.symm⟩).symm)
    · rcases exists_reduced_word_of_pos_length hφ (Nat.pos_of_ne_zero h0) with
        ⟨p, hp_red, hp_prod, hp_len⟩
      have hp_ne : p.toList ≠ [] := by
        intro hnil; rw [hnil] at hp_len; simp at hp_len; exact h0 hp_len.symm
      rcases list_split_last hp_ne with ⟨p₀, lastP, hp_eq⟩
      have hp_ch : (p₀ ++ [lastP]).IsChain (fun u v => u.1 ≠ v.1) := hp_eq ▸ p.chain_ne
      have hp₀_ch : p₀.IsChain (fun u v => u.1 ≠ v.1) := (List.isChain_append.mp hp_ch).1
      have hp₀_last : ∀ a ∈ p₀.getLast?, a.1 ≠ lastP.1 := fun a ha =>
        (List.isChain_append.mp hp_ch).2.2 a ha lastP (by simp)
      have hp₀_red : ∀ a ∈ p₀, a.2 ∉ (φ a.1).range := fun a ha =>
        hp_red a (hp_eq ▸ List.mem_append_left _ ha)
      have hinv_p₀_ch : (listInv p₀).IsChain (fun u v => u.1 ≠ v.1) := isChain_listInv hp₀_ch
      have hinv_p₀_red : ∀ a ∈ listInv p₀, a.2 ∉ (φ a.1).range := reduced_listInv hp₀_red
      have hinv_p₀_head : ∀ a ∈ (listInv p₀).head?, lastP.1 ≠ a.1 := by
        intro a ha
        have hch_inv : (⟨lastP.1, lastP.2⁻¹⟩ :: listInv p₀).IsChain (fun u v => u.1 ≠ v.1) := by
          rw [← listInv_append_singleton, ← hp_eq]
          exact isChain_listInv p.chain_ne
        exact (List.isChain_cons.mp hch_inv).1 a ha
      by_cases hki : lastP.1 = i
      · let g₁ : G i := (hki ▸ lastP.2) * g * (hki ▸ lastP.2)⁻¹
        have hg₁_not : g₁ ∉ (φ i).range := by
          rintro ⟨c, hc⟩
          exact hnot c ((isConj_iff.mpr ⟨hki ▸ lastP.2, hc.symm⟩).symm)
        have hu_eq : u * PushoutI.of (φ := φ) i g * u⁻¹ =
            listProd p₀ * PushoutI.of i g₁ * (listProd p₀)⁻¹ := by
          rw [← hp_prod, ofCoprodI_word_prod, hp_eq, listProd_append]
          have hofP : PushoutI.of (φ := φ) lastP.1 lastP.2 = PushoutI.of i (hki ▸ lastP.2) := by
            cases lastP; dsimp at hki; subst hki; rfl
          simp only [listProd_cons, listProd_nil, mul_one, mul_inv_rev, mul_assoc, hofP, g₁,
            map_mul, map_inv]
        cases hp₀_nil : p₀ with
        | nil =>
          rw [hp₀_nil, listProd_nil, one_mul, inv_one, mul_one] at hu_eq
          rw [hu_eq] at hu
          by_cases hij : i = j
          · subst hij
            refine ⟨rfl, ?_⟩
            rw [isConj_iff]
            exact ⟨hki ▸ lastP.2, of_injective hφ i hu⟩
          · exfalso
            have hmem : PushoutI.of (φ := φ) i g₁ ∈
                (PushoutI.of i).range ⊓ (PushoutI.of j).range :=
              ⟨⟨g₁, rfl⟩, ⟨g', hu.symm⟩⟩
            rw [inf_of_range_eq_base_range hφ hij] at hmem
            rcases hmem with ⟨c, hc⟩
            rw [← of_apply_eq_base φ i c] at hc
            exact hg₁_not ⟨c, of_injective hφ i hc⟩
        | cons x t =>
          exfalso
          let qList : List (Σ m, G m) := p₀ ++ (⟨i, g₁⟩ :: listInv p₀)
          have hq_ch : qList.IsChain (fun u v => u.1 ≠ v.1) := by
            refine isChain_append_sigma hp₀_ch
              (List.isChain_cons.mpr ⟨fun a ha => hki ▸ hinv_p₀_head a ha, hinv_p₀_ch⟩) ?_
            intro a ha b hb
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst hb; exact hki ▸ hp₀_last a ha
          have hq_red : ∀ a ∈ qList, a.2 ∉ (φ a.1).range := by
            intro a ha
            simp only [qList, List.mem_append, List.mem_cons] at ha
            rcases ha with ha | rfl | ha
            · exact hp₀_red a ha
            · exact hg₁_not
            · exact hinv_p₀_red a ha
          let q : Word G := mkReducedWord qList hq_ch hq_red
          have hq_prod : ofCoprodI (φ := φ) q.prod = PushoutI.of j g' := by
            rw [← hu, hu_eq, ofCoprodI_word_prod, mkReducedWord_toList]
            simp [qList, listProd_listInv, mul_assoc]
          have h1 : syllableLength hφ (PushoutI.of (φ := φ) j g') ≤ 1 :=
            syllableLength_le_one_of hφ g'
          rw [← hq_prod, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hq_ch hq_red)] at h1
          simp only [mkReducedWord_toList, qList, hp₀_nil, List.length_append, List.length_cons,
            listInv_length] at h1
          omega
      · exfalso
        let qList : List (Σ m, G m) := p.toList ++ (⟨i, g⟩ :: listInv p.toList)
        have hq_ch : qList.IsChain (fun u v => u.1 ≠ v.1) := by
          have hr_ch : (⟨i, g⟩ :: listInv p.toList).IsChain (fun u v => u.1 ≠ v.1) := by
            refine List.isChain_cons.mpr ⟨?_, isChain_listInv p.chain_ne⟩
            intro a ha
            rw [hp_eq, listInv_append_singleton] at ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
            subst ha; exact Ne.symm hki
          refine isChain_append_sigma p.chain_ne hr_ch ?_
          intro a ha b hb
          rw [hp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
          simp only [List.getLast?_singleton, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
          subst ha; subst hb; exact hki
        have hq_red : ∀ a ∈ qList, a.2 ∉ (φ a.1).range := by
          intro a ha
          simp only [qList, List.mem_append, List.mem_cons] at ha
          rcases ha with ha | rfl | ha
          · exact hp_red a ha
          · exact hg_not_base
          · exact reduced_listInv hp_red a ha
        let q : Word G := mkReducedWord qList hq_ch hq_red
        have hq_prod : ofCoprodI (φ := φ) q.prod = PushoutI.of j g' := by
          rw [← hu, ← hp_prod, ofCoprodI_word_prod, ofCoprodI_word_prod, mkReducedWord_toList]
          simp [qList, listProd_listInv, mul_assoc]
        have h1 : syllableLength hφ (PushoutI.of (φ := φ) j g') ≤ 1 :=
          syllableLength_le_one_of hφ g'
        rw [← hq_prod, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hq_ch hq_red)] at h1
        simp only [mkReducedWord_toList, qList, hp_eq, List.length_append, List.length_cons,
          listInv_length] at h1
        omega
  · rintro ⟨rfl, hconj⟩
    exact (PushoutI.of (φ := φ) i).map_isConj hconj

/-- One-step factorwise conjugacy relation on the amalgamated subgroup `H`: `h₁` and `h₂` are
conjugate in some factor `G k`. -/
def AmalgamConjStep (φ : ∀ i, H →* G i) (h₁ h₂ : H) : Prop :=
  ∃ k : ι, IsConj (φ k h₁) (φ k h₂)

/-- **Solitar's Conjugacy Theorem (Part 4 — amalgam element conjugated into a factor)**:
`base φ h` is conjugate in `Monoid.PushoutI φ` to `PushoutI.of j g'` if and only if there is a
finite chain of factorwise conjugacies in `H` from `h` to some `h' : H` such that `φ j h'` is
conjugate to `g'` in `G j`. -/
theorem solitar_conjugacy_base_of (hφ : ∀ i, Function.Injective (φ i))
    {h : H} {j : ι} {g' : G j} :
    IsConj (base φ h) (PushoutI.of (φ := φ) j g') ↔
      ∃ h' : H, Relation.ReflTransGen (AmalgamConjStep φ) h h' ∧ IsConj (φ j h') g' := by
  constructor
  · intro hconj
    rw [isConj_iff] at hconj
    rcases hconj with ⟨u, hu⟩
    suffices ∀ n (h : H) (u : PushoutI φ), syllableLength hφ u = n →
        u * base φ h * u⁻¹ = PushoutI.of j g' →
        ∃ h' : H, Relation.ReflTransGen (AmalgamConjStep φ) h h' ∧ IsConj (φ j h') g' from
      this (syllableLength hφ u) h u rfl hu
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h u hulen hu
      by_cases h0 : n = 0
      · rw [h0, syllableLength_eq_zero_iff] at hulen
        rcases hulen with ⟨c, rfl⟩
        refine ⟨h, Relation.ReflTransGen.refl, ?_⟩
        rw [← of_apply_eq_base φ j c, ← of_apply_eq_base φ j h, ← map_inv, ← map_mul,
          ← map_mul] at hu
        rw [isConj_iff]
        exact ⟨φ j c, of_injective hφ j hu⟩
      · rcases exists_reduced_word_of_pos_length hφ (x := u) (by omega) with
          ⟨p, hp_red, hp_prod, hp_len⟩
        have hp_ne : p.toList ≠ [] := by
          intro hnil; rw [hnil] at hp_len; simp at hp_len; omega
        rcases list_split_last hp_ne with ⟨p₀, lastP, hp_eq⟩
        have hp_ch : (p₀ ++ [lastP]).IsChain (fun u v => u.1 ≠ v.1) := hp_eq ▸ p.chain_ne
        have hp₀_ch : p₀.IsChain (fun u v => u.1 ≠ v.1) := (List.isChain_append.mp hp_ch).1
        have hp₀_last : ∀ a ∈ p₀.getLast?, a.1 ≠ lastP.1 := fun a ha =>
          (List.isChain_append.mp hp_ch).2.2 a ha lastP (by simp)
        have hp₀_red : ∀ a ∈ p₀, a.2 ∉ (φ a.1).range := fun a ha =>
          hp_red a (hp_eq ▸ List.mem_append_left _ ha)
        have hinv_p₀_ch : (listInv p₀).IsChain (fun u v => u.1 ≠ v.1) := isChain_listInv hp₀_ch
        have hinv_p₀_red : ∀ a ∈ listInv p₀, a.2 ∉ (φ a.1).range := reduced_listInv hp₀_red
        have hinv_p₀_head : ∀ a ∈ (listInv p₀).head?, lastP.1 ≠ a.1 := by
          intro a ha
          have hch_inv : (⟨lastP.1, lastP.2⁻¹⟩ :: listInv p₀).IsChain (fun u v => u.1 ≠ v.1) := by
            rw [← listInv_append_singleton, ← hp_eq]
            exact isChain_listInv p.chain_ne
          exact (List.isChain_cons.mp hch_inv).1 a ha
        let g₁ : G lastP.1 := lastP.2 * φ lastP.1 h * lastP.2⁻¹
        have hu_eq : u * base φ h * u⁻¹ =
            listProd p₀ * PushoutI.of lastP.1 g₁ * (listProd p₀)⁻¹ := by
          rw [← hp_prod, ofCoprodI_word_prod, hp_eq, listProd_append]
          simp only [listProd_cons, listProd_nil, mul_one, mul_inv_rev, mul_assoc, g₁, map_mul,
            map_inv, of_apply_eq_base]
        by_cases hg₁ : g₁ ∈ (φ lastP.1).range
        · rcases hg₁ with ⟨h₁, hh₁⟩
          have hstep : AmalgamConjStep φ h h₁ :=
            ⟨lastP.1, isConj_iff.mpr ⟨lastP.2, hh₁.symm⟩⟩
          rw [← hh₁, of_apply_eq_base] at hu_eq
          let wp₀ : Word G := mkReducedWord p₀ hp₀_ch hp₀_red
          have hp₀_prod : ofCoprodI (φ := φ) wp₀.prod = listProd p₀ := by
            rw [ofCoprodI_word_prod]; rfl
          have hp₀_len : syllableLength hφ (listProd p₀) < n := by
            rw [← hp₀_prod, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hp₀_ch hp₀_red)]
            simp only [mkReducedWord_toList]
            have hplen_eq : p.toList.length = p₀.length + 1 := by
              have := congrArg List.length hp_eq; simpa using this
            omega
          rcases ih (syllableLength hφ (listProd p₀)) hp₀_len h₁ (listProd p₀) rfl
              (hu_eq.symm.trans hu) with ⟨h', hchain, hconj'⟩
          exact ⟨h', Relation.ReflTransGen.head hstep hchain, hconj'⟩
        · cases hp₀_nil : p₀ with
          | nil =>
            rw [hp₀_nil, listProd_nil, one_mul, inv_one, mul_one] at hu_eq
            rw [hu_eq] at hu
            by_cases hkj : lastP.1 = j
            · subst hkj
              refine ⟨h, Relation.ReflTransGen.refl, ?_⟩
              rw [isConj_iff]
              exact ⟨lastP.2, of_injective hφ lastP.1 hu⟩
            · exfalso
              have hmem : PushoutI.of (φ := φ) lastP.1 g₁ ∈
                  (PushoutI.of lastP.1).range ⊓ (PushoutI.of j).range :=
                ⟨⟨g₁, rfl⟩, ⟨g', hu.symm⟩⟩
              rw [inf_of_range_eq_base_range hφ hkj] at hmem
              rcases hmem with ⟨c, hc⟩
              rw [← of_apply_eq_base φ lastP.1 c] at hc
              exact hg₁ ⟨c, of_injective hφ lastP.1 hc⟩
          | cons x t =>
            exfalso
            let qList : List (Σ m, G m) := p₀ ++ (⟨lastP.1, g₁⟩ :: listInv p₀)
            have hq_ch : qList.IsChain (fun u v => u.1 ≠ v.1) := by
              refine isChain_append_sigma hp₀_ch
                (List.isChain_cons.mpr ⟨hinv_p₀_head, hinv_p₀_ch⟩) ?_
              intro a ha b hb
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              subst hb; exact hp₀_last a ha
            have hq_red : ∀ a ∈ qList, a.2 ∉ (φ a.1).range := by
              intro a ha
              simp only [qList, List.mem_append, List.mem_cons] at ha
              rcases ha with ha | rfl | ha
              · exact hp₀_red a ha
              · exact hg₁
              · exact hinv_p₀_red a ha
            let q : Word G := mkReducedWord qList hq_ch hq_red
            have hq_prod : ofCoprodI (φ := φ) q.prod = PushoutI.of j g' := by
              rw [← hu, hu_eq, ofCoprodI_word_prod, mkReducedWord_toList]
              simp [qList, listProd_listInv, mul_assoc]
            have h1 : syllableLength hφ (PushoutI.of (φ := φ) j g') ≤ 1 :=
              syllableLength_le_one_of hφ g'
            rw [← hq_prod, syllableLength_ofCoprodI hφ (mkReducedWord_reduced _ hq_ch hq_red)] at h1
            simp only [mkReducedWord_toList, qList, hp₀_nil, List.length_append, List.length_cons,
              listInv_length] at h1
            omega
  · rintro ⟨h', hchain, hconj⟩
    have h1 : IsConj (base φ h) (base φ h') := by
      clear hconj
      induction hchain with
      | refl => exact IsConj.refl _
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨k, hk⟩
        have hstep : IsConj (base φ b) (base φ c) := by
          rw [← of_apply_eq_base φ k b, ← of_apply_eq_base φ k c]
          exact (PushoutI.of (φ := φ) k).map_isConj hk
        exact ih.trans hstep
    have h2 : IsConj (base φ h') (PushoutI.of (φ := φ) j g') := by
      rw [← of_apply_eq_base φ j h']
      exact (PushoutI.of (φ := φ) j).map_isConj hconj
    exact h1.trans h2

/-- When `[Nonempty ι]`, two amalgam elements `base φ h₁` and `base φ h₂` are conjugate in
`Monoid.PushoutI φ` if and only if they are connected by a finite chain of factorwise conjugacies
in `H`. -/
theorem solitar_conjugacy_base_iff (hφ : ∀ i, Function.Injective (φ i)) [Nonempty ι]
    {h₁ h₂ : H} :
    IsConj (base φ h₁) (base φ h₂) ↔ Relation.ReflTransGen (AmalgamConjStep φ) h₁ h₂ := by
  rcases ‹Nonempty ι› with ⟨j⟩
  rw [← of_apply_eq_base φ j h₂, solitar_conjugacy_base_of hφ]
  constructor
  · rintro ⟨h', hchain, hconj⟩
    exact Relation.ReflTransGen.tail hchain ⟨j, hconj⟩
  · intro hchain
    exact ⟨h₂, hchain, IsConj.refl _⟩

end CyclicallyReduced

end TruthMines.Core.GroupTheory.AmalgamatedProduct
