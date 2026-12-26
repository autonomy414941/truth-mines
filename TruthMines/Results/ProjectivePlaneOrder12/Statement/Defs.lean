module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ProjectivePlaneOrder12

open scoped BigOperators

/-- A Steiner system `S(2, 4, 40)` on a `40`-element finite point type `V`: a family of `4`-element
blocks such that every pair of distinct points lies in a unique block. -/
structure Steiner4_40 (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The point set has cardinality `40`. -/
  card_points : Fintype.card V = 40
  /-- The family of `4`-element blocks. -/
  blocks : Finset (Finset V)
  /-- Every block has cardinality `4`. -/
  block_card : ∀ ⦃B : Finset V⦄, B ∈ blocks → B.card = 4
  /-- Every pair of distinct points lies in a unique block. -/
  existsUnique_block : ∀ ⦃x y : V⦄, x ≠ y → ∃! B : Finset V, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

/-- An isomorphism between two `S(2, 4, 40)` Steiner systems. -/
structure SteinerIso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D₁ : Steiner4_40 V) (D₂ : Steiner4_40 W) where
  /-- Point bijection. -/
  toEquiv : V ≃ W
  /-- Block preservation in both directions. -/
  map_mem_blocks : ∀ {B : Finset V}, B.image toEquiv ∈ D₂.blocks ↔ B ∈ D₁.blocks

namespace Steiner4_40

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Steiner4_40 V)

/-- An order-`3` subplane of `D` is a `13`-element block-closed point subset `U ⊆ V`. -/
def IsOrder3Subplane (U : Finset V) : Prop :=
  U.card = 13 ∧
    ∀ ⦃x y : V⦄, x ∈ U → y ∈ U → x ≠ y →
      ∀ ⦃B : Finset V⦄, B ∈ D.blocks → x ∈ B → y ∈ B → B ⊆ U

/-- A family `S` of order-`3` subplanes of `D` is *two-bounded* if no block of `D` lies in three
distinct subplanes of `S` (the line-multiplicity conclusion of Tomar's Theorem A / Corollary 7.7 in
`https://hexagonmath.org/2611.00389`, derived from Theorem 7.6 and Lemma 7.4). -/
def IsTwoBoundedSubplaneFamily (S : Finset (Finset V)) : Prop :=
  (∀ ⦃U : Finset V⦄, U ∈ S → D.IsOrder3Subplane U) ∧
    ∀ ⦃B : Finset V⦄, B ∈ D.blocks → (S.filter (B ⊆ ·)).card ≤ 2

lemma card_offDiagPairs {α : Type*} [DecidableEq α] (S : Finset α) :
    ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card = S.card * S.card - S.card := by
  let diag : Finset (α × α) := S.image (fun a => (a, a))
  have hsub : diag ⊆ S ×ˢ S := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨ha, ha⟩
  have heq : (S ×ˢ S).filter (fun p => p.1 ≠ p.2) = (S ×ˢ S) \ diag := by
    ext ⟨a, b⟩
    simp only [diag, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hne⟩
      refine ⟨hab, ?_⟩
      rintro ⟨c, -, rfl, rfl⟩
      exact hne rfl
    · rintro ⟨hab, hnd⟩
      exact ⟨hab, fun hEq => hnd ⟨a, hab.1, rfl, hEq⟩⟩
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_product,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq _ _ _ _).mp h |>.1)]

end Steiner4_40

section EmbeddedSubplane

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
  [DecidableEq P] [DecidableEq L] [DecidableRel (· ∈ · : P → L → Prop)]
  [Configuration.ProjectivePlane P L]

/-- An embedded order-`3` subplane `(S_P, S_L)` inside an ambient projective plane `(P, L)`. -/
structure EmbeddedOrder3Subplane (P L : Type*) [Membership P L] [DecidableEq P]
    [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)] where
  /-- The `13` points of the subplane. -/
  points : Finset P
  /-- The `13` lines of the subplane. -/
  lines : Finset L
  /-- Point count `3² + 3 + 1 = 13`. -/
  card_points : points.card = 13
  /-- Line count `3² + 3 + 1 = 13`. -/
  card_lines : lines.card = 13
  /-- Every line of the subplane meets the subplane point set in `4` points. -/
  card_line_inter : ∀ ⦃l : L⦄, l ∈ lines → (points.filter (· ∈ l)).card = 4
  /-- Every pair of distinct subplane points lies on a subplane line. -/
  mkLine_mem : ∀ ⦃x y : P⦄, x ∈ points → y ∈ points → x ≠ y →
    ∃ l ∈ lines, x ∈ l ∧ y ∈ l

namespace EmbeddedOrder3Subplane

/-- The free points of `(P, L)` relative to `π₀` (points lying on no line of `π₀`). -/
def freePoints (π₀ : EmbeddedOrder3Subplane P L) : Finset P :=
  Finset.univ.filter (fun x => ∀ l ∈ π₀.lines, x ∉ l)

/-- The `40`-point set `K = π₀.points ∪ π₀.freePoints`. -/
def maximalArc4 (π₀ : EmbeddedOrder3Subplane P L) : Finset P :=
  π₀.points ∪ π₀.freePoints

end EmbeddedOrder3Subplane

end EmbeddedSubplane

/-- Decode a `40`-bit `Nat` mask into a subset of `Fin 40`. -/
def maskToFinset (m : ℕ) : Finset (Fin 40) :=
  Finset.univ.filter (fun x : Fin 40 => m.testBit x.val)

@[simp]
lemma mem_maskToFinset {m : ℕ} {x : Fin 40} :
    x ∈ maskToFinset m ↔ m.testBit x.val = true := by
  simp [maskToFinset]

lemma maskToFinset_inter (m₁ m₂ : ℕ) :
    maskToFinset m₁ ∩ maskToFinset m₂ = maskToFinset (m₁ &&& m₂) := by
  ext x
  simp [maskToFinset, Nat.testBit_and]

lemma lt_two_pow_40_of_shiftRight {m : ℕ} (h : (m >>> 40) = 0) : m < 2 ^ 40 := by
  rw [Nat.shiftRight_eq_div_pow] at h
  by_contra hge
  have hle : 2 ^ 40 ≤ m := Nat.le_of_not_lt hge
  have hpos : 0 < m / 2 ^ 40 := Nat.div_pos hle (Nat.two_pow_pos 40)
  omega

lemma maskToFinset_inj_of_lt {m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ 40) (h₂ : m₂ < 2 ^ 40)
    (heq : maskToFinset m₁ = maskToFinset m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 40
  · have hmem : (⟨i, hi⟩ : Fin 40) ∈ maskToFinset m₁ ↔ (⟨i, hi⟩ : Fin 40) ∈ maskToFinset m₂ := by
      rw [heq]
    simp only [mem_maskToFinset] at hmem
    cases htb1 : m₁.testBit i <;> cases htb2 : m₂.testBit i <;> simp_all
  · have hpow : 2 ^ 40 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁ hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h₂ hpow)]

/-- Count the set bits among positions `0, ..., k - 1` of `m`. -/
def countBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => countBits k m + if m.testBit k then 1 else 0

lemma card_range_filter_testBit (n m : ℕ) :
    ((Finset.range n).filter (fun i => m.testBit i)).card = countBits n m := by
  induction n with
  | zero => simp [countBits]
  | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hk
      · rw [Finset.card_insert_of_notMem, ih, countBits]
        · simp [hk]
        · simp
      · rw [ih, countBits]
        simp [hk]

lemma card_maskToFinset (m : ℕ) : (maskToFinset m).card = countBits 40 m := by
  have himg : (maskToFinset m).image Fin.val = (Finset.range 40).filter (fun i => m.testBit i) := by
    ext i
    simp only [maskToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Fin.exists_iff]
    constructor
    · rintro ⟨a, ha, htb, rfl⟩; exact ⟨ha, htb⟩
    · rintro ⟨hi, htb⟩; exact ⟨i, hi, htb, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, card_range_filter_testBit]

/-- Classic `w & (w - 1) = 0` bit-trick: `w` cannot have two set bits at positions `i < j`. -/
lemma not_two_testBits_of_and_pred_eq_zero {w i j : ℕ} (hand : (w &&& (w - 1)) = 0)
    (hij : i < j) (hi : w.testBit i = true) (hj : w.testBit j = true) : False := by
  have hdiv_i : w / 2 ^ i % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hi
    exact hi
  have hdiv_j : w / 2 ^ j % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hj
    exact hj
  have hrem_pos : 1 ≤ w % 2 ^ j := by
    by_contra hlt
    have hrem0 : w % 2 ^ j = 0 := by omega
    have hw_eq : w = 2 ^ j * (w / 2 ^ j) := by
      have hdm := Nat.div_add_mod w (2 ^ j)
      rw [hrem0, add_zero] at hdm
      exact hdm.symm
    have hj_split : j = i + (1 + (j - i - 1)) := by omega
    have hpow_split : 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1)) := by
      conv_lhs => rw [hj_split]
      rw [pow_add, pow_add, pow_one]
    have hw_mul : w = (2 * (2 ^ (j - i - 1) * (w / 2 ^ j))) * 2 ^ i := by
      calc w = 2 ^ j * (w / 2 ^ j) := hw_eq
        _ = (2 ^ i * (2 * 2 ^ (j - i - 1))) * (w / 2 ^ j) := by rw [hpow_split]
        _ = (2 * (2 ^ (j - i - 1) * (w / 2 ^ j))) * 2 ^ i := by ring
    have hwi : w / 2 ^ i = 2 * (2 ^ (j - i - 1) * (w / 2 ^ j)) := by
      conv_lhs => rw [hw_mul]
      exact Nat.mul_div_cancel _ (Nat.two_pow_pos i)
    omega
  have hpred_div : (w - 1) / 2 ^ j = w / 2 ^ j := by
    have hdm := Nat.div_add_mod w (2 ^ j)
    have hlt : w % 2 ^ j - 1 < 2 ^ j :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt w (Nat.two_pow_pos j))
    have hw1 : w - 1 = (w % 2 ^ j - 1) + 2 ^ j * (w / 2 ^ j) := by omega
    rw [hw1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt, zero_add]
  have hpred_tb : (w - 1).testBit j = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, hpred_div]
    exact hdiv_j
  have hzero : (w &&& (w - 1)).testBit j = false := by
    rw [hand, Nat.zero_testBit]
  rw [Nat.testBit_and, hj, hpred_tb] at hzero
  simp at hzero

lemma card_maskToFinset_le_one_of_and_pred_eq_zero {w : ℕ} (hand : (w &&& (w - 1)) = 0) :
    (maskToFinset w).card ≤ 1 := by
  by_contra hgt
  rw [Nat.not_le] at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  rw [mem_maskToFinset] at hx hy
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt'
  · exact not_two_testBits_of_and_pred_eq_zero hand hlt hx hy
  · exact hxy (Fin.ext heq)
  · exact not_two_testBits_of_and_pred_eq_zero hand hgt' hy hx

/-- Tail-recursive `List.all` avoiding deep `Bool.and` stack frames during kernel `decide`. -/
def allTail {α : Type*} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then allTail p xs else false

lemma allTail_eq_true {α : Type*} {p : α → Bool} {xs : List α} :
    allTail p xs = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [allTail]
  | cons x xs ih =>
      simp only [allTail, List.mem_cons, forall_eq_or_imp]
      cases p x <;> simp [ih]

/-- Tail-recursive pairwise bitwise intersection check (`== 0` comparison only!). -/
def pairwiseAtMostOne : List ℕ → Bool
  | [] => true
  | m :: ms =>
      if allTail (fun n => (let w := m &&& n; w &&& (w - 1)) == 0) ms then
        pairwiseAtMostOne ms
      else
        false

lemma pairwise_of_pairwiseAtMostOne {masks : List ℕ}
    (h : pairwiseAtMostOne masks = true) :
    List.Pairwise (fun m n => ((m &&& n) &&& ((m &&& n) - 1)) = 0) masks := by
  induction masks with
  | nil => exact List.Pairwise.nil
  | cons m ms ih =>
      unfold pairwiseAtMostOne at h
      split_ifs at h with hall
      rw [allTail_eq_true] at hall
      exact List.Pairwise.cons (fun n hn => beq_iff_eq.mp (hall n hn)) (ih h)

lemma and_pred_eq_zero_of_pairwise {masks : List ℕ}
    (hpw : List.Pairwise (fun m n => ((m &&& n) &&& ((m &&& n) - 1)) = 0) masks)
    {m₁ m₂ : ℕ} (h₁ : m₁ ∈ masks) (h₂ : m₂ ∈ masks) (hne : m₁ ≠ m₂) :
    ((m₁ &&& m₂) &&& ((m₁ &&& m₂) - 1)) = 0 := by
  induction hpw with
  | nil => cases h₁
  | @cons m ms hrel htail ih =>
      rcases List.mem_cons.mp h₁ with rfl | hm₁
      · rcases List.mem_cons.mp h₂ with rfl | hm₂
        · exact False.elim (hne rfl)
        · exact hrel m₂ hm₂
      · rcases List.mem_cons.mp h₂ with rfl | hm₂
        · have hcomm : m₁ &&& m₂ = m₂ &&& m₁ := Nat.and_comm m₁ m₂
          rw [hcomm]
          exact hrel m₁ hm₁
        · exact ih hm₁ hm₂

/-- Boolean certificate checking that `masks` encodes a valid `130`-block `Steiner4_40 (Fin 40)`. -/
def validSteinerMasks (masks : List ℕ) : Bool :=
  (masks.length == 130) &&
    allTail (fun m => ((m >>> 40) == 0) && (countBits 40 m == 4)) masks &&
    pairwiseAtMostOne masks

/-- Soundness of `validSteinerMasks`: builds a `Steiner4_40 (Fin 40)` from `130` certified
`40`-bit `Nat` masks via `130 * 12 = 1560 = 40 * 39` pair-covering completeness. -/
def mkSteiner4_40OfMasks (masks : List ℕ) (hvalid : validSteinerMasks masks = true) :
    Steiner4_40 (Fin 40) := by
  simp only [validSteinerMasks, Bool.and_eq_true, allTail_eq_true, beq_iff_eq] at hvalid
  rcases hvalid with ⟨⟨hlen, hall⟩, hpw_bool⟩
  have hpw := pairwise_of_pairwiseAtMostOne hpw_bool
  have hnodup : masks.Nodup := by
    refine hpw.imp_of_mem ?_
    intro m n hm _ hand hEq
    subst hEq
    rw [Nat.and_self] at hand
    have hle1 := card_maskToFinset_le_one_of_and_pred_eq_zero hand
    rw [card_maskToFinset, (hall m hm).2] at hle1
    omega
  let blocks : Finset (Finset (Fin 40)) := masks.toFinset.image maskToFinset
  have hinj : Set.InjOn maskToFinset (↑masks.toFinset) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, List.mem_toFinset] at hm₁ hm₂
    exact maskToFinset_inj_of_lt
      (lt_two_pow_40_of_shiftRight (hall m₁ hm₁).1)
      (lt_two_pow_40_of_shiftRight (hall m₂ hm₂).1) heq
  have hblocks_card : blocks.card = 130 := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup, hlen]
  have hblock4 : ∀ ⦃B : Finset (Fin 40)⦄, B ∈ blocks → B.card = 4 := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨m, hm, rfl⟩
    rw [List.mem_toFinset] at hm
    rw [card_maskToFinset, (hall m hm).2]
  have hinter_le1 : ∀ ⦃B₁ B₂ : Finset (Fin 40)⦄,
      B₁ ∈ blocks → B₂ ∈ blocks → B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1 := by
    intro B₁ B₂ hB₁ hB₂ hne
    rcases Finset.mem_image.mp hB₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨m₂, hm₂, rfl⟩
    rw [List.mem_toFinset] at hm₁ hm₂
    have hm_ne : m₁ ≠ m₂ := fun h => hne (congrArg maskToFinset h)
    rw [maskToFinset_inter]
    exact card_maskToFinset_le_one_of_and_pred_eq_zero
      (and_pred_eq_zero_of_pairwise hpw hm₁ hm₂ hm_ne)
  refine
    { card_points := Fintype.card_fin 40
      blocks := blocks
      block_card := hblock4
      existsUnique_block := ?_ }
  intro x y hxy
  let ordPairs : Finset (Fin 40 × Fin 40) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
  let bp : Finset (Fin 40) → Finset (Fin 40 × Fin 40) := fun B =>
    (B ×ˢ B).filter (fun p => p.1 ≠ p.2)
  have hdisj_bp : Set.PairwiseDisjoint (↑blocks) bp := by
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint (bp B₁) (bp B₂)
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [bp, Finset.mem_filter, Finset.mem_product] at h1 h2
    have hsub2 : ({u, v} : Finset (Fin 40)) ⊆ B₁ ∩ B₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1.1.1, h2.1.1⟩
      · exact Finset.mem_inter.mpr ⟨h1.1.2, h2.1.2⟩
    have hle1 := hinter_le1 hB₁ hB₂ hne
    have hc2 : ({u, v} : Finset (Fin 40)).card = 2 := Finset.card_pair h1.2
    have := Finset.card_le_card hsub2
    omega
  have hsub_ord : blocks.biUnion bp ⊆ ordPairs := by
    intro ⟨u, v⟩ huv
    rcases Finset.mem_biUnion.mp huv with ⟨B, -, huvB⟩
    simp only [bp, ordPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at huvB ⊢
    exact huvB.2
  have hbp_card : (blocks.biUnion bp).card = 1560 := by
    rw [Finset.card_biUnion hdisj_bp]
    have h12 : ∀ B ∈ blocks, (bp B).card = 12 := by
      intro B hB
      rw [Steiner4_40.card_offDiagPairs, hblock4 hB]
    rw [Finset.sum_const_nat h12, hblocks_card]
  have hord_card : ordPairs.card = 1560 := by
    rw [Steiner4_40.card_offDiagPairs, Finset.card_univ, Fintype.card_fin]
  have hEq : blocks.biUnion bp = ordPairs :=
    Finset.eq_of_subset_of_card_le hsub_ord (by rw [hbp_card, hord_card])
  have hxy_mem : (x, y) ∈ blocks.biUnion bp := by
    rw [hEq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxy⟩
  rcases Finset.mem_biUnion.mp hxy_mem with ⟨B₀, hB₀, hxyB₀⟩
  simp only [bp, Finset.mem_filter, Finset.mem_product] at hxyB₀
  refine ⟨B₀, ⟨hB₀, hxyB₀.1.1, hxyB₀.1.2⟩, ?_⟩
  rintro B ⟨hB, hxB, hyB⟩
  by_contra hne
  have hle1 := hinter_le1 hB hB₀ hne
  have hsub2 : ({x, y} : Finset (Fin 40)) ⊆ B ∩ B₀ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxB, hxyB₀.1.1⟩
    · exact Finset.mem_inter.mpr ⟨hyB, hxyB₀.1.2⟩
  have hc2 : ({x, y} : Finset (Fin 40)).card = 2 := Finset.card_pair hxy
  have := Finset.card_le_card hsub2
  omega


/-- The `130` projective line masks of `PG(3, 3)` in the lexicographic normalized-vector basis of
`Fin 4 → Fin 3`. -/
def pg3_3BlockMasks : List ℕ := [
  0xf, 0x71, 0x381, 0x492, 0x548, 0x624,
  0x8c4, 0x922, 0xa18, 0x10a8, 0x1114, 0x1242,
  0x1c01, 0xe001, 0x70001, 0x92002, 0xa8008, 0xc4004,
  0x118004, 0x124002, 0x142008, 0x214008, 0x222004, 0x248002,
  0x380001, 0x1c00001, 0xe000001, 0x12400002, 0x15000008, 0x18800004,
  0x23000004, 0x24800002, 0x28400008, 0x42800008, 0x44400004, 0x49000002,
  0x70000001, 0x80402010, 0x80808040, 0x81004020, 0x82080400, 0x84201000,
  0x88100800, 0x90010080, 0xa0040200, 0xc0020100, 0x100408020, 0x100804010,
  0x101002040, 0x102200800, 0x104100400, 0x108081000, 0x110040100, 0x120020080,
  0x140010200, 0x200404040, 0x200802020, 0x201008010, 0x202101000, 0x204080800,
  0x208200400, 0x210020200, 0x220010100, 0x240040080, 0x380000001, 0x400480080,
  0x400a00200, 0x401100100, 0x402010010, 0x404040040, 0x408020020, 0x410002400,
  0x420009000, 0x440004800, 0x800600100, 0x800900080, 0x801080200, 0x802040020,
  0x804020010, 0x808010040, 0x810008800, 0x820004400, 0x840003000, 0x1000500200,
  0x1000880100, 0x1001200080, 0x1002020040, 0x1004010020, 0x1008040010, 0x1010005000,
  0x1020002800, 0x1040008400, 0x1c00000001, 0x2000410400, 0x2000841000, 0x2001020800,
  0x2002002080, 0x2004008200, 0x2008004100, 0x2010080010, 0x2020200040, 0x2040100020,
  0x2480000002, 0x2a00000008, 0x3100000004, 0x4000440800, 0x4000820400, 0x4001011000,
  0x4002008100, 0x4004004080, 0x4008002200, 0x4010200020, 0x4020100010, 0x4040080040,
  0x4600000004, 0x4900000002, 0x5080000008, 0x8000421000, 0x8000810800, 0x8001040400,
  0x8002004200, 0x8004002100, 0x8008008080, 0x8010100040, 0x8020080020, 0x8040200010,
  0x8500000008, 0x8880000004, 0x9200000002, 0xe000000001
]

/-- The `10` tangent planes to the elliptic paraboloid ovoid `x₀ x₃ = x₁² + x₂²` in `PG(3, 3)`. -/
def ellipticOvoidPlaneMasks : List ℕ := [
  0x2492492492, 0x2a150a8a18, 0x4623119114, 0x24a4a49242, 0x2a28614548,
  0x46444c48c4, 0x4912648922, 0x50952150a8, 0x88a30c4624, 0x1fff
]

set_option maxRecDepth 8192 in
theorem validSteinerMasks_pg3_3 : validSteinerMasks pg3_3BlockMasks = true := by
  decide

/-- The canonical Steiner system `S(2, 4, 40)` of `3`-dimensional projective space `PG(3, 3)` over
`𝔽₃`. -/
def pg3_3 : Steiner4_40 (Fin 40) :=
  mkSteiner4_40OfMasks pg3_3BlockMasks validSteinerMasks_pg3_3

/-- The `10`-subplane elliptic-paraboloid tangent-plane family in `pg3_3`. -/
def ellipticOvoidSubplanes : Finset (Finset (Fin 40)) :=
  ellipticOvoidPlaneMasks.toFinset.image maskToFinset

/-- The `130` block masks of the explicit non-`PG(3, 3)` Steiner system `S(2, 4, 40)` admitting `8`
order-`3` subplanes with no block in three subplanes. -/
def nonProjective8BlockMasks : List ℕ := [
  0xf, 0x71, 0x381, 0x492, 0x548, 0x624,
  0x8c4, 0x922, 0xa18, 0x10a8, 0x1114, 0x1242,
  0x1c01, 0xe001, 0x70001, 0x92002, 0xa8008, 0xc4004,
  0x118004, 0x124002, 0x142008, 0x214008, 0x222004, 0x248002,
  0x380001, 0x1c00001, 0x7000004, 0xc400008, 0x12400002, 0x18800004,
  0x20600100, 0x20900080, 0x21080200, 0x22040020, 0x24020010, 0x28010040,
  0x30008800, 0x42800008, 0x49000002, 0x54000001, 0x60003000, 0x80402010,
  0x80808040, 0x81004020, 0x82080400, 0x84201000, 0x88100800, 0x90010080,
  0xc0020100, 0x100408020, 0x100804010, 0x101002040, 0x102200800, 0x104100400,
  0x108081000, 0x110040100, 0x140010200, 0x200404040, 0x200802020, 0x201008010,
  0x202101000, 0x204080800, 0x208200400, 0x210020200, 0x240040080, 0x380000001,
  0x400480080, 0x400a00200, 0x401100100, 0x402010010, 0x404040040, 0x408020020,
  0x410002400, 0x440004800, 0x800810800, 0x804002100, 0x80a000001, 0x811000008,
  0x820004400, 0x840400004, 0x880040200, 0x900020080, 0xc00009000, 0x1000500200,
  0x1000880100, 0x1001200080, 0x1002020040, 0x1004010020, 0x1008040010, 0x1010005000,
  0x1040008400, 0x1420000001, 0x1a00000002, 0x2000410400, 0x2000841000, 0x2001020800,
  0x2002002080, 0x2004008200, 0x2008004100, 0x2010080010, 0x2040100020, 0x2220000008,
  0x2480000002, 0x2800200040, 0x3100000004, 0x4000440800, 0x4000820400, 0x4001011000,
  0x4002008100, 0x4004004080, 0x4008002200, 0x4010200020, 0x4040080040, 0x4120000002,
  0x4600000004, 0x4800100010, 0x5080000008, 0x8000421000, 0x8001040400, 0x8002004200,
  0x8004800002, 0x8008008080, 0x8010100040, 0x8040200010, 0x80a0000004, 0x8200010100,
  0x8500000008, 0x8800080020, 0x9000002800, 0xe000000001
]

/-- The `8` order-`3` subplane masks inside `nonProjective8Witness`. -/
def nonProjective8SubplaneMasks : List ℕ := [
  0x1fff, 0x3fe00f, 0x381c0e071, 0x2492492492,
  0x24c9124922, 0x31188c5114, 0x4618a22624, 0x50c28a8548
]

set_option maxRecDepth 8192 in
theorem validSteinerMasks_nonProjective8 :
    validSteinerMasks nonProjective8BlockMasks = true := by
  decide

/-- An explicit non-`PG(3, 3)` Steiner system `S(2, 4, 40)` admitting `8` two-bounded order-`3`
subplanes. -/
def nonProjective8Witness : Steiner4_40 (Fin 40) :=
  mkSteiner4_40OfMasks nonProjective8BlockMasks validSteinerMasks_nonProjective8

/-- The `8`-element two-bounded order-`3` subplane family inside `nonProjective8Witness`. -/
def nonProjective8Subplanes : Finset (Finset (Fin 40)) :=
  nonProjective8SubplaneMasks.toFinset.image maskToFinset

end TruthMines.Results.ProjectivePlaneOrder12
