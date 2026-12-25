module

public import TruthMines.Results.IdentityFreeDimension.Relabel

@[expose] public section

/-!
# Commutativity classes of labellings

* `commRel_mul_iff`: two products are equivalent up to commutativity if and only if their factors
  are equivalent, in one of the two possible orders.
* `exists_card_commRel_lab`: the number of labellings of a tree `w` that are equivalent, up to
  commutativity, to a fixed labelled tree `a` is zero or a power of two depending only on `a`.
-/

namespace TruthMines.Results.IdentityFreeDimension

open Finset

/-! ### The root of a commutativity class -/

section Root

variable {α : Type*}

/-- Both directions of the root characterisation of `CommRel`, proved together because of the
`symm` constructor. -/
private theorem CommRel.root_aux {s t : FreeMagma α} (h : CommRel s t) :
    (∀ a b, s = FreeMagma.mul a b → ∃ c d, t = FreeMagma.mul c d ∧
        ((CommRel a c ∧ CommRel b d) ∨ (CommRel a d ∧ CommRel b c))) ∧
    (∀ c d, t = FreeMagma.mul c d → ∃ a b, s = FreeMagma.mul a b ∧
        ((CommRel a c ∧ CommRel b d) ∨ (CommRel a d ∧ CommRel b c))) := by
  induction h with
  | refl t =>
    exact ⟨fun a b h => ⟨a, b, h, Or.inl ⟨CommRel.refl _, CommRel.refl _⟩⟩,
      fun c d h => ⟨c, d, h, Or.inl ⟨CommRel.refl _, CommRel.refl _⟩⟩⟩
  | symm _ ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun a b h => ?_, fun c d h => ?_⟩
    · obtain ⟨c, d, hc, hcd⟩ := h2 a b h
      refine ⟨c, d, hc, ?_⟩
      rcases hcd with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl ⟨p.symm, q.symm⟩
      · exact Or.inr ⟨q.symm, p.symm⟩
    · obtain ⟨a, b, ha, hab⟩ := h1 c d h
      refine ⟨a, b, ha, ?_⟩
      rcases hab with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl ⟨p.symm, q.symm⟩
      · exact Or.inr ⟨q.symm, p.symm⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨h1, h1'⟩ := ih1
    obtain ⟨h2, h2'⟩ := ih2
    refine ⟨fun a b h => ?_, fun e f h => ?_⟩
    · obtain ⟨c, d, hc, hcd⟩ := h1 a b h
      obtain ⟨e, f, he, hef⟩ := h2 c d hc
      refine ⟨e, f, he, ?_⟩
      rcases hcd with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hef with ⟨p', q'⟩ | ⟨p', q'⟩
      · exact Or.inl ⟨p.trans p', q.trans q'⟩
      · exact Or.inr ⟨p.trans p', q.trans q'⟩
      · exact Or.inr ⟨p.trans q', q.trans p'⟩
      · exact Or.inl ⟨p.trans q', q.trans p'⟩
    · obtain ⟨c, d, hc, hcd⟩ := h2' e f h
      obtain ⟨a, b, ha, hab⟩ := h1' c d hc
      refine ⟨a, b, ha, ?_⟩
      rcases hab with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hcd with ⟨p', q'⟩ | ⟨p', q'⟩
      · exact Or.inl ⟨p.trans p', q.trans q'⟩
      · exact Or.inr ⟨p.trans p', q.trans q'⟩
      · exact Or.inr ⟨p.trans q', q.trans p'⟩
      · exact Or.inl ⟨p.trans q', q.trans p'⟩
  | swap x y =>
    refine ⟨fun a b h => ?_, fun c d h => ?_⟩
    · injection h with h1 h2
      subst h1 h2
      exact ⟨y, x, rfl, Or.inr ⟨CommRel.refl _, CommRel.refl _⟩⟩
    · injection h with h1 h2
      subst h1 h2
      exact ⟨x, y, rfl, Or.inr ⟨CommRel.refl _, CommRel.refl _⟩⟩
  | @mul x x' y y' hx hy _ _ =>
    refine ⟨fun a b h => ?_, fun c d h => ?_⟩
    · injection h with h1 h2
      subst h1 h2
      exact ⟨x', y', rfl, Or.inl ⟨hx, hy⟩⟩
    · injection h with h1 h2
      subst h1 h2
      exact ⟨x, y, rfl, Or.inl ⟨hx, hy⟩⟩

/-- Two products are equivalent up to commutativity if and only if their factors are equivalent,
in one of the two possible orders. -/
theorem commRel_mul_iff {t₁ t₂ u v : FreeMagma α} :
    CommRel (FreeMagma.mul t₁ t₂) (FreeMagma.mul u v) ↔
      (CommRel t₁ u ∧ CommRel t₂ v) ∨ (CommRel t₁ v ∧ CommRel t₂ u) := by
  constructor
  · intro h
    obtain ⟨c, d, hcd, h'⟩ := h.root_aux.1 t₁ t₂ rfl
    injection hcd with h1 h2
    subst h1 h2
    exact h'
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact CommRel.mul h1 h2
    · exact (CommRel.mul h1 h2).trans (CommRel.swap _ _)

/-- A tree equivalent to a leaf is that leaf. -/
theorem CommRel.eq_of {t : FreeMagma α} {p : α} (h : CommRel t (FreeMagma.of p)) :
    t = FreeMagma.of p :=
  eq_of_of_leaves h.leaves_eq

/-- A leaf is not equivalent to a product. -/
theorem CommRel.not_of_mul {p : α} {u v : FreeMagma α} :
    ¬ CommRel (FreeMagma.of p) (FreeMagma.mul u v) := by
  intro h
  have := h.ni_eq
  simp only [ni] at this
  omega

end Root

/-! ### Counting the labellings in a commutativity class -/

section Count

variable {X : Type*} [DecidableEq X]

/-- The number of labellings of `w` that are equivalent to `a`. -/
private def cnt [DecidableRel (CommRel (α := X × ℕ))] (S : Finset ℕ) (w : FreeMagma X)
    (a : FreeMagma (X × ℕ)) : ℕ :=
  ((lab S w).filter (fun t => CommRel t a)).card

/-- The count only depends on the commutativity class of the underlying tree. -/
private theorem cnt_congr [DecidableRel (CommRel (α := X × ℕ))] (S : Finset ℕ)
    (a : FreeMagma (X × ℕ)) {w w' : FreeMagma X} (h : CommRel w w') :
    cnt S w a = cnt S w' a := by
  have key : ∀ w : FreeMagma X, cnt S w a
      = ∑ t ∈ lab S w with leaves t = leaves a, (if CommRel t a then 1 else 0) := by
    intro w
    rw [cnt, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : CommRel t a
    · simp [ht, ht.leaves_eq]
    · simp [ht]
  rw [key, key]
  refine sum_lab_commRel S (leaves a) _ (fun t t' htt' => ?_) h
  by_cases ht : CommRel t a
  · have ht' : CommRel t' a := htt'.symm.trans ht
    simp [ht, ht']
  · have ht' : ¬ CommRel t' a := fun h' => ht (htt'.trans h')
    simp [ht, ht']

/-- If some labelling of `w` is equivalent to `a`, then `w` is equivalent to the tree underlying
`a`. -/
private theorem commRel_of_cnt_ne_zero [DecidableRel (CommRel (α := X × ℕ))] {S : Finset ℕ}
    {w : FreeMagma X} {a : FreeMagma (X × ℕ)} (h : cnt S w a ≠ 0) :
    CommRel w (tmap Prod.fst a) := by
  obtain ⟨t, ht⟩ := Finset.card_ne_zero.mp h
  rw [Finset.mem_filter] at ht
  have := ht.2.tmap Prod.fst
  rwa [(mem_lab.mp ht.1).1] at this

private theorem cnt_of_le_one [DecidableRel (CommRel (α := X × ℕ))] (S : Finset ℕ)
    (w : FreeMagma X) (p : X × ℕ) : cnt S w (FreeMagma.of p) ≤ 1 := by
  rw [cnt, Finset.card_le_one]
  intro s hs t ht
  rw [Finset.mem_filter] at hs ht
  rw [hs.2.eq_of, ht.2.eq_of]

private theorem cnt_of_mul [DecidableRel (CommRel (α := X × ℕ))] (S : Finset ℕ)
    (q : X) (u v : FreeMagma (X × ℕ)) : cnt S (FreeMagma.of q) (FreeMagma.mul u v) = 0 := by
  rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht h
  simp only [lab, Finset.mem_image] at ht
  obtain ⟨l, _, rfl⟩ := ht
  exact CommRel.not_of_mul h

private theorem cnt_mul_mul [DecidableRel (CommRel (α := X × ℕ))] (S : Finset ℕ)
    (x y : FreeMagma X) (u v : FreeMagma (X × ℕ)) :
    cnt S (FreeMagma.mul x y) (FreeMagma.mul u v)
      = (((lab S x).filter (fun t => CommRel t u) ×ˢ (lab S y).filter (fun t => CommRel t v)) ∪
          ((lab S x).filter (fun t => CommRel t v) ×ˢ
            (lab S y).filter (fun t => CommRel t u))).card := by
  have hinj : Function.Injective
      (fun p : FreeMagma (X × ℕ) × FreeMagma (X × ℕ) => FreeMagma.mul p.1 p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only at h
    injection h with h1 h2
    rw [h1, h2]
  rw [cnt, ← Finset.card_image_of_injective _ hinj]
  congr 1
  ext t
  simp only [lab, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_union]
  constructor
  · rintro ⟨⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩, h⟩
    rw [commRel_mul_iff] at h
    refine ⟨(p, q), ?_, rfl⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨hp, h1⟩, ⟨hq, h2⟩⟩
    · exact Or.inr ⟨⟨hp, h1⟩, ⟨hq, h2⟩⟩
  · rintro ⟨⟨p, q⟩, h, rfl⟩
    rcases h with ⟨⟨hp, h1⟩, ⟨hq, h2⟩⟩ | ⟨⟨hp, h1⟩, ⟨hq, h2⟩⟩
    · exact ⟨⟨(p, q), ⟨hp, hq⟩, rfl⟩, commRel_mul_iff.mpr (Or.inl ⟨h1, h2⟩)⟩
    · exact ⟨⟨(p, q), ⟨hp, hq⟩, rfl⟩, commRel_mul_iff.mpr (Or.inr ⟨h1, h2⟩)⟩

/-- Equivalent children: the two ways of matching the children give the same labellings. -/
private theorem cnt_mul_mul_of_commRel [DecidableRel (CommRel (α := X × ℕ))] (S : Finset ℕ)
    (x y : FreeMagma X) {u v : FreeMagma (X × ℕ)} (huv : CommRel u v) :
    cnt S (FreeMagma.mul x y) (FreeMagma.mul u v) = cnt S x u * cnt S y v := by
  have h1 : (lab S x).filter (fun t => CommRel t v) = (lab S x).filter (fun t => CommRel t u) :=
    Finset.filter_congr fun t _ => ⟨fun h => h.trans huv.symm, fun h => h.trans huv⟩
  have h2 : (lab S y).filter (fun t => CommRel t u) = (lab S y).filter (fun t => CommRel t v) :=
    Finset.filter_congr fun t _ => ⟨fun h => h.trans huv, fun h => h.trans huv.symm⟩
  rw [cnt_mul_mul, h1, h2, Finset.union_self, Finset.card_product, cnt, cnt]

/-- Inequivalent children: the two ways of matching the children give disjoint sets of
labellings. -/
private theorem cnt_mul_mul_of_not_commRel [DecidableRel (CommRel (α := X × ℕ))] (S : Finset ℕ)
    (x y : FreeMagma X) {u v : FreeMagma (X × ℕ)} (huv : ¬ CommRel u v) :
    cnt S (FreeMagma.mul x y) (FreeMagma.mul u v)
      = cnt S x u * cnt S y v + cnt S x v * cnt S y u := by
  rw [cnt_mul_mul, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
    cnt, cnt, cnt, cnt]
  rw [Finset.disjoint_product]
  left
  rw [Finset.disjoint_filter]
  intro t _ h1 h2
  exact huv (h1.symm.trans h2)

private theorem mul_eq_zero_or_pow {m n eu ev : ℕ} (hm : m = 0 ∨ m = 2 ^ eu)
    (hn : n = 0 ∨ n = 2 ^ ev) : m * n = 0 ∨ m * n = 2 ^ (eu + ev) := by
  rcases hm with rfl | rfl
  · left; simp
  · rcases hn with rfl | rfl
    · left; simp
    · right; ring

private theorem mul_add_mul_eq_zero_or_pow {m n eu ev : ℕ} (hm : m = 0 ∨ m = 2 ^ eu)
    (hn : n = 0 ∨ n = 2 ^ ev) : m * n + n * m = 0 ∨ m * n + n * m = 2 ^ (eu + ev + 1) := by
  rcases hm with rfl | rfl
  · left; simp
  · rcases hn with rfl | rfl
    · left; simp
    · right; ring

private theorem exists_cnt [DecidableRel (CommRel (α := X × ℕ))] (S : Finset ℕ)
    (a : FreeMagma (X × ℕ)) :
    ∃ e : ℕ, ∀ w : FreeMagma X, cnt S w a = 0 ∨ cnt S w a = 2 ^ e := by
  induction a using FreeMagma.rec with
  | of p =>
    refine ⟨0, fun w => ?_⟩
    have := cnt_of_le_one S w p
    omega
  | mul u v ihu ihv =>
    obtain ⟨eu, hu⟩ := ihu
    obtain ⟨ev, hv⟩ := ihv
    show ∃ e : ℕ, ∀ w : FreeMagma X,
      cnt S w (FreeMagma.mul u v) = 0 ∨ cnt S w (FreeMagma.mul u v) = 2 ^ e
    by_cases huv : CommRel u v
    · refine ⟨eu + ev, fun w => ?_⟩
      cases w with
      | of q => exact Or.inl (cnt_of_mul S q u v)
      | mul x y =>
        rw [cnt_mul_mul_of_commRel S x y huv]
        exact mul_eq_zero_or_pow (hu x) (hv y)
    · by_cases hUV : CommRel (tmap Prod.fst u) (tmap Prod.fst v)
      · refine ⟨eu + ev + 1, fun w => ?_⟩
        cases w with
        | of q => exact Or.inl (cnt_of_mul S q u v)
        | mul x y =>
          rw [cnt_mul_mul_of_not_commRel S x y huv]
          by_cases hxy : CommRel x y
          · rw [cnt_congr S v hxy, cnt_congr S u hxy.symm]
            exact mul_add_mul_eq_zero_or_pow (hu x) (hv y)
          · have h1 : cnt S x u * cnt S y v = 0 := by
              by_contra hne
              obtain ⟨hx, hy⟩ := Nat.mul_ne_zero_iff.mp hne
              exact hxy ((commRel_of_cnt_ne_zero hx).trans
                (hUV.trans (commRel_of_cnt_ne_zero hy).symm))
            have h2 : cnt S x v * cnt S y u = 0 := by
              by_contra hne
              obtain ⟨hx, hy⟩ := Nat.mul_ne_zero_iff.mp hne
              exact hxy ((commRel_of_cnt_ne_zero hx).trans
                (hUV.symm.trans (commRel_of_cnt_ne_zero hy).symm))
            left
            rw [h1, h2]
      · refine ⟨eu + ev, fun w => ?_⟩
        cases w with
        | of q => exact Or.inl (cnt_of_mul S q u v)
        | mul x y =>
          rw [cnt_mul_mul_of_not_commRel S x y huv]
          by_cases hxu : cnt S x u = 0
          · have := mul_eq_zero_or_pow (hu y) (hv x)
            rw [hxu, Nat.zero_mul, Nat.zero_add, Nat.mul_comm (cnt S x v) (cnt S y u)]
            exact this
          · have hxv : cnt S x v = 0 := by
              by_contra hne
              exact hUV ((commRel_of_cnt_ne_zero hxu).symm.trans (commRel_of_cnt_ne_zero hne))
            rw [hxv, Nat.zero_mul, Nat.add_zero]
            exact mul_eq_zero_or_pow (hu x) (hv y)

end Count

/-- The number of labellings of a tree that are equivalent, up to commutativity, to a fixed
labelled tree `a` is zero or a power of two depending only on `a`. -/
theorem exists_card_commRel_lab {X : Type*} [DecidableEq X]
    [DecidableRel (CommRel (α := X × ℕ))] (S : Finset ℕ) (a : FreeMagma (X × ℕ)) :
    ∃ e : ℕ, ∀ w : FreeMagma X,
      ((lab S w).filter (fun t => CommRel t a)).card = 0 ∨
      ((lab S w).filter (fun t => CommRel t a)).card = 2 ^ e :=
  exists_cnt S a

end TruthMines.Results.IdentityFreeDimension
