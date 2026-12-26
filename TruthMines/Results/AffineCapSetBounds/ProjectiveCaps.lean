module

public import TruthMines.Results.AffineCapSetBounds.SecantBounds

/-!
# Projective representatives from the symmetric ovoid products

We work in homogeneous coordinates. Over the ternary field the only nonzero
scalars are 1 and -1. Thus forbidding opposite representatives rules out
proportional pairs of distinct columns, and the last condition rules out
a linear dependence with all three coefficients nonzero.
-/

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.SecantExtension

variable {d : ℕ}

structure IsProjectiveCap (R : Finset (TernarySpace d)) : Prop where
  nonzero : 0 ∉ R
  no_opposites : ∀ x ∈ R, -x ∉ R
  no_line : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ a b c : ZMod 3,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → a • x + b • y + c • z = 0 → x = y ∧ y = z

private lemma scaled {a : ZMod 3} (ha : a ≠ 0) (x : TernarySpace d) :
    a • x = x ∨ a • x = -x := by
  have cases : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = -1 := by decide
  rcases cases a ha with rfl | rfl
  · exact Or.inl (one_smul _ x)
  · exact Or.inr (funext fun i => neg_one_mul (x i))

theorem projectivize {S : Finset (TernarySpace d)} {n : ℕ} (hcap : IsCapSet S)
    (hcard : S.card = 2 * n) (hz : 0 ∉ S) (hs : ∀ x ∈ S, -x ∈ S) :
    ∃ R : Finset (TernarySpace d), IsProjectiveCap R ∧ R.card = n := by
  let e := Fintype.equivFin (TernarySpace d)
  let R := S.filter fun x => e x < e (-x)
  have sub : R ⊆ S := Finset.filter_subset _ _
  have hn : ∀ x ∈ R, -x ∉ R := by
    intro x hx hnx
    have h := (Finset.mem_filter.mp hnx).2
    rw [neg_neg] at h
    exact (not_lt_of_ge h.le) (Finset.mem_filter.mp hx).2
  have decomp : R ∪ R.image Neg.neg = S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact sub h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact hs _ (sub hy)
    · intro hx
      rcases lt_trichotomy (e x) (e (-x)) with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · have hx0 : x = 0 := funext fun i =>
          zmod3_eq_zero_of_eq_neg _ (congrFun (e.injective h) i)
        exact (hz (hx0 ▸ hx)).elim
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨-x, Finset.mem_filter.mpr ⟨hs _ hx, by rwa [neg_neg]⟩, neg_neg x⟩)
  have hd : Disjoint R (R.image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    intro x hx hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
    exact hn y hy hx
  have mem {x : TernarySpace d} {a : ZMod 3} (hx : x ∈ R) (ha : a ≠ 0) : a • x ∈ S := by
    rcases scaled ha x with h | h
    · exact h.symm ▸ sub hx
    · exact h.symm ▸ hs x (sub hx)
  have unique {x y : TernarySpace d} {a b : ZMod 3} (hx : x ∈ R) (hy : y ∈ R)
      (ha : a ≠ 0) (hb : b ≠ 0) (h : a • x = b • y) : x = y := by
    rcases scaled ha x with h₁ | h₁ <;> rcases scaled hb y with h₂ | h₂ <;>
      rw [h₁, h₂] at h
    · exact h
    · exact (hn y hy (h ▸ hx)).elim
    · exact (hn x hx (h.symm ▸ hy)).elim
    · exact neg_injective h
  refine ⟨R, ⟨fun h => hz (sub h), hn, ?_⟩, ?_⟩
  · intro x hx y hy z hzr a b c ha hb hc h
    obtain ⟨hxy, hyz⟩ := hcap _ (mem hx ha) _ (mem hy hb) _ (mem hzr hc) h
    exact ⟨unique hx hy ha hb hxy, unique hy hzr hb hc hyz⟩
  · rw [← decomp, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective]
      at hcard
    omega

theorem projective15 :
    ∃ R : Finset (TernarySpace 16), IsProjectiveCap R ∧ R.card = 148096 := by
  obtain ⟨S, h, hc, hz, hs⟩ := cap16
  exact projectivize h hc hz hs

theorem projective21 :
    ∃ R : Finset (TernarySpace 22), IsProjectiveCap R ∧ R.card = 17920000 := by
  obtain ⟨S, h, hc, hz, hs⟩ := cap22
  exact projectivize h hc hz hs

end TruthMines.Results.AffineCapSetBounds.SecantExtension
