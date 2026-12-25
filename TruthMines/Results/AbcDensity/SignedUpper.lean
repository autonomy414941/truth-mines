module

public import TruthMines.Results.AbcDensity.Individual

/-!
# The upper bound for primitive signed triples

There are three possible positions for the absolute value of the
largest term. Each permutation has the same optimized exponent.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {a b c X r : ℝ} {u : Signed}

lemma permuted (hu : u ∈ mazur a b c X) :
    individual a b c (unsigned u) ∨ individual b c a (unsigned u) ∨
      individual a c b (unsigned u) := by
  obtain ⟨_,_,ha,hb,hc⟩ := hu
  simp only [unsigned]
  split_ifs
  · exact Or.inl ⟨ha,hb,hc⟩
  · exact Or.inr (Or.inl ⟨hb,hc,ha⟩)
  · exact Or.inr (Or.inr ⟨ha,hc,hb⟩)

theorem signed_bound (h : Coverage (a+b+c-1))
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 1 ≤ a+b+c) (hr : exponent a b c < r) :
    ∀ᶠ X : ℝ in atTop, ((mazur a b c X).ncard:ℝ) < estimate (a+b+c-1) r X := by
  classical
  have he : b+c+a = a+b+c := by ring
  have hf : a+c+b = a+b+c := by ring
  have hk : (0:ℝ) < 18 := by norm_num
  have hr' : exponent b c a < r := by
    rwa [show exponent b c a = exponent a b c by unfold exponent; ring]
  have hr'' : exponent a c b < r := by
    rwa [show exponent a c b = exponent a b c by unfold exponent; ring]
  filter_upwards [individual_bound h ha ha' hb hb' hc hc' hD hr hk,
    individual_bound (by rwa [he]) hb hb' hc hc' ha ha' (by rwa [he]) hr' hk,
    individual_bound (by rwa [hf]) ha ha' hc hc' hb hb' (by rwa [hf]) hr'' hk]
      with X h₁ h₂ h₃
  rw [he] at h₂
  rw [hf] at h₃
  have hm := mazur_finite a b c X
  rw [Set.ncard_eq_toFinset_card _ hm]
  let S := hm.toFinset.image unsigned
  let T (a b c : ℝ) := S.filter (individual a b c)
  have ht (i j k : ℝ) (t : RawTriple) (ht : t ∈ T i j k) :
      Admissible t ∧ (t.2.2:ℝ) ≤ X ∧ individual i j k t := by
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hx,_⟩ := hm.mem_toFinset.mp hu
    exact ⟨unsigned_ok hp,by rwa [unsigned_height hp.1],hi⟩
  have hs : S ⊆ T a b c ∪ (T b c a ∪ T a c b) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    rcases permuted (hm.mem_toFinset.mp hu) with hi|hi|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,hi⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ht,hi⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ht,hi⟩))
  have hs' := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hsc := signed_card hm.toFinset (fun u hu => (hm.mem_toFinset.mp hu).1.1)
  have hh : (#hm.toFinset:ℝ) ≤ 6 * ((#(T a b c):ℝ) + (#(T b c a) + (#(T a c b):ℝ))) := by
    exact_mod_cast hsc.trans (Nat.mul_le_mul_left 6 hs')
  linarith only [hh,h₁ _ (ht a b c),h₂ _ (ht b c a),h₃ _ (ht a c b)]

end TruthMines.Results.AbcDensity
