module

public import TruthMines.Results.RationalTwists.Labels

/-!
# Counting distinct twists in a truncated window

Take the least rational parameter for each label in the finite
window. Testing only the prescribed matrices never discards this
representative. Every extra survivor is a first representative of
an unlisted repetition.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} {n y v T : ℕ} {S : Finset Move} {L X : ℝ} {p q : Point} {f : Pullback F}

def firsts (f : Pullback F) (n T : ℕ) (L X : ℝ) :=
  (candidates f n T L X).filter fun p =>
    ∀ q ∈ candidates f n T L X, label F n p = label F n q → ratio p ≤ ratio q

lemma firsts_card : #(firsts f n T L X) = #(truncated f n T L X) := by
  let s := candidates f n T L X
  have hi : Set.InjOn (label F n) ↑(firsts f n T L X) := by
    intro p hp q hq he
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    exact ratio_inj (candidate_info hp).1.1 (candidate_info hq).1.1
      (le_antisymm (hp' q hq he) (hq' p hp he.symm))
  rw [← card_image_of_injOn hi]
  apply congrArg Finset.card
  apply Subset.antisymm (image_mono _ (filter_subset ..))
  intro d hd
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  let t := s.filter (fun q => label F n q = label F n p)
  obtain ⟨q,hq,hmin⟩ := t.exists_min_image ratio ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hq,h⟩ := mem_filter.mp hq
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,fun a ha he =>
    hmin a (mem_filter.mpr ⟨ha,he.symm.trans h⟩)⟩,h⟩

lemma firsts_subset (hn : 2 ≤ n) :
    firsts f n T L X ⊆ selected L (retained f n T L S) X := by
  intro p hp
  obtain ⟨hp,hmin⟩ := mem_filter.mp hp
  obtain ⟨y,hy,hw⟩ := mem_candidates.mp hp
  obtain ⟨hd,hb,he⟩ := witness_info (factor_pos hy) hw
  refine mem_selected.mpr ⟨hw.2.1,y,hy,hw,?_⟩
  rintro ⟨v,hv,M,_,h⟩
  obtain ⟨q,_,hr,hh,hlt,he'⟩ :=
    (earlier_iff f hn (factor_pos hy) (factor_pos hv) hw.1.1 hd he).mp h
  have hq := mem_candidates.mpr ⟨v,hv,witness_of_label hr hh (factor_pos hv) hd hb he'⟩
  exact hlt.not_ge (hmin q hq (label_eq (factor_pos hv) hd he').symm)

lemma missing_of_surplus (hn : 2 ≤ n) (hp : p ∈ selected L (retained f n T L S) X)
    (hp' : p ∉ firsts f n T L X) : missing f n T S (L*X) p := by
  obtain ⟨_,y,hy,hw,hk⟩ := mem_selected.mp hp
  obtain ⟨hd,_,he⟩ := witness_info (factor_pos hy) hw
  have hh : ¬∀ q ∈ candidates f n T L X, label F n p = label F n q → ratio p ≤ ratio q :=
    fun h => hp' (mem_filter.mpr ⟨mem_candidates.mpr ⟨y,hy,hw⟩,h⟩)
  push Not at hh
  obtain ⟨q,hq,hq',hlt⟩ := hh
  obtain ⟨hr,hh,_,_,v,hv,hv'⟩ := candidate_info hq
  rw [← hq'] at hv'
  refine ⟨y,hy,v,hv,hw.1,hw.2.1,q,hr,hh,⟨_,Int.natAbs_ne_zero.mp
    (TruthMines.Core.NumberTheory.PowerFree.free_ne_zero hd),he,hv'⟩,?_⟩
  intro M hm h
  exact hk ⟨v,hv,M,hm,(earlier_iff f hn (factor_pos hy) (factor_pos hv) hw.1.1 hd he).mpr
    ⟨q,h,hr,hh,hlt,hv'⟩⟩

theorem scaled_moves (f : Pullback F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) (T : ℕ) (hl : 1 ≤ L) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset Move, ∀ᶠ X : ℝ in atTop, Bound (missing f n T S (L*X)) (ε*X^2) := by
  have hp := zero_lt_one.trans_le hl
  obtain ⟨S,h⟩ := finite_moves f hn hu h6 T (show 0 < ε/L^2 by positivity)
  refine ⟨S,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hp).eventually h] with X hx
  exact hx.weaken (le_of_eq (by simp only [id_eq,mul_pow]; field_simp))

theorem truncated_density (f : Pullback F) (hf : Simple F) (hn : F.natDegree ≤ n)
    (hu : n ≤ F.natDegree+1) (h6 : 6 ≤ n) (T : ℕ) (hl : 1 ≤ L) :
    HasDensity (fun X => #(truncated f n T L X)) := by
  apply HasDensity.approx
  intro ε he
  obtain ⟨S,h⟩ := scaled_moves f hn hu h6 T hl he
  refine ⟨_,retained_density f hf hn hu h6 hl T S,?_⟩
  filter_upwards [h] with X hx
  have hn' : 2 ≤ n := by omega
  have h₁ : (#(firsts f n T L X) : ℝ) ≤ #(selected L (retained f n T L S) X) :=
    Nat.cast_le.mpr (card_le_card (firsts_subset hn'))
  have h₂ : (#(selected L (retained f n T L S) X) : ℝ) ≤ #(firsts f n T L X) + ε*X^2 :=
    compare_count hx (fun _ hp hp' => missing_of_surplus hn' hp hp')
  rw [← firsts_card,abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith

end RationalTwists
