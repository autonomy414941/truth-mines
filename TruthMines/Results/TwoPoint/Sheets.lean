module

public import TruthMines.Results.TwoPoint.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Separating the two sheets of a scalar projection

The ordered pair of distinct preimages is unique when it exists.
Lusin–Souslin thus makes its first-coordinate image Borel. -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.TwoPoint

variable {E : Set ℝ} {f D : ℝ → ℝ}

theorem AtMostTwo.subset (h : AtMostTwo E f) {A : Set ℝ} (ha : A ⊆ E) :
    AtMostTwo A f := fun s hs t ht u hu => h s (ha hs) t (ha ht) u (ha hu)

theorem AtMostTwo.split (h : AtMostTwo E f) (he : MeasurableSet E) (hf : Measurable f) :
    ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧ A ∪ B = E ∧
      InjOn f A ∧ InjOn f B := by
  let W := {p : ℝ × ℝ | (p.1 ∈ E ∧ p.2 ∈ E) ∧ p.1 < p.2 ∧ f p.1 = f p.2}
  have hw : MeasurableSet W := (he.prod he).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_snd)))
  have hi : InjOn Prod.fst W := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy, eq⟩ ⟨u,v⟩ ⟨⟨_, hv⟩, huv, eq'⟩ hu
    change x = u at hu
    subst u
    exact Prod.ext rfl (((h _ hx _ hy _ hv eq eq').resolve_left hxy.ne).resolve_left huv.ne)
  let A := Prod.fst '' W
  have ha : MeasurableSet A := hw.image_of_measurable_injOn measurable_fst hi
  have hs : A ⊆ E := by rintro x ⟨p,hp,rfl⟩; exact hp.1.1
  refine ⟨A, E \ A, ha, he.diff ha, disjoint_sdiff_self_right, union_sdiff_cancel hs, ?_, ?_⟩
  · have hh (s t : ℝ) (hs : s ∈ A) (ht : t ∈ A) (hl : s < t) (heq : f s = f t) :
        False := by
      obtain ⟨⟨a,u⟩, ⟨⟨hu₁, hu₂⟩, hlu, heu⟩, h'⟩ := ht
      change a = t at h'
      subst a
      have hh := h s (show s ∈ E from by obtain ⟨_,h,rfl⟩ := hs; exact h.1.1)
        t hu₁ u hu₂ heq (heq.trans heu)
      exact hlu.ne ((hh.resolve_left hl.ne).resolve_left (hl.trans hlu).ne)
    intro s hs t ht heq
    exact le_antisymm (le_of_not_gt fun h' => hh t s ht hs h' heq.symm)
      (le_of_not_gt fun h' => hh s t hs ht h' heq)
  · intro s hs t ht heq
    exact le_antisymm
      (le_of_not_gt fun h' => ht.2 ⟨(t,s), ⟨⟨ht.1, hs.1⟩, h', heq.symm⟩, rfl⟩)
      (le_of_not_gt fun h' => hs.2 ⟨(s,t), ⟨⟨hs.1, ht.1⟩, h', heq⟩, rfl⟩)

theorem area_eq (he : MeasurableSet E) (hd : ∀ t ∈ E, HasDerivAt f (D t) t)
    (hi : InjOn f E) :
    (∫⁻ t in E, ENNReal.ofReal |D t|) = volume (f '' E) := by
  simpa [setLIntegral_one] using (lintegral_image_eq_lintegral_abs_deriv_mul he
    (fun t ht => (hd t ht).hasDerivWithinAt) hi 1).symm

theorem AtMostTwo.area (h : AtMostTwo E f) (he : MeasurableSet E) (hf : Measurable f)
    (hd : ∀ t ∈ E, HasDerivAt f (D t) t) :
    ∃ A B, A ⊆ E ∧ B ⊆ E ∧ (∫⁻ t in E, ENNReal.ofReal |D t|) =
      volume (f '' A) + volume (f '' B) ∧
      ∀ b, Twice E f b → b ∈ f '' A ∧ b ∈ f '' B := by
  obtain ⟨A,B,ha,hb,hab,rfl,ia,ib⟩ := h.split he hf
  refine ⟨A,B,subset_union_left,subset_union_right,?_,?_⟩
  · rw [lintegral_union hb hab, area_eq ha (fun _ ht => hd _ (.inl ht)) ia,
      area_eq hb (fun _ ht => hd _ (.inr ht)) ib]
  · rintro b ⟨s,hs,t,ht,hne,h₁,h₂⟩
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact (hne (ia hs ht (h₁.trans h₂.symm))).elim
    · exact ⟨⟨s,hs,h₁⟩,⟨t,ht,h₂⟩⟩
    · exact ⟨⟨t,ht,h₂⟩,⟨s,hs,h₁⟩⟩
    · exact (hne (ib hs ht (h₁.trans h₂.symm))).elim

theorem AtMostTwo.area_le (h : AtMostTwo E f) (he : MeasurableSet E) (hf : Measurable f)
    (hd : ∀ t ∈ E, HasDerivAt f (D t) t) {I : Set ℝ} (hi : MapsTo f E I) :
    (∫⁻ t in E, ENNReal.ofReal |D t|) ≤ 2 * volume I := by
  obtain ⟨A,B,ha,hb,eq,_⟩ := h.area he hf hd
  rw [eq, two_mul]
  exact add_le_add (measure_mono (image_subset_iff.mpr fun _ ht => hi (ha ht)))
    (measure_mono (image_subset_iff.mpr fun _ ht => hi (hb ht)))

theorem AtMostTwo.area_ge (h : AtMostTwo E f) (he : MeasurableSet E) (hf : Measurable f)
    (hd : ∀ t ∈ E, HasDerivAt f (D t) t) {I : Set ℝ} (hi : ∀ᵐ b, b ∈ I → Twice E f b) :
    2 * volume I ≤ ∫⁻ t in E, ENNReal.ofReal |D t| := by
  obtain ⟨A,B,_,_,eq,h₂⟩ := h.area he hf hd
  rw [eq, two_mul]
  exact add_le_add (measure_mono_ae (hi.mono fun b hb hb' => (h₂ b (hb hb')).1))
    (measure_mono_ae (hi.mono fun b hb hb' => (h₂ b (hb hb')).2))

end TruthMines.Results.TwoPoint
