module

public import TruthMines.Results.WilsonSlabOverlap.Joint

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set
variable {Ω ι κ : Type} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
  {μ : Measure Ω} [IsFiniteMeasure μ] {R S : ι → ι → Prop}
  {A B : ι → Set Ω} {q : ℝ}

/-- Every occurrence requires two separated occurrences at the previous
level, with a fixed finite set of possible witnesses. -/
theorem Joint.branch (h : Joint μ R B q) (hir : ∀ i, ¬R i i)
    (child : ι → κ → Bool → ι)
    (siblings : ∀ i k s t, s ≠ t → R (child i k s) (child i k t))
    (cousins : ∀ i j, S i j → ∀ k l s t, R (child i k s) (child j l t))
    (step : ∀ i x, x ∈ A i → ∃ k, ∀ t, x ∈ B (child i k t)) :
    Joint μ S A (Fintype.card κ * q^2) := by
  classical
  let E (i : ι) (k : κ) := ⋂ t, B (child i k t)
  refine Joint.sub (B:=fun i => ⋃ k, E i k) ?_ ?_
  · intro s hs
    refine selection s E fun f => ?_
    let u := s ×ˢ (Finset.univ : Finset Bool)
    let g (v : ι × Bool) := child v.1 (f v.1) v.2
    have hR : (u : Set (ι × Bool)).Pairwise (fun a b => R (g a) (g b)) := by
      rintro ⟨i,b⟩ hi ⟨j,c⟩ hj hne
      by_cases hij : i = j
      · subst j
        exact siblings i _ b c (fun he => hne (by rw [he]))
      · exact cousins i j (hs (Finset.mem_product.mp hi).1
          (Finset.mem_product.mp hj).1 hij) _ _ b c
    have hinj : InjOn g u := by
      intro a ha b hb he
      by_contra hn
      have hr : R (g a) (g b) := hR ha hb hn
      rw [he] at hr
      exact hir _ hr
    have hpair : (↑(u.image g) : Set ι).Pairwise R := by
      intro a ha b hb hab
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      exact hR hx hy (mt (congrArg g) hab)
    have hu := h _ hpair
    rw [Finset.card_image_of_injOn hinj,show u.card = 2*s.card by
      simp [u,Nat.mul_comm],pow_mul] at hu
    refine (measureReal_mono ?_).trans hu
    intro x hx
    refine mem_iInter₂.mpr fun i hi => ?_
    obtain ⟨⟨j,b⟩,hj,rfl⟩ := Finset.mem_image.mp hi
    exact mem_iInter.mp (mem_iInter₂.mp hx j (Finset.mem_product.mp hj).1) b
  · intro i x hx
    obtain ⟨k,hk⟩ := step i x hx
    exact mem_iUnion.mpr ⟨k,mem_iInter.mpr hk⟩

omit [IsFiniteMeasure μ] in
theorem Joint.one (h : Joint μ R B q) (i : ι) : μ.real (B i) ≤ q := by
  classical
  simpa using h {i} (by simp)

end TruthMines.Results.WilsonSlabOverlap
