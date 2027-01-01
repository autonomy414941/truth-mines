module

public import TruthMines.Results.RationalTwists.Distinct
public import TruthMines.Results.RationalTwists.Rational

/-!
# Removing the height and extraction cutoffs

Each omitted label has a representative in one of the tails or among
the finite exceptions of the cover. This argument uses no uniform
bound on the number of rational points on a twist.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {n T : ℕ} {X L : ℝ} {S : Finset Move}

include f in
theorem twist_density (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) (he : Even n) : HasDensity (fun X => #(twists F (X^n))) := by
  apply HasDensity.approx
  intro ε hε
  obtain ⟨T,L,_,hl,h⟩ := tight f hf hn hu h6 (half_pos hε)
  obtain ⟨K,_,hk⟩ := exceptions f
  refine ⟨_,truncated_density f hf hn hu h6 T hl,?_⟩
  filter_upwards [h,eventually_constant K (half_pos hε)] with X hx hX
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card (truncated_subset hn he))))]
  have hh : (#(twists F (X^n)) : ℝ) ≤ #(truncated f n T L X) + (ε/2*X^2+K) := by
    apply compare_count ((hx.or hk).map (label F n))
    intro d hd hd'
    obtain ⟨hf',hb,p,y,hp,hy,h₀⟩ := (represented hn he).mp hd
    refine ⟨p,?_,label_eq hy hf' h₀⟩
    by_cases hm : marked f p = 0
    · exact Or.inr ⟨hp,hm⟩
    have hr : regular f p := ⟨hp,hm⟩
    have hl' : limited F n X p y :=
      ⟨hy,((TruthMines.Core.NumberTheory.PowerFree.exact_signed hy).mpr ⟨_,hf',h₀⟩).2.1,(size_iff hy h₀).mpr hb⟩
    refine Or.inl ⟨hr,y,hl',?_⟩
    by_contra! h'
    exact hd' (mem_truncated.mpr ⟨hf',hb,p,hr,h'.2,y,mem_Icc.mpr ⟨hy,h'.1⟩,h₀⟩)
  linarith

private lemma images (S : Finset Move) (p : Point) :
    Bound (fun q => ∃ M ∈ S, sends M p q) #S := by
  have h (M : Move) (_ : M ∈ S) : Bound (sends M p) 1 := by
    intro s hs
    exact_mod_cast (card_le_one.mpr (fun _ hx _ hy => sends_unique (hs _ hx) (hs _ hy)))
  simpa only [mul_one] using Bound.uniform h

/-- A fibre containing one point outside the exceptional set is bounded
by the number of matrices, by applying the matrices to that point. -/
theorem multiplicity {B : ℝ} (h : Bound (missing f n T S (L*X)) B) :
    (#(candidates f n T L X) : ℝ) ≤ B + #(truncated f n T L X) * (#S+1 : ℝ) := by
  let R (d : ℤ) (p : Point) := p ∈ candidates f n T L X ∧
    label F n p = d ∧ ¬missing f n T S (L*X) p
  have hfib (d : ℤ) (_ : d ∈ truncated f n T L X) : Bound (R d) (#S+1) := by
    intro s hs
    rcases s.eq_empty_or_nonempty with h₀|⟨p,hp⟩
    · rw [h₀,card_empty,Nat.cast_zero]; positivity
    obtain ⟨hp,hp',h₀⟩ := hs p hp
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply images S p
    intro q hq
    obtain ⟨hq,hq',_⟩ := hs q hq
    obtain ⟨y,hy,v,hv,hr⟩ := candidate_repeat hp hq (hp'.trans hq'.symm)
    obtain ⟨h₁,h₂,_⟩ := candidate_info hp
    obtain ⟨h₃,h₄,_⟩ := candidate_info hq
    by_contra! hk
    exact h₀ ⟨y,hy,v,hv,h₁,h₂,q,h₃,h₄,hr,hk⟩
  apply h.or (Bound.uniform hfib)
  intro p hp
  exact or_iff_not_imp_left.mpr fun he =>
    ⟨_,mem_image_of_mem _ hp,hp,rfl,he⟩

end RationalTwists
