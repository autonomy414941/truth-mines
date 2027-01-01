module

public import TruthMines.Results.RationalTwists.Limit

/-!
# Positivity

A small fixed fraction of the window already provides enough
primitive inputs. Discarding the square tail leaves many candidates.
A bounded list of matrices controls the multiplicity on all fibres
that contain a good candidate.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

private lemma small_box (F : ℤ[X]) (hn : 1 ≤ n) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℝ, 1 ≤ X → ∀ p : Point, prim p → ht p ≤ X/A →
      ∀ y : ℕ, 0 < y → |(form F n p : ℝ)| ≤ X^n*(y:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := form_upper F n
  let A := C+1
  have ha : 1 ≤ A := by unfold A; linarith
  have hp := zero_lt_one.trans_le ha
  have hc : C ≤ A^n :=
    (show C ≤ A^1 by rw [pow_one]; unfold A; linarith).trans (pow_le_pow_right₀ ha hn)
  refine ⟨A,ha,?_⟩
  intro X hx p h₀ hh y hy
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast hy
  have ht' := zero_lt_one.trans_le (ht_one h₀)
  calc
    _ ≤ C*ht p^n := h p ht'
    _ ≤ A^n * (X/A)^n := by gcongr
    _ = X^n := by rw [← mul_pow,mul_div_cancel₀ _ hp.ne']
    _ ≤ _ := le_mul_of_one_le_right (pow_nonneg (by linarith) _) (one_le_pow₀ hy')

private theorem many_candidates (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) :
    ∃ (T : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ X : ℝ in atTop,
      2*δ*X^2 ≤ (#(candidates f n T 1 X) : ℝ) := by
  obtain ⟨A,hA,h⟩ := small_box F (show 1 ≤ n by omega)
  have ha := zero_lt_one.trans_le hA
  let δ := 1/(32*A^2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨T,_,ht'⟩ := large_squares f hf hn hu h6 hd
  obtain ⟨K,_,hk⟩ := exceptions f
  refine ⟨T,δ,hd,?_⟩
  filter_upwards [ht',eventually_constant K hd,eventually_ge_atTop (16*A),
    eventually_ge_atTop (1:ℝ)] with X hx hK hh hX
  have h₀ : 16 ≤ X/A := (le_div_iff₀ ha).mpr hh
  have h₁ := primitive_count h₀
  have h₂ : (#((quadrant (X/A)).filter prim) : ℝ) ≤ #(candidates f n T 1 X) + (δ*X^2 + K) := by
    apply compare_count (hx.or hk)
    intro p hp hp'
    obtain ⟨hp,hr⟩ := mem_filter.mp hp
    obtain ⟨_,_,hh'⟩ := (mem_quadrant (by linarith : 0 ≤ X/A)).mp hp
    by_cases hm : marked f p = 0
    · exact Or.inr ⟨hr,hm⟩
    have hg : regular f p := ⟨hr,hm⟩
    have hne := Int.natAbs_ne_zero.mpr (nonzero_form f hn hu hg)
    let y := extraction (form F n p).natAbs
    have hy : 0 < y ∧ TruthMines.Core.NumberTheory.PowerFree.Exact 2 y (form F n p).natAbs := extraction_spec hne
    have hb := h X hX p hr hh' y hy.1
    have hl : ht p ≤ 1*X := by
      rw [one_mul]
      exact hh'.trans (div_le_self (by linarith) hA)
    have ht : T ≤ y := le_of_not_ge (fun hle => hp' (mem_candidates.mpr
      ⟨y,mem_Icc.mpr ⟨hy.1,hle⟩,hg,hl,hy.2,hb⟩))
    exact Or.inl ⟨hg,y,⟨hy.1,hy.2.2.1,hb⟩,by exact_mod_cast ht⟩
  rw [show (X/A)^2/8 = 4*δ*X^2 by unfold δ; ring] at h₁
  linarith

include f in
theorem many_twists (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) (he : Even n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c*X^2 ≤ (#(twists F (X^n)) : ℝ) := by
  obtain ⟨T,δ,hd,h⟩ := many_candidates f hf hn hu h6
  obtain ⟨S,hS⟩ := scaled_moves f hn hu h6 T (le_refl 1) hd
  refine ⟨δ/(#S+1:ℝ),by positivity,?_⟩
  filter_upwards [h,hS] with X hx hs
  have h₀ := multiplicity f hs
  apply le_trans _ (Nat.cast_le.mpr (card_le_card (truncated_subset hn he (f := f) (T := T) (L := 1))))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end RationalTwists
