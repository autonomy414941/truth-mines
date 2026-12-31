module

public import TruthMines.Results.RationalTwists.Outliers

/-!
# Tightness for the height and extraction factor

For every tolerance we may restrict to a box of height L X
and square factors y ≤ T. The loss is measured in parameters,
so the estimate remains valid when taking distinct twists.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

private lemma long_boxes (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) {T ε : ℝ} (hT : 1 ≤ T) (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ X : ℝ, 1 ≤ X →
      Bound (fun p => L*X ≤ ht p ∧ ∃ y : ℕ, medium F n X (p,y) ∧ (y : ℝ) ≤ T) (ε*X^2) := by
  obtain ⟨C,hC,h⟩ := sublevel_tail hf hn hu h6
  let L := max T (C*T^3/ε)
  have hl : T ≤ L := le_max_left ..
  have hp := zero_lt_one.trans_le hT
  have hl' := hp.trans_le hl
  refine ⟨L,hT.trans hl,?_⟩
  intro X hx
  have hx' := zero_lt_one.trans_le hx
  have h₀ := h 1 0 (X*T) (L*X) one_pos (one_le_mul_of_one_le_of_one_le hx hT)
    (by rw [mul_comm X T]; gcongr)
  refine (h₀.weaken ?_).mono ?_
  · have hh : C*T^3 ≤ L*ε := (div_le_iff₀ he).mp (le_max_right ..)
    rw [Nat.cast_one,one_pow,div_one,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ X^3 by positivity)]
  rintro p ⟨hh,y,⟨_,⟨hy,_,hb⟩,_,hsize⟩,hy'⟩
  have hy₀ : (1:ℝ) ≤ y := by exact_mod_cast hy
  refine ⟨⟨⟨by simp [Int.ModEq],by simp [Int.ModEq]⟩,hb.trans ?_,?_⟩,hh⟩
  · have h' : (y : ℝ)^2 ≤ T^n := (pow_le_pow_left₀ (Nat.cast_nonneg _) hy' _).trans
      (pow_le_pow_right₀ hT (by omega))
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ X^n)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [Nat.cast_one,one_mul]
  exact ((le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hy₀)).trans hsize).trans
    (pow_le_pow_left₀ hx'.le (le_mul_of_one_le_right hx'.le hT) _)

def discarded (n T : ℕ) (L X : ℝ) (p : Point) :=
  regular f p ∧ ∃ y : ℕ, limited F n X p y ∧ (T < y ∨ L*X < ht p)

theorem tight (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ (T : ℕ) (L : ℝ), 1 ≤ T ∧ 1 ≤ L ∧
      ∀ᶠ X : ℝ in atTop, Bound (discarded f n T L X) (ε*X^2) := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨T,hT,ht⟩ := large_squares f hf hn hu h6 he'
  obtain ⟨L,hL,hl⟩ := long_boxes hf hn hu h6 (show (1:ℝ) ≤ T by exact_mod_cast hT) he'
  refine ⟨T,L,hT,hL,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),ht,outside_small f hn hu h6 he'] with X hx h h'
  refine ((h.or (h'.or (hl X hx))).weaken (by ring_nf; exact le_rfl)).mono ?_
  rintro p ⟨hr,y,hb,h₀⟩
  rcases le_or_gt y T with hy|hy
  · apply Or.inr
    by_cases hm : medium F n X (p,y)
    · exact Or.inr ⟨(h₀.resolve_left hy.not_gt).le,y,hm,by exact_mod_cast hy⟩
    exact Or.inl ⟨hr,y,hb,hm⟩
  exact Or.inl ⟨hr,y,hb,by exact_mod_cast hy.le⟩

def largeDivisor (n T : ℕ) (H : ℝ) (p : Point) :=
  regular f p ∧ ht p ≤ H ∧ ∃ y : ℕ, T ≤ y ∧ y^2 ∣ (form F n p).natAbs

theorem divisor_tail (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) {L ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ᶠ X : ℝ in atTop, Bound (largeDivisor f n T (L*X)) (ε*X^2) := by
  obtain ⟨T,hT,h⟩ := large_squares f hf hn hu h6 he
  obtain ⟨C,hC,k⟩ := form_upper F n
  obtain ⟨A,hA⟩ := exists_nat_gt (C*L^n)
  refine ⟨max T A,hT.trans (le_max_left ..),?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X hx hx'
  refine hx.mono ?_
  rintro p ⟨hr,hh,y,hy,hd⟩
  obtain ⟨hy,h'⟩ := max_le_iff.mp hy
  have hp : (1 : ℝ) ≤ y := by exact_mod_cast hT.trans hy
  have hsize : C*L^n ≤ (y : ℝ)^2 :=
    (hA.le.trans (Nat.cast_le.mpr h')).trans (by nlinarith)
  refine ⟨hr,y,⟨hT.trans hy,hd,(k p (zero_lt_one.trans_le (ht_one hr.1))).trans ?_⟩,
    by exact_mod_cast hy⟩
  calc
    _ ≤ C*(L*X)^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_nonneg _) hh _) hC.le
    _ = X^n*(C*L^n) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize (pow_nonneg (by linarith) _)

end RationalTwists
