module

public import TruthMines.Results.RationalTwists.Medium
public import TruthMines.Results.RationalTwists.Extremes

/-!
# Transition from global to local bounds

Beyond height X^(9/8) or square factor X^(3/8) the global estimates
suffice, at a cost O(X^(31/16)). Inside these cutoffs, the lattice
estimate applies since y² H² ≤ X³.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

private lemma within {X y H : ℝ} (hx : 1 ≤ X) (hy : 0 ≤ y) (hh : 0 ≤ H)
    (hy' : y ≤ X^(3/8:ℝ)) (hh' : H ≤ X^(9/8:ℝ)) :
    y^2 ≤ X ∧ y^2*H^2 ≤ X^3 := by
  have hp := zero_lt_one.trans_le hx
  have h₁ := pow_le_pow_left₀ hy hy' 2
  have h₂ := pow_le_pow_left₀ hh hh' 2
  rw [← rpow_mul_natCast hp.le] at h₁ h₂
  constructor
  · apply h₁.trans
    conv_rhs => rw [← rpow_one X]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  apply (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans_eq
  rw [← rpow_add hp]
  norm_num

def outside (n : ℕ) (X : ℝ) (p : Point) :=
  regular f p ∧ ∃ y : ℕ, limited F n X p y ∧ ¬medium F n X (p,y)

theorem outside_count (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → Bound (outside f n X) (C * X^(31/16:ℝ)) := by
  obtain ⟨A,hA,h⟩ := far_heights f hn hu h6 (show (0:ℝ) < 1/18 by norm_num) (by norm_num)
  obtain ⟨B,hB,k⟩ := big_factors f hn hu (show (0:ℝ) < 1/18 by norm_num)
  refine ⟨A+B,by positivity,?_⟩
  intro X hX
  let L := X^(9/8:ℝ)
  let Y := X^(3/8:ℝ)
  have hp := zero_lt_one.trans_le hX
  have hl : X ≤ L := (rpow_one X).symm.le.trans (rpow_le_rpow_of_exponent_le hX (by norm_num))
  have hl' := hp.trans_le hl
  have hy : 0 < Y := by unfold Y; positivity
  have h₁ : Bound (fun p => regular f p ∧ L ≤ ht p ∧ ∃ y : ℕ, limited F n X p y)
      (A * X^3 * L^(-1+(1/18:ℝ))) := h X L hX hl
  have h₂ : Bound (fun p => regular f p ∧ ht p ≤ 2*L ∧ ∃ y : ℕ, Y ≤ y ∧
      y^2 ∣ (form F n p).natAbs) (B * L^(2+(1/18:ℝ))/Y) := k L Y (hX.trans hl) hy
  refine ((h₁.or h₂).weaken ?_).mono ?_
  · unfold L Y
    rw [add_mul,← rpow_mul hp.le,← rpow_mul hp.le,mul_assoc,← rpow_natCast X 3,← rpow_add hp,
      mul_div_assoc,← rpow_sub hp]
    norm_num
  rintro p ⟨hr,y,hb,h'⟩
  rcases le_total L (ht p) with ht'|ht'
  · exact Or.inl ⟨hr,ht',y,hb⟩
  have hle : Y ≤ (y : ℝ) := le_of_not_ge (fun h₀ =>
    h' ⟨hr.1,hb,within hX (Nat.cast_nonneg _) (ht_nonneg _) h₀ ht'⟩)
  exact Or.inr ⟨hr,by linarith,y,hle,hb.2.1⟩

theorem outside_small (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Bound (outside f n X) (ε*X^2) := by
  obtain ⟨C,_,h⟩ := outside_count f hn hu h6
  have ht := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/16 by norm_num)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds he)] with X hX hx
  apply (h X hX).weaken
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hx) (sq_nonneg X))
  rw [mul_assoc,← rpow_two,← rpow_add (zero_lt_one.trans_le hX)]
  norm_num

def largeSquare (n : ℕ) (X T : ℝ) (p : Point) :=
  regular f p ∧ ∃ y : ℕ, limited F n X p y ∧ T ≤ y

theorem large_squares (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ᶠ X : ℝ in atTop, Bound (largeSquare f n X T) (ε*X^2) := by
  obtain ⟨C,hC,h⟩ := medium_tail f hf hn hu h6
  have ht := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at ht
  obtain ⟨T,hT,ht'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually (gt_mem_nhds (half_pos he)))).exists
  refine ⟨T,hT,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),outside_small f hn hu h6 (half_pos he)] with X hX hx
  have h₀ := h X T hX (by exact_mod_cast hT)
  refine ((hx.or h₀).weaken ?_).mono ?_
  · have hh : C * (T : ℝ)^(-(1/4:ℝ)) < ε/2 := ht'
    linarith [mul_le_mul_of_nonneg_right hh.le (sq_nonneg X)]
  rintro p ⟨hr,y,hy,hy'⟩
  by_cases hm : medium F n X (p,y)
  · exact Or.inr ⟨y,hm,hy'⟩
  exact Or.inl ⟨hr,y,hy,hm⟩

end RationalTwists
