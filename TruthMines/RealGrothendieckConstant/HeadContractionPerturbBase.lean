import TruthMines.RealGrothendieckConstant.HeadContractionHeadroom

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  uePackedRows36 uoPackedRows36 vePackedRows36 voPackedRows36

/-! ## Section C: Truncated `ℓ¹` Perturbation Calculus and `SF = 2^54` Mini-Band Error Bound -/

/-- Truncated `ℓ¹` norm on degrees `0, …, K - 1`. -/
def seqTruncNorm (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, |f k|

/-- Cauchy convolution of two real sequences. -/
def realCauchySeq (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (k + 1), f d * g (k - d)

/-- Monomial shift `u^s * f(u)` on real sequences. -/
def realShiftSeq (s : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if s ≤ k then f (k - s) else 0

lemma seqTruncNorm_nonneg (K : ℕ) (f : ℕ → ℝ) : 0 ≤ seqTruncNorm K f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma seqTruncNorm_mono {K' K : ℕ} (hle : K' ≤ K) (f : ℕ → ℝ) :
    seqTruncNorm K' f ≤ seqTruncNorm K f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) (fun _ _ _ => abs_nonneg _)

lemma seqTruncNorm_add_le (K : ℕ) (f g : ℕ → ℝ) :
    seqTruncNorm K (fun k => f k + g k) ≤ seqTruncNorm K f + seqTruncNorm K g := by
  unfold seqTruncNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => abs_add_le _ _

lemma seqTruncNorm_sub_le (K : ℕ) (f g : ℕ → ℝ) :
    seqTruncNorm K (fun k => f k - g k) ≤ seqTruncNorm K f + seqTruncNorm K g := by
  unfold seqTruncNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => abs_sub _ _

lemma seqTruncNorm_tri (K : ℕ) (f g h : ℕ → ℝ) :
    seqTruncNorm K (fun k => f k - h k) ≤
      seqTruncNorm K (fun k => f k - g k) + seqTruncNorm K (fun k => g k - h k) := by
  unfold seqTruncNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => abs_sub_le (f k) (g k) (h k)

lemma seqTruncNorm_const_mul (K : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    seqTruncNorm K (fun k => c * f k) = |c| * seqTruncNorm K f := by
  unfold seqTruncNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => abs_mul c (f k)

lemma seqTruncNorm_finset_sum_le {ι : Type*} (S : Finset ι) (K : ℕ) (F : ι → ℕ → ℝ) :
    seqTruncNorm K (fun k => ∑ i ∈ S, F i k) ≤ ∑ i ∈ S, seqTruncNorm K (F i) := by
  unfold seqTruncNorm
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _

lemma seqTruncNorm_realShiftSeq_eq {N a : ℕ} (ha : a ≤ N) (f : ℕ → ℝ) :
    seqTruncNorm N (realShiftSeq a f) = seqTruncNorm (N - a) f := by
  unfold seqTruncNorm
  have hsplit : Finset.range N = Finset.range a ∪ Finset.Ico a N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
  have hlow : ∑ k ∈ Finset.range a, |realShiftSeq a f k| = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    unfold realShiftSeq
    have : ¬ (a ≤ k) := not_le.mpr (Finset.mem_range.mp hk)
    simp [this]
  rw [hlow, zero_add]
  refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega_safe
  · intro kA hA kB hB heq; rw [Finset.mem_Ico] at hA hB; omega_safe
  · intro m hm; rw [Finset.mem_range] at hm
    refine ⟨a + m, ?_, by omega_safe⟩
    rw [Finset.mem_Ico]; omega_safe
  · intro k hk
    unfold realShiftSeq
    simp [(Finset.mem_Ico.mp hk).1]

lemma seqTruncNorm_realShiftSeq_one_le (K : ℕ) (f : ℕ → ℝ) :
    seqTruncNorm K (realShiftSeq 1 f) ≤ seqTruncNorm K f := by
  rcases K with _ | K'
  · simp [seqTruncNorm]
  · rw [seqTruncNorm_realShiftSeq_eq (N := K' + 1) (a := 1) (by omega_safe)]
    exact seqTruncNorm_mono (by omega_safe) f

lemma realCauchySeq_eq_filter_product (K : ℕ) (f g : ℕ → ℝ) {k : ℕ} (hk : k < K) :
    (∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
      f ij.1 * g ij.2) = realCauchySeq f g k := by
  unfold realCauchySeq
  refine Finset.sum_bij (fun ij _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij
    have heq := (Finset.mem_filter.mp hij).2
    rw [Finset.mem_range]; omega_safe
  · intro ijA hA ijB hB hfst
    have eA := (Finset.mem_filter.mp hA).2
    have eB := (Finset.mem_filter.mp hB).2
    ext
    · exact hfst
    · omega_safe
  · intro d hd
    rw [Finset.mem_range] at hd
    refine ⟨(d, k - d), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega_safe
  · intro ij hij
    have heq := (Finset.mem_filter.mp hij).2
    have h2 : ij.2 = k - ij.1 := by omega_safe
    rw [h2]

lemma seqTruncNorm_realCauchySeq_le (K : ℕ) (f g : ℕ → ℝ) :
    seqTruncNorm K (realCauchySeq f g) ≤ seqTruncNorm K f * seqTruncNorm K g := by
  unfold seqTruncNorm
  have hpt : ∀ k ∈ Finset.range K,
      |realCauchySeq f g k| ≤
        ∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
          |f ij.1| * |g ij.2| := by
    intro k hk
    rw [← realCauchySeq_eq_filter_product K f g (Finset.mem_range.mp hk)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun ij _ => abs_mul _ _
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K))
      (fun k => (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k)) := by
    intro kA _ kB _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ij hA hB
    have eA := (Finset.mem_filter.mp hA).2
    have eB := (Finset.mem_filter.mp hB).2
    omega_safe
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  intro ij hij
  rw [Finset.mem_biUnion] at hij
  rcases hij with ⟨_, _, hmem⟩
  exact (Finset.mem_filter.mp hmem).1

lemma seqTruncNorm_realCauchySeq_sub_le (K : ℕ) (f f' g g' : ℕ → ℝ) :
    seqTruncNorm K (fun k => realCauchySeq f g k - realCauchySeq f' g' k) ≤
      seqTruncNorm K (fun k => f k - f' k) * seqTruncNorm K g +
        seqTruncNorm K f' * seqTruncNorm K (fun k => g k - g' k) := by
  have hid : ∀ k, realCauchySeq f g k - realCauchySeq f' g' k =
      realCauchySeq (fun i => f i - f' i) g k +
        realCauchySeq f' (fun j => g j - g' j) k := by
    intro k
    unfold realCauchySeq
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by dsimp only; ring
  simp_rw [hid]
  exact (seqTruncNorm_add_le K _ _).trans
    (add_le_add (seqTruncNorm_realCauchySeq_le K _ _) (seqTruncNorm_realCauchySeq_le K _ _))

lemma poly_mul_coeff_eq_realCauchySeq (P Q : Polynomial ℝ) (k : ℕ) :
    (P * Q).coeff k = realCauchySeq (fun i => P.coeff i) (fun j => Q.coeff j) k := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j)]
  rfl

lemma cast_cauchySeq_div (f g : ℕ → ℤ) (SA SB : ℝ) (k : ℕ) :
    ((cauchySeq f g k : ℤ) : ℝ) / (SA * SB) =
      realCauchySeq (fun i => (f i : ℝ) / SA) (fun j => (g j : ℝ) / SB) k := by
  unfold cauchySeq realCauchySeq
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Int.cast_mul]; ring

lemma cast_shiftSeq_div (s : ℕ) (f : ℕ → ℤ) (S : ℝ) (k : ℕ) :
    ((shiftSeq s f k : ℤ) : ℝ) / S = realShiftSeq s (fun i => (f i : ℝ) / S) k := by
  unfold shiftSeq realShiftSeq
  split_ifs
  · rfl
  · simp

lemma abs_intShrFloor_div_sub_le (sh : ℕ) (c : ℤ) (S : ℝ) (hS : 0 < S) :
    |((intShrFloor sh c : ℤ) : ℝ) / S - (c : ℝ) / (((2 ^ sh : ℕ) : ℝ) * S)| ≤ 1 / S := by
  obtain ⟨hlo, hhi⟩ := intShrFloor_bounds sh c
  have hlo_r : (0 : ℝ) ≤ (c : ℝ) - ((2 ^ sh : ℕ) : ℝ) * (intShrFloor sh c : ℝ) := by
    exact_mod_cast hlo
  have hhi_r : (c : ℝ) - ((2 ^ sh : ℕ) : ℝ) * (intShrFloor sh c : ℝ) ≤ ((2 ^ sh : ℕ) : ℝ) := by
    exact_mod_cast (le_of_lt hhi)
  have h2_pos : (0 : ℝ) < ((2 ^ sh : ℕ) : ℝ) := by positivity
  have heq : ((intShrFloor sh c : ℤ) : ℝ) / S - (c : ℝ) / (((2 ^ sh : ℕ) : ℝ) * S) =
      -(((c : ℝ) - ((2 ^ sh : ℕ) : ℝ) * (intShrFloor sh c : ℝ)) / (((2 ^ sh : ℕ) : ℝ) * S)) := by
    field_simp
    ring
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg hlo_r (mul_pos h2_pos hS).le)]
  rw [div_le_div_iff₀ (mul_pos h2_pos hS) hS]
  nlinarith

lemma seqTruncNorm_intShrFloor_div_sub_le (K sh : ℕ) (f : ℕ → ℤ) (S : ℝ) (hS : 0 < S) :
    seqTruncNorm K (fun k => ((intShrFloor sh (f k) : ℤ) : ℝ) / S -
      (f k : ℝ) / (((2 ^ sh : ℕ) : ℝ) * S)) ≤ (K : ℝ) / S := by
  unfold seqTruncNorm
  have h1 : (K : ℝ) / S = ∑ _k ∈ Finset.range K, (1 / S) := by
    simp [div_eq_mul_inv]
  rw [h1]
  exact Finset.sum_le_sum fun k _ => abs_intShrFloor_div_sub_le sh (f k) S hS

/-! ### Steps 1–4: Hadamard, Quartic, and Row-Vector Truncated `ℓ¹` Error Bounds -/

lemma hadPoly_sum_truncNorm_le_one {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    seqTruncNorm 1472 (fun k => (hadEvenPoly nA nB).coeff k) +
      seqTruncNorm 1472 (fun k => (hadOddPoly nA nB).coeff k) ≤ 1 := by
  have hmul := sum_abs_innerInt_mul_le hA hB
  have hcoeffE : ∀ k < 1472, (hadEvenPoly nA nB).coeff k =
      ((innerEvenInt nA k * innerEvenInt nB k : ℤ) : ℝ) / (2 : ℝ) ^ 64 := by
    intro k hk
    unfold hadEvenPoly innerQuantEven innerEvenInt
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, Int.cast_mul]; ring
    · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  have hcoeffO : ∀ k < 1472, (hadOddPoly nA nB).coeff k =
      ((innerOddInt nA k * innerOddInt nB k : ℤ) : ℝ) / (2 : ℝ) ^ 64 := by
    intro k hk
    unfold hadOddPoly innerQuantOdd innerOddInt
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, Int.cast_mul]; ring
    · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  unfold seqTruncNorm
  rw [← Finset.sum_add_distrib]
  have hsum_eq :
      (∑ k ∈ Finset.range 1472, (|(hadEvenPoly nA nB).coeff k| + |(hadOddPoly nA nB).coeff k|)) =
      ((∑ k ∈ Finset.range 1472,
        (|innerEvenInt nA k * innerEvenInt nB k| + |innerOddInt nA k * innerOddInt nB k|) : ℤ) : ℝ) /
        (2 : ℝ) ^ 64 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt := Finset.mem_range.mp hk
    rw [hcoeffE k hk_lt, hcoeffO k hk_lt, abs_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64),
        Int.cast_add, Int.cast_abs, Int.cast_abs, add_div]
  rw [hsum_eq, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)]
  have hcast :
      ((∑ k ∈ Finset.range 1472,
        (|innerEvenInt nA k * innerEvenInt nB k| + |innerOddInt nA k * innerOddInt nB k|) : ℤ) : ℝ) ≤
      (((2 ^ 64 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hmul
  refine hcast.trans (le_of_eq ?_)
  norm_num

lemma hadIntSeq_err_and_norm {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    let SF : ℝ := (2 : ℝ) ^ 54
    seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) ≤
      1472 / SF ∧
    seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) ≤
      1472 / SF ∧
    seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF) ≤ 1 + 1472 / SF ∧
    seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF) ≤ 1 + 1472 / SF := by
  intro SF
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hsum1 := hadPoly_sum_truncNorm_le_one hA hB
  have hnnE := seqTruncNorm_nonneg 1472 (fun k => (hadEvenPoly nA nB).coeff k)
  have hnnO := seqTruncNorm_nonneg 1472 (fun k => (hadOddPoly nA nB).coeff k)
  have herrE :
      seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) ≤
        1472 / SF := by
    have heq : seqTruncNorm 1472
        (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) =
      seqTruncNorm 1472
        (fun k => ((intShrFloor 10 (innerEvenInt nA k * innerEvenInt nB k) : ℤ) : ℝ) / SF -
          ((innerEvenInt nA k * innerEvenInt nB k : ℤ) : ℝ) / (((2 ^ 10 : ℕ) : ℝ) * SF)) := by
      unfold seqTruncNorm
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt := Finset.mem_range.mp hk
      unfold hadEvenIntSeq hadEvenPoly innerQuantEven innerEvenInt
      simp only [hk_lt, ↓reduceIte, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, Int.cast_mul]
        congr 1
        have h64 : ((2 ^ 10 : ℕ) : ℝ) * SF = (2 : ℝ) ^ 64 := by dsimp only [SF]; norm_num
        rw [h64]; ring
      · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hm; exact absurd hk hm
    rw [heq]
    exact seqTruncNorm_intShrFloor_div_sub_le 1472 10 _ SF hSF
  have herrO :
      seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) ≤
        1472 / SF := by
    have heq : seqTruncNorm 1472
        (fun k => (hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) =
      seqTruncNorm 1472
        (fun k => ((intShrFloor 10 (innerOddInt nA k * innerOddInt nB k) : ℤ) : ℝ) / SF -
          ((innerOddInt nA k * innerOddInt nB k : ℤ) : ℝ) / (((2 ^ 10 : ℕ) : ℝ) * SF)) := by
      unfold seqTruncNorm
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt := Finset.mem_range.mp hk
      unfold hadOddIntSeq hadOddPoly innerQuantOdd innerOddInt
      simp only [hk_lt, ↓reduceIte, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, Int.cast_mul]
        congr 1
        have h64 : ((2 ^ 10 : ℕ) : ℝ) * SF = (2 : ℝ) ^ 64 := by dsimp only [SF]; norm_num
        rw [h64]; ring
      · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hm; exact absurd hk hm
    rw [heq]
    exact seqTruncNorm_intShrFloor_div_sub_le 1472 10 _ SF hSF
  have hnormE : seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF) ≤ 1 + 1472 / SF := by
    have htri : seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF) ≤
        seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) +
          seqTruncNorm 1472 (fun k => (hadEvenPoly nA nB).coeff k) := by
      have hid : ∀ k, (hadEvenIntSeq nA nB k : ℝ) / SF =
          ((hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) +
            (hadEvenPoly nA nB).coeff k := fun _ => by ring
      conv_lhs => arg 2; ext idx; rw [hid]
      exact seqTruncNorm_add_le 1472 _ _
    linarith
  have hnormO : seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF) ≤ 1 + 1472 / SF := by
    have htri : seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF) ≤
        seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) +
          seqTruncNorm 1472 (fun k => (hadOddPoly nA nB).coeff k) := by
      have hid : ∀ k, (hadOddIntSeq nA nB k : ℝ) / SF =
          ((hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) +
            (hadOddPoly nA nB).coeff k := fun _ => by ring
      conv_lhs => arg 2; ext idx; rw [hid]
      exact seqTruncNorm_add_le 1472 _ _
    linarith
  exact ⟨herrE, herrO, hnormE, hnormO⟩

lemma quarticExact_truncNorm_le_two {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    seqTruncNorm 1472 (fun k => (quarticEvenPoly nA nB).coeff k) ≤ 2 ∧
    seqTruncNorm 1472 (fun k => (quarticOddPoly nA nB).coeff k) ≤ 2 := by
  set A := hadEvenPoly nA nB
  set D := hadOddPoly nA nB
  set s := seqTruncNorm 1472 (fun k => A.coeff k)
  set t := seqTruncNorm 1472 (fun k => D.coeff k)
  have hs_nn : 0 ≤ s := seqTruncNorm_nonneg 1472 _
  have ht_nn : 0 ≤ t := seqTruncNorm_nonneg 1472 _
  have hst : s + t ≤ 1 := hadPoly_sum_truncNorm_le_one hA hB
  have hA2 : seqTruncNorm 1472 (fun k => (A ^ 2).coeff k) ≤ s ^ 2 := by
    simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]
    exact seqTruncNorm_realCauchySeq_le 1472 _ _
  have hD2 : seqTruncNorm 1472 (fun k => (D ^ 2).coeff k) ≤ t ^ 2 := by
    simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]
    exact seqTruncNorm_realCauchySeq_le 1472 _ _
  have hAD : seqTruncNorm 1472 (fun k => (A * D).coeff k) ≤ s * t := by
    simp_rw [poly_mul_coeff_eq_realCauchySeq]
    exact seqTruncNorm_realCauchySeq_le 1472 _ _
  have hXD2 : seqTruncNorm 1472 (fun k => (Polynomial.X * D ^ 2).coeff k) ≤ t ^ 2 := by
    have hsh : (fun k => (Polynomial.X * D ^ 2).coeff k) =
        realShiftSeq 1 (fun k => (D ^ 2).coeff k) := by
      ext k; rw [← pow_one Polynomial.X, coeff_X_pow_mul_shift]; rfl
    rw [hsh]
    exact (seqTruncNorm_realShiftSeq_one_le 1472 _).trans hD2
  have hsumAD : seqTruncNorm 1472 (fun k => (A ^ 2 + Polynomial.X * D ^ 2).coeff k) ≤
      s ^ 2 + t ^ 2 := by
    simp_rw [Polynomial.coeff_add]
    exact (seqTruncNorm_add_le 1472 _ _).trans (add_le_add hA2 hXD2)
  constructor
  · unfold quarticEvenPoly
    simp_rw [Polynomial.coeff_C_mul]
    rw [seqTruncNorm_const_mul]
    have hc : |if nB = nA then (4 : ℝ) else 8| ≤ 8 := by split_ifs <;> norm_num
    have hprod : seqTruncNorm 1472 (fun k => (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k) ≤
        (s * t) * (s ^ 2 + t ^ 2) := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq (A * D) (A ^ 2 + Polynomial.X * D ^ 2)]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      exact mul_le_mul hAD hsumAD (seqTruncNorm_nonneg _ _) (mul_nonneg hs_nn ht_nn)
    have halg : 8 * ((s * t) * (s ^ 2 + t ^ 2)) ≤ 2 := by
      have h4st : 4 * (s * t) ≤ (s + t) ^ 2 := by nlinarith [sq_nonneg (s - t)]
      have hst2 : s ^ 2 + t ^ 2 ≤ (s + t) ^ 2 := by nlinarith
      have h1 : (s + t) ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hs_nn ht_nn, add_nonneg (sq_nonneg s) (sq_nonneg t)]
    nlinarith [seqTruncNorm_nonneg 1472 (fun k => (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k)]
  · unfold quarticOddPoly
    simp_rw [Polynomial.coeff_C_mul]
    rw [seqTruncNorm_const_mul]
    have hc : |if nB = nA then (1 : ℝ) else 2| ≤ 2 := by split_ifs <;> norm_num
    have hs2 : seqTruncNorm 1472 (fun k => ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k) ≤
        (s ^ 2 + t ^ 2) ^ 2 := by
      simp_rw [sq (A ^ 2 + Polynomial.X * D ^ 2), poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      rw [sq (s ^ 2 + t ^ 2)]
      exact mul_le_mul hsumAD hsumAD (seqTruncNorm_nonneg _ _) (add_nonneg (sq_nonneg s) (sq_nonneg t))
    have hp2 : seqTruncNorm 1472
        (fun k => (Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2).coeff k) ≤
        4 * (s ^ 2 * t ^ 2) := by
      have hrew : Polynomial.C (4 : ℝ) * Polynomial.X * A ^ 2 * D ^ 2 =
          Polynomial.C (4 : ℝ) * (A ^ 2 * (Polynomial.X * D ^ 2)) := by ring
      rw [hrew]
      simp_rw [Polynomial.coeff_C_mul, poly_mul_coeff_eq_realCauchySeq (A ^ 2) (Polynomial.X * D ^ 2)]
      rw [seqTruncNorm_const_mul, show |(4 : ℝ)| = 4 by norm_num]
      refine mul_le_mul_of_nonneg_left ((seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_) (by norm_num)
      exact mul_le_mul hA2 hXD2 (seqTruncNorm_nonneg _ _) (sq_nonneg s)
    have hcomb : seqTruncNorm 1472
        (fun k => (((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 +
          Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2)).coeff k) ≤
        (s ^ 2 + t ^ 2) ^ 2 + 4 * (s ^ 2 * t ^ 2) := by
      simp_rw [Polynomial.coeff_add]
      exact (seqTruncNorm_add_le 1472 _ _).trans (add_le_add hs2 hp2)
    have halg : 2 * ((s ^ 2 + t ^ 2) ^ 2 + 4 * (s ^ 2 * t ^ 2)) ≤ 2 := by
      have hid : (s ^ 2 + t ^ 2) ^ 2 + 4 * (s ^ 2 * t ^ 2) ≤ (s + t) ^ 4 := by
        have : (s + t) ^ 4 - ((s ^ 2 + t ^ 2) ^ 2 + 4 * (s ^ 2 * t ^ 2)) =
            4 * s * t * (s ^ 2 + t ^ 2) := by ring
        nlinarith [mul_nonneg hs_nn ht_nn, add_nonneg (sq_nonneg s) (sq_nonneg t)]
      have h4 : (s + t) ^ 4 ≤ 1 := by
        have h2 : (s + t) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (s + t)]
      linarith
    nlinarith [seqTruncNorm_nonneg 1472
      (fun k => (((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 +
        Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2)).coeff k)]

/-! ### Quartic, Row-Vector, Polynomial-Power, and Per-Mini-Band `ℓ¹` Error Bounds -/

lemma quarticIntSeq_err_le {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    let SF : ℝ := (2 : ℝ) ^ 54
    seqTruncNorm 1472
      (fun k => (quarticEvenIntSeq nA nB k : ℝ) / SF - (quarticEvenPoly nA nB).coeff k) ≤
      120000 / SF ∧
    seqTruncNorm 1472
      (fun k => (quarticOddIntSeq nA nB k : ℝ) / SF - (quarticOddPoly nA nB).coeff k) ≤
      120000 / SF := by
  intro SF
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hSFSF : ((2 ^ 54 : ℕ) : ℝ) * SF = SF * SF := by dsimp only [SF]; norm_num
  obtain ⟨herrA, herrD, hnormAq, hnormDq⟩ := hadIntSeq_err_and_norm hA hB
  have hsumAD_ex := hadPoly_sum_truncNorm_le_one hA hB
  set A := hadEvenPoly nA nB
  set D := hadOddPoly nA nB
  have hnormA : seqTruncNorm 1472 (fun k => A.coeff k) ≤ 1 := by
    have := seqTruncNorm_nonneg 1472 (fun k => D.coeff k); linarith
  have hnormD : seqTruncNorm 1472 (fun k => D.coeff k) ≤ 1 := by
    have := seqTruncNorm_nonneg 1472 (fun k => A.coeff k); linarith
  set aS := hadEvenIntSeq nA nB
  set dS := hadOddIntSeq nA nB
  set aSq := fun k => intShrFloor 54 (cauchySeq aS aS k)
  set dSq := fun k => intShrFloor 54 (cauchySeq dS dS k)
  set adPr := fun k => intShrFloor 54 (cauchySeq aS dS k)
  -- Quadratic error helper: `intShrFloor 54 (cauchySeq x y) / SF` vs `(X * Y).coeff`:
  have hquad : ∀ (x y : ℕ → ℤ) (P Q : Polynomial ℝ),
      seqTruncNorm 1472 (fun k => (x k : ℝ) / SF - P.coeff k) ≤ 1472 / SF →
      seqTruncNorm 1472 (fun k => (y k : ℝ) / SF - Q.coeff k) ≤ 1472 / SF →
      seqTruncNorm 1472 (fun k => P.coeff k) ≤ 1 →
      seqTruncNorm 1472 (fun k => Q.coeff k) ≤ 1 →
      seqTruncNorm 1472 (fun k => (x k : ℝ) / SF) ≤ 1 + 1472 / SF →
      seqTruncNorm 1472 (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF -
        (P * Q).coeff k) ≤ 4500 / SF ∧
      seqTruncNorm 1472 (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF) ≤
        1 + 4500 / SF := by
    intro x y P Q hx hy hP hQ hxN
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 54 (cauchySeq x y) SF hSF
    simp_rw [hSFSF, cast_cauchySeq_div x y SF SF] at hfl
    have hbil : seqTruncNorm 1472
        (fun k => realCauchySeq (fun i => (x i : ℝ) / SF) (fun j => (y j : ℝ) / SF) k -
          (P * Q).coeff k) ≤
        (1472 / SF) * (1 + 1472 / SF) + 1 * (1472 / SF) := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq P Q]
      have hb := seqTruncNorm_realCauchySeq_sub_le 1472
        (fun i => (x i : ℝ) / SF) (fun i => P.coeff i)
        (fun j => (y j : ℝ) / SF) (fun j => Q.coeff j)
      have hyN : seqTruncNorm 1472 (fun j => (y j : ℝ) / SF) ≤ 1 + 1472 / SF := by
        have htri : seqTruncNorm 1472 (fun j => (y j : ℝ) / SF) ≤
            seqTruncNorm 1472 (fun j => (y j : ℝ) / SF - Q.coeff j) +
              seqTruncNorm 1472 (fun j => Q.coeff j) := by
          have hid : ∀ j, (y j : ℝ) / SF = ((y j : ℝ) / SF - Q.coeff j) + Q.coeff j :=
            fun _ => by ring
          conv_lhs => arg 2; ext idx; rw [hid]
          exact seqTruncNorm_add_le 1472 _ _
        linarith
      refine hb.trans (add_le_add ?_ ?_)
      · exact mul_le_mul hx hyN (seqTruncNorm_nonneg _ _) (by positivity)
      · exact mul_le_mul hP hy (seqTruncNorm_nonneg _ _) (by norm_num)
    have herr : seqTruncNorm 1472
        (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF - (P * Q).coeff k) ≤
        4500 / SF := by
      have ht := seqTruncNorm_tri 1472
        (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF)
        (realCauchySeq (fun i => (x i : ℝ) / SF) (fun j => (y j : ℝ) / SF))
        (fun k => (P * Q).coeff k)
      have hnum : 1472 / SF + ((1472 / SF) * (1 + 1472 / SF) + 1 * (1472 / SF)) ≤ 4500 / SF := by
        dsimp only [SF]; norm_num
      linarith
    have hPQ : seqTruncNorm 1472 (fun k => (P * Q).coeff k) ≤ 1 := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      nlinarith [seqTruncNorm_nonneg 1472 (fun k => P.coeff k),
        seqTruncNorm_nonneg 1472 (fun k => Q.coeff k)]
    have hnorm : seqTruncNorm 1472
        (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF) ≤ 1 + 4500 / SF := by
      have htri : seqTruncNorm 1472 (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF) ≤
          seqTruncNorm 1472 (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF - (P * Q).coeff k) +
            seqTruncNorm 1472 (fun k => (P * Q).coeff k) := by
        have hid : ∀ k, ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF =
            (((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF - (P * Q).coeff k) +
              (P * Q).coeff k := fun _ => by ring
        conv_lhs => arg 2; ext idx; rw [hid]
        exact seqTruncNorm_add_le 1472 _ _
      linarith
    exact ⟨herr, hnorm⟩
  obtain ⟨haSq_err, haSq_norm⟩ := hquad aS aS A A herrA herrA hnormA hnormA hnormAq
  obtain ⟨hdSq_err, hdSq_norm⟩ := hquad dS dS D D herrD herrD hnormD hnormD hnormDq
  obtain ⟨hadPr_err, hadPr_norm⟩ := hquad aS dS A D herrA herrD hnormA hnormD hnormAq
  rw [← sq A] at haSq_err; rw [← sq D] at hdSq_err
  -- Bound `sumAD = aSq + shiftSeq 1 dSq` vs `A^2 + X * D^2`:
  set sumAD := fun k => aSq k + shiftSeq 1 dSq k
  have hsh_err : seqTruncNorm 1472
      (fun k => ((shiftSeq 1 dSq k : ℤ) : ℝ) / SF - (Polynomial.X * D ^ 2).coeff k) ≤
      4500 / SF := by
    have hid : (fun k => ((shiftSeq 1 dSq k : ℤ) : ℝ) / SF - (Polynomial.X * D ^ 2).coeff k) =
        realShiftSeq 1 (fun k => (dSq k : ℝ) / SF - (D ^ 2).coeff k) := by
      ext k
      rw [cast_shiftSeq_div, ← pow_one Polynomial.X, coeff_X_pow_mul_shift]
      unfold realShiftSeq
      split_ifs <;> ring
    rw [hid]
    exact (seqTruncNorm_realShiftSeq_one_le 1472 _).trans hdSq_err
  have hsumAD_err : seqTruncNorm 1472
      (fun k => (sumAD k : ℝ) / SF - (A ^ 2 + Polynomial.X * D ^ 2).coeff k) ≤
      9000 / SF := by
    have hid : ∀ k, (sumAD k : ℝ) / SF - (A ^ 2 + Polynomial.X * D ^ 2).coeff k =
        ((aSq k : ℝ) / SF - (A ^ 2).coeff k) +
          (((shiftSeq 1 dSq k : ℤ) : ℝ) / SF - (Polynomial.X * D ^ 2).coeff k) := by
      intro k; dsimp only [sumAD]; rw [Int.cast_add, Polynomial.coeff_add]; ring
    simp_rw [hid]
    have h := (seqTruncNorm_add_le 1472 _ _).trans (add_le_add haSq_err hsh_err)
    linarith
  have hsumAD_ex_le : seqTruncNorm 1472 (fun k => (A ^ 2 + Polynomial.X * D ^ 2).coeff k) ≤ 1 := by
    set s := seqTruncNorm 1472 (fun k => A.coeff k)
    set t := seqTruncNorm 1472 (fun k => D.coeff k)
    have hA2 : seqTruncNorm 1472 (fun k => (A ^ 2).coeff k) ≤ s ^ 2 := by
      simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]; exact seqTruncNorm_realCauchySeq_le 1472 _ _
    have hD2 : seqTruncNorm 1472 (fun k => (D ^ 2).coeff k) ≤ t ^ 2 := by
      simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]; exact seqTruncNorm_realCauchySeq_le 1472 _ _
    have hXD2 : seqTruncNorm 1472 (fun k => (Polynomial.X * D ^ 2).coeff k) ≤ t ^ 2 := by
      have hsh : (fun k => (Polynomial.X * D ^ 2).coeff k) =
          realShiftSeq 1 (fun k => (D ^ 2).coeff k) := by
        ext k; rw [← pow_one Polynomial.X, coeff_X_pow_mul_shift]; rfl
      rw [hsh]; exact (seqTruncNorm_realShiftSeq_one_le 1472 _).trans hD2
    simp_rw [Polynomial.coeff_add]
    have hadd := (seqTruncNorm_add_le 1472 _ _).trans (add_le_add hA2 hXD2)
    have : s ^ 2 + t ^ 2 ≤ 1 := by
      nlinarith [seqTruncNorm_nonneg 1472 (fun k => A.coeff k),
        seqTruncNorm_nonneg 1472 (fun k => D.coeff k)]
    linarith
  have hsumAD_norm : seqTruncNorm 1472 (fun k => (sumAD k : ℝ) / SF) ≤ 1 + 9000 / SF := by
    have htri : seqTruncNorm 1472 (fun k => (sumAD k : ℝ) / SF) ≤
        seqTruncNorm 1472 (fun k => (sumAD k : ℝ) / SF - (A ^ 2 + Polynomial.X * D ^ 2).coeff k) +
          seqTruncNorm 1472 (fun k => (A ^ 2 + Polynomial.X * D ^ 2).coeff k) := by
      have hid : ∀ k, (sumAD k : ℝ) / SF =
          ((sumAD k : ℝ) / SF - (A ^ 2 + Polynomial.X * D ^ 2).coeff k) +
            (A ^ 2 + Polynomial.X * D ^ 2).coeff k := fun _ => by ring
      conv_lhs => arg 2; ext idx; rw [hid]
      exact seqTruncNorm_add_le 1472 _ _
    linarith
  have hAD_ex_le : seqTruncNorm 1472 (fun k => (A * D).coeff k) ≤ 1 := by
    simp_rw [poly_mul_coeff_eq_realCauchySeq]
    refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
    nlinarith [seqTruncNorm_nonneg 1472 (fun k => A.coeff k),
      seqTruncNorm_nonneg 1472 (fun k => D.coeff k)]
  constructor
  · -- Even quartic `mEv`:
    unfold quarticEvenIntSeq quarticEvenPoly
    set wtZ : ℤ := if nB = nA then 4 else 8
    set wtR : ℝ := if nB = nA then 4 else 8
    have hwt_cast : (wtZ : ℝ) = wtR := by dsimp only [wtZ, wtR]; split_ifs <;> norm_num
    have hwt_abs : |wtR| ≤ 8 := by dsimp only [wtR]; split_ifs <;> norm_num
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 54
      (fun k => wtZ * cauchySeq adPr sumAD k) SF hSF
    have hpre_eq : ∀ k, ((wtZ * cauchySeq adPr sumAD k : ℤ) : ℝ) / (((2 ^ 54 : ℕ) : ℝ) * SF) -
        (Polynomial.C wtR * (A * D * (A ^ 2 + Polynomial.X * D ^ 2))).coeff k =
        wtR * (realCauchySeq (fun i => (adPr i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
          (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k) := by
      intro k
      rw [hSFSF, Int.cast_mul, hwt_cast, mul_div_assoc, cast_cauchySeq_div adPr sumAD SF SF,
          Polynomial.coeff_C_mul, ← mul_sub]
    have hbil : seqTruncNorm 1472
        (fun k => realCauchySeq (fun i => (adPr i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
          (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k) ≤
        (4500 / SF) * (1 + 9000 / SF) + 1 * (9000 / SF) := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq (A * D) (A ^ 2 + Polynomial.X * D ^ 2)]
      refine (seqTruncNorm_realCauchySeq_sub_le 1472 _ _ _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul hadPr_err hsumAD_norm (seqTruncNorm_nonneg _ _) (by positivity)
      · exact mul_le_mul hAD_ex_le hsumAD_err (seqTruncNorm_nonneg _ _) (by norm_num)
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 54 (wtZ * cauchySeq adPr sumAD k) : ℤ) : ℝ) / SF)
      (fun k => ((wtZ * cauchySeq adPr sumAD k : ℤ) : ℝ) / (((2 ^ 54 : ℕ) : ℝ) * SF))
      (fun k => (Polynomial.C wtR * (A * D * (A ^ 2 + Polynomial.X * D ^ 2))).coeff k)
    simp_rw [hpre_eq] at ht
    rw [seqTruncNorm_const_mul] at ht
    have hnum : 1472 / SF + 8 * ((4500 / SF) * (1 + 9000 / SF) + 1 * (9000 / SF)) ≤ 120000 / SF := by
      dsimp only [SF]; norm_num
    nlinarith [seqTruncNorm_nonneg 1472
      (fun k => realCauchySeq (fun i => (adPr i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
        (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k)]
  · -- Odd quartic `mOd`:
    unfold quarticOddIntSeq quarticOddPoly
    set wtZ : ℤ := if nB = nA then 1 else 2
    set wtR : ℝ := if nB = nA then 1 else 2
    have hwt_cast : (wtZ : ℝ) = wtR := by dsimp only [wtZ, wtR]; split_ifs <;> norm_num
    have hwt_abs : |wtR| ≤ 2 := by dsimp only [wtR]; split_ifs <;> norm_num
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 54
      (fun k => wtZ * (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k)) SF hSF
    have hsSq_bil : seqTruncNorm 1472
        (fun k => realCauchySeq (fun i => (sumAD i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
          ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k) ≤
        (9000 / SF) * (1 + 9000 / SF) + 1 * (9000 / SF) := by
      simp_rw [sq (A ^ 2 + Polynomial.X * D ^ 2), poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_sub_le 1472 _ _ _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul hsumAD_err hsumAD_norm (seqTruncNorm_nonneg _ _) (by positivity)
      · exact mul_le_mul hsumAD_ex_le hsumAD_err (seqTruncNorm_nonneg _ _) (by norm_num)
    have hA2_ex_le : seqTruncNorm 1472 (fun k => (A ^ 2).coeff k) ≤ 1 := by
      simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      nlinarith [seqTruncNorm_nonneg 1472 (fun k => A.coeff k)]
    have hsh_norm : seqTruncNorm 1472 (fun k => ((shiftSeq 1 dSq k : ℤ) : ℝ) / SF) ≤ 1 + 4500 / SF := by
      simp_rw [cast_shiftSeq_div]
      exact (seqTruncNorm_realShiftSeq_one_le 1472 _).trans hdSq_norm
    have hpSq_bil : seqTruncNorm 1472
        (fun k => realCauchySeq (fun i => (aSq i : ℝ) / SF) (fun j => ((shiftSeq 1 dSq j : ℤ) : ℝ) / SF) k -
          (A ^ 2 * (Polynomial.X * D ^ 2)).coeff k) ≤
        (4500 / SF) * (1 + 4500 / SF) + 1 * (4500 / SF) := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq (A ^ 2) (Polynomial.X * D ^ 2)]
      refine (seqTruncNorm_realCauchySeq_sub_le 1472 _ _ _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul haSq_err hsh_norm (seqTruncNorm_nonneg _ _) (by positivity)
      · exact mul_le_mul hA2_ex_le hsh_err (seqTruncNorm_nonneg _ _) (by norm_num)
    have hpre_eq : ∀ k,
        ((wtZ * (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k) : ℤ) : ℝ) /
          (((2 ^ 54 : ℕ) : ℝ) * SF) -
        (Polynomial.C wtR *
          ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 + Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2)).coeff k =
        wtR * ((realCauchySeq (fun i => (sumAD i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
            ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k) +
          4 * (realCauchySeq (fun i => (aSq i : ℝ) / SF)
              (fun j => ((shiftSeq 1 dSq j : ℤ) : ℝ) / SF) k -
            (A ^ 2 * (Polynomial.X * D ^ 2)).coeff k)) := by
      intro k
      have hrew : Polynomial.C (4 : ℝ) * Polynomial.X * A ^ 2 * D ^ 2 =
          Polynomial.C (4 : ℝ) * (A ^ 2 * (Polynomial.X * D ^ 2)) := by ring
      rw [hrew, hSFSF, Int.cast_mul, Int.cast_add, Int.cast_mul, hwt_cast,
          Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hc1 := cast_cauchySeq_div sumAD sumAD SF SF k
      have hc2 := cast_cauchySeq_div aSq (shiftSeq 1 dSq) SF SF k
      have hd1 : ((wtR * ((cauchySeq sumAD sumAD k : ℝ) + ((4 : ℤ) : ℝ) *
          (cauchySeq aSq (shiftSeq 1 dSq) k : ℝ))) / (SF * SF)) =
          wtR * ((cauchySeq sumAD sumAD k : ℝ) / (SF * SF) +
            4 * ((cauchySeq aSq (shiftSeq 1 dSq) k : ℝ) / (SF * SF))) := by push_cast; ring
      rw [hd1, hc1, hc2]; ring
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 54 (wtZ * (cauchySeq sumAD sumAD k +
        4 * cauchySeq aSq (shiftSeq 1 dSq) k)) : ℤ) : ℝ) / SF)
      (fun k => ((wtZ * (cauchySeq sumAD sumAD k +
        4 * cauchySeq aSq (shiftSeq 1 dSq) k) : ℤ) : ℝ) / (((2 ^ 54 : ℕ) : ℝ) * SF))
      (fun k => (Polynomial.C wtR *
        ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 + Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2)).coeff k)
    simp_rw [hpre_eq] at ht
    rw [seqTruncNorm_const_mul] at ht
    have hsum_in := (seqTruncNorm_add_le 1472
      (fun k => realCauchySeq (fun i => (sumAD i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
        ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k)
      (fun k => 4 * (realCauchySeq (fun i => (aSq i : ℝ) / SF)
        (fun j => ((shiftSeq 1 dSq j : ℤ) : ℝ) / SF) k -
        (A ^ 2 * (Polynomial.X * D ^ 2)).coeff k)))
    rw [seqTruncNorm_const_mul, show |(4 : ℝ)| = 4 by norm_num] at hsum_in
    have hnum : 1472 / SF + 2 * (((9000 / SF) * (1 + 9000 / SF) + 1 * (9000 / SF)) +
        4 * ((4500 / SF) * (1 + 4500 / SF) + 1 * (4500 / SF))) ≤ 120000 / SF := by
      dsimp only [SF]; norm_num
    nlinarith [seqTruncNorm_nonneg 1472
      (fun k => (realCauchySeq (fun i => (sumAD i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
        ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k) +
        4 * (realCauchySeq (fun i => (aSq i : ℝ) / SF)
          (fun j => ((shiftSeq 1 dSq j : ℤ) : ℝ) / SF) k -
          (A ^ 2 * (Polynomial.X * D ^ 2)).coeff k))]

lemma rowVecIntSeq_err_and_norm {nA q : ℕ} (hnA : nA < 633) (hq : q < 104) :
    let SF : ℝ := (2 : ℝ) ^ 54
    seqTruncNorm 1472 (fun k => (exactRowVecEven nA q).coeff k) ≤ 4 ∧
    seqTruncNorm 1472 (fun k => (exactRowVecOdd nA q).coeff k) ≤ 4 ∧
    seqTruncNorm 1472
      (fun k => (rowVecEvenIntSeq nA q k : ℝ) / SF - (exactRowVecEven nA q).coeff k) ≤
      250000 / SF ∧
    seqTruncNorm 1472
      (fun k => (rowVecOddIntSeq nA q k : ℝ) / SF - (exactRowVecOdd nA q).coeff k) ≤
      250000 / SF := by
  intro SF
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hVe_sub : (∑ nB ∈ Finset.Ico nA 633, |outerVeCoeff q nB|) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
      (fun _ _ _ => abs_nonneg _)).trans (le_of_lt (sum_abs_outerVeCoeff_lt_two hq))
  have hVo_sub : (∑ nB ∈ Finset.Ico nA 633, |outerVoCoeff q nB|) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
      (fun _ _ _ => abs_nonneg _)).trans (le_of_lt (sum_abs_outerVoCoeff_lt_two hq))
  have hnormE : seqTruncNorm 1472 (fun k => (exactRowVecEven nA q).coeff k) ≤ 4 := by
    unfold exactRowVecEven
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    simp_rw [seqTruncNorm_const_mul]
    have hpt : ∀ nB ∈ Finset.Ico nA 633,
        |outerVeCoeff q nB| * seqTruncNorm 1472 (fun k => (quarticEvenPoly nA nB).coeff k) ≤
        |outerVeCoeff q nB| * 2 := fun nB hnB =>
      mul_le_mul_of_nonneg_left
        (quarticExact_truncNorm_le_two hnA (Finset.mem_Ico.mp hnB).2).1 (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]; linarith
  have hnormO : seqTruncNorm 1472 (fun k => (exactRowVecOdd nA q).coeff k) ≤ 4 := by
    unfold exactRowVecOdd
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    simp_rw [seqTruncNorm_const_mul]
    have hpt : ∀ nB ∈ Finset.Ico nA 633,
        |outerVoCoeff q nB| * seqTruncNorm 1472 (fun k => (quarticOddPoly nA nB).coeff k) ≤
        |outerVoCoeff q nB| * 2 := fun nB hnB =>
      mul_le_mul_of_nonneg_left
        (quarticExact_truncNorm_le_two hnA (Finset.mem_Ico.mp hnB).2).2 (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]; linarith
  have herrE : seqTruncNorm 1472
      (fun k => (rowVecEvenIntSeq nA q k : ℝ) / SF - (exactRowVecEven nA q).coeff k) ≤
      250000 / SF := by
    unfold rowVecEvenIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 32
      (fun k => ∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k) SF hSF
    have hpre : seqTruncNorm 1472
        (fun k => ((∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) -
          (exactRowVecEven nA q).coeff k) ≤ 2 * (120000 / SF) := by
      have hid : ∀ k,
          ((∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) - (exactRowVecEven nA q).coeff k =
          ∑ nB ∈ Finset.Ico nA 633,
            outerVeCoeff q nB *
              ((quarticEvenIntSeq nA nB k : ℝ) / SF - (quarticEvenPoly nA nB).coeff k) := by
        intro k
        unfold exactRowVecEven outerVeCoeff outerVeInt
        rw [Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun nB _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        have : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
        rw [this]; ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      simp_rw [seqTruncNorm_const_mul]
      have hpt : ∀ nB ∈ Finset.Ico nA 633,
          |outerVeCoeff q nB| * seqTruncNorm 1472
            (fun k => (quarticEvenIntSeq nA nB k : ℝ) / SF - (quarticEvenPoly nA nB).coeff k) ≤
          |outerVeCoeff q nB| * (120000 / SF) := fun nB hnB =>
        mul_le_mul_of_nonneg_left
          (quarticIntSeq_err_le hnA (Finset.mem_Ico.mp hnB).2).1 (abs_nonneg _)
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hVe_sub (by positivity)
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 32
        (∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k : ℤ) : ℝ) /
        (((2 ^ 32 : ℕ) : ℝ) * SF))
      (fun k => (exactRowVecEven nA q).coeff k)
    have hnum : 1472 / SF + 2 * (120000 / SF) ≤ 250000 / SF := by dsimp only [SF]; norm_num
    linarith
  have herrO : seqTruncNorm 1472
      (fun k => (rowVecOddIntSeq nA q k : ℝ) / SF - (exactRowVecOdd nA q).coeff k) ≤
      250000 / SF := by
    unfold rowVecOddIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 32
      (fun k => ∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k) SF hSF
    have hpre : seqTruncNorm 1472
        (fun k => ((∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) -
          (exactRowVecOdd nA q).coeff k) ≤ 2 * (120000 / SF) := by
      have hid : ∀ k,
          ((∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) - (exactRowVecOdd nA q).coeff k =
          ∑ nB ∈ Finset.Ico nA 633,
            outerVoCoeff q nB *
              ((quarticOddIntSeq nA nB k : ℝ) / SF - (quarticOddPoly nA nB).coeff k) := by
        intro k
        unfold exactRowVecOdd outerVoCoeff outerVoInt
        rw [Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun nB _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        have : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
        rw [this]; ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      simp_rw [seqTruncNorm_const_mul]
      have hpt : ∀ nB ∈ Finset.Ico nA 633,
          |outerVoCoeff q nB| * seqTruncNorm 1472
            (fun k => (quarticOddIntSeq nA nB k : ℝ) / SF - (quarticOddPoly nA nB).coeff k) ≤
          |outerVoCoeff q nB| * (120000 / SF) := fun nB hnB =>
        mul_le_mul_of_nonneg_left
          (quarticIntSeq_err_le hnA (Finset.mem_Ico.mp hnB).2).2 (abs_nonneg _)
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hVo_sub (by positivity)
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 32
        (∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k : ℤ) : ℝ) /
        (((2 ^ 32 : ℕ) : ℝ) * SF))
      (fun k => (exactRowVecOdd nA q).coeff k)
    have hnum : 1472 / SF + 2 * (120000 / SF) ≤ 250000 / SF := by dsimp only [SF]; norm_num
    linarith
  exact ⟨hnormE, hnormO, herrE, herrO⟩

end

end TruthMines.RealGrothendieckConstant
