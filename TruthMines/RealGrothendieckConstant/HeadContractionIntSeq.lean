import TruthMines.RealGrothendieckConstant.HeadContractionPolyIdentity

/-!
# Finite Fixed-Point Integer Sequence Model for the Head Contraction Certificate

Defines the straightforward, bitpack-free mathematical finite-integer recurrence (`Finset.sum`,
`intShrFloor`, `cauchySeq`, `shiftSeq`, and `miniBandIntSeq`) at fixed-point scale `2^54` / `2^108`
whose `0 .. 633` surplus floor is certified by `certificates/real-grothendieck-constant/` and
connected to the analytical Mehler series `cTableApprox` via exact rounding-error bounds.
-/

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

lemma intShrFloor_unique (sh : ℕ) (c q : ℤ)
    (hlo : 0 ≤ c - ((2 ^ sh : ℕ) : ℤ) * q)
    (hhi : c - ((2 ^ sh : ℕ) : ℤ) * q < ((2 ^ sh : ℕ) : ℤ)) :
    intShrFloor sh c = q := by
  obtain ⟨hflo, hfhi⟩ := intShrFloor_bounds sh c
  set S : ℤ := ((2 ^ sh : ℕ) : ℤ)
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : intShrFloor sh c + 1 ≤ q := by omega_safe
    have hm : S ≤ S * (q - intShrFloor sh c) := by nlinarith
    linarith
  · have hge : q + 1 ≤ intShrFloor sh c := by omega_safe
    have hm : S ≤ S * (intShrFloor sh c - q) := by nlinarith
    linarith

lemma intShrFloor_round_abs_sub_le (sh : ℕ) (hsh : 0 < sh) (c : ℤ) :
    |((2 ^ sh : ℕ) : ℤ) * intShrFloor sh (c + ((2 ^ (sh - 1) : ℕ) : ℤ)) - c| ≤
      ((2 ^ (sh - 1) : ℕ) : ℤ) := by
  obtain ⟨hlo, hhi⟩ := intShrFloor_bounds sh (c + ((2 ^ (sh - 1) : ℕ) : ℤ))
  have hpow : ((2 ^ sh : ℕ) : ℤ) = 2 * ((2 ^ (sh - 1) : ℕ) : ℤ) := by
    have : 2 ^ sh = 2 * 2 ^ (sh - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsh, pow_succ, mul_comm]
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

lemma intShrFloor_mul_abs_le (sh : ℕ) (c : ℤ) :
    ((2 ^ sh : ℕ) : ℤ) * |intShrFloor sh c| ≤ |c| + (((2 ^ sh : ℕ) : ℤ) - 1) := by
  obtain ⟨hlo, hhi⟩ := intShrFloor_bounds sh c
  set S : ℤ := ((2 ^ sh : ℕ) : ℤ)
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hS_abs : |S| = S := abs_of_pos hS_pos
  rw [← hS_abs, ← abs_mul]
  rcases le_or_gt 0 (S * intShrFloor sh c) with hnn | hneg
  · rw [abs_of_nonneg hnn]
    have hc_nn : 0 ≤ c := by linarith
    rw [abs_of_nonneg hc_nn]
    linarith
  · rw [abs_of_neg hneg]
    have hq_neg : intShrFloor sh c < 0 := by nlinarith
    have hq_le : intShrFloor sh c + 1 ≤ 0 := by omega
    have hSp1 : S * intShrFloor sh c + S ≤ 0 := by nlinarith
    have hhi_le : c - S * intShrFloor sh c + 1 ≤ S := hhi
    have hc_neg : c < 0 := by linarith
    rw [abs_of_neg hc_neg]
    linarith

/-- Integer table lookups (`2^32`-scaled). -/
def innerEvenInt (n r : ℕ) : ℤ := packed36Coeff (allInnerEvenRows36.getD n 0) r
def innerOddInt (n r : ℕ) : ℤ := packed36Coeff (allInnerOddRows36.getD n 0) r
def outerUeInt (a q : ℕ) : ℤ := packed36Coeff (uePackedRows36.getD a 0) q
def outerUoInt (a q : ℕ) : ℤ := packed36Coeff (uoPackedRows36.getD a 0) q
def outerVeInt (q n : ℕ) : ℤ := packed36Coeff (vePackedCols36.getD n 0) q
def outerVoInt (q n : ℕ) : ℤ := packed36Coeff (voPackedCols36.getD n 0) q

/-- Nearest-integer `2^54`-scaled coefficients of `pengCompressedPoly`. -/
def mkPengQ1Scaled54 : List Int :=
  let sf54 : Int := ((1 <<< 54 : Nat) : Int)
  let den : Int := (pengOddDenom : Int)
  let half : Int := den / 2
  pengOddNumer41.map fun num =>
    if num >= 0 then (num * sf54 + half) / den
    else -(((-num) * sf54 + half) / den)

/-- Quantized `2^54`-scaled coefficients of `pengCompressedPoly`. -/
def pengQuantSeq (k : ℕ) : ℤ := mkPengQ1Scaled54.getD k 0

/-- Cauchy convolution of two integer sequences. -/
def cauchySeq (f g : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (k + 1), f d * g (k - d)

/-- Monomial degree shift `u^s * f(u)` on integer sequences. -/
def shiftSeq (s : ℕ) (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  if s ≤ k then f (k - s) else 0

lemma cauchySeq_eq_filter_product (K : ℕ) (f g : ℕ → ℤ) {k : ℕ} (hk : k < K) :
    (∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
      f ij.1 * g ij.2) = cauchySeq f g k := by
  unfold cauchySeq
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

lemma sum_abs_cauchySeq_le (K : ℕ) (f g : ℕ → ℤ) :
    (∑ k ∈ Finset.range K, |cauchySeq f g k|) ≤
      (∑ i ∈ Finset.range K, |f i|) * (∑ j ∈ Finset.range K, |g j|) := by
  have hpt : ∀ k ∈ Finset.range K,
      |cauchySeq f g k| ≤
        ∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
          |f ij.1| * |g ij.2| := by
    intro k hk
    rw [← cauchySeq_eq_filter_product K f g (Finset.mem_range.mp hk)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun ij _ => abs_mul _ _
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
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  intro ij hij
  rw [Finset.mem_biUnion] at hij
  rcases hij with ⟨_, _, hmem⟩
  exact (Finset.mem_filter.mp hmem).1

/-- Fixed-point `2^54`-scaled Hadamard sequences (`intShrFloor 10` of `2^64`-scaled products). -/
def hadEvenIntSeq (nA nB k : ℕ) : ℤ :=
  if k < 1472 then intShrFloor 10 (innerEvenInt nA k * innerEvenInt nB k) else 0

def hadOddIntSeq (nA nB k : ℕ) : ℤ :=
  if k < 1472 then intShrFloor 10 (innerOddInt nA k * innerOddInt nB k) else 0

/-- Fixed-point `2^54`-scaled 4D quartic even-`j` sequence. -/
def quarticEvenIntSeq (nA nB : ℕ) : ℕ → ℤ :=
  let aS := hadEvenIntSeq nA nB
  let dS := hadOddIntSeq nA nB
  let aSq := fun k => intShrFloor 54 (cauchySeq aS aS k)
  let dSq := fun k => intShrFloor 54 (cauchySeq dS dS k)
  let adPr := fun k => intShrFloor 54 (cauchySeq aS dS k)
  let sumAD := fun k => aSq k + shiftSeq 1 dSq k
  let wt : ℤ := if nB = nA then 4 else 8
  fun k => intShrFloor 54 (wt * cauchySeq adPr sumAD k)

/-- Fixed-point `2^54`-scaled 4D quartic odd-`j` sequence. -/
def quarticOddIntSeq (nA nB : ℕ) : ℕ → ℤ :=
  let aS := hadEvenIntSeq nA nB
  let dS := hadOddIntSeq nA nB
  let aSq := fun k => intShrFloor 54 (cauchySeq aS aS k)
  let dSq := fun k => intShrFloor 54 (cauchySeq dS dS k)
  let sumAD := fun k => aSq k + shiftSeq 1 dSq k
  let sSq := cauchySeq sumAD sumAD
  let pSq := cauchySeq aSq (shiftSeq 1 dSq)
  let wt : ℤ := if nB = nA then 1 else 2
  fun k => intShrFloor 54 (wt * (sSq k + 4 * pSq k))

/-- Fixed-point `2^54`-scaled row-accumulated vectors. -/
def rowVecEvenIntSeq (nA q k : ℕ) : ℤ :=
  intShrFloor 32 (∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k)

def rowVecOddIntSeq (nA q k : ℕ) : ℤ :=
  intShrFloor 32 (∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k)

/-- Fixed-point `2^54`-scaled outer matrix entries. -/
def outerMatEvenInt (a nA : ℕ) : ℤ :=
  intShrFloor 10 (∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q nA)

def outerMatOddInt (a nA : ℕ) : ℤ :=
  intShrFloor 10 (∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q nA)

/-- Fixed-point `2^54`-scaled inner products. -/
def rowDotEvenIntSeq (a nA k : ℕ) : ℤ :=
  intShrFloor 32 (∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k)

def rowDotOddIntSeq (a nA k : ℕ) : ℤ :=
  intShrFloor 32 (∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k)

/-- Fixed-point `2^54`-scaled mini-band polynomials. -/
def bandEvenIntSeq (nLo count a k : ℕ) : ℤ :=
  intShrFloor 54 (∑ r ∈ Finset.range count,
    outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k)

def bandOddIntSeq (nLo count a k : ℕ) : ℤ :=
  intShrFloor 54 (∑ r ∈ Finset.range count,
    outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k)

/-- Fixed-point `2^54`-scaled polynomial powers `2a` and `2a + 1` of `pengQuantSeq`. -/
def quantPengPowSeq : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then ((2 ^ 54 : ℕ) : ℤ) else 0
  | j + 1, k => intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + ((2 ^ 53 : ℕ) : ℤ))

/-- Fixed-point `2^108`-scaled mini-band total output sequence. -/
def miniBandIntSeq (nLo count k : ℕ) : ℤ :=
  ∑ a ∈ Finset.range 1472,
    (shiftSeq a (cauchySeq (bandOddIntSeq nLo count a) (quantPengPowSeq (2 * a + 1))) k -
     shiftSeq a (cauchySeq (bandEvenIntSeq nLo count a) (quantPengPowSeq (2 * a))) k)

end

end TruthMines.RealGrothendieckConstant
