module

public import TruthMines.Results.TotallyRealFiniteFold.IntegralPairs
public import TruthMines.Results.TotallyRealFiniteFold.Balance
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Height and the sizes of integral representatives

The archimedean product of the Euclidean norms differs from the projective
multiplicative height by the ideal norm and a bounded comparison factor.
Here all real embeddings count once.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Ideal Height Real

variable {K : Type*} [Field K] [NumberField K]

abbrev places (K : Type*) [Field K] [NumberField K] := Fintype.card (InfinitePlace K)

lemma places_pos (K : Type*) [Field K] [NumberField K] : 0 < places K := Fintype.card_pos

def pair (a b : 𝓞 K) : Fin 2 → K := fun i => (![a, b] i : K)

omit [NumberField K] in
@[simp] lemma pair_zero (a b : 𝓞 K) : pair a b 0 = (a : K) := rfl
omit [NumberField K] in
@[simp] lemma pair_one (a b : 𝓞 K) : pair a b 1 = (b : K) := rfl

omit [NumberField K] in
lemma pair_ne {a b : 𝓞 K} (h : a ≠ 0 ∨ b ≠ 0) : pair a b ≠ 0 := by
  intro he
  rcases h with ha | hb
  · exact ha (RingOfIntegers.coe_eq_zero_iff.mp (congrFun he 0))
  · exact hb (RingOfIntegers.coe_eq_zero_iff.mp (congrFun he 1))

omit [NumberField K] in
lemma nonzero_of_pair_ne {a b : 𝓞 K} (h : pair a b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra! hh
  apply h
  ext i
  fin_cases i <;> simp [hh.1, hh.2]

def Fits (a b : 𝓞 K) (x : Fin 2 → K) : Prop := ∃ c : K, c ≠ 0 ∧ pair a b = c • x

lemma Fits.ne {a b : 𝓞 K} {x : Fin 2 → K} (hf : Fits a b x) (hx : x ≠ 0) :
    pair a b ≠ 0 := by
  obtain ⟨c, hc, he⟩ := hf
  rw [he]
  exact smul_ne_zero hc hx

lemma Fits.height {a b : 𝓞 K} {x : Fin 2 → K} (hf : Fits a b x) :
    logHeight (pair a b) = logHeight x := by
  obtain ⟨c, hc, he⟩ := hf
  rw [he, logHeight_smul_eq_logHeight _ hc]

omit [NumberField K] in
lemma Fits.mul {a b r : 𝓞 K} {x : Fin 2 → K} (hf : Fits a b x) (hr : r ≠ 0) :
    Fits (r * a) (r * b) x := by
  obtain ⟨c, hc, he⟩ := hf
  refine ⟨(r : K) * c, mul_ne_zero (mt RingOfIntegers.coe_eq_zero_iff.mp hr) hc, ?_⟩
  rw [mul_smul, ← he]
  ext i
  fin_cases i <;> simp

/-- The projective point at infinity also has coordinates with bounded
common ideal. -/
theorem coordinate_ideal (K : Type*) [Field K] [NumberField K] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x : Fin 2 → K, x ≠ 0 →
      ∃ a b : 𝓞 K, Fits a b x ∧ (absNorm (span {a, b}) : ℝ) ≤ D := by
  obtain ⟨d, hd, hc⟩ := common_multiple K
  let S := {I : Ideal (𝓞 K) | d ∈ I}
  have : Finite S := (finite_ideals K hd).to_subtype
  obtain ⟨D, hD, h⟩ := upper (fun I : S => (absNorm I.val : ℝ))
  refine ⟨D, hD, fun x hx => ?_⟩
  by_cases hz : x 1 = 0
  · have hn : x 0 ≠ 0 := by
      intro he
      apply hx
      ext i
      fin_cases i <;> simp [hz, he]
    refine ⟨1, 0, ⟨(x 0)⁻¹, inv_ne_zero hn, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [hz, hn]
    · simpa using hD
  obtain ⟨a, b, hb, ha, hm⟩ := hc (x 0 / x 1)
  have hn := mt RingOfIntegers.coe_eq_zero_iff.mp hb
  refine ⟨a, b, ⟨(b : K) / x 1, div_ne_zero hn hz, ?_⟩, h ⟨_, hm⟩⟩
  ext i
  fin_cases i
  · change (a : K) = (b : K) / x 1 * x 0
    rw [ha]
    ring
  · exact (div_mul_cancel₀ _ hz).symm

variable [IsTotallyReal K]

def sqSize (a b : 𝓞 K) (v : InfinitePlace K) : ℝ := ev v (a ^ 2 + b ^ 2)

def volume (a b : 𝓞 K) : ℝ := ∏ v, sqSize a b v

omit [NumberField K] in
lemma sqSize_eq (a b : 𝓞 K) (v : InfinitePlace K) :
    sqSize a b v = ev v a ^ 2 + ev v b ^ 2 := by simp [sqSize]

omit [NumberField K] in
lemma sqSize_nonneg (a b : 𝓞 K) (v : InfinitePlace K) :
    0 ≤ sqSize a b v := by rw [sqSize_eq]; positivity

lemma sqSize_pos {a b : 𝓞 K} (h : pair a b ≠ 0) (v : InfinitePlace K) :
    0 < sqSize a b v := by
  rw [sqSize_eq]
  rcases nonzero_of_pair_ne h with ha | hb
  · have := (map_ne_zero_iff (ev v) (ev_injective v)).mpr ha
    positivity
  · have := (map_ne_zero_iff (ev v) (ev_injective v)).mpr hb
    positivity

omit [NumberField K] in
lemma sqSize_mul (r a b : 𝓞 K) (v : InfinitePlace K) :
    sqSize (r * a) (r * b) v = ev v r ^ 2 * sqSize a b v := by
  simp only [sqSize_eq, map_mul, mul_pow, mul_add]

private def supSize (a b : 𝓞 K) (v : InfinitePlace K) := max |ev v a| |ev v b|

omit [NumberField K] in
private lemma sup_eq (a b : 𝓞 K) (v : InfinitePlace K) :
    (⨆ i, v (pair a b i)) = supSize a b v := by
  unfold supSize
  rw [abs_ev, abs_ev]
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have h := (Set.finite_range (fun i => v (pair a b i))).bddAbove
    exact max_le (le_ciSup h 0) (le_ciSup h 1)

private lemma sup_product {a b : 𝓞 K} (h : pair a b ≠ 0) :
    ∏ v, supSize a b v = (absNorm (span {a, b}) : ℝ) * mulHeight (pair a b) := by
  have hn : ![a, b] ≠ 0 := by
    intro he
    apply h
    ext i
    simp [pair, he]
  have hi := NumberField.absNorm_mul_finprod_finitePlace_eq_one hn
  have hr : Set.range ![a, b] = {a, b} := by
    ext x
    simp [or_comm]
  rw [hr] at hi
  rw [NumberField.mulHeight_eq h, mul_left_comm, show
    (absNorm (span {a, b}) : ℝ) * ∏ᶠ v : FinitePlace K, ⨆ i, v (pair a b i) = 1 from hi,
    mul_one]
  simp only [IsTotallyReal.mult_eq, pow_one, sup_eq]

omit [NumberField K] in
private lemma size_compare (a b : 𝓞 K) (v : InfinitePlace K) :
    supSize a b v ^ 2 ≤ sqSize a b v ∧ sqSize a b v ≤ 2 * supSize a b v ^ 2 := by
  rw [sqSize_eq, supSize]
  rcases le_total |ev v a| |ev v b| with h | h
  · rw [max_eq_right h, sq_abs]
    constructor <;> linarith [sq_nonneg (ev v a), sq_le_sq.mpr h]
  · rw [max_eq_left h, sq_abs]
    constructor <;> linarith [sq_nonneg (ev v b), sq_le_sq.mpr h]

theorem volume_bounds {a b : 𝓞 K} (h : pair a b ≠ 0) :
    exp (2 * logHeight (pair a b)) ≤ volume a b ∧
    volume a b ≤ 2 ^ places K * (absNorm (span {a, b}) : ℝ) ^ 2 *
        exp (2 * logHeight (pair a b)) := by
  have he : exp (2 * logHeight (pair a b)) = mulHeight (pair a b) ^ 2 := by
    rw [two_mul, exp_add, logHeight_eq_log_mulHeight, exp_log (mulHeight_pos _), sq]
  have hn : span {a, b} ≠ (0 : Ideal (𝓞 K)) := by
    rcases nonzero_of_pair_ne h with ha | hb
    · rw [Set.pair_comm]
      exact pair_ne_zero ha
    · exact pair_ne_zero hb
  have hi : (1 : ℝ) ≤ absNorm (span {a,b}) := by
    exact_mod_cast Nat.succ_le_of_lt (absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hn))
  rw [he]
  constructor
  · calc
      _ ≤ ((absNorm (span {a, b}) : ℝ) * mulHeight (pair a b)) ^ 2 := by
        gcongr; exact le_mul_of_one_le_left (mulHeight_pos _).le hi
      _ = ∏ v, supSize a b v ^ 2 := by rw [Finset.prod_pow, sup_product h]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun v _ => (size_compare a b v).1)
  · apply le_trans (Finset.prod_le_prod₀ (fun v _ => sqSize_nonneg a b v)
      (fun v _ => (size_compare a b v).2))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow,
      sup_product h, mul_pow, ← mul_assoc]

end TruthMines.Results.TotallyRealFiniteFold
