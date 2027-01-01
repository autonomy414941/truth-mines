module

public import TruthMines.Results.MomentSlicing.Localization
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling

/-!
# Cost at the balanced radius
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

section LocalScale

variable {q r L : ℝ}

lemma radius_range (m : ℕ) (hq : 1 < q) (hr : 0 < r) (hu : r ≤ 1) :
    r ≤ r ^ radiusPower m q ∧ r ^ radiusPower m q ≤ 1 := by
  constructor
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hr hu (radius_lt m hq).le
  exact Real.rpow_le_one hr.le hu (radius_pos m hq).le

lemma tail_scale (a q : ℝ) (hr : 0 < r) (hL : 0 < L) :
    (L * r ^ a)^q = L^q * r ^ (a*q) := by
  rw [Real.mul_rpow hL.le (by positivity),← Real.rpow_mul hr.le]

lemma test_scale (m : ℕ) (hq : 1 < q) (hr : 0 < r) :
    r ^ critical m q * (r ^ radiusPower m q)^m = r^m * r := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hr.le,← Real.rpow_add hr,critical_eq m hq,
    Real.rpow_add hr, Real.rpow_natCast,Real.rpow_one]

end LocalScale

variable {d n m : ℕ} [NeZero d] {A : Slab d n} {V : Submodule ℝ (Space d)}
  {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L q M r H : ℝ} {f : Test d}

omit [NeZero d] [IsProbabilityMeasure μ] in
lemma tail_rate (a : ℝ) (hμ : Tails μ q M) (hL : 0 < L) (hr : 0 < r) :
    μ.real {x | L * r ^ a ≤ ‖x‖} ≤ (M/L^q) / r ^ (a*q) := by
  rw [div_div,le_div_iff₀' (by positivity),← tail_scale a q hr hL]
  exact hμ _ (by positivity)

lemma price_tail (A : Averages d) {a : ℝ} (hμ : Tails μ q M) (hL : 0 < L)
    (hr : 0 < r) (he : r ≤ r^a ∧ r^a ≤ 1) (hH : 0 < H) (hf : ∀ x, |f x| ≤ H) :
    |(∫ z, A.smooth r f z.val ∂trunc μ L) -
      read μ L (A.smooth r (window d (r ^ a) * f))| ≤
      2 * (M/L^q) * H / r ^ (a*q) := by
  refine (local_loss A μ hL hr he.1 he.2 hf).trans ?_
  refine (mul_le_mul_of_nonneg_right (tail_rate a hμ hL hr) (by positivity : 0 ≤ 2*H)).trans_eq ?_
  ring

lemma window_price (A : Averages d) {a : ℝ} (hμ : Tails μ q M)
    (hν : Tails ν q M) (hL : 0 < L) (hr : 0 < r) (he : r ≤ r^a ∧ r^a ≤ 1)
    (hH : 0 < H) (hf : ∀ x, |f x| ≤ H)
    (hc : let G := A.smooth r (window d (r^a) * f)
      |read μ L G - read ν L G| ≤ 2 * (M/L^q) * H / r^(a*q)) :
    |delta (trunc μ L) (trunc ν L) (A.smooth r f)| ≤ 6 * (M/L^q) * H / r^(a*q) := by
  have ha := price_tail A hμ hL hr he hH hf
  have hb := price_tail A hν hL hr he hH hf
  dsimp only at hc
  rw [delta_apply]
  rw [show 6 * (M/L^q) * H / r^(a*q) = 3 * (2 * (M/L^q) * H / r^(a*q)) by ring]
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

def Balanced (m : ℕ) (q M S L : ℝ) : Prop := 64^(m+1) * (S / L) ≤ M / L^q

lemma price_core (hinv : LocalInverse A m V) (hq : 1 < q) (hμ : Tails μ q M)
    (hν : Tails ν q M) (hL : 0 < L) (hB : Balanced m q M (average μ ν V) L)
    (i : ℕ) (hH : 0 < H) (hf : ∀ x, |f x| ≤ H)
    (hl : ∀ x y, |f x - f y| ≤ H / scale i * dist x y) :
    let G := A.smooth (scale i) (window d (scale i ^ radiusPower m q) * f)
    |read μ L G - read ν L G| ≤ 2 * (M/L^q) * H / scale i ^ critical m q := by
  have hi := scale_pos i
  have hR := (radius_range m hq hi (scale_unit i)).1
  have h := whole_scale hinv (hμ.first hq) (hν.first hq) i hL (hi.trans_le hR)
    (window_support (hi.trans_le hR) f) (by positivity) (local_lip hi hR hH hf hl)
  apply le_of_mul_le_mul_left _ (pow_pos hi m)
  refine h.trans ?_
  rw [← mul_div_assoc (scale i ^ m),le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ scale i ^ m * (2*H))
  have hs := test_scale m hq hi
  calc
    _ = 64^(m+1) * (average μ ν V / L) *
        ((scale i ^ critical m q * (scale i ^ radiusPower m q)^m) * (2*H) / scale i) := by ring
    _ = 64^(m+1) * (average μ ν V / L) * (scale i ^ m * (2*H)) := by rw [hs]; field_simp
    _ ≤ _ := he
    _ = _ := by ring

theorem price (hinv : LocalInverse A m V) (hq : 1 < q) (hμ : Tails μ q M)
    (hν : Tails ν q M) (hL : 0 < L) (hB : Balanced m q M (average μ ν V) L)
    (i : ℕ) (hH : 0 < H) (hf : ∀ x, |f x| ≤ H)
    (hl : ∀ x y, |f x - f y| ≤ H / scale i * dist x y) :
    |delta (trunc μ L) (trunc ν L) (A.smooth (scale i) f)| ≤
      6 * (M/L^q) * H / scale i ^ critical m q := by
  exact window_price A.averages hμ hν hL (scale_pos i)
    (radius_range m hq (scale_pos i) (scale_unit i)) hH hf
    (price_core hinv hq hμ hν hL hB i hH hf hl)

end TruthMines.MomentSlicing
