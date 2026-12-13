module

public import TruthMines.SphericalSlicing.Sheets
public import TruthMines.SphericalSlicing.Differences

/-!
# Realizing alternating differences with probability measures

Start with two reflected offsets. At each step mix a law with the
opposite law at the next offset. This implements the binomial
coefficients while keeping positivity and total mass built in.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

variable {A : Type*} [MeasurableSpace A]

def half (P Q : Measure A) := (2 : ℝ≥0∞)⁻¹ • (P + Q)

instance half_probability (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (half P Q) := by
  constructor
  simp [half]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]

lemma half_integral (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : A → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ t, |f t| ≤ B) :
    (∫ x, f x ∂half P Q) = ((∫ x, f x ∂P) + (∫ x, f x ∂Q))/2 := by
  rw [half, integral_smul_measure,
    integral_add_measure (int_bounded hm hb) (int_bounded hm hb)]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def mix (a : S) (ε : ℝ) : ℕ → ℝ → Bool → Measure (S)
  | 0, t, b => layer a (if b then t else -t)
  | k+1, t, b => half (mix a ε k t b) (mix a ε k (t+ε) (!b))

instance mix_probability (a : S) (ε : ℝ) (k : ℕ) (t : ℝ) (b : Bool) :
    IsProbabilityMeasure (mix a ε k t b) := by
  induction k generalizing t b with
  | zero => rw [mix]; infer_instance
  | succ k ih =>
    rw [mix]
    exact @half_probability _ _ _ _ (ih _ _) (ih _ _)

lemma mix_gap (a : S) (ε : ℝ) (k : ℕ) (t : ℝ) {f : S → ℝ}
    (hm : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (2:ℝ)^k * gap (mix a ε k t true) (mix a ε k t false) f =
      delta k ε (fun s => gap (layer a s) (layer a (-s)) f) t := by
  induction k generalizing t with
  | zero => simp [mix, delta]
  | succ k ih =>
    simp only [delta, mix, Bool.not_true, Bool.not_false]
    rw [← ih, ← ih]
    simp only [gap, half_integral _ _ hm hb, pow_succ]
    ring

end TruthMines.SphericalSlicing.Sharp
