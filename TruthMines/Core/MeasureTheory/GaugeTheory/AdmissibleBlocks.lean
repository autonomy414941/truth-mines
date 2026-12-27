module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Coupled block redraws on a restricted configuration space

The space X can be a strict subset of a product. We compare arbitrary pairs
in X without any path of admissible single-coordinate changes. A transport
plan may align the representatives of each pair independently provided its
integrals agree on the chosen class of test functions. The correlation
estimate uses conditional orthogonality only for blocks away from the
second test function. No separation property of the full kernels is needed.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.AdmissibleBlocks

open _root_.MeasureTheory Filter

variable {ι B X : Type*} [Fintype ι] [Fintype B] [MeasurableSpace X]

/-- A bounded discrepancy at each link. In applications it is an indicator
on the support, before optimizing over the gauge of the endpoints. -/
structure Cost (ι X : Type*) [Fintype ι] where
  d : ι → X → X → ℝ
  nonneg : ∀ i x y, 0 ≤ d i x y
  bounded : ∀ i x y, d i x y ≤ 1
  w : ι → ℝ
  pos : ∀ i, 0 ≤ w i

noncomputable def Cost.dist (c : Cost ι X) (x y : X) :=
  ∑ i, c.w i * c.d i x y

def Controlled (c : Cost ι X) (L : ℝ) (F : X → ℝ) :=
  ∀ x y, |F x - F y| ≤ L * c.dist x y

/-- A simultaneous endpoint plan. Only integrals against allowed tests need
to have the right differences. The array a includes unchanged links. -/
structure Plan (c : Cost ι X) (allowed : (X → ℝ) → Prop) (Q : (X → ℝ) → X → ℝ)
    (a : ι → ℝ) (x y : X) where
  μ : Measure (X × X)
  cost : Integrable (fun z : X × X => c.dist z.1 z.2) μ
  budget : ∫ z, c.dist z.1 z.2 ∂μ ≤ ∑ i, a i * c.d i x y
  diff : ∀ f, allowed f →
    Integrable (fun z : X × X => f z.1 - f z.2) μ ∧
    (∫ z, f z.1 - f z.2 ∂μ) = Q f x - Q f y

/-- Normalized update rates, block kernels and the averaged column test. -/
structure Scan (c : Cost ι X) (allowed : (X → ℝ) → Prop) (B : Type*) [Fintype B]
    (q : ℝ) where
  p : B → ℝ
  pos : ∀ b, 0 ≤ p b
  total : ∑ b, p b = 1
  Q : B → (X → ℝ) → X → ℝ
  a : B → ι → ℝ
  plan : ∀ b x y, Nonempty (Plan c allowed (Q b) (a b) x y)
  col : ∀ i, ∑ b, p b * a b i ≤ q * c.w i
  pres : ∀ f, allowed f → allowed (fun x => ∑ b, p b * Q b f x)

variable {c : Cost ι X} {allowed : (X → ℝ) → Prop} {L q : ℝ}
  {F G : X → ℝ} {ν : Measure X}

noncomputable def Scan.step (s : Scan c allowed B q) (f : X → ℝ) (x : X) :=
  ∑ b, s.p b * s.Q b f x

theorem transport (s : Scan c allowed B q) (hl : 0 ≤ L)
    (hf : allowed F) (h : Controlled c L F) :
    Controlled c (L*q) (s.step F) := by
  intro x y
  have hb (b : B) : |s.Q b F x - s.Q b F y| ≤ L * ∑ i, s.a b i * c.d i x y := by
    obtain ⟨π⟩ := s.plan b x y
    rw [← (π.diff F hf).2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (π.cost.const_mul L)
      (.of_forall fun z => ?_)).trans ?_
    · exact (Real.norm_eq_abs _).trans_le (h z.1 z.2)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left π.budget hl
  unfold Scan.step
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b, s.p b * (L * ∑ i, s.a b i * c.d i x y) := by
      refine Finset.sum_le_sum (fun b _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (s.pos b)]
      exact mul_le_mul_of_nonneg_left (hb b) (s.pos b)
    _ = L * ∑ i, (∑ b, s.p b * s.a b i) * c.d i x y := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ L * ∑ i, q * c.w i * c.d i x y := by
      apply mul_le_mul_of_nonneg_left _ hl
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (s.col i) (c.nonneg i x y)
    _ = _ := by simp only [Cost.dist, mul_assoc, ← Finset.mul_sum]

/-- One-step locality for a fixed centered second observable G. A disjoint
block gives zero by conditional expectation. Otherwise r bounds the sum of
weights in the resampled region. -/
structure Locality (ν : Measure X) (s : Scan c allowed B q) (G : X → ℝ)
    (r : B → ℝ) : Prop where
  centered : ∫ x, G x ∂ν = 0
  int : Integrable G ν
  ip : ∀ f, allowed f → Integrable (fun x => f x * G x) ν
  iq : ∀ b f, allowed f → Integrable (fun x => s.Q b f x * G x) ν
  localize : ∀ b f A, allowed f → 0 ≤ A → Controlled c A f →
    ((∫ x, f x * G x ∂ν) = ∫ x, s.Q b f x * G x ∂ν) ∧ 0 ≤ r b ∨
      ∀ x, |f x - s.Q b f x| ≤ A * r b

/-- An elementary telescoping estimate keeps the multiplicative constant
in the eventual bound independent of the initial diameter estimate. -/
theorem telescope {z : ℕ → ℝ} {A D : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ n, |z n| ≤ D*q^n) (d : ∀ n, |z n - z (n+1)| ≤ A*q^n) :
    |z 0| ≤ A/(1-q) := by
  have hp : 0 < 1-q := by linarith
  have he (n : ℕ) : |z 0| ≤ A/(1-q) * (1-q^n) + |z n| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := abs_sub_abs_le_abs_sub (z n) (z (n+1))
      have hi : A/(1-q) * (1-q^(n+1)) = A/(1-q) * (1-q^n) + A*q^n := by
        rw [pow_succ]
        have hz := div_mul_cancel₀ A hp.ne'
        linear_combination q^n * hz
      rw [hi]
      linarith [d n]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have hh := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).const_mul (A/(1-q))).add (ht.const_mul D)
  have hk := ge_of_tendsto hh (Eventually.of_forall fun n => (he n).trans
    (add_le_add le_rfl (h n)))
  simpa using hk

variable {s : Scan c allowed B q} {r : B → ℝ}

private theorem integral_bound {f : X → ℝ} {M : ℝ} (hg : Integrable G ν)
    (h : ∀ x, |f x| ≤ M) :
    |∫ x, f x * G x ∂ν| ≤ M * ∫ x, |G x| ∂ν := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hg.abs.const_mul M)
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

private theorem increment (loc : Locality ν s G r)
    (hl : 0 ≤ L) (hf : allowed F) (h : Controlled c L F) :
    |(∫ x, F x * G x ∂ν) - ∫ x, s.step F x * G x ∂ν| ≤
      L * (∑ b, s.p b * r b) * ∫ x, |G x| ∂ν := by
  let t := ∫ x, F x * G x ∂ν
  let z := fun b => ∫ x, s.Q b F x * G x ∂ν
  have step : (∫ x, s.step F x * G x ∂ν) = ∑ b, s.p b * z b := by
    simp only [Scan.step, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun b _ => (loc.iq b F hf).const_mul (s.p b)]
    simp only [integral_const_mul, z]
  have term (b : B) : |t-z b| ≤ L*r b * ∫ x, |G x| ∂ν := by
    rcases loc.localize b F L hf hl h with ⟨hg, hr⟩ | hd
    · change t = z b at hg
      rw [hg, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hl hr) (integral_nonneg fun x => abs_nonneg _)
    · unfold t z
      rw [← integral_sub (loc.ip F hf) (loc.iq b F hf)]
      simp_rw [← sub_mul]
      exact integral_bound (f := fun x => F x - s.Q b F x) loc.int hd
  rw [step]
  change |t - _| ≤ _
  have ht : t = ∑ b, s.p b * t := by rw [← Finset.sum_mul, s.total, one_mul]
  rw [ht, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  rw [← mul_sub, abs_mul, abs_of_nonneg (s.pos b)]
  exact (mul_le_mul_of_nonneg_left (term b) (s.pos b)).trans_eq (by ring)

/-- Covariance with a centered G. The cost bound only uses r on blocks
where G changes. The diameter ∑ w may diverge with volume without any
loss in this estimate. -/
theorem covariance [Nonempty X] (loc : Locality ν s G r)
    (hl : 0 ≤ L) (hq : 0 ≤ q) (hq' : q < 1) (hf : allowed F) (h : Controlled c L F) :
    |∫ x, F x * G x ∂ν| ≤
      (L * (∑ b, s.p b * r b) * ∫ x, |G x| ∂ν) / (1-q) := by
  let f := fun n : ℕ => s.step^[n] F
  have hc (n : ℕ) : allowed (f n) ∧ Controlled c (L*q^n) (f n) := by
    induction n with
    | zero => simpa [f] using And.intro hf h
    | succ n ih =>
      have he : f (n+1) = s.step (f n) := Function.iterate_succ_apply' _ _ _
      rw [he, pow_succ, ← mul_assoc]
      exact ⟨s.pres _ ih.1, transport s (mul_nonneg hl (pow_nonneg hq n)) ih.1 ih.2⟩
  apply telescope (z := fun n => ∫ x, f n x * G x ∂ν)
    (D := L * (∑ i, c.w i) * ∫ x, |G x| ∂ν) hq hq'
  · intro n
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have diff (x : X) : |f n x - f n x₀| ≤ (L*q^n) * ∑ i, c.w i := by
      refine ((hc n).2 x x₀).trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg hl (pow_nonneg hq n)))
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (c.pos i) (c.bounded i x x₀)
    have hu := integral_bound (f := fun x => f n x - f n x₀) loc.int diff
    simp only [sub_mul] at hu
    rw [integral_sub (loc.ip _ (hc n).1) (loc.int.const_mul (f n x₀)), integral_const_mul,
      loc.centered, mul_zero, sub_zero] at hu
    exact hu.trans_eq (by ring)
  · intro n
    have he : f (n+1) = s.step (f n) := Function.iterate_succ_apply' _ _ _
    rw [he]
    exact (increment loc (mul_nonneg hl (pow_nonneg hq n)) (hc n).1 (hc n).2).trans_eq (by ring)

end TruthMines.Core.MeasureTheory.GaugeTheory.AdmissibleBlocks
