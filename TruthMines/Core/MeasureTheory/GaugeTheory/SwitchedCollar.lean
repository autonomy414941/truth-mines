module

public import TruthMines.Core.MeasureTheory.GaugeTheory.AdmissibleBlocks
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Conditional covariance for a stationary step with nonlocal randomness

Split one update into two independent outputs by keeping disjoint sets
of noise coordinates and replacing the others. The split can be different
for each pair of supports. Its errors are measured in the same costs as
the two contraction estimates. This avoids exact finite propagation when
an update occasionally reads a very large neighborhood.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SwitchedCollar

open _root_.MeasureTheory AdmissibleBlocks

/-- The inactive part of the split has constant weight. -/
theorem inactive (u c : ℝ) : Real.exp (-u) * (1 - (1 - Real.exp (u-c))) =
    Real.exp (-c) := by
  rw [sub_sub_cancel, ← Real.exp_add]
  congr 1
  ring

theorem flag_bound {u c b : ℝ} (hu : u ≤ c) (hb : c-u ≤ b) :
    1 - Real.exp (u-c) ∈ Set.Icc (0 : ℝ) b := by
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu)),
    by linarith [Real.add_one_le_exp (u-c)]⟩

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]
  {c d : Cost ι X} {K : (X → ℝ) → X → ℝ} {allowed : (X → ℝ) → Prop}
  {f g : X → ℝ} {a b L M q : ℝ}

/-- The first component has the law of one update. The other two
components have independent copies of this law. It suffices to check
the resulting difference of integrals on the invariant test class. -/
structure Split (c d : Cost ι X) (K : (X → ℝ) → X → ℝ)
    (allowed : (X → ℝ) → Prop) (x : X) (a b : ℝ) where
  μ : Measure (X × X × X)
  first : Integrable (fun z : X × X × X => c.dist z.1 z.2.1) μ
  second : Integrable (fun z : X × X × X => d.dist z.1 z.2.2) μ
  left : ∫ z, c.dist z.1 z.2.1 ∂μ ≤ a
  right : ∫ z, d.dist z.1 z.2.2 ∂μ ≤ b
  diff : ∀ f g, allowed f → allowed g →
    (∫ z, f z.1 * g z.1 - f z.2.1 * g z.2.2 ∂μ) = K (f*g) x - K f x * K g x

theorem conditional {x : X} (s : Split c d K allowed x a b)
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hq : 0 ≤ q)
    (hf : allowed f) (hg : allowed g)
    (hfc : Controlled c (L*q) f) (hgc : Controlled d (M*q) g)
    (hfu : ∀ y, |f y| ≤ L) (hgu : ∀ y, |g y| ≤ M) :
    |K (f*g) x - K f x * K g x| ≤ L*M*(a+b)*q := by
  rw [← s.diff f g hf hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((s.first.add s.second).const_mul (L*M*q))
    (.of_forall fun z => ?_)).trans ?_
  · simp only [Real.norm_eq_abs, Pi.add_apply]
    have e : f z.1 * g z.1 - f z.2.1 * g z.2.2 =
        (f z.1-f z.2.1)*g z.1 + f z.2.1*(g z.1-g z.2.2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hfc _ _) (hgu _) (abs_nonneg _)
      ((abs_nonneg _).trans (hfc _ _)))
      (mul_le_mul (hfu _) (hgc _ _) (abs_nonneg _) hl)).trans_eq ?_
    ring
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add s.first s.second]
    exact (mul_le_mul_of_nonneg_left (add_le_add s.left s.right)
      (mul_nonneg (mul_nonneg hl hm) hq)).trans_eq (by ring)

/-- Basic stationary-step facts, allowing different costs for the two
observables. Use AdmissibleBlocks.transport for the contract obligations. -/
structure Stationary (ν : Measure X) (K : (X → ℝ) → X → ℝ)
    (allowed : (X → ℝ) → Prop) : Prop where
  pres : ∀ f, allowed f → allowed (K f)
  prod : ∀ f g, allowed f → allowed g → allowed (f*g)
  finite : ∀ f, allowed f → Integrable f ν
  stationary : ∀ f, allowed f → ∫ x, K f x ∂ν = ∫ x, f x ∂ν
  bound : ∀ f L, allowed f → (∀ x, |f x| ≤ L) → ∀ x, |K f x| ≤ L

def Contracts (c : Cost ι X) (K : (X → ℝ) → X → ℝ)
    (allowed : (X → ℝ) → Prop) (q : ℝ) :=
  ∀ f A, allowed f → 0 ≤ A → Controlled c A f → Controlled c (A*q) (K f)

variable {ν : Measure X}

theorem iterate (h : Stationary ν K allowed) (hl : 0 ≤ L) (hq : 0 ≤ q)
    (hc : Contracts c K allowed q) (hf : allowed f) (hfc : Controlled c L f)
    (hfu : ∀ x, |f x| ≤ L) (n : ℕ) :
    allowed (K^[n] f) ∧ Controlled c (L*q^n) (K^[n] f) ∧ ∀ x, |K^[n] f x| ≤ L := by
  induction n with
  | zero => simpa using And.intro hf (And.intro hfc hfu)
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact ⟨h.pres _ ih.1, hc _ _ ih.1 (mul_nonneg hl (pow_nonneg hq n)) ih.2.1,
      h.bound _ L ih.1 ih.2.2⟩

private theorem centered [IsProbabilityMeasure ν] (hf : Integrable f ν) (h : Controlled c L f)
    (hl : 0 ≤ L) (x : X) : |f x - ∫ y, f y ∂ν| ≤ L * ∑ i, c.w i := by
  have he : f x - ∫ y, f y ∂ν = ∫ y, f x - f y ∂ν := by
    rw [integral_sub (integrable_const _) hf]
    simp
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (L * ∑ i, c.w i))
    (.of_forall fun y => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  refine (h x y).trans (mul_le_mul_of_nonneg_left ?_ hl)
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (c.pos i) (c.bounded i x y)

/-- A one-step independent split replaces the exact disjoint-support
identity of a finite-range sweep. The final covariance estimate has no
diameter factor. -/
theorem covariance [IsProbabilityMeasure ν] (h : Stationary ν K allowed)
    (split : ∀ x, Nonempty (Split c d K allowed x a b))
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hq : 0 ≤ q) (hq' : q < 1)
    (hc : Contracts c K allowed q) (hd : Contracts d K allowed q)
    (hf : allowed f) (hg : allowed g) (hfc : Controlled c L f) (hgc : Controlled d M g)
    (hfu : ∀ y, |f y| ≤ L) (hgu : ∀ y, |g y| ≤ M) :
    |(∫ x, (f*g) x ∂ν) - (∫ x, f x ∂ν) * ∫ x, g x ∂ν| ≤ L*M*(a+b)/(1-q) := by
  let z := fun n : ℕ => (∫ x, (K^[n] f * K^[n] g) x ∂ν) -
    (∫ x, K^[n] f x ∂ν) * ∫ x, K^[n] g x ∂ν
  have ff := iterate h hl hq hc hf hfc hfu
  have gg := iterate h hm hq hd hg hgc hgu
  apply telescope (z := z) (D := L * (∑ i, c.w i) * M) hq hq'
  · intro n
    let A := ∫ x, K^[n] f x ∂ν
    have hfg : Integrable (fun x => K^[n] f x * K^[n] g x) ν := h.finite _ (h.prod _ _ (ff n).1 (gg n).1)
    have he : z n = ∫ x, (K^[n] f x - A)*K^[n] g x ∂ν := by
      simp only [sub_mul]
      rw [integral_sub hfg ((h.finite _ (gg n).1).const_mul A), integral_const_mul]
      rfl
    rw [he, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (L * (∑ i, c.w i) * M * q^n))
      (.of_forall fun x => ?_)).trans (by simp)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have H := centered (h.finite _ (ff n).1) (ff n).2.1 (mul_nonneg hl (pow_nonneg hq n)) x
    exact (mul_le_mul H ((gg n).2.2 x) (abs_nonneg _) ((abs_nonneg _).trans H)).trans_eq
      (by ring)
  · intro n
    have hfg := h.prod _ _ (ff n).1 (gg n).1
    have hf'g' := h.prod _ _ (h.pres _ (ff n).1) (h.pres _ (gg n).1)
    have he : z n - z (n+1) = ∫ x,
        K (K^[n] f * K^[n] g) x - (K (K^[n] f) * K (K^[n] g)) x ∂ν := by
      unfold z
      rw [integral_sub (h.finite _ (h.pres _ hfg)) (h.finite _ hf'g'), h.stationary _ hfg,
        Function.iterate_succ_apply', Function.iterate_succ_apply' K n g,
        h.stationary _ (ff n).1, h.stationary _ (gg n).1]
      ring
    rw [he, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (L*M*(a+b)*q^n))
      (.of_forall fun x => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact conditional (split x).some hl hm (pow_nonneg hq n) (ff n).1 (gg n).1
      (ff n).2.1 (gg n).2.1 (ff n).2.2 (gg n).2.2

end TruthMines.Core.MeasureTheory.GaugeTheory.SwitchedCollar
