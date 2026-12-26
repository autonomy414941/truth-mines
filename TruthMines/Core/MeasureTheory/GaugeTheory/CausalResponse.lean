module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Interval control of a response in a finite causal kernel

A likelihood with log derivative S and log second derivative -V yields the
curvature integral of a fixed event against S² - V. The bounds below use
the information identity, so there is no factor two from a triangle bound.
A mesh can be used in both directions, for a fixed adverse response, or to
certify uniform upper bounds by handling each event separately.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CausalResponse

open _root_.MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The two integration-by-parts identities for a tilted spherical
coordinate imply a bound on its variance. The remainder term R is
nonnegative and increasing in X. Only monotonicity about its mean is
needed. For S³ take X = κ(1-u), R = X/(2(2κ-X)), and A = 3/2. -/
theorem variance_from_parts [IsProbabilityMeasure μ] {X R : Ω → ℝ} {m r A : ℝ}
    (hr : ∀ᵐ ω ∂μ, 0 ≤ R ω)
    (hmono : ∀ᵐ ω ∂μ, 0 ≤ (X ω-m)*(R ω-r))
    (hi : Integrable X μ) (hi' : Integrable R μ)
    (hv : Integrable (fun ω => (X ω-m)^2) μ)
    (hp : Integrable (fun ω => (X ω-m)*(X ω+R ω-A)) μ)
    (he : ∫ ω, X ω ∂μ = m)
    (h1 : ∫ ω, X ω + R ω ∂μ = A)
    (h2 : ∫ ω, (X ω-m)*(X ω+R ω-A) ∂μ = m) :
    ∫ ω, (X ω-m)^2 ∂μ ≤ A := by
  have ht : ∫ ω, (X ω-m)*(m+r-A) ∂μ = 0 := by
    rw [integral_mul_const, integral_sub hi (integrable_const _), he]
    simp
  rw [integral_add hi hi', he] at h1
  have hm : m ≤ A := by linarith [integral_nonneg_of_ae hr]
  have hb := integral_mono_ae (hv.add ((hi.sub (integrable_const m)).mul_const (m+r-A))) hp
    (by
      filter_upwards [hmono] with ω hω
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith)
  simp only [Pi.add_apply, Pi.sub_apply] at hb
  have hdm : Integrable (fun ω => X ω - m) μ := hi.sub (integrable_const m)
  rw [integral_add hv (hdm.mul_const (m+r-A)), ht, add_zero, h2] at hb
  exact hb.trans hm

/-- Information identity for a finite sequence of centered innovations. The
off-diagonal products integrate to zero by conditioning on the past. -/
theorem information {ι : Type*} [Fintype ι] {s v : ι → Ω → ℝ}
    (hi : ∀ i j, Integrable (fun ω => s i ω * s j ω) μ)
    (hv : ∀ i, Integrable (v i) μ)
    (hz : ∀ i j, i ≠ j → ∫ ω, s i ω * s j ω ∂μ = 0)
    (hd : ∀ i, ∫ ω, s i ω ^ 2 ∂μ = ∫ ω, v i ω ∂μ) :
    ∫ ω, (∑ i, s i ω) ^ 2 ∂μ = ∫ ω, ∑ i, v i ω ∂μ := by
  classical
  have hs (i : ι) : Integrable (fun ω => ∑ j, s i ω * s j ω) μ :=
    integrable_finsetSum _ (fun j _ => hi i j)
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hs i), integral_finsetSum _ (fun i _ => hv i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_eq_single i]
  · simp_rw [← sq]
    exact hd i
  · exact fun j _ h => hz i j (Ne.symm h)
  · simp

/-- A curvature bound for a bounded observation, taking the likelihood
second derivative formula and information identity as inputs. -/
theorem event_bound {g S V : Ω → ℝ} {M : ℝ}
    (hg : ∀ ω, g ω ∈ Icc (0 : ℝ) 1)
    (hv : ∀ ω, 0 ≤ V ω)
    (hi : Integrable (fun ω => g ω * (S ω ^ 2 - V ω)) μ)
    (hs : Integrable (fun ω => S ω ^ 2) μ) (hv' : Integrable V μ)
    (he : ∫ ω, S ω ^ 2 ∂μ = ∫ ω, V ω ∂μ)
    (hm : ∫ ω, V ω ∂μ ≤ M) :
    |∫ ω, g ω * (S ω ^ 2 - V ω) ∂μ| ≤ M := by
  apply abs_le.mpr
  constructor
  · calc
      -M ≤ ∫ ω, -V ω ∂μ := by rw [integral_neg]; exact neg_le_neg hm
      _ ≤ _ := by
        apply integral_mono hv'.neg hi
        intro ω
        dsimp
        nlinarith [mul_nonneg (hg ω).1 (sq_nonneg (S ω)),
          mul_nonneg (sub_nonneg.mpr (hg ω).2) (hv ω)]
  · calc
      _ ≤ ∫ ω, S ω ^ 2 ∂μ := by
        apply integral_mono hi hs
        intro ω
        dsimp
        nlinarith [mul_nonneg (hg ω).1 (hv ω),
          mul_nonneg (sub_nonneg.mpr (hg ω).2) (sq_nonneg (S ω))]
      _ ≤ M := he.trans_le hm

/-- One-sided curvature control on a closed interval suffices to turn endpoint
upper bounds into bounds on the whole interval, with quadratic mesh error. -/
theorem mesh_upper {f : ℝ → ℝ} {a b x C : ℝ} (hx : x ∈ Icc a b)
    (hc : 0 ≤ C) (hd : Differentiable ℝ f) (hd' : Differentiable ℝ (deriv f))
    (hl : ∀ y ∈ Icc a b, -C ≤ deriv (deriv f) y) :
    f x ≤ max (f a) (f b) + C * (b - a) ^ 2 / 8 := by
  let u := fun y : ℝ => f y + C / 2 * (y - a) * (y - b)
  have hu (y : ℝ) : HasDerivAt u
      (deriv f y + (C/2 * 1 * (y-b) + C/2 * (y-a) * 1)) y := by
    exact (hd y).hasDerivAt.add ((((hasDerivAt_id' y).sub_const a).const_mul
      (C/2)).mul ((hasDerivAt_id' y).sub_const b))
  have he : deriv u = fun y => deriv f y + (C/2 * 1 * (y-b) + C/2 * (y-a) * 1) :=
    funext fun y => (hu y).deriv
  have hu' (y : ℝ) : HasDerivAt (deriv u) (deriv (deriv f) y + C) y := by
    rw [he]
    have d := (hd' y).hasDerivAt.add ((((hasDerivAt_id' y).sub_const b).const_mul
      (C/2*1)).add ((((hasDerivAt_id' y).sub_const a).const_mul (C/2)).mul_const 1))
    convert d using 1
    ring
  have hconv : ConvexOn ℝ (Icc a b) u := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
      (fun y _ => (hu y).differentiableAt.differentiableWithinAt)
      (fun y _ => (hu' y).differentiableAt.differentiableWithinAt)
    intro y hy
    change 0 ≤ deriv (deriv u) y
    rw [(hu' y).deriv]
    linarith [hl y hy]
  have hab := hx.1.trans hx.2
  have h := hconv.le_max_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hx
  simp only [u, sub_self, zero_mul, mul_zero, add_zero] at h
  linarith [mul_nonneg hc (sq_nonneg (2*x-a-b))]

/-- The dual lower test, for one fixed observable and fixed adverse pairs. -/
theorem mesh_lower {f : ℝ → ℝ} {a b x C : ℝ} (hx : x ∈ Icc a b)
    (hc : 0 ≤ C) (hd : Differentiable ℝ f) (hd' : Differentiable ℝ (deriv f))
    (hl : ∀ y ∈ Icc a b, deriv (deriv f) y ≤ C) :
    min (f a) (f b) - C * (b - a) ^ 2 / 8 ≤ f x := by
  have e : deriv (-f) = -(deriv f) := funext fun y => (hd y).hasDerivAt.neg.deriv
  have h := mesh_upper (f := -f) hx hc hd.neg (by rw [e]; exact hd'.neg)
    (by intro y hy; rw [e, (hd' y).hasDerivAt.neg.deriv]; exact neg_le_neg (hl y hy))
  simp only [Pi.neg_apply] at h
  have t : max (-f a) (-f b) ≤ -min (f a) (f b) :=
    max_le (neg_le_neg (min_le_left _ _)) (neg_le_neg (min_le_right _ _))
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.CausalResponse
