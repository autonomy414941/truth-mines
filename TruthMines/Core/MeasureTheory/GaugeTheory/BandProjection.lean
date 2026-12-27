module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BandReweight
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Lower bounds on the affinity from a posterior sampling rule

The auxiliary randomness can include any number of successive draws.
Only the conditional first moments have to agree or be lower bounds.
The inputs permit hard restrictions and missing support.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity

open _root_.MeasureTheory MidbandAffinity ConditionalPrediction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private theorem geom {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hi : Integrable p ν) (hj : Integrable q ν)
    (hk : Integrable (fun y => Real.sqrt (p y*q y)) ν) :
    (∫ y, Real.sqrt (p y*q y) ∂ν) ≤ Real.sqrt ((∫ y, p y ∂ν)*(∫ y, q y ∂ν)) := by
  have h (t : ℝ) : 0 ≤ (∫ y, p y ∂ν)*(t*t) + (-2*(∫ y, Real.sqrt (p y*q y) ∂ν))*t +
      (∫ y, q y ∂ν) := by
    have h₁ := hi.mul_const (t*t)
    have h₂ := hk.const_mul (-2*t)
    have h₃ : Integrable (fun y => p y*(t*t)+(-2*t)*Real.sqrt (p y*q y)) ν := h₁.add h₂
    have g : 0 ≤ ∫ y, p y*(t*t) + (-2*t)*Real.sqrt (p y*q y) + q y ∂ν := by
      apply integral_nonneg
      intro y
      dsimp only [Pi.zero_apply]
      rw [Real.sqrt_mul (hp _)]
      linarith only [sq_nonneg (t*Real.sqrt (p y)-Real.sqrt (q y)),
        congrArg (fun a : ℝ => t^2*a) (Real.sq_sqrt (hp y)), Real.sq_sqrt (hq y)]
    rw [integral_add h₃ hj, integral_add h₁ h₂, integral_mul_const, integral_const_mul] at g
    linarith only [g]
  have h₀ := discrim_le_zero h
  unfold discrim at h₀
  exact (Real.le_sqrt (integral_nonneg fun _ => Real.sqrt_nonneg _)
    (mul_nonneg (integral_nonneg hp) (integral_nonneg hq))).mpr (by linarith only [h₀])

/-- A score whose calculation only requires the same conditional
simulation for both nonnegative likelihoods. -/
def score (μ : Measure X) (ν : Measure Y) (F G : X → Y → ℝ) :=
  ∫ x, ∫ y, Real.sqrt (F x y*G x y) ∂ν ∂μ

/-- F and G may be nonnegative averages of dependent conditional
replicates. Here x is the observed configuration and y the simulator
randomness. All three integrability hypotheses are for ordinary real
integrals. -/
theorem posterior {P Q : X → ℝ} {F G : X → Y → ℝ} {a b : ℝ}
    (hP : Law μ P) (hQ : Law μ Q) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ x y, 0 ≤ F x y) (hg : ∀ x y, 0 ≤ G x y)
    (hfi : ∀ᵐ x ∂μ, Integrable (F x) ν ∧ (∫ y, F x y ∂ν) ≤ a*P x)
    (hgi : ∀ᵐ x ∂μ, Integrable (G x) ν ∧ (∫ y, G x y ∂ν) ≤ b*Q x)
    (hfg : ∀ᵐ x ∂μ, Integrable (fun y => Real.sqrt (F x y*G x y)) ν)
    (hi : Integrable (fun x => ∫ y, Real.sqrt (F x y*G x y) ∂ν) μ) :
    score μ ν F G ^ 2 ≤ a*b*affinity μ P Q ^ 2 := by
  have he : score μ ν F G ≤ Real.sqrt (a*b)*affinity μ P Q := by
    unfold score affinity
    rw [← integral_const_mul]
    apply integral_mono_ae hi ((root_int hP hQ).const_mul _)
    filter_upwards [hfi,hgi,hfg] with x h₁ h₂ h₃
    apply (geom (hf x) (hg x) h₁.1 h₂.1 h₃).trans
    rw [← Real.sqrt_mul (mul_pos ha hb).le, mul_mul_mul_comm]
    exact Real.sqrt_le_sqrt (mul_le_mul h₁.2 h₂.2
      (integral_nonneg (hg x)) (mul_nonneg ha.le (hP.pos x)))
  have hn : 0 ≤ score μ ν F G :=
    integral_nonneg fun _ => integral_nonneg fun _ => Real.sqrt_nonneg _
  have hh := pow_le_pow_left₀ hn he 2
  rwa [mul_pow, Real.sq_sqrt (mul_pos ha hb).le] at hh

/-- The comparison is relative, even for small matched insertions. -/
theorem relative {p q r s : X → ℝ} {a b d : ℝ}
    (hp : Law μ p) (hq : Law μ q) (hr : Law μ r) (hs : Law μ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, a*(p x*q x) = b*(r x*s x))
    (h₁ : 1-d ≤ affinity μ p q ^ 2) (h₂ : 1-d ≤ affinity μ r s ^ 2) :
    a*(1-d) ≤ b ∧ b*(1-d) ≤ a := by
  have hd := congrArg (fun u : ℝ => u^2) (identity ha hb h)
  rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at hd
  have up {p q : X → ℝ} (h₃ : Law μ p) (h₄ : Law μ q) : affinity μ p q ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (integral_nonneg fun _ => Real.sqrt_nonneg _)
      (affinity_bounds h₃ h₄).2 2).trans_eq (one_pow _)
  exact ⟨(mul_le_mul_of_nonneg_left h₁ ha).trans
    (hd.trans_le (mul_le_of_le_one_right hb (up hr hs))),
    (mul_le_mul_of_nonneg_left h₂ hb).trans
    (hd.symm.trans_le (mul_le_of_le_one_right ha (up hp hq)))⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity
