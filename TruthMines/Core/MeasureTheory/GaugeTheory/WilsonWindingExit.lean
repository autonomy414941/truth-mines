module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SheetWitness
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge

/-!
# From one-sided sheet obstructions to a Wilson transfer estimate

The comparison law at the final scale need not be reflection positive.
The first test can be used with repeated or winding terms on the
interaction list. The second test needs two separated seams and uses
only connection probabilities in the two diagonal ensembles.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonWindingExit

open _root_.MeasureTheory SheetSwitch WilsonSlabExit WilsonShapeTwo

variable {P Q : Pair} {e p : ℝ}

/-- General bounds can use the exponential threshold directly, without
rounding a small probability twice. -/
theorem threshold {a : ℝ} (h : (1-p)*Q.small^2 ≤ Q.big)
    (hp : 1 ≤ (1-p)*Real.exp a) : Q.excess ≤ a := by
  have u := mul_le_mul_of_nonneg_right hp (sq_nonneg Q.small)
  have v := mul_le_mul_of_nonneg_right h (Real.exp_pos a).le
  apply (Real.log_le_iff_le_exp (div_pos (pow_pos Q.s 2) Q.b)).mpr
  apply (div_le_iff₀ Q.b).mpr
  linarith only [u,v]

theorem threshold_two {a : ℝ} (h : (1-p)*(Q.small^2)^2 ≤ Q.big^2)
    (hp : 1 ≤ (1-p)*Real.exp (a+a)) : Q.excess ≤ a := by
  have u := mul_le_mul_of_nonneg_right hp (sq_nonneg (Q.small^2))
  have v := mul_le_mul_of_nonneg_right h (Real.exp_pos (a+a)).le
  rw [Real.exp_add] at u v
  apply (Real.log_le_iff_le_exp (div_pos (pow_pos Q.s 2) Q.b)).mpr
  apply (div_le_iff₀ Q.b).mpr
  apply (sq_le_sq₀ (sq_nonneg _) (mul_pos (Real.exp_pos _) Q.b).le).mp
  linarith only [u,v]

variable {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J] [DecidableEq J]
  {E : J → Type*} {A : System X I J E} {μ : I → Measure X} [∀ i, SigmaFinite (μ i)]

structure Cover (A : System X I J E) (μ : I → Measure X) (Q : Pair) : Prop where
  mw : ∀ j, Measurable (A.part j).w
  mm : ∀ j, Measurable (A.part j).m
  finite : ∀ b, Integrable (A.total b) (ground μ)
  short : (∫ y, A.single y ∂Measure.pi μ) = Q.small
  long : (∫ x, A.total true x ∂ground μ) = Q.big

theorem Cover.lower (h : Cover A μ Q)
    (hp : A.conflict μ false ≤ p * Q.small^2) : (1-p)*Q.small^2 ≤ Q.big := by
  rw [← h.short, ← h.long]
  rw [← h.short] at hp
  exact A.one_sided μ (fun b => A.term_integrable h.mw h.mm b (h.finite b)) hp

theorem Cover.test (h : Cover A μ Q) (hp : A.conflict μ false ≤ 0.0243 * Q.small^2) :
    Q.excess ≤ 0.025 :=
  threshold (h.lower hp) (by
    have hw := Real.add_one_le_exp 0.025
    linarith only [hw])

theorem Cover.list_test (h : Cover A μ Q) {r : J → ℝ} (hr : A.Price false r)
    {W : Finset (Finset J)} (hw : System.Covers A.Winding W)
    (hp : (∑ R ∈ W, ∏ j ∈ R, r j) ≤ 0.0243) : Q.excess ≤ 0.025 := by
  have hv := A.conflict_bound μ hr hw (A.term_integrable h.mw h.mm false (h.finite _))
  rw [h.short] at hv
  exact h.test (hv.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _)))

variable {U V : Set I} {f g : Bool → (I → X) → ℝ}

structure Joins (A : System X I J E) (μ : I → Measure X) (Q : Pair)
    (U V : Set I) (f g : Bool → (I → X) → ℝ) : Prop where
  left : ∀ i, Reads U (f i)
  right : ∀ i, Reads V (g i)
  pf : ∀ i x, 0 ≤ f i x
  pg : ∀ i x, 0 ≤ g i x
  finite : ∀ c S, Integrable (fun x => A.term false S x * System.gates f g c x) (ground μ)
  diag : A.joint μ f g false false * A.joint μ f g true true = (Q.small^2)^2
  off : A.joint μ f g false true * A.joint μ f g true false = Q.big^2

theorem Joins.lower (h : Joins A μ Q U V f g)
    (hp : A.joined μ U V f g false ≤ p * (Q.small^2)^2) : (1-p)*(Q.small^2)^2 ≤ Q.big^2 := by
  rw [← h.diag, ← h.off]
  rw [← h.diag] at hp
  exact A.join_lower μ h.left h.right h.pf h.pg h.finite hp

theorem Joins.test (h : Joins A μ Q U V f g)
    (hp : A.joined μ U V f g false ≤ 0.048 * (Q.small^2)^2) : Q.excess ≤ 0.025 := by
  apply threshold_two (h.lower hp)
  have hw := Real.add_one_le_exp 0.025
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.025+1) hw 2
  rw [Real.exp_add]
  linarith only [ht]

theorem transport (h : Q.excess ≤ 0.025) (hm : Match P Q e) (he : e ≤ 0.005) :
    P.excess ≤ 0.03 := by
  linarith only [h, hm.transport, he]

variable {N t L n : ℕ} [NeZero t] [NeZero L] [NeZero n] {β r : ℝ}

theorem exit (hβ : 0 ≤ β) (h : Q.excess ≤ 0.025)
    (hm : Match (original N β t) Q e) (he : e ≤ 0.005)
    (hr : 0 < r) (ht : r*(t:ℝ) ≤ 0.0158) (hL : 2*t ≤ L) (hn : L ≤ n) :
    Separated N hβ L L L (Real.exp (-r)) ∧ Real.exp (-r) < 1 ∧
    ratio N β n L L L - 1 ≤ Real.exp (-r*n) :=
  spectrum_and_trace hβ (show seam N β t ≤ 0.03 from transport h hm he) hr ht hL hn

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonWindingExit
