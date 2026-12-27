module

public import TruthMines.Results.RingSpinMoments.ChartMap
import Mathlib.Tactic.Ring

/-! A polynomial divided by a denominator nonzero at infinity
gives a real smooth component in the physical Cartesian frame. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


def realField (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) : FieldFn :=
  ⟨fun p => (f p : ℂ), Complex.ofRealCLM.contDiff.comp hf⟩

def RealValue (f : FieldFn) : Prop := ∀ p, ((value p f).re : ℂ) = value p f

lemma real_field (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) : RealValue (realField f hf) :=
  fun _ => rfl

lemma smooth_polynomial (p : Pol) :
    ∃ f : Point → ℝ, ∃ hf : ContDiff ℝ ∞ f,
      pack (realField f hf) = place p ∧ f 0 = origin p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f,hf,he,hf0⟩ := hp
    obtain ⟨g,hg,hi,hg0⟩ := hq
    refine ⟨f+g,hf.add hg,?_,by simp [hf0,hg0]⟩
    rw [map_add,← he,← hi,← map_add]
    apply congrArg pack
    exact value_ext fun _ => Complex.ofReal_add _ _
  | monomial n a =>
    obtain ⟨f,hf,rfl⟩ := Chart.lift a
    rw [← C_mul_X_pow_eq_monomial]
    refine ⟨fun p => f (diffRadius p) * sumRadius p ^ n,
      (hf.comp diff_smooth).mul (sum_smooth.pow _),?_,by simp [origin]⟩
    rw [map_mul,place_C,map_pow,place_X]
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun p => ?_
    change ((f (diffRadius p)*sumRadius p^n:ℝ) : ℂ) = (f (diffRadius p):ℂ) * (sumRadius p:ℂ)^n
    push_cast
    rfl

lemma quotient (p d : Pol) (h : origin d ≠ 0) :
    ∃ f : FieldFn, RealValue f ∧ place d * pack f = place p := by
  obtain ⟨a,ha,hae,_⟩ := smooth_polynomial p
  obtain ⟨b,hb,hbe,h0⟩ := smooth_polynomial d
  have hn := (hb.continuous.continuousAt (x := 0)).eventually_ne
    (show b 0 ≠ 0 by rw [h0]; exact h)
  obtain ⟨z,hz,he⟩ := extension (f := fun p => a p / b p)
    (hn.mono fun x hx => ha.contDiffAt.div hb.contDiffAt hx)
  refine ⟨realField z hz,real_field _ _,?_⟩
  rw [← hae,← hbe,← map_mul]
  apply Germ.coe_eq.mpr
  filter_upwards [he,hn] with x hx hne
  change (b x : ℂ) * z x = a x
  rw [hx,← Complex.ofReal_mul,mul_div_cancel₀ _ hne]

lemma place_unit {d : Pol} (h : origin d ≠ 0) : IsUnit (place d) := by
  obtain ⟨z,_,hz⟩ := quotient 1 d h
  rw [map_one] at hz
  exact isUnit_iff_exists_inv.mpr ⟨_,hz⟩

end Chart

end TruthMines.Results.RingSpinMoments
