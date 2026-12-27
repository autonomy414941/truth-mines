module

public import TruthMines.Results.RingSpinMoments.RayCurvature
public import TruthMines.Results.RingSpinMoments.Statement.Spin
import Mathlib.Tactic.Ring

/-! Changing the sign of the complex test direction by real spatial inversion. -/
@[expose] public noncomputable section
open Filter PowerSeries
open scoped Topology ContDiff
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


lemma reflected_pd {f g : FieldFn}
    (h : ∀ᶠ p in 𝓝 (0 : Point), value (-p) f = value p g) (v : Point) :
    ∀ᶠ p in 𝓝 (0 : Point), value (-p) (pd (-v) f) = value p (pd v g) := by
  have he : (f.val ∘ (fun p => -p)) =ᶠ[𝓝 (0 : Point)] g.val := h
  filter_upwards [he.fderiv (𝕜 := ℝ)] with p hp
  have hd : DifferentiableAt ℝ (fun q : Point => -q) p := differentiableAt_id.neg
  rw [value_pd,value_pd,← hp, fderiv_comp _ ((smooth_val f).differentiable (by simp) _) hd]
  simp [fderiv_fun_neg (f := fun x : Point => x)]

lemma reflected_jet {f g : FieldFn}
    (h : ∀ᶠ p in 𝓝 (0 : Point), value (-p) f = value p g) (n : Vec) :
    jet (-n) f = jet n g := by
  ext k
  induction k generalizing f g with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,constant_jet,constant_jet]
    simpa using h.self_of_nhds
  | succ k ih =>
    have hk : (k : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    apply mul_right_cancel₀ hk
    rw [← coeff_derivative, ← coeff_derivative, ← jet_dir, ← jet_dir]
    apply ih
    filter_upwards [reflected_pd h (realPart n),reflected_pd h (imagPart n)]
      with p hr hi
    have er : realPart (-n) = -realPart n := by funext i; simp [realPart]
    have ei : imagPart (-n) = -imagPart n := by funext i; simp [imagPart]
    simp only [dir, er,ei, Derivation.add_apply,Derivation.smul_apply,map_add,map_smul,hr,hi]

lemma Reversal.entry {A : Potential} (ha : Reversal A)
    (n z : Vec) (k : ℕ) (a b : Axis) :
    term (-n) k (along A z) a b =
      -(parity a * parity b) * term n k (along A z) a b := by
  let c := -(parity a * parity b)
  have h : ∀ᶠ p in 𝓝 (0 : Point),
      value (-p) (along A z a b) = value p (c • along A z a b) := by
    filter_upwards [ha] with p hp
    simp only [along, Matrix.sum_apply, Matrix.smul_apply, map_smul,map_sum,
      Finset.smul_sum,hp,smul_eq_mul,c]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [term_apply, term_apply, reflected_jet h n, map_smul, coeff_smul]
  rfl

end Kelvin

end TruthMines.Results.RingSpinMoments
