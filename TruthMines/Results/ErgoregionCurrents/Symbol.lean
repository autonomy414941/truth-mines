module

public import TruthMines.Results.ErgoregionCurrents.Prolong
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A sign-definite divergence cannot see the unrestricted Bianchi
derivatives. Differentiating that cancellation in the polarization
direction kills the quadratic curvature coefficient on each wave. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Topology
namespace TruthMines.Results.ErgoregionCurrents

variable {J : Current} {F : Two} {C : Four} {Y : Five} {s : ℝ}

private def test (Y : Five) : (Four →L[ℝ] Vec) →L[ℝ] ℝ :=
  ∑ a, (ContinuousLinearMap.proj a : Vec →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Vec (Y a))

private theorem test_apply (Y : Five) (A : Four →L[ℝ] Vec) :
    test Y A = ∑ a, A (Y a) a := by
  simp [test]

theorem slope_zero {a b : ℝ} (h : ∀ r : ℝ, 0 ≤ a + r*b) : b = 0 := by
  by_contra hn
  have := h ((-1-a)/b)
  rw [div_mul_cancel₀ _ hn] at this
  linarith

private theorem variable_derivative (h : J.nonnegative s F) (hb : Bianchi Y)
    (hy : Y 4 = 0) : test Y (J.A (value s, F)) = 0 := by
  apply slope_zero (a := J.div s F 0 0)
  intro r
  have hz : Jet s F 0 (r • Y) := by
    refine ⟨Weyl.zero, hb.smul r, ?_⟩
    rw [Pi.smul_apply, hy, smul_zero, smul_zero]
    have z := (Jet.zero (s := s) (F := F)).stationary
    simpa only [Pi.zero_apply, smul_zero] using z
  have hv := h _ _ hz
  rw [test_apply, mul_sum]
  simp only [Current.div, Pi.smul_apply, Pi.zero_apply, map_zero, map_smul,
    smul_eq_mul, add_zero, sum_add_distrib] at hv ⊢
  exact hv

private theorem vary_F (hf : skew F) (hJ : J.regular s F)
    (h : ∀ᶠ G in 𝓝 F, skew G → J.nonnegative s G) (hb : Bianchi Y)
    (hy : Y 4 = 0) {B : Two} (hb' : skew B) :
    test Y (fderiv ℝ J.A (value s, F) (0,B)) = 0 := by
  let p : Data := (value s,F)
  let w : Data := (0,B)
  let c : ℝ → Data := fun r => p + r • w
  have hc : HasDerivAt c w 0 := by
    simpa only [one_smul, zero_add, c] using
      (hasDerivAt_const (0:ℝ) p).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const w)
  have ha : HasFDerivAt J.A (fderiv ℝ J.A p) (c 0) := by
    rw [show c 0 = p by simp [c]]
    exact hJ.2.hasFDerivAt
  have ht := (test Y).hasFDerivAt.comp_hasDerivAt 0 (ha.comp_hasDerivAt 0 hc)
  apply ht.unique
  apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
  have tc : Tendsto (fun r : ℝ => F + r • B) (𝓝 0) (𝓝 F) := by
    have co : Continuous (fun r : ℝ => F + r • B) := by fun_prop
    simpa [ContinuousAt] using co.continuousAt (x := 0)
  filter_upwards [tc.eventually h] with r hr
  have hs : skew (F + r • B) := by
    intro i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hf i j + r * hb' i j
  change test Y (J.A (c r)) = 0
  rw [show c r = (value s, F + r • B) by simp [c,p,w,Prod.smul_mk]]
  exact variable_derivative (hr hs) hb hy

theorem symbol_cancel (hf : skew F) (hJ : J.regular s F)
    (h : ∀ᶠ G in 𝓝 F, skew G → J.nonnegative s G) (hc : C ∈ tangentModes) :
    (∑ a, (fderiv ℝ J.A (value s, F) (0, s • C a 4)) C a) = 0 := by
  obtain ⟨ξ,B,hb,h4,hB,e⟩ := tangent_rate hc s
  have v := vary_F hf hJ h hb (by simp [symbol,h4]) hB
  rw [test_apply] at v
  refine Eq.trans (sum_congr rfl fun a _ => ?_) v
  have he : ((0, s • C a 4) : Data) = ξ a • (0,B) := by
    rw [e]
    simp [Prod.smul_mk]
  rw [he, map_smul, _root_.smul_apply]
  simp [symbol]

end TruthMines.Results.ErgoregionCurrents
