module
public import TruthMines.Results.VacuumCharacteristicRigidity.RayGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cross-focusing and the cancellation at the rim -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
variable {A : Marking M} {S : Set M} {d ε : ℝ} {p : M}
  (H : Band A S d ε) {γ : ℝ → M} (G : Generator A S d γ)

namespace Marking
def flux (A : Marking M) (x : M) := A.m x * A.l x
def corrected (A : Marking M) (x : M) := A.e x - A.l x + A.flux x
end Marking

theorem exp_small {x : ℝ} (h : x ≤ 1/2) : Real.exp x ≤ 2 := by
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at b
  linarith only [b,mul_le_mul_of_nonneg_left h (Real.exp_pos x).le]

namespace Generator
include G

theorem src {t ε w : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hd : 0 < d) (he : d ≤ ε)
    (hw : A.z (γ t)*|w| ≤ 16*ε) :
    |speedR d t * w| ≤ 64*ε^4*(1-t)^2 := by
  have hp := hd.trans_le he
  have h := pow_le_pow_left₀ hd.le he 3
  rw [abs_mul,abs_of_pos (speed_pos hd ht)]
  rw [G.location _ ht] at hw
  have a := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*d*(d*(1-t))^2 by positivity)
  have b := mul_le_mul_of_nonneg_right h (show 0 ≤ ε*(1-t)^2 by positivity)
  unfold speedR
  linarith only [a,b]

theorem flux_rate {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (E : Equations A ε (γ t)) :
    HasDerivAt (A.flux ∘ γ) (A.m (γ t) * (speedR d t * E.W)) t := by
  have h := ((G.along ht E.f).exp).mul (G.along ht E.l)
  convert h using 1
  · rfl
  · simp only [Marking.m,Function.comp_apply]
    ring

theorem corrected_rate {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (E : Equations A ε (γ t)) :
    HasDerivAt (A.corrected ∘ γ)
      (speedR d t * E.Q + A.m (γ t) * (speedR d t * E.W)) t :=
  (G.along ht E.shift).add (G.flux_rate ht E)

include H

theorem relative {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (h : s ≤ t) : A.m (γ t) ≤ 2*A.m (γ s) := by
  have h' := exp_small (x := A.f (γ t) - A.f (γ s)) (by
    linarith only [G.log_step H hs ht h,H.four,H.sq,H.at_most])
  rw [Real.exp_sub] at h'
  exact (div_le_iff₀ (Real.exp_pos _)).mp h'

theorem reciprocal {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : A.n (γ t) ≤ 2 :=
  exp_small (by linarith only [G.trace_floor H ht,H.four,H.sq,H.at_most])

theorem flux_step {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (hst : s ≤ t) :
    |A.flux (γ t) - A.flux (γ s)| ≤ 128*ε^4*A.m (γ s) := by
  have b : |(A.flux ∘ γ) t - (A.flux ∘ γ) s| ≤ 128*ε^4*A.m (γ s)*(t-s) := by
    refine two_sided hst fun u hu => ?_
    have xu : u ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans hu.1,hu.2.trans_lt ht.2⟩
    obtain ⟨E⟩ := H.laws _ (G.stays xu)
    refine ⟨_,G.flux_rate xu E,?_⟩
    rw [abs_mul, abs_of_pos (A.m_pos _)]
    have h1 := G.src xu H.width H.small E.bW
    have h2 : (1-u)^2 ≤ 1 := by nlinarith [xu.1,xu.2]
    have h3 := h1.trans (mul_le_of_le_one_right (by positivity) h2)
    linarith only [mul_le_mul (G.relative H hs xu hu.1) h3 (abs_nonneg _)
      (mul_nonneg zero_le_two (A.m_pos _).le)]
  exact b.trans (mul_le_of_le_one_right (mul_nonneg (by positivity) (A.m_pos _).le)
    (by linarith [ht.2,hs.1]))

theorem corrected_limit : Tendsto (A.corrected ∘ γ) (𝓝[<] 1) (𝓝 0) := by
  have hm : Tendsto (A.m ∘ γ) (𝓝[<] 1) (𝓝 1) := by
    simpa only [Real.exp_zero] using! (Real.continuous_exp.tendsto 0).comp G.area
  have h1 : Tendsto (fun t => 1-(A.m ∘ γ) t) (𝓝[<] 1) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hm
  let u := fun t => A.e (γ t) - A.l (γ t)
  have hu : IsBoundedUnder (· ≤ ·) (𝓝[<] 1) (norm ∘ u) := by
    refine ⟨64*ε^4+|u 0|,?_⟩
    change ∀ᶠ t in 𝓝[<] (1:ℝ), ‖u t‖ ≤ 64*ε^4+|u 0|
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have he : |u t - u 0| ≤ 64*ε^4*(t-0) := by
      refine two_sided ht.1.le fun s hs => ?_
      have xs : s ∈ Ico (0:ℝ) 1 := ⟨hs.1,hs.2.trans_lt ht.2⟩
      obtain ⟨E⟩ := H.laws _ (G.stays xs)
      refine ⟨_,G.along xs E.shift,(G.src xs H.width H.small E.bQ).trans ?_⟩
      exact mul_le_of_le_one_right (by positivity) (by nlinarith [xs.1,xs.2])
    rw [Real.norm_eq_abs]
    linarith only [abs_sub_abs_le_abs_sub (u t) (u 0),he,
      mul_le_of_le_one_right (show 0 ≤ 64*ε^4 by positivity) (show t-0 ≤ 1 by linarith [ht.2])]
  have he := (h1.zero_mul_isBoundedUnder_le hu).add (hm.mul G.longitudinal)
  simp only [mul_zero,add_zero] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  simp only [Marking.corrected,Marking.flux,u,Function.comp_apply]
  ring

/-- The area-transport defect is small relative to the local area.
The area at the other end of the generator has no prescribed bound. -/
theorem corrected_le {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    |A.corrected (γ s)| ≤ 256*ε^4 * A.m (γ s) * (1-s)^3 := by
  have hx : 1 ≤ 2*A.m (γ s) := by
    simpa only [Marking.nm] using
      mul_le_mul_of_nonneg_right (G.reciprocal H hs) (A.m_pos (γ s)).le
  have h : |(A.corrected ∘ γ) s| ≤ 256*ε^4*A.m (γ s)*(1-s)^2*(1-s) := by
    refine from_face hs.2 (G.corrected_limit H) fun t ht => ?_
    have xt : t ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans ht.1,ht.2⟩
    obtain ⟨E⟩ := H.laws _ (G.stays xt)
    refine ⟨_,G.corrected_rate xt E,(abs_add_le _ _).trans ?_⟩
    rw [abs_mul (A.m _),abs_of_pos (A.m_pos _)]
    have hL : (1-t)^2 ≤ (1-s)^2 :=
      pow_le_pow_left₀ (sub_pos.mpr ht.2).le (by linarith [ht.1]) _
    have hQ := G.src xt H.width H.small E.bQ
    have hW := G.src xt H.width H.small E.bW
    have hq := mul_le_mul hx hQ (abs_nonneg _) (mul_nonneg zero_le_two (A.m_pos _).le)
    have hw := mul_le_mul (G.relative H hs xt ht.1) hW (abs_nonneg _)
      (mul_nonneg zero_le_two (A.m_pos _).le)
    have hr := mul_le_mul_of_nonneg_left hL (mul_nonneg (show 0 ≤ ε^4 by positivity)
      (A.m_pos (γ s)).le)
    linarith only [hq,hw,hr]
  rw [pow_succ (1-s) 2,← mul_assoc]
  exact h

end Generator

end TruthMines.Results.VacuumCharacteristicRigidity
