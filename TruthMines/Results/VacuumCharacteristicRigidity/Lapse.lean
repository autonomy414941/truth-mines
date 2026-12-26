module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoughShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Renormalized null lapse and the sign of the shear contribution -/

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

/-- This combination cancels the entire coupling between the shears. -/
def Marking.renorm (A : Marking M) (p : M) :=
  A.κ p + A.l p/2 - A.Y p/A.l p

private theorem renorm_estimate {l y z w b r : ℝ} (hr : 0 ≤ r)
    (hl : -3 ≤ l ∧ l ≤ -7/4)
    (hz : |z| ≤ 64*r) (hw : |w| ≤ 64*r) (hb : |b| ≤ 256*r)
    (hy : |w*y| ≤ 64*r) :
    |z + w/2 - b/l + w*y/l^2| ≤ 512*r := by
  have ll : 1 ≤ |l| := (neg_le_abs l).trans' (by linarith only [hl.2])
  have hd : |b/l| ≤ 256*r := by
    rw [abs_div]
    exact (div_le_iff₀ (zero_lt_one.trans_le ll)).mpr
      (hb.trans (le_mul_of_one_le_right (by positivity) ll))
  have hv : |w*y/l^2| ≤ 64*r := by
    rw [abs_div,abs_pow]
    have hh : 1 ≤ |l|^2 := one_le_pow₀ ll
    exact (div_le_iff₀ (zero_lt_one.trans_le hh)).mpr
      (hy.trans (le_mul_of_one_le_right (by positivity) hh))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hz,abs_le.mp hw,abs_le.mp hd,abs_le.mp hv,hr]

namespace Generator
include G H

theorem shear_force {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (E : Equations A ε (γ t)) :
    |speedR d t * E.B| ≤ 256*ε^4 := by
  have he := H.pos
  have hy := E.normH
  have h₀ : A.z (γ t)*|E.B| ≤ 32*ε*(1+A.Y (γ t)) := by
    rw [← abs_of_pos (H.scales _ (G.stays ht)).1,← abs_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow (32*ε)]
    refine E.bB.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    nlinarith [sq_nonneg (A.Y (γ t))]
  rw [abs_mul, abs_of_pos (speed_pos H.width ht)]
  have h₁ : speedR d t * |E.B| ≤ 128*ε^4*(1-t)^2*(1+A.Y (γ t)) := by
    rw [G.location _ ht] at h₀
    have h := mul_le_mul_of_nonneg_left h₀
      (show 0 ≤ 4*d*(d*(1-t))^2 from by have := H.width; positivity)
    have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ H.width.le H.small 3)
      (show 0 ≤ ε*(1-t)^2*(1+A.Y (γ t)) from by positivity)
    unfold speedR
    linarith only [h,h']
  have h₂ : (1-t)^2*(1+A.Y (γ t)) ≤ 2 := by
    have h3 := mul_le_of_le_one_left (show 0 ≤ (1-t)*(1+A.Y (γ t)) from
      mul_nonneg (sub_pos.mpr ht.2).le (by positivity)) (show 1-t ≤ 1 by linarith [ht.1])
    linarith only [h3,G.rough_unit H ht,ht.1]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ε^4 by positivity)]

theorem renorm_rate {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (E : Equations A ε (γ t)) :
    HasDerivAt (A.renorm ∘ γ)
      (speedR d t*E.Z + speedR d t*E.W/2 - speedR d t*E.B/A.l (γ t)
        + speedR d t*E.W*A.Y (γ t)/A.l (γ t)^2) t := by
  have hn : A.l (γ t) ≠ 0 := by linarith [(H.l_bounds (G.stays ht)).2]
  have h := ((G.along ht E.lapse).add ((G.along ht E.l).div_const 2)).sub
    ((G.along ht E.shear).div (G.along ht E.l) hn)
  convert h using 1
  · rfl
  · simp only [Function.comp_apply]
    field_simp
    ring

theorem renorm_step {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    |A.renorm (γ t) - A.renorm (γ 0)| ≤ 512*ε^4 := by
  have hi : |(A.renorm ∘ γ) t - (A.renorm ∘ γ) 0| ≤ 512*ε^4*(t-0) := by
    refine two_sided ht.1 fun s hs => ?_
    have xs : s ∈ Ico (0:ℝ) 1 := ⟨hs.1,hs.2.trans_lt ht.2⟩
    obtain ⟨E⟩ := H.laws _ (G.stays xs)
    have h1 : (1-s)^2 ≤ 1 := by nlinarith [xs.1,xs.2]
    have hz := G.src xs H.width H.small E.bZ
    have hw := G.src xs H.width H.small E.bW
    refine ⟨_,G.renorm_rate H xs E,renorm_estimate (by positivity)
      (H.l_bounds (G.stays xs)) (hz.trans (mul_le_of_le_one_right (by positivity) h1))
      (hw.trans (mul_le_of_le_one_right (by positivity) h1)) (G.shear_force H xs E) ?_⟩
    rw [abs_mul,abs_of_nonneg E.normH]
    have h2 : (1-s)^2*A.Y (γ s) ≤ 1 := by
      have h := mul_le_of_le_one_left (mul_nonneg (sub_pos.mpr xs.2).le E.normH)
        (show 1-s ≤ 1 by linarith [xs.1])
      linarith only [h,G.rough_unit H xs]
    linarith only [mul_le_mul_of_nonneg_right hw E.normH,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 64*ε^4 by positivity)]
  exact hi.trans (mul_le_of_le_one_right (by positivity) (by linarith [ht.2]))

end Generator

namespace Band
include H

theorem shear_ratio (hp : p ∈ S) : -A.Y p ≤ A.Y p/A.l p ∧ A.Y p/A.l p ≤ 0 := by
  have hl := (H.l_bounds hp).2
  have hy := (H.laws _ hp).some.normH
  refine ⟨(le_div_iff_of_neg (by linarith only [hl] : A.l p < 0)).mpr ?_,
    div_nonpos_of_nonneg_of_nonpos hy (by linarith only [hl])⟩
  linarith only [mul_le_mul_of_nonneg_right hl hy,hy]

theorem renorm_bound (hp : p ∈ S) : |A.renorm p + 1| ≤ 4*ε := by
  obtain ⟨γ,G,t,ht,rfl⟩ := H.flow.outgoing p hp
  have h0 := G.stays start
  have h := G.renorm_step H ht
  obtain ⟨_,hl,hy,hk,_⟩ := H.cut _ h0 G.start_cut
  have h1 := H.shear_ratio h0
  unfold Marking.renorm at h ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h,abs_le.mp hl,hy,abs_le.mp hk,h1,H.sq,H.four,H.pos]

/-- Upper lapse slope before any uniform bound for the incoming shear. -/
theorem lapse_upper (hp : p ∈ S) : A.κ p ≤ 7*ε := by
  have h := (abs_le.mp (H.renorm_bound hp)).2
  unfold Marking.renorm at h
  linarith only [h,(H.shear_ratio hp).2,(abs_le.mp (H.expansion hp)).1]

end Band

end TruthMines.Results.VacuumCharacteristicRigidity
