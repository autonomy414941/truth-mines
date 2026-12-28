module
public import TruthMines.Results.VacuumCharacteristicRigidity.AreaBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charging the incoming shear to the exact outgoing area primitive -/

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
def intensity (A : Marking M) (p : M) := A.m p * A.Y p
end Marking

private theorem cross_bound {m l y x w c g q i e : ℝ}
    (hm : m ≤ 2) (hl : -3 ≤ l ∧ l ≤ -7/4) (hy : 0 ≤ y)
    (hi : 0 ≤ i) (he : 0 ≤ e) (hc : c^2 ≤ x*w)
    (h₁ : i = m*w) (h₂ : e = g*q*x) (h₃ : y*g = 4*q) :
    (y*m*l*g*c)^2 ≤ 72*y*i*e := by
  have h : (y*m*l*g*c)^2 ≤ (y*m*l*g)^2 * (x*w) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  have b : m*l^2 ≤ 18 := (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (by
    nlinarith [hl.1,hl.2])
  calc
    _ ≤ _ := h
    _ = (4*m*l^2)*y*i*e := by
      rw [h₁,h₂,show q = y*g/4 by linarith only [h₃]]
      ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ y*i*e by positivity)]

private theorem force_bound {m ε d z y w b i : ℝ} (hm' : m ≤ 2)
    (he : 0 < ε) (hd : d ≤ ε) (hd' : 0 < d) (hz : 0 < z) (hz' : z ≤ ε)
    (hs : 10^8*ε^4 ≤ ε^2) (hl : ε ≤ 1) (hi : 0 ≤ i)
    (hB : (z*b)^2 ≤ (32*ε)^2*w) (h₁ : i = m*w) :
    (y*m*(4*d*z^3)*b)^2 ≤ y^2 * i * ε^4 := by
  have h : (y*m*(4*d*z^3)*b)^2 ≤ (4*y*m*d*z^2)^2 * ((32*ε)^2*w) := by
    convert mul_le_mul_of_nonneg_left hB (sq_nonneg (4*y*m*d*z^2)) using 1
    ring
  have hu : m*d^2*z^4 ≤ 2*ε^2*ε^4 :=
    mul_le_mul (mul_le_mul hm' (pow_le_pow_left₀ hd'.le hd 2) (sq_nonneg _) zero_le_two)
      (pow_le_pow_left₀ hz.le hz' 4) (by positivity) (by positivity)
  have hε : 16384 * m*d^2*z^4*ε^2 ≤ ε^4 := by
    have u := pow_le_pow_left₀ he.le hl 2
    have w1 := mul_le_mul_of_nonneg_right hs (sq_nonneg ε)
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg ε),
      mul_le_mul_of_nonneg_right w1 (sq_nonneg ε),
      mul_le_mul_of_nonneg_right u (show 0 ≤ ε^4 by positivity),show 0 ≤ ε^4 by positivity]
  refine h.trans ?_
  have hv := mul_le_mul_of_nonneg_left hε (show 0 ≤ y^2*i by positivity)
  rw [h₁] at hv ⊢
  linarith only [hv]

private theorem young {v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : v^2 ≤ a*b) :
    v ≤ (a+b)/2 :=
  le_of_sq_le_sq (by nlinarith [sq_nonneg (a-b)]) (by positivity)

namespace Generator

include G

theorem intensity_rate {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (E : Equations A ε (γ t)) :
    HasDerivAt (A.intensity ∘ γ)
      (A.m (γ t)*speedR d t*(-A.l (γ t)*E.C + E.B)) t := by
  have h := ((G.along ht E.f).exp).mul (G.along ht E.shear)
  convert h using 1
  · rfl
  · simp only [Marking.m,Function.comp_apply]
    ring

include H

/-- Same differential estimate, paid for with two different weights.
Write e = -budget'. The first inequality costs y e, the second e.
We use the second only when the primitive is known to be O(y²). -/
theorem intensity_cost {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (E : Equations A ε (γ t)) :
    let y := 1-t
    let i := A.intensity (γ t)
    let v := A.m (γ t)*speedR d t*(-A.l (γ t)*E.C + E.B)
    let e := speedR d t * A.z (γ t)^4 * A.X (γ t)
    y*v ≤ i/2 + 72*y*e + ε^4 ∧ y*v ≤ y*i/2 + 72*e + y*ε^4 := by
  intro y i v e
  have h := G.stays ht
  obtain ⟨_,hm,_⟩ := H.mass h
  obtain ⟨hz,hd⟩ := H.scales _ h
  have hg := speed_pos H.width ht
  have hy : 0 < y := sub_pos.mpr ht.2
  have h1 : y ≤ 1 := sub_le_self _ ht.1
  have hi : 0 ≤ i := mul_nonneg (A.m_pos _).le E.normH
  have he : 0 ≤ e := mul_nonneg (mul_nonneg hg.le (by positivity)) E.norm
  have hq : y*speedR d t = 4*A.z (γ t)^4 := by
    rw [G.location _ ht]; unfold speedR y; ring
  have hC := cross_bound hm (H.l_bounds h) hy.le hi he E.product rfl rfl hq
  have hB := force_bound (y := y) hm H.pos H.small H.width hz
    (hd.trans H.small) H.four H.at_most hi E.bB rfl
  rw [show 4*d*A.z (γ t)^3 = speedR d t by rw [G.location _ ht];rfl] at hB
  have hb : (y*v)^2 ≤ i*(144*y*e+2*y^2*ε^4) := by
    unfold v
    linarith only [hC,hB,sq_nonneg (y*A.m (γ t)*A.l (γ t)*speedR d t*E.C +
      y*A.m (γ t)*speedR d t*E.B)]
  constructor
  · have hh := young hi (by positivity) hb
    have h' := pow_le_pow_left₀ hy.le h1 2
    linarith only [hh,mul_le_mul_of_nonneg_right h' (show 0 ≤ ε^4 by positivity)]
  · have heq : (y*v)^2 ≤ y*i*(144*e+2*y*ε^4) := by linarith only [hb]
    linarith only [young (by positivity) (by positivity) heq]

end Generator

end TruthMines.Results.VacuumCharacteristicRigidity
