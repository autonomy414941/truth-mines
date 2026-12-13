module

public import TruthMines.FourierTransport.Estimate
public import TruthMines.FourierTransport.Threshold

/-!
# Power bounds on the variation of a Fourier error budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

variable {d : ℕ} {a b x y r s : ℝ}

/-- The allowed discrepancy at frequency radius x. The ratio between any two
positive values lies between the corresponding powers of the radius ratio. -/
structure Budget (a b : ℝ) where
  value : ℝ → ℝ
  zero : value 0 = 0
  pos : ∀ {x : ℝ}, 0 < x → 0 < value x
  lower : ∀ {x y : ℝ}, 0 < x → x ≤ y → value x * y^a ≤ value y * x^a
  upper : ∀ {x y : ℝ}, 0 < x → x ≤ y → value y * x^b ≤ value x * y^b

namespace Budget

def power (ha : 0 < a) : Budget a a where
  value x := x^a
  zero := Real.zero_rpow ha.ne'
  pos hx := Real.rpow_pos_of_pos hx _
  lower _ _ := (mul_comm ..).le
  upper _ _ := (mul_comm ..).le

variable (M : Budget a b)

lemma mono (ha : 0 < a) (hx : 0 < x) (h : x ≤ y) : M.value x ≤ M.value y := by
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx a)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le h ha.le) (M.pos hx).le).trans
    (M.lower hx h)

/-- The factor multiplying a transport tail probability. -/
def weight (d : ℕ) (r : ℝ) := r ^ loss d / M.value r⁻¹

lemma weight_pos (d : ℕ) (hr : 0 < r) : 0 < M.weight d r :=
  div_pos (Real.rpow_pos_of_pos hr _) (M.pos (inv_pos.mpr hr))

lemma weight_lower (d : ℕ) (hr : 0 < r) (h : r ≤ s) :
    M.weight d r * s^(a+loss d) ≤ M.weight d s * r^(a+loss d) := by
  have hs := hr.trans_le h
  have hv := M.lower (inv_pos.mpr hs) (inv_anti₀ hr h)
  rw [Real.inv_rpow hr.le,Real.inv_rpow hs.le] at hv
  have h1 := M.pos (inv_pos.mpr hr)
  have h2 := M.pos (inv_pos.mpr hs)
  rw [weight,weight,Real.rpow_add hr,Real.rpow_add hs]
  field_simp at hv ⊢
  simp only [one_div] at hv ⊢
  rw [div_le_div_iff₀ (M.pos (inv_pos.mpr (by assumption))) (M.pos (inv_pos.mpr (by assumption)))]
  rwa [mul_comm (M.value _) _] at hv

lemma weight_upper (d : ℕ) (hr : 0 < r) (h : r ≤ s) :
    M.weight d s * r^(b+loss d) ≤ M.weight d r * s^(b+loss d) := by
  have hs := hr.trans_le h
  have hv := M.upper (inv_pos.mpr hs) (inv_anti₀ hr h)
  rw [Real.inv_rpow hr.le,Real.inv_rpow hs.le] at hv
  have h1 := M.pos (inv_pos.mpr hr)
  have h2 := M.pos (inv_pos.mpr hs)
  rw [weight,weight,Real.rpow_add hr,Real.rpow_add hs]
  field_simp at hv ⊢
  simp only [one_div] at hv ⊢
  rw [div_le_div_iff₀ (M.pos (inv_pos.mpr (by assumption))) (M.pos (inv_pos.mpr (by assumption)))]
  rwa [mul_comm (M.value _) _] at hv

def Pointwise (μ ν : Measure (Space d)) : Prop :=
  ∀ ξ, error μ ν ξ ≤ M.value ‖ξ‖

structure Spherical (μ ν : Measure (Space d)) (D : ℝ) : Prop where
  nn : 0 ≤ D
  bound : ∀ ξ, (∫ g, error μ ν (turn g ξ)^2 ∂orthHaar d) ≤ (D * M.value ‖ξ‖)^2

end Budget

end TruthMines.FourierTail
