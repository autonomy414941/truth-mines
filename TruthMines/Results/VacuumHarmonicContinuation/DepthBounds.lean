module

public import TruthMines.Results.VacuumHarmonicContinuation.SecondJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative control of the lower jets after multiplication by depth -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s r B T' A k C : ℝ}
  {x y : Vec3} {f : ℝ → ℝ}

structure Profile (C A d y s : ℝ) : Prop where
  big : 1 ≤ C
  unit : 1 ≤ A
  depth : 0 < d
  radius : d ≤ C
  low : 0 ≤ y
  next : 0 ≤ s
  second : d*y ≤ C*A
  third : d^3*s ≤ C*A^3
  fourth : d^3*y^4 ≤ C*A^4

structure Bounds (g : Sym2Field4) (R C : ℝ) : Prop where
  big : 1 ≤ C
  low : ∀ t ∈ times R, squareCost g 2 t ≤ C
  next : ∀ t ∈ times R, squareCost g 3 t ≤ C
  weighted : ∀ ⦃T' A⦄, Capacity g R T' A → ∀ ⦃p⦄, p ∈ strip R T' →
    0 < depth p → Profile C A (depth p) (mag g 2 p) (mag g 3 p)

theorem Bounds.pos (h : Bounds g R C) : 0 < C := zero_lt_one.trans_le h.big

theorem depth_zoom {d : ℝ} (hd : 0 < d) (hr : d ≤ R) (ha : 0 < A) :
    d * zoom A d ≤ (1+R)*A := by
  have hn := hd.trans_le hr
  apply (pow_le_pow_iff_left₀ (by unfold zoom; positivity) (by positivity)
    (by decide : 4 ≠ 0)).mp
  rw [mul_pow,mul_pow,show d^4 * zoom A d^4 = d*A^4 by
    conv => rhs; rw [← zoom_eq (A := A) hd]
    ring]
  exact mul_le_mul_of_nonneg_right ((hr.trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_self_pow₀ (le_add_of_nonneg_right hn.le) (by decide))) (by positivity)

theorem Data.bounds (b : Data g U R Λ f) : ∃ C, Bounds g R C := by
  obtain ⟨D,hD,h₁⟩ := b.second_bound
  obtain ⟨E,hE,h₂⟩ := b.third_bound
  obtain ⟨F,_,h₃⟩ := b.hessian_square
  obtain ⟨G,_,h₄⟩ := b.low_square
  let C := max (max (max 1 R) (max F G)) (max (max (D*(1+R)) (E*(1+R)^3)) (D^4))
  have h₀ : 1 ≤ C := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hr : R ≤ C := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  refine ⟨C,h₀,fun _ ht => (h₃ _ ht).trans
    (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))),
    fun _ ht => (h₄ _ ht).trans
    (le_max_of_le_left (le_max_of_le_right (le_max_right _ _))),?_⟩
  intro T' A ha p hp hd
  have h := depth_le hp.1
  have hu := zoom_scale ha.large hd h
  have hv := depth_zoom hd h ha.pos
  have hY := h₁ ha hp hd hu
  rw [pow_one] at hY
  have hS := h₂ ha hp hd hu
  have hy := mag_nn g 2 p
  have ha' := ha.pos
  refine ⟨h₀,ha.unit,hd,h.trans hr,hy,mag_nn _ _ _,?_,?_,?_⟩
  · have ht : D*(1+R) ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
    linarith only [mul_le_mul_of_nonneg_left hY hd.le,
      mul_le_mul_of_nonneg_left hv (zero_le_one.trans hD),mul_le_mul_of_nonneg_right ht ha'.le]
  · have ht : E*(1+R)^3 ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    have he := pow_le_pow_left₀ (mul_nonneg hd.le hu.pos.le) hv 3
    linarith only [mul_le_mul_of_nonneg_left hS (pow_nonneg hd.le 3),
      mul_le_mul_of_nonneg_left he (zero_le_one.trans hE),
      mul_le_mul_of_nonneg_right ht (pow_nonneg ha'.le 3)]
  · have ht : D^4 ≤ C := le_max_of_le_right (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hY 4)
      (pow_nonneg hd.le 3)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (pow_nonneg ha'.le 4))
    conv => rhs; rw [← zoom_eq (A := A) hd]
    exact le_of_eq (by ring)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
