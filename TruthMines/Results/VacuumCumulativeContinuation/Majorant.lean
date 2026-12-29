module

public import TruthMines.Results.VacuumCumulativeContinuation.CompactIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Integral comparison on compact slices -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

namespace CompactIntegral

variable {α : Type} [TopologicalSpace α] [MeasurableSpace α]

structure Upper (D : CompactIntegral α) (f : α → ℝ) (x : ℝ) : Prop where
  cont : ContinuousOn f D.carrier
  bound : D.total f ≤ x

variable {D : CompactIntegral α} {f g : α → ℝ} {x y : ℝ}

theorem Upper.scale_by (h : D.Upper f x) {c : ℝ} (hc : 0 ≤ c) :
    D.Upper (fun a => c * f a) (c*x) :=
  ⟨h.cont.const_mul c, (D.mul c f).trans_le (mul_le_mul_of_nonneg_left h.bound hc)⟩

variable [T2Space α] [OpensMeasurableSpace α]

theorem Upper.add (h : D.Upper f x) (k : D.Upper g y) :
    D.Upper (fun a => f a + g a) (x+y) :=
  ⟨h.cont.add k.cont,(D.add h.cont k.cont).trans_le (add_le_add h.bound k.bound)⟩

theorem Upper.compare (h : D.Upper g y) (hf : ContinuousOn f D.carrier)
    (he : ∀ a ∈ D.carrier, f a ≤ g a) : D.Upper f y :=
  ⟨hf,(D.mono hf h.cont he).trans h.bound⟩

theorem Upper.compare_abs (h : D.Upper g y) (hf : ContinuousOn f D.carrier)
    (he : ∀ a ∈ D.carrier, |f a| ≤ g a) : |D.total f| ≤ y :=
  (D.absolute f).trans (h.compare (f := fun a => |f a|) hf.abs he).bound

theorem Upper.product (hf : ContinuousOn f D.carrier) (hg : ContinuousOn g D.carrier)
    (hx : D.ltwo f ≤ x) (hy : D.ltwo g ≤ y) :
    D.Upper (fun a => f a * g a) (x*y) :=
  ⟨hf.mul hg,(D.cauchy hf hg).trans
    (mul_le_mul hx hy (D.ltwo_nn _) ((D.ltwo_nn _).trans hx))⟩

theorem Upper.square (hf : ContinuousOn f D.carrier) (hx : D.ltwo f ≤ x) :
    D.Upper (fun a => f a ^ 2) (x^2) :=
  ⟨hf.pow 2,(D.ltwo_sq f).symm.trans_le (pow_le_pow_left₀ (D.ltwo_nn _) hx _)⟩

theorem Upper.root (h : D.Upper (fun a => f a ^ 2) (x^2)) (hx : 0 ≤ x) :
    D.ltwo f ≤ x :=
  le_of_sq_le_sq ((D.ltwo_sq f).trans_le h.bound) hx

end CompactIntegral

theorem body_eq (t : ℝ) (f : Vec3 → ℝ) :
    (body t).total f = ∫ x in ballAt t, f x := one_mul _

theorem skin_eq (t : ℝ) (f : Sphere → ℝ) :
    (skin t).total f = (-t)^2 * ∫ om, f om ∂sphereMeasure3 := by
  simp [skin,CompactIntegral.total]

def restrictSide (t : ℝ) {α : Type*} (f : Vec3 → α) (om : Sphere) :=
  f ((-t) • (om : Vec3))

theorem restrict_mem {t : ℝ} (ht : t < 0) (om : Sphere) :
    (-t) • (om : Vec3) ∈ ballAt t := by
  simp [ballAt,norm_smul,abs_of_neg ht]

theorem restrict_cont {t : ℝ} (ht : t < 0) {f : Vec3 → ℝ}
    (hf : ContinuousOn f (ballAt t)) : Continuous (restrictSide t f) :=
  hf.comp_continuous (by fun_prop) (restrict_mem ht)

end TruthMines.Results.VacuumCumulativeContinuation
