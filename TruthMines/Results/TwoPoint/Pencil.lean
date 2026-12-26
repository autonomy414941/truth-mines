module

public import TruthMines.Results.TwoPoint.Sheets
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Lines through one point and the two far-field bounds -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.TwoPoint

namespace Curve

variable {C : Curve} {S : Set Plane} {p : Plane} {r : ℝ}

theorem Embedded.pencil_inj (h : C.Embedded S) (hs : Sparse S) (hp : p ∈ S)
    (a b u c d v : ℝ) (h₁ : proj a b p + u = 0) (h₂ : proj c d p + v = 0)
    (hind : ∀ s : ℝ, a - s * c ≠ 0 ∨ b - s * d ≠ 0)
    {A : Set ℝ} (ha : ∀ t ∈ A, t ∈ C.E ∧ proj c d (C.point t) + v ≠ 0) :
    InjOn (fun t => (proj a b (C.point t) + u) / (proj c d (C.point t) + v)) A := by
  intro t ht w hw he
  let s := (proj a b (C.point t) + u) / (proj c d (C.point t) + v)
  have heq (q : Plane) (hq : proj a b q + u = s * (proj c d q + v)) :
      proj (a - s * c) (b - s * d) q = s * v - u := by
    unfold proj at *
    linarith
  have ep := heq p (by rw [h₁, h₂, mul_zero])
  have et := heq (C.point t) ((div_eq_iff (ha t ht).2).mp rfl)
  have ew := heq (C.point w) ((div_eq_iff (ha w hw).2).mp he.symm)
  have hne (x : ℝ) (hx : x ∈ A) : p ≠ C.point x := fun e => (ha x hx).2 (e ▸ h₂)
  exact h.1 (ha t ht).1 (ha w hw).1 ((((hs _ _ (hind s)) p hp _
    (h.mem (ha t ht).1) _ (h.mem (ha w hw).1) (ep.trans et.symm)
    (ep.trans ew.symm)).resolve_left (hne t ht)).resolve_left (hne w hw))

def slope (C : Curve) (p : Plane) (t : ℝ) := (C.y t - p.2) / (C.x t - p.1)

def slopeD (C : Curve) (p : Plane) (t : ℝ) :=
  (C.dy t - C.slope p t * C.dx t) / (C.x t - p.1)

def cone (C : Curve) (p : Plane) := {t | C.x t - p.1 ≠ 0 ∧ |C.slope p t| ≤ 5/4}

def inverseD (C : Curve) (p : Plane) (t : ℝ) := -C.dx t / (C.x t - p.1)^2

def far (C : Curve) (p : Plane) (r : ℝ) := {t | 8*r ≤ |C.x t - p.1|}

def weight (A : Set ℝ) (D : ℝ → ℝ) := A.indicator fun t => ENNReal.ofReal |D t|

@[fun_prop] theorem measurable_slope (C : Curve) (p : Plane) :
    Measurable (C.slope p) := by unfold slope; fun_prop

@[fun_prop] theorem measurable_slopeD (C : Curve) (p : Plane) :
    Measurable (C.slopeD p) := by unfold slopeD; fun_prop

@[fun_prop] theorem measurable_inverseD (C : Curve) (p : Plane) :
    Measurable (C.inverseD p) := by unfold inverseD; fun_prop

theorem measurable_cone (C : Curve) (p : Plane) : MeasurableSet (C.cone p) :=
  (measurableSet_eq_fun (C.mx.sub_const p.1) measurable_const).compl.inter
    (measurableSet_le (continuous_abs.measurable.comp (C.measurable_slope p)) measurable_const)

theorem measurable_far (C : Curve) (p : Plane) (r : ℝ) : MeasurableSet (C.far p r) :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp (C.mx.sub_const p.1))

theorem measurable_weight {A : Set ℝ} {D : ℝ → ℝ} (ha : MeasurableSet A)
    (hd : Measurable D) : Measurable (weight A D) := (continuous_abs.measurable.comp hd).ennreal_ofReal.indicator ha

theorem Embedded.slope_bound (h : C.Embedded S) (hs : Sparse S) (hp : p ∈ S) :
    (∫⁻ t in C.E, weight (C.cone p) (C.slopeD p) t) ≤ ENNReal.ofReal (5/2) := by
  have hi : InjOn (C.slope p) (C.cone p ∩ C.E) := by
    have hh := h.pencil_inj hs hp 0 1 (-p.2) 1 0 (-p.1) (by simp [proj])
      (by simp [proj]) (by simp) (A := C.cone p ∩ C.E)
      (fun t ht => ⟨ht.2, by simpa [proj, point, sub_eq_add_neg] using ht.1.1⟩)
    unfold slope
    simpa [proj, point, sub_eq_add_neg] using hh
  have hd : ∀ t ∈ C.cone p ∩ C.E, HasDerivAt (C.slope p) (C.slopeD p t) t := by
    intro t ht
    have hn : C.x t - p.1 ≠ 0 := ht.1.1
    have hh := ((C.diffy t ht.2).sub_const p.2).div ((C.diffx t ht.2).sub_const p.1) hn
    convert hh using 1
    · rfl
    unfold slopeD slope
    field_simp
  unfold weight
  rw [setLIntegral_indicator (C.measurable_cone p),
    area_eq ((C.measurable_cone p).inter C.mE) hd hi]
  refine (measure_mono (show C.slope p '' (C.cone p ∩ C.E) ⊆ Icc (-(5/4)) (5/4)
    from image_subset_iff.mpr fun _ ht => abs_le.mp ht.1.2)).trans ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem Embedded.inverse_bound (h : C.Embedded S) (hs : Sparse S) (p : Plane) (hr : 0 < r) :
    (∫⁻ t in C.E, weight (C.far p r) (C.inverseD p) t) ≤ ENNReal.ofReal (1/(2*r)) := by
  let f := fun t => (C.x t - p.1)⁻¹
  have hf : Measurable f := (C.mx.sub_const _).inv
  have hm : AtMostTwo (C.far p r ∩ C.E) f := by
    intro t ht u hu v hv e₁ e₂
    exact h.atMostTwo_x hs t ht.2 u hu.2 v hv.2
      (sub_left_inj.mp (inv_injective e₁)) (sub_left_inj.mp (inv_injective e₂))
  have hd : ∀ t ∈ C.far p r ∩ C.E, HasDerivAt f (C.inverseD p t) t := by
    intro t ht
    have hn : C.x t - p.1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity : 0 < 8*r) ht.1)
    exact ((C.diffx _ ht.2).sub_const p.1).inv hn
  have hi : MapsTo f (C.far p r ∩ C.E) (Icc (-(8*r)⁻¹) (8*r)⁻¹) := by
    intro t ht
    apply abs_le.mp
    rw [show f t = (C.x t - p.1)⁻¹ from rfl, abs_inv]
    exact inv_anti₀ (by positivity) ht.1
  unfold weight
  rw [setLIntegral_indicator (C.measurable_far p r)]
  refine (hm.area_le ((C.measurable_far p r).inter C.mE) hf hd hi).trans ?_
  rw [Real.volume_Icc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (by field_simp; linarith)

end Curve

end TruthMines.Results.TwoPoint
