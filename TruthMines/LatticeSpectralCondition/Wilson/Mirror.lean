module

public import TruthMines.LatticeSpectralCondition.Wilson.Geometry

/-!
# Diagonal reflection of link configurations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory

variable (i : Fin 3) {G : Type*} [Group G]

/-- Reflection in t + xᵢ = 0. Both normal coordinate directions are reversed. -/
def mirror (u : LinkField G) : LinkField G :=
  fun e => if reversed i e.2 then (u (edge i e))⁻¹ else u (edge i e)

theorem mirror_involutive : Function.Involutive (mirror i (G := G)) := by
  intro u
  funext e
  have he : (edge i e).2 = perm i e.2 := rfl
  by_cases h : reversed i e.2 <;> simp only [mirror, he, reversed_perm, h, edge_edge] <;> simp

theorem mirror_boundary (u : LinkField G) {e : LinkZ4} (he : level i e = 0) :
    mirror i u e = u e := by
  obtain ⟨h1,h2⟩ := edge_fixed i he
  simp [mirror, h1, h2]

theorem continuous_mirror [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous (mirror i (G := G)) := by
  apply continuous_pi
  intro e
  by_cases h : reversed i e.2
  · simp only [mirror, ite_eq_left h]
    exact (continuous_apply _).inv
  · simp only [mirror, ite_eq_right h]
    exact continuous_apply _

theorem mirror_translate (d : SiteZ4) (u : LinkField G) :
    mirror i (latticeTranslate d u) = latticeTranslate (site i d) (mirror i u) := by
  funext e
  have he : edge i (e.1 + site i d, e.2) = ((edge i e).1 + d, (edge i e).2) := by
    simp only [edge, site_add, site_site]
    congr 1
    abel
  simp only [mirror, latticeTranslate, he]

theorem mirror_gauge (g : SiteZ4 → G) (u : LinkField G) :
    mirror i (gaugeTransformZ4 g u) = gaugeTransformZ4 (g ∘ site i) (mirror i u) := by
  funext e
  by_cases h : reversed i e.2
  · simp only [mirror, ite_eq_left h, gaugeTransformZ4, edge, back, shift_eq, sub_add_cancel,
      mul_inv_rev, inv_inv, Function.comp_apply, site_add, site_unit, ← sub_eq_add_neg, mul_assoc]
  · simp [mirror, h, gaugeTransformZ4, edge, back, shift_eq, site_add, site_unit]

/-- Coordinate left translation after reflecting can be implemented by a
combination of left and right translations before reflecting. -/
theorem lift_mul (g : LinkField G) :
    ∃ a b : LinkField G, ∀ u, mirror i (a*u*b) = g * mirror i u := by
  refine ⟨fun e => if reversed i e.2 then 1 else g (edge i e),
    fun e => if reversed i e.2 then (g (edge i e))⁻¹ else 1, fun u => ?_⟩
  funext e
  have he : (edge i e).2 = perm i e.2 := rfl
  by_cases h : reversed i e.2 <;>
    simp [mirror, he, h]

/-- Closed half-space of links on the positive side of the diagonal plane. -/
def positive : Set LinkZ4 := {e | 0 ≤ level i e}

theorem mem_positive_iff (e : LinkZ4) : e ∈ positive i ↔ 0 ≤ height i e.1 := by
  change 0 ≤ level i e ↔ _
  unfold level rise
  split <;> omega

end TruthMines.LatticeSpectralCondition.Wilson
