module
public import TruthMines.Results.WilsonAdjointEdge.Tests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Internal links and coding of unit directions by a finite alphabet. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

abbrev Vertex (L : ℕ+) := Site4D (Period L)
abbrev Bond (L : ℕ+) := Link4D (Period L)
abbrev Config (L : ℕ+) := GaugeConfig 2 (Period L)
abbrev Wave (L : ℕ+) := Vertex L → Spin

variable {L : ℕ+}

def tip (e : Bond L) := shiftSite e.1 e.2

def stars (s : Finset (Vertex L)) : Finset (Bond L) := s ×ˢ Finset.univ

def inside (s : Finset (Vertex L)) : Finset (Bond L) :=
  (stars s).filter fun e => tip e ∈ s

def vertical (s : Finset (Vertex L)) := (inside s).filter fun e => e.2 = 0

def tips (s : Finset (Vertex L)) := (vertical s).image tip

/-- The support is unwrapped in one direction. -/
def Ordered (s : Finset (Vertex L)) : Prop :=
  ∃ h : Vertex L → ℕ, ∀ e ∈ vertical s, h e.1 < h (tip e)

theorem stars_card (s : Finset (Vertex L)) : (stars s).card = s.card * 4 := by
  simp [stars]

theorem stars_mem {s : Finset (Vertex L)} {e : Bond L} : e ∈ stars s ↔ e.1 ∈ s := by
  simp [stars]

theorem inside_mem {s : Finset (Vertex L)} {e : Bond L} :
    e ∈ inside s ↔ e.1 ∈ s ∧ tip e ∈ s := by
  simp [inside, stars_mem]

theorem shift_inj (i : Fin 4) : Function.Injective (fun x : Vertex L => shiftSite x i) := by
  intro x y h
  ext j
  have he := congrFun h j
  by_cases hj : j = i
  · subst j; simpa [shiftSite] using he
  · simpa [shiftSite, hj] using he

theorem tips_card (s : Finset (Vertex L)) : (tips s).card = (vertical s).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  unfold tip at he
  rw [hx',hy'] at he
  exact Prod.ext (shift_inj 0 he) (hx'.trans hy'.symm)

theorem inside_card (s : Finset (Vertex L)) : (inside s).card ≤ (tips s).card + 3*s.card := by
  rw [tips_card]
  let w := s ×ˢ (Finset.univ.erase (0 : Fin 4))
  have h : inside s ⊆ vertical s ∪ w := by
    intro e he
    by_cases hz : e.2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hz⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨(inside_mem.mp he).1,Finset.mem_erase.mpr ⟨hz,Finset.mem_univ _⟩⟩)
  apply (Finset.card_le_card h).trans
  apply (Finset.card_union_le _ _).trans
  simp [w, Finset.card_erase_of_mem, Nat.mul_comm]

theorem tips_sub (s : Finset (Vertex L)) : tips s ⊆ s := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
  exact (inside_mem.mp (Finset.mem_filter.mp he).1).2

namespace Gibbs

abbrev Code (s : Finset (Vertex L)) (a : Finset Spin) := ↥s → ↥a

variable {s : Finset (Vertex L)} {a : Finset Spin}

def assign (c : Code s a) : Wave L :=
  fun x => if hx : x ∈ s then (c ⟨x,hx⟩).val else north

theorem assign_in (c : Code s a) (x : Vertex L) (hx : x ∈ s) :
    assign c x = (c ⟨x,hx⟩).val := dite_eq_left hx

theorem assign_unit {r : ℝ} (ha : Spread r a) (c : Code s a) (x : Vertex L) :
    ‖assign c x‖ = 1 := by
  unfold assign
  split
  · exact ha.1 _ (c _).property
  · exact north_unit

theorem code_card (s : Finset (Vertex L)) (a : Finset Spin) :
    Fintype.card (Code s a) = a.card ^ s.card := by simp [Code]

def hits (E : Finset (Bond L)) (c : Code s a) (r : ℝ) :=
  tests E (fun e => assign c e.1) (fun e => assign c (tip e)) r

theorem hits_mem {E : Finset (Bond L)} {c : Code s a} {r : ℝ} {U : Config L} :
    U ∈ hits E c r ↔ ∀ e ∈ E, dist (assign c e.1) (rot (U e) (assign c (tip e))) < r :=
  mem_tests

theorem hits_meas (E : Finset (Bond L)) (c : Code s a) (r : ℝ) :
    MeasurableSet (hits E c r) := tests_meas _ _ _ _

theorem hits_prob {u r : ℝ} (hu : Spread u a) (E : Finset (Bond L)) (c : Code s a)
    (hr : 0 < r) (hr' : r ≤ 1) {β B : ℝ} (hb : β ∈ Icc 0 B) :
    (Real.exp (-(12*B)) * (r^2 / 32))^E.card ≤
      (wilsonMeasure 2 (Period L) β).real (hits E c r) ∧
    (wilsonMeasure 2 (Period L) β).real (hits E c r) ≤
      (Real.exp (12*B) * (3*r^2))^E.card :=
  wilson_bounds (fun e _ => assign_unit hu c e.1) (fun e _ => assign_unit hu c (tip e))
    hr hr' hb

end Gibbs

end
end
end TruthMines.Results.WilsonAdjointEdge
