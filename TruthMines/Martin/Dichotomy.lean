module

public import TruthMines.Martin.Atoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Essential countability or concentration in one class -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


theorem stationary_unique (μ : Measure X) [IsProbabilityMeasure μ]
    (hs : ∀ i j, i ≠ j → ∀ b r, MeasurePreserving (gen i j b r) μ μ) :
    μ = fair := by
  have hh : Stable (μ.prod μ) 0 := by
    intro i j hij b r
    have hg := hs i j hij b r
    rw [show (μ.prod μ).map (both (gen i j b r)) = μ.prod μ from (hg.prod hg).map_eq]
    exact fun s _ => by simp
  have ha (i j : Row) (hij : i ≠ j) (a : Stream) :
      MeasurePreserving (changeRow i j false a) μ μ := by
    have hc := hh.all_masks hij false a
    rw [show cost 0 = 0 by simp [cost]] at hc
    let f := changeRow i j false a
    have hm : Measurable f := measurable_change _ _ _ _
    have he := hc.eq
    rw [both,← Measure.map_prod_map _ _ hm hm] at he
    have : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have ht := congrArg Measure.fst he
    rw [Measure.fst_prod,Measure.fst_prod] at ht
    exact ⟨hm,ht⟩
  have hinv : μ.IsAddRightInvariant := by
    constructor
    intro x
    let i : Row := none
    let j : Row := some true
    let k : Row := some false
    have he : (fun y : X => y+x) =
        changeRow k i false (x k) ∘ changeRow j i false (x j) ∘ changeRow i k false (x i) := by
      funext y r
      rcases r with _|(_|_) <;> simp [changeRow,source,mult_monomial,rowOp,i,j,k]
    rw [he]
    exact ((ha k i (by decide) _).comp
      ((ha j i (by decide) _).comp (ha i k (by decide) _))).map_eq
  have hd : MeasurePreserving id μ fair :=
    affine_law measurable_id (fun b => ⟨b,fun _ => rfl⟩)
  simpa using hd.map_eq

theorem ergodic {s : Set X} (hm : MeasurableSet s) (hp : fair s ≠ 0)
    (hs : ∀ i j, i ≠ j → ∀ b r, gen i j b r ⁻¹' s = s) : fair sᶜ = 0 := by
  let μ := (fair s)⁻¹ • fair.restrict s
  have hi : IsProbabilityMeasure μ := by
    constructor
    simp [μ,ENNReal.inv_mul_cancel hp (measure_ne_top fair s)]
  have he : μ = fair := by
    apply stationary_unique
    intro i j hij b r
    have hh := (gen_law hij b r).restrict_preimage hm
    rw [hs i j hij b r] at hh
    exact hh.smul_measure _
  have hn : μ sᶜ = 0 := by simp [μ,Measure.restrict_apply' hm]
  rwa [he] at hn

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {F : X → Y}

/-- Borel homomorphisms from the elementary affine action to a countable
Borel equivalence relation, given by a sequence enumerating each class.
The second branch asserts countability of *point* fibers on a common conull
Borel set. Countability of equivalence classes then gives the same conclusion
for class fibers. -/
theorem affine_dichotomy (hF : Measurable F) {R : Y → Y → Prop}
    (hr : Equivalence R)
    (graph : ∃ g : ℕ → Y → Y, (∀ l, Measurable (g l)) ∧ ∀ x y, R x y ↔ ∃ l, y = g l x)
    (h : ∀ i j, i ≠ j → ∀ b r x, R (F x) (F (gen i j b r x))) :
    (∃ y, ∀ᵐ x ∂fair, R y (F x)) ∨ EssentiallyCountable F := by
  obtain ⟨g,hg,hR⟩ := graph
  by_cases hd : Diffuse F
  · exact .inr ((selectors_of_graph hF g hg (fun i j hij b r x =>
      (hR _ _).mp (h i j hij b r x))).essential hF hd)
  · obtain ⟨y,hy⟩ := not_forall.mp hd
    let s := {x | R y (F x)}
    have hm : MeasurableSet s := by
      rw [show s = ⋃ l, {x | F x = g l y} by ext; simp [s,hR]]
      exact MeasurableSet.iUnion fun _ => measurableSet_eq_fun hF measurable_const
    have hp : fair s ≠ 0 := fun hn => hy (measure_mono_null (fun x hx =>
      show R y (F x) by rw [show F x = y from hx]; exact hr.refl _) hn)
    refine .inl ⟨y,ae_iff.mpr (ergodic hm hp ?_)⟩
    intro i j hij b r
    ext x
    have hh := h i j hij b r x
    exact ⟨fun h => hr.trans h (hr.symm hh),fun h => hr.trans h hh⟩

end TruthMines.Martin
