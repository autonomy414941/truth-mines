module

public import TruthMines.Martin.Lift
public import TruthMines.Martin.Division
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Spreading an off-diagonal pair by three random updates -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


theorem coins_singleton (s : Stream) : coins {s} = 0 := by
  by_contra hn
  have hc : Set.Countable (univ : Set Stream) := by
    refine (Measure.countable_meas_level_set_pos (μ:=coins) (measurable_id (α:=Stream))).mono ?_
    intro x _
    change 0 < coins {x}
    rwa [Measure.addHaar_singleton coins x, ← Measure.addHaar_singleton coins s,pos_iff_ne_zero]
  obtain ⟨f,hf⟩ := hc.exists_eq_range univ_nonempty
  have h : (fun k => f k k + 1) ∈ range f := hf ▸ mem_univ _
  obtain ⟨k,hk⟩ := h
  have he := congrFun hk k
  simp at he

theorem draw_event {x y : Stream} (h : x ≠ y) {P : Params → Prop}
    (hp : ∀ᵐ b ∂noise, P b) : ∀ᵐ d ∂noise, P (draw x y d) := by
  let E := toMeasurable noise {b | ¬P b}
  have hh : ∀ᵐ b ∂noise, b ∈ Eᶜ := by
    simp only [ae_iff, mem_compl_iff, not_not,E,measure_toMeasurable,ofPred_mem_eq]
    exact ae_iff.mp hp
  filter_upwards [draw_ae h (measurableSet_toMeasurable _ _).compl hh] with d hd
  exact by_contra fun hn => hd (subset_toMeasurable _ _ hn)

def plant (i : Row) (d : Params) : Pair :=
  (fun r => if r = i then d.1 else 0, fun r => if r = i then d.2 else 0)

theorem plant_add (i : Row) (a b : Params) : plant i (a+b) = plant i a + plant i b := by
  ext r <;> by_cases h : r = i <;> simp [plant,h]

@[fun_prop] theorem measurable_plant (i : Row) : Measurable (plant i) := by
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro k <;>
    by_cases h : k = i <;> simp [h] <;> fun_prop

def row (x : Pair) (r : Row) : Params := (x.1 r,x.2 r)

def Distinct (i j k : Row) := i ≠ j ∧ j ≠ k ∧ i ≠ k

theorem Distinct.all {i j k : Row} (h : Distinct i j k) (r : Row) :
    r = i ∨ r = j ∨ r = k := by
  have ht : ∀ i j k : Row, Distinct i j k → ∀ r : Row, r = i ∨ r = j ∨ r = k := by
    unfold Distinct
    decide
  exact ht _ _ _ h r

theorem Distinct.assemble {i j k : Row} (h : Distinct i j k) (b : Pair) :
    plant i (row b i) + plant j (row b j) + plant k (row b k) = b := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  apply Prod.ext <;> funext r <;> rcases (Distinct.all ⟨h₁,h₂,h₃⟩ r) with rfl|rfl|rfl <;>
    simp [row,plant,h₁,h₂,h₃,h₁.symm,h₂.symm,h₃.symm]

abbrev Dice := Params × Params × Params
abbrev rolls := noise.prod (noise.prod noise)

def spread (w : Pair) (i j k : Row) (t : Dice) : Pair :=
  w + plant i t.1 + plant j t.2.1 + plant k t.2.2

set_option synthInstance.maxSize 512 in
theorem spread_law {i j k : Row} (h : Distinct i j k) (w : Pair) :
    MeasurePreserving (spread w i j k) rolls independent := by
  have h₁ := prod_invariant noise noise
  have h₂ := prod_invariant noise (noise.prod noise)
  have h₃ := prod_invariant fair fair
  apply affine_law
  · unfold spread
    fun_prop
  · intro b
    refine ⟨(row b i,row b j,row b k),?_⟩
    intro x
    simp only [spread, Prod.fst_add, Prod.snd_add,plant_add]
    conv_rhs => rhs; rw [← h.assemble b]
    abel

end TruthMines.Martin
