module

public import TruthMines.Martin.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Uniform control of simultaneous row changes on Borel events -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


abbrev Pair := X × X

def Stable (π : Measure Pair) (δ : ℝ) :=
  ∀ i j, i ≠ j → ∀ b r, Close (π.map (both (gen i j b r))) π δ

def cost (δ : ℝ) := √(96*(2*δ)*4)

variable {π : Measure Pair} [IsProbabilityMeasure π] {δ : ℝ} {i j : Row}

theorem finite_preimage {A B : Type} {g : A → A} {f : B → B} {t : A → B}
    (h : ∀ x, t (g x) = f (t x)) (U : Set B) :
    g ⁻¹' (t ⁻¹' U) = t ⁻¹' (f ⁻¹' U) := by
  ext x
  simp only [mem_preimage,h]

omit [IsProbabilityMeasure π] in
theorem Stable.controls (h : Stable π δ) (n : ℕ) (hij : i ≠ j) (b : Bool) (r : Fin 5) :
    Controls π (both (trunc n)) (both (test i j b r)) δ := by
  intro s
  have hs : MeasurableSet s := Set.to_countable s |>.measurableSet
  have hm := (measurable_both (measurable_trunc n)) hs
  have hh := h i j hij b r _ hm
  have he (x : Pair) : both (trunc n) (both (gen i j b r) x) =
      both (test i j b r) (both (trunc n) x) := Prod.ext (trunc_gen _ _ _ _ _ _) (trunc_gen _ _ _ _ _ _)
  rw [Measure.real,Measure.map_apply (measurable_both (measurable_gen _ _ _ _)) hm,
    finite_preimage he] at hh
  exact hh

theorem Stable.all_masks (h : Stable π δ) (hij : i ≠ j) (b : Bool) (a : Stream) :
    Close (π.map (both (changeRow i j b a))) π (cost δ) := by
  have : BorelSpace (X × X) := Prod.borelSpace
  apply reads_trunc.pair.close
  intro n s
  have hs : MeasurableSet s := (Set.to_countable s).measurableSet
  have ht := measurable_both (measurable_trunc n)
  have he (x : Pair) : both (trunc n) (both (changeRow i j b a) x) =
      both (mask i j b (cut n a)) (both (trunc n) x) :=
    Prod.ext (trunc_change _ _ _ _ _ _) (trunc_change _ _ _ _ _ _)
  rw [Measure.real,Measure.map_apply (measurable_both (measurable_change _ _ _ _)) (ht hs),
    finite_preimage he]
  have hp := generate (amplitude π (both (trunc n))) (δ:=2*δ)
    (fun _ _ hkl c r => (h.controls n hkl c r).energy_le ht (inv_both (row_inv hkl _)))
    hij b (cut n a)
  exact controls_of_energy ht (inv_both (row_inv hij _)) hp s

theorem close_comp {A : Type} [MeasurableSpace A] {μ : Measure A} {g f : A → A} {γ : ℝ}
    (hg : Measurable g) (hf : Measurable f)
    (h : Close (μ.map f) μ δ) (k : Close (μ.map g) μ γ) :
    Close (μ.map (g ∘ f)) μ (δ+γ) := by
  rw [← Measure.map_map hg hf]
  exact (h.map hg).trans k

def update (i j : Row) (d : Params) : X → X :=
  rowOp i j (fun x => mult d.1 x + d.2)

theorem update_eq (hij : i ≠ j) (d : Params) :
    update i j d = changeRow i j false d.2 ∘ changeRow i j true d.1 := by
  unfold update changeRow
  simp only [source, Bool.false_eq_true,ite_false,ite_true,mult_monomial]
  exact row_comp hij _ _

@[fun_prop] theorem measurable_update (i j : Row) {A : Type} [MeasurableSpace A]
    {d : A → Params} {x : A → X} (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun z => update i j (d z) (x z)) :=
  mrow i j hx (f:=fun z u => mult (d z).1 u + (d z).2)
    ((mmult hd.fst ((measurable_pi_apply j).comp hx)).add hd.snd)

@[fun_prop] theorem measurable_pair_update (i j : Row) {A : Type} [MeasurableSpace A]
    {d : A → Params} {x : A → Pair} (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun z => both (update i j (d z)) (x z)) :=
  (measurable_update i j hd hx.fst).prodMk (measurable_update i j hd hx.snd)

theorem Stable.update (h : Stable π δ) (hij : i ≠ j) (d : Params) :
    Close (π.map (both (update i j d))) π (cost δ + cost δ) := by
  rw [update_eq hij]
  exact close_comp (g:=both (changeRow i j false d.2)) (f:=both (changeRow i j true d.1))
    (measurable_both (measurable_change _ _ _ _))
    (measurable_both (measurable_change _ _ _ _))
    (h.all_masks hij true d.1) (h.all_masks hij false d.2)

end TruthMines.Martin
