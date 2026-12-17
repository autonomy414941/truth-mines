module

public import TruthMines.Martin.Concentrate
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Conditional resampling and its transport under a generator -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace TruthMines.Martin

open scoped ProbabilityTheory


abbrev joining (K : Kernel X X) := fair ⊗ₘ K

variable {Y : Type*} [MeasurableSpace Y]
  {D : X → Y} {K : Kernel X X}

structure Along (K : Kernel X X) (D : X → Y) : Prop where
  stationary : (joining K).snd = fair
  same : ∀ᵐ p ∂joining K, D p.1 = D p.2
  constant : ∀ x y, D x = D y → K x = K y

def resample (h : Measurable D) := (condDistrib id D fair).comap D h

instance (h : Measurable D) : IsMarkovKernel (resample h) := by
  unfold resample
  infer_instance

theorem resample_law (h : Measurable D) :
    (joining (resample h)).map (fun p => (D p.1,p.2)) = fair.map (fun x => (D x,x)) := by
  rw [← show fair.map D ⊗ₘ condDistrib id D fair = fair.map (fun x => (D x,x)) from
    compProd_map_condDistrib h.aemeasurable aemeasurable_id]
  ext s hs
  have hm : Measurable (fun p : Pair => (D p.1,p.2)) := (h.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hm hs,joining,Measure.compProd_apply (hm hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) h]
  rfl

theorem resample_along [MeasurableEq Y] (h : Measurable D) :
    Along (resample h) D := by
  let f (p : Pair) := (D p.1,p.2)
  have hf : Measurable f := (h.comp measurable_fst).prodMk measurable_snd
  have he := resample_law h
  change (joining (resample h)).map f = _ at he
  constructor
  · have hh := congrArg (Measure.map Prod.snd) he
    rw [Measure.map_map measurable_snd hf,
      Measure.map_map measurable_snd (show Measurable (fun x => (D x,x)) from h.prodMk measurable_id)] at hh
    change (joining (resample h)).snd = fair.map id at hh
    rwa [Measure.map_id] at hh
  · let A := {z : Y × X | z.1 ≠ D z.2}
    have hm : MeasurableSet A := (measurableSet_eq_fun measurable_fst (h.comp measurable_snd)).compl
    have hu : (joining (resample h)).map f A = 0 := by
      rw [he,Measure.map_apply (show Measurable (fun x => (D x,x)) from h.prodMk measurable_id) hm]
      simp [A,preimage]
    rw [Measure.map_apply hf hm] at hu
    exact ae_iff.mpr hu
  · intro x y heq
    unfold resample
    rw [Kernel.comap_apply,Kernel.comap_apply, heq]

variable {s : X → X} [IsMarkovKernel K]

def transport (K : Kernel X X) (h : Measurable s) := (K.comap s h).map s

instance (h : Measurable s) : IsMarkovKernel (transport K h) := by
  unfold transport
  exact Kernel.IsMarkovKernel.map _ h

omit [IsMarkovKernel K] in
theorem transport_apply (h : Measurable s) (x : X) :
    transport K h x = (K (s x)).map s := by
  simp [transport,Kernel.map_apply _ h]

theorem transport_law (hs : MeasurePreserving s fair fair) (hi : Function.Involutive s) :
    joining (transport K hs.measurable) = (joining K).map (both s) := by
  have hb := measurable_both hs.measurable
  ext E he
  rw [Measure.map_apply hb he,joining,joining,Measure.compProd_apply he,
    Measure.compProd_apply (hb he)]
  have hm := Kernel.measurable_kernel_prodMk_left (κ:=transport K hs.measurable) he
  rw [← hs.lintegral_comp hm]
  apply lintegral_congr
  intro x
  rw [transport_apply,hi x,Measure.map_apply hs.measurable (measurable_prodMk_left he)]
  rfl

theorem Along.transport [MeasurableEq Y] (h : Along K D) (hs : MeasurePreserving s fair fair)
    (hi : Function.Involutive s) (hd : Measurable D) :
    Along (transport K hs.measurable) (D ∘ s) := by
  constructor
  · rw [transport_law hs hi,Measure.snd,Measure.map_map measurable_snd (measurable_both hs.measurable)]
    change (joining K).map (s ∘ Prod.snd) = _
    rw [← Measure.map_map hs.measurable measurable_snd]
    exact (congrArg (Measure.map s) h.stationary).trans hs.map_eq
  · rw [transport_law hs hi]
    have hm := hd.comp hs.measurable
    apply (ae_map_iff (measurable_both hs.measurable).aemeasurable
      (measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd))).mpr
    simpa only [Function.comp_def,both,Prod.map_fst,Prod.map_snd,hi _] using h.same
  · intro x y hxy
    rw [transport_apply,transport_apply,h.constant _ _ hxy]

end TruthMines.Martin
