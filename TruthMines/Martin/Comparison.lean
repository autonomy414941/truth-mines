module

public import TruthMines.Martin.Joining
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Comparing conditional resamplings by drawing both from one initial state -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace TruthMines.Martin

open scoped ProbabilityTheory


variable {K L : Kernel X X} [IsMarkovKernel K] [IsMarkovKernel L]
  {Y : Type*} {D : X → Y}

def bridge (K L : Kernel X X) [IsMarkovKernel K] [IsMarkovKernel L] :=
  (K ×ₖ L) ∘ₘ fair

instance : IsProbabilityMeasure (bridge K L) := by unfold bridge; infer_instance

theorem bridge_swap : (bridge K L).map Prod.swap = bridge L K := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs,bridge,bridge,
    Measure.bind_apply (measurable_swap hs) (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
  apply lintegral_congr
  intro x
  rw [Kernel.prod_apply,Kernel.prod_apply,← Measure.map_apply measurable_swap hs,Measure.prod_swap]

def sectionMass (K : Kernel X X) (s : Set Pair) (x y : X) := K x (Prod.mk y ⁻¹' s)

theorem measurable_sectionMass {s : Set Pair} (hs : MeasurableSet s) :
    Measurable (Function.uncurry (sectionMass K s)) := by
  let t := (fun z : Pair × X => (z.1.2,z.2)) ⁻¹' s
  have ht : MeasurableSet t := (measurable_fst.snd.prodMk measurable_snd) hs
  exact Kernel.measurable_kernel_prodMk_left (κ:=K.comap Prod.fst measurable_fst) ht

theorem bridge_apply {s : Set Pair} (hs : MeasurableSet s) :
    bridge K L s = ∫⁻ p, sectionMass L s p.1 p.2 ∂joining K := by
  have hm : Measurable (fun p : Pair => sectionMass L s p.1 p.2) :=
    measurable_sectionMass hs
  rw [bridge,Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    joining,Measure.lintegral_compProd hm]
  exact lintegral_congr fun x => Kernel.prod_apply' K L x hs

omit [IsMarkovKernel K] in
theorem Along.joining_apply (h : Along K D) {s : Set Pair} (hs : MeasurableSet s) :
    joining L s = ∫⁻ p, sectionMass L s p.2 p.2 ∂joining K := by
  have hm : Measurable (fun y => sectionMass L s y y) :=
    Kernel.measurable_kernel_prodMk_left hs
  rw [← lintegral_map hm measurable_snd,show (joining K).map Prod.snd = fair from h.stationary]
  exact Measure.compProd_apply hs

theorem le_exception {μ : Measure Pair} {f g : Pair → ℝ≥0∞} {B : Set Pair}
    (hm : MeasurableSet B) (hf : ∀ x, f x ≤ 1) (h : ∀ᵐ x ∂μ, x ∉ B → f x = g x) :
    (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, g x ∂μ) + μ B := by
  let e := B.indicator (fun _ => (1 : ℝ≥0∞))
  have he : Measurable e := measurable_const.indicator hm
  have hh : ∫⁻ x, e x ∂μ = μ B := by simp [e,lintegral_indicator hm]
  rw [← hh,← lintegral_add_right _ he]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  by_cases hb : x ∈ B
  · exact (hf x).trans ((show (1:ℝ≥0∞) = e x from (indicator_of_mem hb (fun _ => (1:ℝ≥0∞))).symm).le.trans
      le_add_self)
  · exact (hx hb).le.trans le_self_add

theorem Along.bridge_close (h : Along K D) {B : Set Pair} (hm : MeasurableSet B)
    (he : ∀ᵐ p ∂joining K, p ∉ B → L p.1 = L p.2) :
    Close (bridge K L) (joining L) ((joining K).real B) := by
  intro s hs
  have hh : ∀ᵐ p ∂joining K, p ∉ B → sectionMass L s p.1 p.2 = sectionMass L s p.2 p.2 :=
    he.mono fun p hp hb => by simp only [sectionMass, hp hb]
  have h₁ : bridge K L s ≤ joining L s + joining K B := by
    rw [h.joining_apply hs,bridge_apply hs]
    exact le_exception hm (fun _ => prob_le_one) hh
  have h₂ : joining L s ≤ bridge K L s + joining K B := by
    rw [h.joining_apply hs,bridge_apply hs]
    exact le_exception hm (fun _ => prob_le_one) (hh.mono fun _ hw hb => (hw hb).symm)
  rw [abs_le]
  have a := ENNReal.toReal_mono (by finiteness) h₁
  have b := ENNReal.toReal_mono (by finiteness) h₂
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at a b
  simp only [Measure.real]
  constructor <;> linarith


theorem Along.symmetric (h : Along K D) : (joining K).map Prod.swap = joining K := by
  have hc := h.bridge_close (L:=K) MeasurableSet.empty
    (h.same.mono fun p hp _ => h.constant _ _ hp)
  rw [measureReal_empty] at hc
  rw [← hc.eq,bridge_swap]

def bad (E : Set X) := (Prod.fst ⁻¹' Eᶜ ∪ Prod.snd ⁻¹' Eᶜ : Set Pair)

theorem measurable_bad {E : Set X} (he : MeasurableSet E) : MeasurableSet (bad E) :=
  (measurable_fst he.compl).union (measurable_snd he.compl)

theorem Along.bad_le (h : Along K D) {E : Set X} (he : MeasurableSet E) :
    (joining K).real (bad E) ≤ 2*fair.real Eᶜ := by
  have h₁ : MeasurePreserving Prod.fst (joining K) fair :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have h₂ : MeasurePreserving Prod.snd (joining K) fair := ⟨measurable_snd,h.stationary⟩
  unfold bad
  refine (measureReal_union_le _ _).trans ?_
  rw [h₁.measureReal_preimage he.compl.nullMeasurableSet,
    h₂.measureReal_preimage he.compl.nullMeasurableSet,two_mul]

theorem Along.compatible {Z : Type*} {D' : X → Z}
    (h : Along K D) (h' : Along L D') {E : Set X} (hm : MeasurableSet E)
    (hu : ∀ x ∈ E, ∀ y ∈ E, D x = D y → D' x = D' y) :
    Close (bridge K L) (joining L) (2 * fair.real Eᶜ) := by
  have hh : ∀ᵐ p ∂joining K, p ∉ bad E → L p.1 = L p.2 := by
    filter_upwards [h.same] with p hp
    intro he
    have h₁ : p.1 ∈ E := by_contra fun hn => he (.inl hn)
    have h₂ : p.2 ∈ E := by_contra fun hn => he (.inr hn)
    exact h'.constant _ _ (hu _ h₁ _ h₂ hp)
  exact fun s hs => (h.bridge_close (measurable_bad hm) hh s hs).trans (h.bad_le hm)

/-- On a set of probability 1−ε the two labellings determine each other.
The total variation distance between their conditional couplings is at most 4ε. -/
theorem Along.compare {Z : Type*} {D' : X → Z}
    (h : Along K D) (h' : Along L D') {E : Set X} (hm : MeasurableSet E)
    (hu : ∀ x ∈ E, ∀ y ∈ E, D x = D y ↔ D' x = D' y) :
    Close (joining L) (joining K) (4 * fair.real Eᶜ) := by
  have h₁ := h.compatible h' hm fun x hx y hy => (hu x hx y hy).mp
  have h₂ := (h'.compatible h hm fun x hx y hy => (hu x hx y hy).mpr).map measurable_swap
  rw [bridge_swap,h.symmetric] at h₂
  rw [show 4*fair.real Eᶜ = 2*fair.real Eᶜ + 2*fair.real Eᶜ by ring]
  exact h₁.symm.trans h₂

end TruthMines.Martin
