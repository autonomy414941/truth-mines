module

public import TruthMines.Martin.Selectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Essential countability from the mass on the diagonal -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace TruthMines.Martin

open scoped ProbabilityTheory


def atoms (μ : Measure X) := {x : X | 0 < μ {x}}

theorem countable_atoms (μ : Measure X) [IsFiniteMeasure μ] : (atoms μ).Countable :=
  Measure.countable_meas_level_set_pos (μ:=μ) (measurable_id (α:=X))

def fixed (K : Kernel X X) := {x | x ∈ atoms (K x)}

theorem measurable_fixed (K : Kernel X X) [IsMarkovKernel K] :
    MeasurableSet (fixed K) := by
  let diag := {p : Pair | p.2 = p.1}
  have hm : MeasurableSet diag := measurableSet_eq_fun measurable_snd measurable_fst
  exact measurableSet_lt measurable_const (Kernel.measurable_kernel_prodMk_left (κ:=K) hm)

theorem fixed_mass (K : Kernel X X) [IsMarkovKernel K] :
    fair.real (fixed K)ᶜ ≤ (joining K).real {p | p.1 ≠ p.2} := by
  have he : ∀ᵐ p ∂joining K, p.1 ∉ fixed K → p.1 ≠ p.2 := by
    refine (Measure.ae_compProd_iff (p:=fun p : Pair => p.1 ∉ fixed K → p.1 ≠ p.2)
      ((measurable_fst (measurable_fixed K).compl).imp
        (measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr ?_
    refine Eventually.of_forall fun x => ?_
    by_cases h : x ∈ fixed K
    · exact Eventually.of_forall fun _ hn => False.elim (hn h)
    · have hz : K x {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
      rw [ae_iff]
      refine measure_mono_null ?_ hz
      intro y hy
      exact (not_not.mp (fun hne : x ≠ y => hy fun _ => hne)).symm
  have hf : MeasurePreserving Prod.fst (joining K) fair :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  rw [← hf.measureReal_preimage (measurable_fixed K).compl.nullMeasurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)

variable {Y : Type*} [MeasurableSpace Y] {F : X → Y}

def EssentiallyCountable (F : X → Y) :=
  ∃ A : Set X, MeasurableSet A ∧ fair Aᶜ = 0 ∧ ∀ y, {x ∈ A | F x = y}.Countable

def captured (hF : Measurable F) := ⋃ n, fixed (resample (measurable_label hF n))

theorem captured_countable (hF : Measurable F) (y : Y) :
    {x ∈ captured hF | F x = y}.Countable := by
  let K (n : ℕ) := condDistrib id (label F n) fair
  have hh : {x ∈ captured hF | F x = y} ⊆ ⋃ n, ⋃ t : Block n, atoms (K n (y,t)) := by
    rintro x ⟨hx,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨trunc n x,hn⟩⟩
  exact (countable_iUnion fun n => countable_iUnion fun t => countable_atoms _).mono hh

def Diffuse (F : X → Y) := ∀ y, fair {x | F x = y} = 0

variable [StandardBorelSpace Y]

theorem diffuse_independent (hF : Measurable F) (hd : Diffuse F) :
    independent {p | F p.1 = F p.2} = 0 := by
  have hm : MeasurableSet {p : Pair | F p.1 = F p.2} :=
    measurableSet_eq_fun (hF.comp measurable_fst) (hF.comp measurable_snd)
  rw [independent,Measure.prod_apply hm]
  have hz (x : X) : fair (Prod.mk x ⁻¹' {p : Pair | F p.1 = F p.2}) = 0 :=
    measure_mono_null (fun y hy => Eq.symm hy) (hd (F x))
  simp_rw [hz]
  exact lintegral_zero

theorem coupled_eq (hF : Measurable F) (n : ℕ) :
    coupling hF n {p | F p.1 = F p.2}ᶜ = 0 := by
  have h := (resample_along (measurable_label hF n)).same
  exact ae_iff.mp (h.mono fun _ he => congrArg Prod.fst he)

/-- For a diffuse factor, almost every point has positive conditional mass
once some finite prefix is supplied in addition to the output. -/
theorem Selectors.essential (h : Selectors F) (hF : Measurable F) (hd : Diffuse F) :
    EssentiallyCountable F := by
  refine ⟨captured hF, MeasurableSet.iUnion (fun _ => measurable_fixed _),?_,captured_countable hF⟩
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hn
  let ε := fair.real (captured hF)ᶜ
  have he : 0 < ε := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  let δ := (ε / 1000)^2
  obtain ⟨n,hn⟩ := (h.stable hF (show 0 < δ by unfold δ; positivity)).exists
  have hm : MeasurableSet {p : Pair | F p.1 = F p.2} :=
    measurableSet_eq_fun (hF.comp measurable_fst) (hF.comp measurable_snd)
  have ht := hn.diagonal hm (diffuse_independent hF hd) (coupled_eq hF n)
  have hl : ε ≤ 18*cost δ := by
    apply le_trans _ ((fixed_mass (resample (measurable_label hF n))).trans ht)
    exact measureReal_mono (compl_subset_compl.mpr (subset_iUnion (fun m => fixed (resample (measurable_label hF m))) n))
  have hs : cost δ ≤ ε/20 := by
    rw [cost, Real.sqrt_le_iff]
    exact ⟨by positivity,by unfold δ; nlinarith [sq_nonneg ε]⟩
  linarith

end TruthMines.Martin
