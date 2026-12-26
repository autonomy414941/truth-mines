module

public import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Measurability of the common part

For a pair of finite kernels, take the smaller of the two densities
relative to their sum. This allows integration against the lattice
infimum in each fibre, including its singular part.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

variable {Ω X T : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T]

def views (μ : Measure X) [IsFiniteMeasure μ] {P : Ω × X → T} (hP : Measurable P) :
    Kernel Ω T where
  toFun p := μ.map (P ∘ Prod.mk p)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro S hs
    simp_rw [Measure.map_apply (hP.comp measurable_prodMk_left) hs]
    exact measurable_measure_prodMk_left (hP hs)

instance (μ : Measure X) [IsFiniteMeasure μ] {P : Ω × X → T} (hP : Measurable P) :
    IsFiniteKernel (views μ hP) := by
  refine ⟨μ univ, measure_lt_top _ _, ?_⟩
  intro p
  change μ.map (P ∘ Prod.mk p) univ ≤ _
  rw [Measure.map_apply (hP.comp measurable_prodMk_left) .univ, preimage_univ]

lemma inf_density {ζ : Measure T} {f g : T → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ζ.withDensity f ⊓ ζ.withDensity g = ζ.withDensity (fun t => min (f t) (g t)) := by
  refine le_antisymm ?_ (le_inf (withDensity_mono (ae_of_all _ fun _ => min_le_left _ _))
    (withDensity_mono (ae_of_all _ fun _ => min_le_right _ _)))
  let ρ := ζ.withDensity f ⊓ ζ.withDensity g
  let D := {t | f t ≤ g t}
  have hd : MeasurableSet D := measurableSet_le hf hg
  apply Measure.le_iff.mpr
  intro s hs
  rw [← measure_inter_add_sdiff s hd, ← measure_inter_add_sdiff (μ := ζ.withDensity _) s hd]
  refine add_le_add (((inf_le_left : ρ ≤ _) _).trans_eq ?_)
    (((inf_le_right : ρ ≤ _) _).trans_eq ?_)
  · simp only [withDensity_apply _ (hs.inter hd)]
    exact setLIntegral_congr_fun (hs.inter hd) (fun _ hx => (min_eq_left hx.2).symm)
  simp only [withDensity_apply _ (hs.diff hd)]
  exact setLIntegral_congr_fun (hs.diff hd) (fun _ hx => (min_eq_right (le_of_not_ge hx.2)).symm)

variable [MeasurableSpace.CountableOrCountablyGenerated Ω T]

lemma density_rep {κ η : Kernel Ω T} [IsFiniteKernel κ] [IsFiniteKernel η] {p : Ω}
    (h : κ p ≤ η p) : (η p).withDensity (κ.rnDeriv η p) = κ p := by
  rw [← Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv κ η)]
  exact Kernel.withDensity_rnDeriv_eq (Measure.absolutelyContinuous_of_le h)

def meet (κ η : Kernel Ω T) [IsFiniteKernel κ] [IsFiniteKernel η] : Kernel Ω T :=
  (κ + η).withDensity (fun p t =>
    min (κ.rnDeriv (κ + η) p t) (η.rnDeriv (κ + η) p t))

lemma meet_apply (κ η : Kernel Ω T) [IsFiniteKernel κ] [IsFiniteKernel η] (p : Ω) :
    meet κ η p = κ p ⊓ η p := by
  let ζ := κ + η
  let g := κ.rnDeriv ζ
  let h := η.rnDeriv ζ
  have hg := Kernel.measurable_rnDeriv κ ζ
  have hh := Kernel.measurable_rnDeriv η ζ
  have hm : Measurable fun z : Ω × T => min (g z.1 z.2) (h z.1 z.2) := hg.min hh
  have he (p : Ω) : κ p ⊓ η p = (ζ p).withDensity (fun t => min (g p t) (h p t)) := by
    have h₁ : κ p ≤ ζ p := by
      intro s; change κ p s ≤ κ p s + η p s; exact le_self_add
    have h₂ : η p ≤ ζ p := by
      intro s; change η p s ≤ κ p s + η p s; exact le_add_self
    have hg' : Measurable (g p) := hg.comp measurable_prodMk_left
    have hh' : Measurable (h p) := hh.comp measurable_prodMk_left
    rw [← inf_density hg' hh', density_rep h₁, density_rep h₂]
  exact (Kernel.withDensity_apply ζ (f := fun p t => min (g p t) (h p t)) hm p).trans
    (he p).symm

instance (κ η : Kernel Ω T) [IsFiniteKernel κ] [IsFiniteKernel η] :
    IsFiniteKernel (meet κ η) := by
  obtain ⟨C, hC, hc⟩ := IsFiniteKernel.exists_univ_le (κ := κ)
  refine ⟨C, hC, fun p => ?_⟩
  rw [meet_apply]
  exact ((inf_le_left : κ p ⊓ η p ≤ κ p) _).trans (hc p)

lemma measurable_common (κ η : Kernel Ω T) [IsFiniteKernel κ] [IsFiniteKernel η]
    {f : Ω × T → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p => ∫⁻ t, f (p,t) ∂(κ p ⊓ η p) := by
  simp_rw [← meet_apply]
  exact hf.lintegral_kernel_prod_right'

end TruthMines.PhaseOverlap
