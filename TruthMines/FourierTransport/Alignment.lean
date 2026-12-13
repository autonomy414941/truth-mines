module

public import TruthMines.FourierTransport.Blocks

/-!
# Preserving a constant-length matching through the Fourier construction
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

open TruthMines.Core.ProbabilityMixtures

namespace Sharp

variable {d : ℕ} {h : ℝ} {P Q : Pair d}

def Aligned (P : Pair d) (h : ℝ) : Prop :=
  ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧ γ.fst = P.l.μ ∧ γ.snd = P.r.μ ∧
    ∀ᵐ z ∂γ, dist z.1 z.2 = h

lemma aligned_atom {v : Space d} (he : ‖v‖ = h) :
    Aligned (⟨atom 0,atom v⟩ : Pair d) h := by
  refine ⟨Measure.dirac (0,v),inferInstance,?_,?_,?_⟩
  · rw [Measure.fst,Measure.map_dirac]; rfl
  · rw [Measure.snd,Measure.map_dirac]; rfl
  simpa using he

lemma Aligned.flip (hP : Aligned P h) : Aligned P.flip h := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := hP
  refine ⟨γ.map Prod.swap,(Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hγ,?_,?_,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst (by fun_prop)]
    exact hr
  · rw [Measure.snd,Measure.map_map measurable_snd (by fun_prop)]
    exact hl
  apply (ae_map_iff (by fun_prop) (by measurability)).mpr
  filter_upwards [he] with z hz using (dist_comm _ _).trans hz

lemma Aligned.attach (hP : Aligned P h) (hQ : Aligned Q h) (v : Space d) :
    Aligned (Sharp.attach P Q v) h := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := hP
  obtain ⟨η,hη,h1,h2,hf⟩ := hQ
  let f := fun z : Space d × Space d => (z.1+v,z.2+v)
  have hm : Measurable f := by unfold f; fun_prop
  have : IsProbabilityMeasure (η.map f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hη
  refine ⟨half γ (η.map f),inferInstance,?_,?_,?_⟩
  · change (half γ (η.map f)).fst = half P.l.μ (Q.l.μ.map (· + v))
    rw [← hl,← h1,half,half,Measure.fst,Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst hm,Measure.fst,
      Measure.fst,Measure.map_map (by fun_prop) measurable_fst]
    rfl
  · change (half γ (η.map f)).snd = half P.r.μ (Q.r.μ.map (· + v))
    rw [← hr,← h2,half,half,Measure.snd,Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_add _ _ measurable_snd,Measure.map_map measurable_snd hm,Measure.snd,
      Measure.snd,Measure.map_map (by fun_prop) measurable_snd]
    rfl
  refine Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨he,?_⟩) _
  apply (ae_map_iff hm.aemeasurable (by measurability)).mpr
  filter_upwards [hf] with z hz using (dist_add_right _ _ _).trans hz

end Sharp

end TruthMines.FourierTransport
