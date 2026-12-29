module

public import TruthMines.Results.FiveBody.Coverage

/-!
# Reduction to instantaneous phase tests

Only the volume decay and the pointwise coverage of the phase tests
remain as inputs. In particular there is no hypothesis on any integrated
cost along trajectories, on the number of visits, or on their endpoints.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {A B U : ℝ}

def Pointwise (hm : ∀ i, 0 < M i) (A B U E C K v Q H L : ℝ)
    (G : FullPhase ι → ENNReal) :=
  VisitConstants hm E v U Q C K H L ∧ 2*E < Q ∧
  ∀ (T : ℝ) (q u : ℝ → Config ι), T ∈ Icc 0 E → Box M E (q 0,u 0) →
    Stopped hm A B v T q u →
    ∀ p t, t ∈ Icc 0 T → Covers hm p q u A Q C K H L v U t (G (q t,u t))

theorem global_of_pointwise (e : Fin 5 ≃ ι) (hp : Parameters hm A B U)
    (h : ∀ E : ℝ, 1 ≤ E → ∃ (C K : ℝ) (w : ℕ → ℝ) (G : ℕ → FullPhase ι → ENNReal),
      (∀ n, 0 < w n) ∧ Tendsto w atTop atTop ∧ (∀ n, Measurable (G n)) ∧
      Tendsto (fun n => ∫⁻ z, G n z) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ Q H L, Pointwise hm A B U E C K (w n) Q H L (G n)) :
    volume (Failure M) = 0 := by
  apply global_of_costs e hp
  intro E hE
  obtain ⟨C,K,w,G,hw,hl,hg,hvol,hcost⟩ := h E hE
  let c := multiplier hm K C
  have hc : c ≠ ⊤ := multiplier_finite hm K C
  refine ⟨w,fun n z => c * G n z,hw,hl,fun n => measurable_const.mul (hg n),?_,?_⟩
  · simp only [lintegral_const_mul' _ _ hc]
    simpa using ENNReal.Tendsto.const_mul hvol (Or.inr hc)
  · filter_upwards [hcost] with n hn
    obtain ⟨Q,H,L,hv,hQ,ht⟩ := hn
    intro T q u hT hz hs hu
    have hh : ContinuousOn (fun t => (q t,u t)) (Icc 0 T) :=
      fun t h' => ((hs.regular.position t h').prodMk (hs.regular.velocity t h')).continuousAt.continuousWithinAt
    rw [lintegral_const_mul' _ _ hc]
    exact hu.charge e hs hp hz hT.2 hv hQ ((hg n).comp_aemeasurable
      (hh.aemeasurable measurableSet_Icc)) (ht T q u hT hz hs)

end TruthMines.FiveBody
