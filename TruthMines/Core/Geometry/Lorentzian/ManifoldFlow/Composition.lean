module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.MaximalDomain

/-! # Exact composition law on maximal flow domains

Translation of actual manifold integral curves and their gluing on
overlapping open intervals provide the full domain-shift equivalence.
The inverse time slice is not merely a formal inverse: it exists
precisely on the proper time domain of the shifted event.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
variable {X : (p : M) → TangentSpace 𝓘(ℝ,E) p}
variable (hX : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (X p)))
include hX

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Gluing two genuinely defined successive integral curves shows that
the translated time belongs to the original maximal domain, and gives
the exact composition value. -/
theorem flow_add_forward {p : M} {s t : ℝ}
    (hs : s ∈ timeDomain X p) (ht : t ∈ timeDomain X (maximalFlow X s p)) :
    s+t ∈ timeDomain X p ∧ maximalFlow X (s+t) p = maximalFlow X t (maximalFlow X s p) := by
  obtain ⟨a,b,γ,hz,hs',hp,hg,eqs⟩ := flow_witness hs
  obtain ⟨c,d,η,hz',ht',hp',hh,eqt⟩ := flow_witness ht
  let β : ℝ → M := fun r => η (r-s)
  have dom : {r : ℝ | r-s ∈ Ioo c d} = Ioo (s+c) (s+d) := by
    ext r
    simp only [mem_ofPred_eq,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hb : IsMIntegralCurveOn β X (Ioo (s+c) (s+d)) := by
    rw [←dom]
    exact (isMIntegralCurveOn_comp_sub (dt := s)).2 hh
  have hst : s ∈ Ioo (s+c) (s+d) := ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
  have join : γ s = β s := by
    change γ s = η (s-s)
    rw [sub_self,hp',eqs]
  let κ : ℝ → M := piecewise (Ioo a b) γ β
  have κg : IsMIntegralCurveOn κ X (Ioo a b ∪ Ioo (s+c) (s+d)) :=
    isMIntegralCurveOn_piecewise (hX.of_le (by simp)) hg hb ⟨hs',hst⟩ join
  have eqdom : Ioo a b ∪ Ioo (s+c) (s+d) = Ioo (min a (s+c)) (max b (s+d)) :=
    Ioo_union_Ioo' (hst.1.trans hs'.2) (hs'.1.trans hst.2)
  have κ0 : κ 0 = p := by
    simp only [κ,piecewise,ite_eq_left hz,hp]
  have tz : (0:ℝ) ∈ Ioo (min a (s+c)) (max b (s+d)) := eqdom ▸ Or.inl hz
  have endβ : s+t ∈ Ioo (s+c) (s+d) := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  have endκ : s+t ∈ Ioo (min a (s+c)) (max b (s+d)) := eqdom ▸ Or.inr endβ
  have val : κ (s+t) = maximalFlow X t (maximalFlow X s p) := by
    have eq := (eqOn_piecewise_of_isMIntegralCurveOn_Ioo (hX.of_le (by simp)) hg hb ⟨hs',hst⟩ join) endβ
    change κ (s+t) = β (s+t) at eq
    rw [eq]
    change η (s+t-s) = _
    rw [show s+t-s=t by ring,eqt]
  rw [eqdom] at κg
  have w : ValueWitness X p (s+t) (maximalFlow X t (maximalFlow X s p)) :=
    ⟨_,_,κ,tz,endκ,κ0,κg,val⟩
  exact ⟨⟨_,w⟩,flow_eq_of_witness hX w⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Translation of the integral curve on its whole maximal interval
gives the reverse implication of the domain-shift law. -/
theorem flow_add_backward {p : M} {s t : ℝ}
    (hs : s ∈ timeDomain X p) (hst : s+t ∈ timeDomain X p) :
    t ∈ timeDomain X (maximalFlow X s p) := by
  obtain ⟨a,b,ha,hb,sub⟩ := common_interval (timeDomain_isOpen p) (timeDomain_ordConnected p) hs hst
  let γ : ℝ → M := fun r => maximalFlow X r p
  have hg := (flow_integral hX p).mono sub
  let β : ℝ → M := fun r => γ (r+s)
  have dom : {r : ℝ | r+s ∈ Ioo a b} = Ioo (a-s) (b-s) := by
    ext r
    simp only [mem_ofPred_eq,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have βg : IsMIntegralCurveOn β X (Ioo (a-s) (b-s)) := by
    rw [←dom]
    exact hg.comp_add s
  have hz : (0:ℝ) ∈ Ioo (a-s) (b-s) := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have ht : t ∈ Ioo (a-s) (b-s) := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have eq : β 0 = maximalFlow X s p := by simp [β,γ]
  exact ⟨β t,witness_of_curve hz eq βg ht⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The exact translated domain law of the maximal flow. -/
theorem flow_add_domain_iff {p : M} {s t : ℝ} (hs : s ∈ timeDomain X p) :
    t ∈ timeDomain X (maximalFlow X s p) ↔ s+t ∈ timeDomain X p :=
  ⟨fun ht => (flow_add_forward hX hs ht).1,flow_add_backward hX hs⟩

end TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
