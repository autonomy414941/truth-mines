module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Simultaneous moment constraints on a compact transport plan
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace TruthMines.Core.Analysis.TransportDual

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem represent (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hp : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ L f)
    (h1 : L 1 = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ f : C(X, ℝ), (∫ x, f x ∂μ) = L f := by
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => L.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => L.map_smul c f.toContinuousMap
      monotone' := by
        intro f g h
        have h0 := hp (g.toContinuousMap - f.toContinuousMap)
          fun x => sub_nonneg.mpr (h x)
        rwa [map_sub, sub_nonneg] at h0 }
  let μ := RealRMK.rieszMeasure Λ
  have he (f : C(X, ℝ)) : (∫ x, f x ∂μ) = L f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ,⟨?_⟩,he⟩
  have h := (he 1).trans h1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), ← Measure.real_def, h, ENNReal.ofReal_one]

end

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem cone_probability (x₀ : X) (P : C(X, ℝ) → Prop)
    (pos : ∀ F, (∀ x, 0 ≤ F x) → P F)
    (add : ∀ F G, P F → P G → P (F+G))
    (mul : ∀ (c : ℝ), 0 ≤ c → ∀ F, P F → P (c • F))
    (consistent : ∀ a : ℝ, P (a • (1 : C(X, ℝ))) → 0 ≤ a) :
    ∃ γ : Measure X, IsProbabilityMeasure γ ∧ ∀ F : C(X, ℝ), P F → 0 ≤ ∫ x, F x ∂γ := by
  let s : PointedCone ℝ C(X, ℝ) :=
    { carrier := { F | P F }
      zero_mem' := pos _ (fun x => le_rfl)
      smul_mem' := fun c F h => mul c c.property F h
      add_mem' := fun h k => add _ _ h k }
  let f := (ContinuousMap.evalCLM ℝ (M := ℝ) x₀).toLinearMap.toPMap
    (Submodule.span ℝ {(1 : C(X, ℝ))})
  have hs : ∀ x : f.domain, (x : C(X, ℝ)) ∈ s → 0 ≤ f x := by
    rintro ⟨x,hx⟩ h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    change 0 ≤ a * 1
    rw [mul_one]
    exact consistent a h
  have hd : ∀ y, ∃ x : f.domain, (x : C(X, ℝ)) + y ∈ s := by
    intro y
    refine ⟨⟨‖y‖ • (1:C(X, ℝ)), Submodule.mem_span_singleton.mpr ⟨_,rfl⟩⟩,?_⟩
    refine pos _ fun x => ?_
    have h := y.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h
    change 0 ≤ ‖y‖ * 1 + y x
    linarith [(abs_le.mp h).1]
  obtain ⟨L,hL,hp⟩ := riesz_extension s f hs hd
  have h1 : L 1 = 1 :=
    hL ⟨1,Submodule.subset_span (mem_singleton (1 : C(X, ℝ)))⟩
  obtain ⟨γ,hγ,e⟩ := represent L (fun F h => hp F (pos F h)) h1
  exact ⟨γ,hγ,fun F h => (hp F h).trans_eq (e F).symm⟩

end

section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Jointly requested upper bounds on expectations, closed under finite
nonnegative linear combinations. -/
structure MomentCone (X : Type*) [TopologicalSpace X] where
  admits : C(X × X, ℝ) → ℝ → Prop
  zero : admits 0 0
  add : ∀ {F G a b}, admits F a → admits G b → admits (F+G) (a+b)
  smul : ∀ {F a c}, 0 ≤ c → admits F a → admits ((c:ℝ) • F) (c*a)

namespace MomentCone

variable (T : MomentCone X) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def Dual : Prop :=
  ∀ (F : C(X × X, ℝ)) (a : ℝ), T.admits F a → ∀ u v : C(X, ℝ),
    (∀ x y, u x + v y ≤ F (x,y)) → (∫ x, u x ∂μ) + (∫ y, v y ∂ν) ≤ a

private def covers (G : C(X × X, ℝ)) : Prop :=
  ∃ (F : C(X × X, ℝ)) (a : ℝ), T.admits F a ∧ ∃ u v : C(X, ℝ),
    a ≤ (∫ x, u x ∂μ) + (∫ y, v y ∂ν) ∧ ∀ x y, u x + v y - F (x,y) ≤ G (x,y)

private lemma ci (f : C(X, ℝ)) (ρ : Measure X) [IsFiniteMeasure ρ] :
    Integrable f ρ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma positive (G : C(X × X, ℝ)) (h : ∀ x, 0 ≤ G x) : T.covers μ ν G := by
  refine ⟨0,0,T.zero,0,0,by simp,fun x y => ?_⟩
  simpa using h (x,y)

private lemma closed_add (G H : C(X × X, ℝ)) (hg : T.covers μ ν G) (hh : T.covers μ ν H) :
    T.covers μ ν (G+H) := by
  obtain ⟨F,a,ha,u,v,huv,hF⟩ := hg
  obtain ⟨B,b,hb,x,y,hxy,hB⟩ := hh
  refine ⟨F+B,a+b,T.add ha hb,u+x,v+y,?_,fun p q => ?_⟩
  · simp only [ContinuousMap.add_apply]
    rw [integral_add (ci u μ) (ci x μ),integral_add (ci v ν) (ci y ν)]
    linarith
  · simp only [ContinuousMap.add_apply]
    linarith [hF p q,hB p q]

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma closed_smul (c : ℝ) (hc : 0 ≤ c) (G : C(X × X, ℝ)) (h : T.covers μ ν G) :
    T.covers μ ν (c • G) := by
  obtain ⟨F,a,ha,u,v,huv,hF⟩ := h
  refine ⟨c • F,c*a,T.smul hc ha,c • u,c • v,?_,fun p q => ?_⟩
  · simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,← mul_add]
    exact mul_le_mul_of_nonneg_left huv hc
  · simp only [ContinuousMap.smul_apply,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hF p q) hc]

omit [IsProbabilityMeasure ν] in
private lemma consistent (h : T.Dual μ ν) (a : ℝ)
    (ha : T.covers μ ν (a • (1 : C(X × X, ℝ)))) : 0 ≤ a := by
  obtain ⟨F,b,hb,u,v,huv,hF⟩ := ha
  have he := h F b hb (u - ContinuousMap.const X a) v (by
    intro x y
    have hh := hF x y
    simp only [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one] at hh
    simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply]
    linarith)
  simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply] at he
  rw [integral_sub (ci u μ) (integrable_const _),integral_const,probReal_univ,one_smul] at he
  linarith

variable {γ : Measure (X × X)} [IsProbabilityMeasure γ]

omit [IsProbabilityMeasure ν] in
private lemma lower (h : ∀ G, T.covers μ ν G → 0 ≤ ∫ z, G z ∂γ)
    {F : C(X × X, ℝ)} {a : ℝ} (ha : T.admits F a) (u v : C(X, ℝ)) :
    (∫ x, u x ∂μ) + (∫ y, v y ∂ν) - a ≤
      ∫ z, u z.1 + v z.2 - F z ∂γ := by
  let c := (∫ x, u x ∂μ) + (∫ y, v y ∂ν) - a
  let G : C(X × X, ℝ) := ⟨fun z => u z.1 + v z.2 - F z, by fun_prop⟩
  have he := h (G - ContinuousMap.const _ c) (by
    refine ⟨F,a,ha,u - ContinuousMap.const _ c,v,?_,fun x y => ?_⟩
    · simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply]
      rw [integral_sub (ci u μ) (integrable_const _),integral_const,probReal_univ,one_smul]
      unfold c
      linarith
    · simp only [G,ContinuousMap.sub_apply,ContinuousMap.const_apply,ContinuousMap.coe_mk]
      linarith)
  simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply] at he
  rw [integral_sub (ci G γ) (integrable_const _),integral_const,probReal_univ,one_smul] at he
  exact sub_nonneg.mp he

omit [IsProbabilityMeasure ν] in
private lemma pair (h : ∀ G, T.covers μ ν G → 0 ≤ ∫ z, G z ∂γ) (u v : C(X, ℝ)) :
    (∫ z, u z.1 + v z.2 ∂γ) = (∫ x, u x ∂μ) + (∫ y, v y ∂ν) := by
  have h1 := T.lower μ ν h T.zero u v
  have h2 := T.lower μ ν h T.zero (-u) (-v)
  simp only [ContinuousMap.neg_apply,ContinuousMap.zero_apply,sub_zero,
    ← neg_add, integral_neg] at h1 h2
  exact le_antisymm (by linarith) h1

/-- All the specified upper bounds hold for one probability coupling. -/
theorem plan (x₀ : X) (h : T.Dual μ ν) :
    ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      ∀ F a, T.admits F a → (∫ z, F z ∂γ) ≤ a := by
  obtain ⟨γ,hγ,he⟩ := cone_probability (x₀,x₀) _ (T.positive μ ν)
    (T.closed_add μ ν) (T.closed_smul μ ν) (T.consistent μ ν h)
  refine ⟨γ,hγ,?_,?_,?_⟩
  · apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    refine (integral_map (μ := γ) measurable_fst.aemeasurable
      f.continuous.aestronglyMeasurable).trans ?_
    simpa using T.pair μ ν he f.toContinuousMap 0
  · apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    refine (integral_map (μ := γ) measurable_snd.aemeasurable
      f.continuous.aestronglyMeasurable).trans ?_
    simpa using T.pair μ ν he 0 f.toContinuousMap
  · intro F a ha
    simpa [integral_neg] using T.lower μ ν he ha 0 0

end MomentCone

end

end TruthMines.Core.Analysis.TransportDual
