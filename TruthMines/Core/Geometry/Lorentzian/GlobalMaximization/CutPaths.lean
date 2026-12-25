module

public import TruthMines.Core.Geometry.Lorentzian.NormalLength.Paths
public import TruthMines.Core.Geometry.Lorentzian.CausalChartCone
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Proper-time additivity and cutting native causal paths

The existing smooth pieces can be restricted at arbitrary parameter
values. Continuity of their true tangent field gives integrability, so
proper-time addition across cuts is exact. Finite chains retain all
curve witnesses while being concatenated or confined to subregions.
-/

@[expose] public noncomputable section
open Set Bundle MeasureTheory
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : LorentzianMetric I M} {p q r : M}

namespace SmoothCurvePiece
variable (c : SmoothCurvePiece I p q)

/-- Actual proper-time integrand of the existing proper-time integral. -/
def properTimeSpeed (G : LorentzianMetric I M) (t : ℝ) : ℝ :=
  Real.sqrt (-G.form (c.curve t) (curveVelocity (I := I) c.curve t)
    (curveVelocity (I := I) c.curve t))

theorem properTimeSpeed_continuousOn : ContinuousOn (c.properTimeSpeed G) (Icc c.start c.finish) := by
  let S := Icc c.start c.finish
  let lift : S → TangentBundle 𝓘(ℝ,ℝ) ℝ := fun t => TotalSpace.mk' ℝ t.1 (1:ℝ)
  let V := tangentMap 𝓘(ℝ,ℝ) I c.curve ∘ lift
  have L : Continuous lift := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)
  have cv : Continuous V := continuous_iff_continuousAt.mpr fun t =>
    ((c.smooth t.1 t.2).continuousAt_tangentMap (x₀ := lift t) (by simp)).comp L.continuousAt
  have cc : Continuous (fun t : S => c.curve t.1) :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp cv
  have v' : Continuous (fun t : S =>
      TotalSpace.mk' E (c.curve t.1) (curveVelocity (I := I) c.curve t.1)) := cv
  exact continuousOn_iff_continuous_domRestrict.mpr
    (Real.continuous_sqrt.comp
      ((G.toPseudoRiemannianMetric.continuous_pair cc v' v').neg))

theorem properTime_nonneg : 0 ≤ c.properTime G :=
  intervalIntegral.integral_nonneg c.ordered.le (fun _ _ => Real.sqrt_nonneg _)

theorem properTime_restrict_eq {a b : ℝ} (ha : c.start ≤ a) (hb : b ≤ c.finish) (hab : a < b) :
    (c.restrict ha hb hab).properTime G = ∫ t in a..b, c.properTimeSpeed G t := rfl

theorem IsFutureCausal.restrict {T : TimeOrientation G} {c : SmoothCurvePiece I p q}
    (h : c.IsFutureCausal T) {a b : ℝ} (ha : c.start ≤ a) (hb : b ≤ c.finish) (hab : a < b) :
    (c.restrict ha hb hab).IsFutureCausal T :=
  fun t ht => h t ⟨ha.trans ht.1,ht.2.trans hb⟩

/-- Every point of a genuine causal piece lies between its endpoints
for the original ambient causal relation. -/
theorem causal_between {T : TimeOrientation G} (hc : c.IsFutureCausal T)
    {t : ℝ} (ht : t ∈ Icc c.start c.finish) :
    T.Causal p (c.curve t) ∧ T.Causal (c.curve t) q := by
  constructor
  · rcases ht.1.eq_or_lt with e | h
    · rw [←e,c.start_eq]
      exact Relation.ReflTransGen.refl
    · have a : T.Causal (c.curve c.start) (c.curve t) :=
        Relation.ReflTransGen.single ⟨c.restrict le_rfl ht.2 h,hc.restrict le_rfl ht.2 h⟩
      rwa [c.start_eq] at a
  · rcases ht.2.eq_or_lt with e | h
    · rw [e,c.finish_eq]
      exact Relation.ReflTransGen.refl
    · have a : T.Causal (c.curve t) (c.curve c.finish) :=
        Relation.ReflTransGen.single ⟨c.restrict ht.1 le_rfl h,hc.restrict ht.1 le_rfl h⟩
      rwa [c.finish_eq] at a

end SmoothCurvePiece

namespace TimeOrientation

variable (T : TimeOrientation G)

/-- The genuine causal diamond in the established ambient causal relation. -/
def causalDiamond (p q : M) : Set M := {x | T.Causal p x ∧ T.Causal x q}

theorem causalWithin_univ_iff : T.CausalWithin univ p q ↔ T.Causal p q := by
  constructor
  · rintro ⟨_,h⟩
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih =>
      obtain ⟨c,hc,_⟩ := e
      exact Relation.ReflTransGen.tail ih ⟨c,hc⟩
  · intro h
    refine ⟨mem_univ _,?_⟩
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih =>
      obtain ⟨c,hc⟩ := e
      exact Relation.ReflTransGen.tail ih ⟨c,hc,fun _ _ => mem_univ _⟩

namespace CausalChainWithin
variable {T} {U V : Set M}

/-- Concatenation of the actual witnessed chains. -/
def append {p q r : M} (P : T.CausalChainWithin U p q) :
    T.CausalChainWithin U q r → T.CausalChainWithin U p r
  | .nil _ _ => P
  | .snoc Q c hc hi => .snoc (append P Q) c hc hi

theorem length_append {p q r : M} (P : T.CausalChainWithin U p q)
    (Q : T.CausalChainWithin U q r) : (P.append Q).length = P.length + Q.length := by
  induction Q with
  | nil hp => simp [append,length]
  | snoc Q c hc hi ih => simp [append,length,ih,add_assoc]

/-- Every point of the original chain remains in its concatenation
with an actual subsequent chain. -/
theorem image_prefix_append {p q r : M} (P : T.CausalChainWithin U p q)
    (Q : T.CausalChainWithin U q r) : P.image ⊆ (P.append Q).image := by
  induction Q with
  | nil _ => simp only [append,subset_rfl]
  | snoc Q c hc hi ih =>
    simp only [append,image]
    exact ih.trans subset_union_left

/-- Confine a chain to a region containing its entire image. -/
def confine {p q : M} : (P : T.CausalChainWithin U p q) → P.image ⊆ V →
    T.CausalChainWithin V p q
  | .nil _ hp, sub => .nil p (sub (by simp [image]))
  | .snoc P c hc hi, sub =>
    .snoc (confine P (fun x hx => sub (by simp only [image]; exact Or.inl hx))) c hc
      (fun t ht => sub (by simp only [image]; exact Or.inr ⟨t,ht,rfl⟩))

theorem length_confine {p q : M} (P : T.CausalChainWithin U p q) (sub : P.image ⊆ V) :
    (P.confine sub).length = P.length := by
  induction P with
  | nil hp => simp only [confine,length]
  | snoc P c hc hi ih =>
    simp only [confine,length]
    rw [ih]

theorem length_nonneg {p q : M} (P : T.CausalChainWithin U p q) : 0 ≤ P.length := by
  induction P with
  | nil hp => simp [length]
  | snoc P c hc hi ih =>
    simp only [length]
    exact add_nonneg ih c.properTime_nonneg

theorem ambient_causal {p q : M} (P : T.CausalChainWithin U p q) : T.Causal p q := by
  induction P with
  | nil hp => exact Relation.ReflTransGen.refl
  | snoc P c hc hi ih => exact Relation.ReflTransGen.tail ih ⟨c,hc⟩

/-- The entire actual chain is contained in its ambient causal diamond. -/
theorem image_subset_causalDiamond {p q : M} (P : T.CausalChainWithin U p q) :
    P.image ⊆ T.causalDiamond p q := by
  induction P with
  | nil hp =>
    intro x hx
    have e : x = p := by simpa only [image,mem_singleton_iff] using hx
    subst x
    exact ⟨Relation.ReflTransGen.refl,Relation.ReflTransGen.refl⟩
  | snoc P c hc hi ih =>
    intro x hx
    simp only [image] at hx
    rcases hx with hx | ⟨t,ht,rfl⟩
    · exact ⟨(ih hx).1,(ih hx).2.trans (Relation.ReflTransGen.single ⟨c,hc⟩)⟩
    · have h := c.causal_between hc ht
      exact ⟨P.ambient_causal.trans h.1,h.2⟩

end CausalChainWithin
end TimeOrientation
end TruthMines.Core.Geometry.Lorentzian
