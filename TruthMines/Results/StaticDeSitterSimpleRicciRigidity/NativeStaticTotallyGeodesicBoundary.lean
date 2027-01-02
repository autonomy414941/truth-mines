/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryMetric
import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
import Mathlib.Tactic.Linarith

/-! # Totally geodesic native horizons

The original half-space chart and the actual induced boundary chart
share their transverse coordinate frame. Tangential differentiation of
metric pairings commutes with restriction. The true static horizon Hessian
vanishes, so the ambient covariant derivative of a tangent field remains
tangential. Koszul's formula then identifies the actual induced
Levi-Civita derivative, without requiring an ambient extension of the
metric through the boundary.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M
local notation "AF" => PseudoRiemannianMetric.TangentField I3 M
local notation "BF" => PseudoRiemannianMetric.TangentField I2 H

def staticBoundaryFrame (p₀ : H) (a : Euc2) : BF :=
  AtlasChart.field (staticBoundaryChart p₀) a

def staticBoundaryAmbientFrame (p₀ : H) (a : Euc2) : AF :=
  staticChartField (chartAt HalfSpace3 p₀.1) (halfSpaceEmbedding 2 a)

theorem staticBoundaryFrame_smooth (p₀ : H) (a : Euc2) {p : H}
    (hp : p ∈ (staticBoundaryChart p₀).source) :
    ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% (staticBoundaryFrame p₀ a)) p :=
  AtlasChart.field_smooth _ (IsManifold.chart_mem_maximalAtlas p₀) a hp

theorem staticBoundaryAmbientFrame_smooth (p₀ : H) (a : Euc2) {p : M}
    (hp : p ∈ (chartAt HalfSpace3 p₀.1).source) :
    ContMDiffAt I3 I3.tangent ∞ (T% (staticBoundaryAmbientFrame p₀ a)) p :=
  staticChartField_smooth _ (IsManifold.chart_mem_maximalAtlas p₀.1) _ hp

theorem staticBoundaryFrame_spans (p₀ : H) {p : H}
    (hp : p ∈ (staticBoundaryChart p₀).source) (v : TangentSpace I2 p) :
    ∃ a : Euc2, staticBoundaryFrame p₀ a p = v := by
  let a := mfderiv I2 I2 (staticBoundaryChart p₀) p v
  refine ⟨a,?_⟩
  exact (AtlasChart.deriv_invertible _ (IsManifold.chart_mem_maximalAtlas p₀) hp).inverse_apply_self _

/-- The actual boundary chart fields push to the ambient chart fields
with inserted zero normal coordinate throughout the boundary chart. -/
theorem staticBoundaryFrame_push (p₀ : H) (a : Euc2) {p : H}
    (hp : p ∈ (staticBoundaryChart p₀).source) :
    staticBoundaryDifferential p (staticBoundaryFrame p₀ a p) =
      staticBoundaryAmbientFrame p₀ a p.1 := by
  let e := chartAt HalfSpace3 p₀.1
  let b := staticBoundaryChart p₀
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p₀.1
  have hb : b ∈ IsManifold.maximalAtlas I2 ∞ H := IsManifold.chart_mem_maximalAtlas p₀
  have hpe : p.1 ∈ e.source := hp
  have he1 : e ∈ IsManifold.maximalAtlas I3 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1:ℕ∞ω) ≤ ∞) he
  have hb1 : b ∈ IsManifold.maximalAtlas I2 1 H :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1:ℕ∞ω) ≤ ∞) hb
  have hcod : MDifferentiableAt I3 𝓘(ℝ,Euc3) (e.extend I3) (staticBoundaryInclusion p) :=
    e.mdifferentiableAt_extend he1 hpe
  have hdom := b.mdifferentiableAt_extend hb1 hp
  have hi := (staticBoundaryInclusion_smooth p).mdifferentiableAt (by simp)
  have hEmb : MDifferentiableAt I2 𝓘(ℝ,Euc3) (halfSpaceEmbedding 2 : Euc2 → Euc3)
      (b.extend I2 p) := (halfSpaceEmbedding 2).differentiableAt.mdifferentiableAt
  have hev : (e.extend I3 ∘ staticBoundaryInclusion) =ᶠ[𝓝 p]
      (halfSpaceEmbedding 2) ∘ b.extend I2 := by
    filter_upwards [b.open_source.mem_nhds hp] with q hq
    exact staticBoundaryInclusion_chart_eq p₀ q hq
  let v := staticBoundaryFrame p₀ a p
  have h := congrArg (fun D : TangentSpace I2 p →L[ℝ] Euc3 => D v)
    (hev.mfderiv_eq (I := I2) (I' := 𝓘(ℝ,Euc3)))
  change (mfderiv I2 𝓘(ℝ,Euc3) (e.extend I3 ∘ staticBoundaryInclusion) p) v =
    (mfderiv I2 𝓘(ℝ,Euc3) ((halfSpaceEmbedding 2 : Euc2 → Euc3) ∘ b.extend I2) p) v at h
  rw [mfderiv_comp p hcod hi,mfderiv_comp p hEmb hdom] at h
  change mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) p.1 (staticBoundaryDifferential p v) =
    mfderiv I2 𝓘(ℝ,Euc3) (halfSpaceEmbedding 2 : Euc2 → Euc3) (b.extend I2 p)
      (mfderiv I2 I2 b p v) at h
  rw [mfderiv_eq_fderiv,(halfSpaceEmbedding 2).hasFDerivAt.fderiv,
    show mfderiv I2 I2 b p v = a from AtlasChart.push_field b hb a hp] at h
  apply (chartCoordEquiv he hpe).injective
  change mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) p.1 (staticBoundaryDifferential p v) =
    mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) p.1 (staticChartField e (halfSpaceEmbedding 2 a) p.1)
  rw [staticChartField_push e he _ hpe,h]
  rfl

theorem staticBoundaryScalarRate_composition (f : M → ℝ) (p : H)
    (v : TangentSpace I2 p) (hf : MDifferentiableAt I3 𝓘(ℝ,ℝ) f p.1) :
    mvfderiv I2 (f ∘ staticBoundaryInclusion) p v =
      mvfderiv I3 f p.1 (staticBoundaryDifferential p v) := by
  have hf' : MDifferentiableAt I3 𝓘(ℝ,ℝ) f (staticBoundaryInclusion p) := hf
  exact mvfderiv_comp_apply p hf' ((staticBoundaryInclusion_smooth p).mdifferentiableAt (by simp)) v

/-- Actual native scalar metric derivatives before and after the
boundary restriction. -/
theorem staticBoundaryFrame_metricRate (S : CompactOrientedStaticDeSitterTriple M)
    (p₀ : H) (a b c : Euc2) {p : H} (hp : p ∈ (staticBoundaryChart p₀).source) :
    S.g.metricRate (staticBoundaryAmbientFrame p₀ a) (staticBoundaryAmbientFrame p₀ b)
      (staticBoundaryAmbientFrame p₀ c) p.1 =
    (staticBoundaryMetric S).metricRate (staticBoundaryFrame p₀ a) (staticBoundaryFrame p₀ b)
      (staticBoundaryFrame p₀ c) p := by
  let X := staticBoundaryAmbientFrame p₀ a
  let Y := staticBoundaryAmbientFrame p₀ b
  let Z := staticBoundaryAmbientFrame p₀ c
  let W := staticBoundaryFrame p₀ a
  let T := (staticBoundaryMetric S).pairField (staticBoundaryFrame p₀ b) (staticBoundaryFrame p₀ c)
  have hp' : p.1 ∈ (chartAt HalfSpace3 p₀.1).source := hp
  have hY := (staticBoundaryAmbientFrame_smooth p₀ b hp').mdifferentiableAt (by simp)
  have hZ := (staticBoundaryAmbientFrame_smooth p₀ c hp').mdifferentiableAt (by simp)
  have eq : S.g.pairField Y Z ∘ staticBoundaryInclusion =ᶠ[𝓝 p] T := by
    filter_upwards [(staticBoundaryChart p₀).open_source.mem_nhds hp] with q hq
    change S.g.form q.1 (Y q.1) (Z q.1) = (staticBoundaryMetric S).form q
      (staticBoundaryFrame p₀ b q) (staticBoundaryFrame p₀ c q)
    rw [staticBoundaryMetric_pair,staticBoundaryFrame_push p₀ b hq,staticBoundaryFrame_push p₀ c hq]
  have h := staticBoundaryScalarRate_composition (S.g.pairField Y Z) p (W p)
    (S.g.pairField_mdifferentiableAt Y Z p.1 hY hZ)
  rw [staticBoundaryFrame_push p₀ a hp] at h
  unfold PseudoRiemannianMetric.metricRate
  change mvfderiv I3 (S.g.pairField Y Z) p.1 (X p.1) = mvfderiv I2 T p (W p)
  rw [← h]
  unfold mvfderiv
  rw [eq.mfderiv_eq (I := I2) (I' := 𝓘(ℝ,ℝ))]
  rfl

/-- Covariant differentiation of an actual tangential ambient field
in a tangential direction stays in the tangent image. Only a genuine
local boundary restriction is required. -/
theorem staticBoundary_cov_tangential (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (X : AF) (hX : MDifferentiableAt I3 I3.tangent (T% X) p.1)
    (hXtan : ∀ᶠ q in 𝓝 p, X q.1 ∈ range (staticBoundaryDifferential q))
    (v : TangentSpace I2 p) :
    S.cov X p.1 (staticBoundaryDifferential p v) ∈ range (staticBoundaryDifferential p) := by
  let B := riemannianGrad S.g S.V
  have hB := (S.gradV_smooth p.1).mdifferentiableAt (by simp)
  have hh : S.g.pairField B X ∘ staticBoundaryInclusion =ᶠ[𝓝 p] (fun _ : H => (0:ℝ)) := by
    filter_upwards [hXtan] with q hq
    exact (staticBoundaryDifferential_range_normal S q (X q.1)).mp hq
  have h := staticBoundaryScalarRate_composition (S.g.pairField B X) p v
    (S.g.pairField_mdifferentiableAt B X p.1 hB hX)
  have hz : mvfderiv I2 (S.g.pairField B X ∘ staticBoundaryInclusion) p v = 0 := by
    unfold mvfderiv
    rw [hh.mfderiv_eq (I := I2) (I' := 𝓘(ℝ,ℝ)),mfderiv_const]
    simp
  rw [hz] at h
  have hg := S.cov_compatible p.1 B X hB hX (staticBoundaryDifferential p v)
  change mvfderiv I3 (S.g.pairField B X) p.1 (staticBoundaryDifferential p v) =
    S.g.form p.1 (S.cov B p.1 (staticBoundaryDifferential p v)) (X p.1) +
      S.g.form p.1 (S.cov X p.1 (staticBoundaryDifferential p v)) (B p.1) at hg
  rw [← h,staticBoundary_grad_cov_zero S p.2,map_zero,zero_apply,zero_add] at hg
  apply (staticBoundaryDifferential_range_normal S p _).2
  rw [S.g.symmetric]
  exact hg.symm

private theorem staticBoundaryAmbientFrame_koszul (S : CompactOrientedStaticDeSitterTriple M)
    (p₀ : H) (a b c : Euc2) {p : H} (hp : p ∈ (staticBoundaryChart p₀).source) :
    let X := staticBoundaryAmbientFrame p₀ a
    let Y := staticBoundaryAmbientFrame p₀ b
    let Z := staticBoundaryAmbientFrame p₀ c
    2*S.g.form p.1 (S.cov Y p.1 (X p.1)) (Z p.1) =
      S.g.metricRate X Y Z p.1 + S.g.metricRate Y Z X p.1 - S.g.metricRate Z X Y p.1 := by
  let X := staticBoundaryAmbientFrame p₀ a
  let Y := staticBoundaryAmbientFrame p₀ b
  let Z := staticBoundaryAmbientFrame p₀ c
  have hp' : p.1 ∈ (chartAt HalfSpace3 p₀.1).source := hp
  have hX := (staticBoundaryAmbientFrame_smooth p₀ a hp').mdifferentiableAt (by simp)
  have hY := (staticBoundaryAmbientFrame_smooth p₀ b hp').mdifferentiableAt (by simp)
  have hZ := (staticBoundaryAmbientFrame_smooth p₀ c hp').mdifferentiableAt (by simp)
  have h := S.g.koszul S.cov S.cov_compatible S.cov_torsionFree p.1 X Y Z hX hY hZ
  have hb (a b : Euc2) :
      VectorField.mlieBracket I3 (staticBoundaryAmbientFrame p₀ a) (staticBoundaryAmbientFrame p₀ b) p.1 = 0 :=
    staticChartField_bracket _ (IsManifold.chart_mem_maximalAtlas p₀.1) _ _ hp'
  change 2*S.g.form p.1 (S.cov Y p.1 (X p.1)) (Z p.1) = _
  rw [show VectorField.mlieBracket I3 Y Z p.1 = 0 from hb b c,
    show VectorField.mlieBracket I3 X Z p.1 = 0 from hb a c,
    show VectorField.mlieBracket I3 X Y p.1 = 0 from hb a b] at h
  simpa only [map_zero,zero_apply,sub_zero,add_zero] using h

/-- The actual induced connection and ambient connection agree on
the genuine tangential chart frame (the horizon is totally geodesic). -/
theorem staticBoundaryFrame_connection (S : CompactOrientedStaticDeSitterTriple M)
    (p₀ : H) (a b : Euc2) {p : H} (hp : p ∈ (staticBoundaryChart p₀).source) :
    staticBoundaryDifferential p
      (staticBoundaryCov S (staticBoundaryFrame p₀ b) p (staticBoundaryFrame p₀ a p)) =
    S.cov (staticBoundaryAmbientFrame p₀ b) p.1 (staticBoundaryAmbientFrame p₀ a p.1) := by
  let X := staticBoundaryAmbientFrame p₀ a
  let Y := staticBoundaryAmbientFrame p₀ b
  let W := staticBoundaryFrame p₀ a
  let T := staticBoundaryFrame p₀ b
  have hp' : p.1 ∈ (chartAt HalfSpace3 p₀.1).source := hp
  have hY := (staticBoundaryAmbientFrame_smooth p₀ b hp').mdifferentiableAt (by simp)
  have htan : ∀ᶠ q in 𝓝 p, Y q.1 ∈ range (staticBoundaryDifferential q) := by
    filter_upwards [(staticBoundaryChart p₀).open_source.mem_nhds hp] with q hq
    exact ⟨T q,staticBoundaryFrame_push p₀ b hq⟩
  have h := staticBoundary_cov_tangential S p Y hY htan (W p)
  rw [staticBoundaryFrame_push p₀ a hp] at h
  obtain ⟨u,hu⟩ := h
  change staticBoundaryDifferential p (staticBoundaryCov S T p (W p)) = S.cov Y p.1 (X p.1)
  rw [← hu]
  congr 1
  apply (staticBoundaryMetric S).eq_of_form_eq
  intro v
  obtain ⟨c,rfl⟩ := staticBoundaryFrame_spans p₀ hp v
  have ham := staticBoundaryAmbientFrame_koszul S p₀ a b c hp
  have hsp := AtlasChart.koszul (staticBoundaryChart p₀) (IsManifold.chart_mem_maximalAtlas p₀)
    (staticBoundaryMetric S) (staticBoundaryCov S) (staticBoundaryCov_compatible S)
    (staticBoundaryCov_torsionFree S) hp a b c
  change 2*S.g.form p.1 (S.cov Y p.1 (X p.1)) (staticBoundaryAmbientFrame p₀ c p.1) = _ at ham
  rw [staticBoundaryFrame_metricRate S p₀ a b c hp,staticBoundaryFrame_metricRate S p₀ b c a hp,
    staticBoundaryFrame_metricRate S p₀ c a b hp] at ham
  change 2*(staticBoundaryMetric S).form p (staticBoundaryCov S T p (W p))
    (staticBoundaryFrame p₀ c p) =
    (staticBoundaryMetric S).metricRate (staticBoundaryFrame p₀ a) (staticBoundaryFrame p₀ b) (staticBoundaryFrame p₀ c) p +
      (staticBoundaryMetric S).metricRate (staticBoundaryFrame p₀ b) (staticBoundaryFrame p₀ c) (staticBoundaryFrame p₀ a) p -
      (staticBoundaryMetric S).metricRate (staticBoundaryFrame p₀ c) (staticBoundaryFrame p₀ a) (staticBoundaryFrame p₀ b) p at hsp
  rw [← hu,← staticBoundaryFrame_push p₀ c hp,← staticBoundaryMetric_pair] at ham
  linarith

/-- Covariant differentiation commutes with the actual inclusion for
any genuinely related local tangent fields. Their restriction is a
germ on the native boundary, not a claimed ambient field equality. -/
theorem staticBoundaryCov_related (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (X : AF) (Y : BF)
    (hX : MDifferentiableAt I3 I3.tangent (T% X) p.1)
    (hY : MDifferentiableAt I2 StaticBoundaryModel.tangent (T% Y) p)
    (hrel : ∀ᶠ q in 𝓝 p, staticBoundaryDifferential q (Y q) = X q.1)
    (v : TangentSpace I2 p) :
    staticBoundaryDifferential p (staticBoundaryCov S Y p v) =
      S.cov X p.1 (staticBoundaryDifferential p v) := by
  have hp : p ∈ (staticBoundaryChart p).source := staticBoundaryChart_mem p
  have hp' : p.1 ∈ (chartAt HalfSpace3 p.1).source := hp
  obtain ⟨a,rfl⟩ := staticBoundaryFrame_spans p hp v
  let W := staticBoundaryFrame p a
  let Z := staticBoundaryAmbientFrame p a
  have ht : ∀ᶠ q in 𝓝 p, X q.1 ∈ range (staticBoundaryDifferential q) :=
    hrel.mono (fun q hq => ⟨Y q,hq⟩)
  have htan := staticBoundary_cov_tangential S p X hX ht (W p)
  obtain ⟨u,hu⟩ := htan
  change staticBoundaryDifferential p (staticBoundaryCov S Y p (W p)) =
    S.cov X p.1 (staticBoundaryDifferential p (W p))
  rw [← hu]
  congr 1
  apply (staticBoundaryMetric S).eq_of_form_eq
  intro t
  obtain ⟨c,rfl⟩ := staticBoundaryFrame_spans p hp t
  let C := staticBoundaryFrame p c
  let A := staticBoundaryAmbientFrame p c
  have hC := (staticBoundaryFrame_smooth p c hp).mdifferentiableAt (by simp)
  have hA := (staticBoundaryAmbientFrame_smooth p c hp').mdifferentiableAt (by simp)
  let f := S.g.pairField X A
  let g := (staticBoundaryMetric S).pairField Y C
  have hfg : f ∘ staticBoundaryInclusion =ᶠ[𝓝 p] g := by
    filter_upwards [hrel,(staticBoundaryChart p).open_source.mem_nhds hp] with q hq hqb
    change S.g.form q.1 (X q.1) (A q.1) = (staticBoundaryMetric S).form q (Y q) (C q)
    rw [staticBoundaryMetric_pair,hq,staticBoundaryFrame_push p c hqb]
  have h := staticBoundaryScalarRate_composition f p (W p)
    (S.g.pairField_mdifferentiableAt X A p.1 hX hA)
  have heq : mvfderiv I2 g p (W p) = mvfderiv I2 (f ∘ staticBoundaryInclusion) p (W p) := by
    unfold mvfderiv
    rw [hfg.mfderiv_eq (I := I2) (I' := 𝓘(ℝ,ℝ))]
    rfl
  rw [← heq] at h
  have hB := staticBoundaryCov_compatible S p Y C hY hC (W p)
  have hM := S.cov_compatible p.1 X A hX hA (staticBoundaryDifferential p (W p))
  change mvfderiv I2 g p (W p) = (staticBoundaryMetric S).form p
    (staticBoundaryCov S Y p (W p)) (C p) +
    (staticBoundaryMetric S).form p (staticBoundaryCov S C p (W p)) (Y p) at hB
  change mvfderiv I3 f p.1 (staticBoundaryDifferential p (W p)) =
    S.g.form p.1 (S.cov X p.1 (staticBoundaryDifferential p (W p))) (A p.1) +
    S.g.form p.1 (S.cov A p.1 (staticBoundaryDifferential p (W p))) (X p.1) at hM
  have hCp : staticBoundaryDifferential p (C p) = A p.1 := staticBoundaryFrame_push p c hp
  have hWp : staticBoundaryDifferential p (W p) = Z p.1 := staticBoundaryFrame_push p a hp
  have hconn : staticBoundaryDifferential p (staticBoundaryCov S C p (W p)) =
      S.cov A p.1 (Z p.1) := staticBoundaryFrame_connection S p a c hp
  rw [← h,hB,← hu,← hCp,← staticBoundaryMetric_pair] at hM
  rw [hWp,← hconn,← hrel.self_of_nhds,← staticBoundaryMetric_pair] at hM
  change (staticBoundaryMetric S).form p (staticBoundaryCov S Y p (W p)) (C p) =
    (staticBoundaryMetric S).form p u (C p)
  linarith

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
