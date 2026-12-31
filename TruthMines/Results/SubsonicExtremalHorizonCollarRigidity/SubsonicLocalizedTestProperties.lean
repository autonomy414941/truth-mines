/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualLocalizedTest
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylTestOperators

/-!
# The actual compact tests have zero generator mean

For sufficiently large lower logarithmic radius the entire
spatial band belongs to the actual signed logarithmic chart.
The weight is independent of time, so the actual zero-mean
curvature generator derivative retains its zero mean after
localization. Every derivative of a compact test vanishes
outside the closed compact band, including where coefficients
are pasted to their global extensions.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

lemma cylTest_D_zero_outside {P:ℝ} {u:CylTestFn P} {K:Set E4} (hK:IsClosed K)
    (hu:∀ z:E,proj4 z∉K→u z=0) {z:E} (hz:proj4 z∉K) (a:I):
    D a u z=0 :=
  D_const_on_open (hK.isOpen_compl.preimage continuous_proj4)
    (fun z hz=>hu z hz) hz a

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem exists_spatialBand_domain {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0):
    ∃ t₀:ℝ,0≤t₀ ∧ ∀ T≥t₀,∀ N:ℝ,A.spatialBand T N⊆A.P.logSpatialDomain Γ :=by
  obtain ⟨t₀,ht₀,h⟩:=A.exists_logTail hg
  refine ⟨t₀,ht₀,fun T hT N y hy=>?_⟩
  rcases hy with ⟨⟨b,t⟩,⟨hb,ht⟩,rfl⟩
  have hP:=HorizonShell4.period_pos hΩ
  have hv:(0:ℝ)∈Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω):=⟨by linarith,hP.le⟩
  have hz: b+(0:ℝ) • e 0+t • e 1∈A.P.logDomain Γ:=
    (h b hb 0 hv t (hT.trans ht.1) 1 (Or.inl rfl)).1
  have hb0:b 0=0:=(p.baseSpacetime_zero i hb).1
  have h0:(b+t • e 1) 0=0:=by simp [hb0,e]
  change embed4 0 (proj4 (b+t • e 1))∈A.P.logDomain Γ
  rw [←h0,embed4_proj4]
  simpa only [zero_smul,add_zero] using hz

lemma localizedVariation_curvature_mean {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (phase:ℝ→ℝ) (T:ℝ) (N:ℕ)
    {y:E4} (hy:y∈A.P.logSpatialDomain Γ) (a:I) (b:Fin 3→I):
    ∫ v in 0..HorizonShell4.period Ω,
      A.localizedVariation Γ sgn T N phase (.curv a b) (embed4 v y)=0 :=by
  have hweight(v:ℝ):A.angularWeight (embed4 v y)=A.angularWeight (embed4 0 y):=by
    have h:=A.angularWeight_time (embed4 0 y) v
    rwa [←congrFun (HorizonShell4.vTranslationFlow_eq_add v) (embed4 0 y),
      HorizonShell4.vTranslationFlow,proj4_embed4,embed4_zero_coord,zero_add] at h
  have he:(fun v:ℝ=>A.localizedVariation Γ sgn T N phase (.curv a b) (embed4 v y))=
      (fun v:ℝ=>(Real.exp (phase (y 0))*A.angularWeight (embed4 0 y)*tailCutoff T N (y 0))*
        A.P.logVariation Γ sgn (.curv a b) (embed4 v y)):=by
    funext v
    unfold localizedVariation
    rw [hweight]
    rfl
  rw [he,intervalIntegral.integral_const_mul,A.P.logCurvature_zero_mean hg hΩ A.periodic hs hy a b,mul_zero]

theorem localizedCurvatureTests {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {phase:ℝ→ℝ} (hp:ContDiff ℝ ∞ phase)
    (T:ℝ) (N:ℕ) (hband:A.spatialBand T N⊆A.P.logSpatialDomain Γ):
    ∃ u:(I×(Fin 3→I))→CylTestFn (HorizonShell4.period Ω),
      (∀ q,∀ z∈A.P.logDomain Γ,u q z=A.localizedVariation Γ sgn T N phase (.curv q.1 q.2) z) ∧
      (∀ q,∀ z,proj4 z∉A.spatialBand T N→u q z=0) ∧
      (∀ q,∀ y:E4,∫ v in 0..HorizonShell4.period Ω,u q (embed4 v y)=0) :=by
  classical
  have h(q:I×(Fin 3→I)):=A.localizedVariation_extend hg hΩ hs hp T N (.curv q.1 q.2) hband
  choose f hf he hzero using h
  let u:=fun q=>(⟨f q,hf q⟩:CylTestFn (HorizonShell4.period Ω))
  refine ⟨u,he,hzero,?_⟩
  intro q y
  by_cases hy:y∈A.P.logSpatialDomain Γ
  · have hx(v:ℝ):embed4 v y∈A.P.logDomain Γ:=by
      rw [A.P.logDomain_eq_preimage A.periodic Γ]
      simpa only [Set.mem_preimage,proj4_embed4] using hy
    have hh:(fun v:ℝ=>u q (embed4 v y))=
        fun v=>A.localizedVariation Γ sgn T N phase (.curv q.1 q.2) (embed4 v y):=
      funext fun v=>he q _ (hx v)
    rw [hh]
    exact A.localizedVariation_curvature_mean hg hΩ hs phase T N hy q.1 q.2
  · have hh:(fun v:ℝ=>u q (embed4 v y))=(fun _=>0):=by
      funext v
      apply hzero q
      rw [proj4_embed4]
      exact fun h=>hy (hband h)
    rw [hh]
    simp

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
