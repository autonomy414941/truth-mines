module

public import DirectSCC.Blueshift.Retreat

/-! # First arrival on a given initial sphere -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M]
  [IsManifold 𝓘(ℝ,Vec4) ∞ M] [T2Space M]
local notation "TM" => TangentBundle 𝓘(ℝ,Vec4) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable {G : LorentzianMetric 𝓘(ℝ,Vec4) M} {T : TimeOrientation G}
  {g : Geometry Vec4 M} {F : Vec3 → M} {x : ℝ → M} {p : M} {z w : Vec3} {k n : Vec4}
  {s t b : ℝ}

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S]
  [IsManifold 𝓘(ℝ,Vec3) ∞ S] {E : AsymptoticallyFlatStructure3 S}
  {d : AsymptoticallyFlatVacuumData3 E} {m : SpacelikeMarking G Vec3 S}
variable [SecondCountableTopology M] [ConnectedSpace M]

variable (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData G T m)
  (i : Fin E.numEnds) {u R : ℝ} {f : ℝ → ℝ}
omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] in
lemma earliest (hm : IsCompact (visible T F x s t R)) (hw : R ≤ ‖w‖)
    (hst : s ≤ t) (hc : T.Causal (F w) (x t)) :
    ∃ l ∈ Icc s t, (∃ z, R ≤ ‖z‖ ∧ T.Causal (F z) (x l)) ∧
      ∀ b ∈ Icc s t, ∀ z, R ≤ ‖z‖ → T.Causal (F z) (x b) → l ≤ b := by
  have hn : (t,w) ∈ visible T F x s t R := ⟨⟨hst,le_rfl⟩,hw,hc⟩
  obtain ⟨⟨l,z⟩,hz,he⟩ := hm.exists_isMinOn ⟨_,hn⟩
    (show Continuous (Prod.fst : ℝ × Vec3 → ℝ) from continuous_fst).continuousOn
  obtain ⟨hl,hr,hz'⟩ := hz
  exact ⟨l,hl,⟨z,hr,hz'⟩,fun b hb y hy hc' =>
    (isMinOn_iff.mp he (b,y) ⟨hb,hy,hc'⟩)⟩

lemma retreat_below (h : finiteFromLeft f t) (hst : s < t) (hb : b < f t) :
    ∃ r ∈ Ioo s t, b < f r := by
  obtain ⟨K,hK⟩ := h
  have hc : Continuous (fun a => K*a) := by fun_prop
  have he := hc.continuousAt.eventually
    (gt_mem_nhds (show K*0 < f t - b by rw [mul_zero]; exact sub_pos.mpr hb))
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := (eventually_mem_nhdsWithin.and (hK.and
    ((he.filter_mono nhdsWithin_le_nhds).and
      ((gt_mem_nhds (sub_pos.mpr hst)).filter_mono nhdsWithin_le_nhds)))).exists
  change 0 < a at ha
  change K*a < f t - b at h₂
  change a < t-s at h₃
  exact ⟨t-a,⟨by linarith,by linarith⟩,by linarith⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
