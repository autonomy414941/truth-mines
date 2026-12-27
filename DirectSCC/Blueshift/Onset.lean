module

public import DirectSCC.Blueshift.Front

/-! # Existence of a clock on a final interval with no regularity assumed for the maximizers -/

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
lemma max_point (hm : IsCompact (visible T F x t t R))
    (hw : R < ‖w‖) (hc : T.Causal (F w) (x t)) :
    ∃ z : Vec3, R < ‖z‖ ∧ T.Causal (F z) (x t) ∧
      ∀ y, T.Causal (F y) (x t) → ‖y‖ ≤ ‖z‖ := by
  have hn : (t,w) ∈ visible T F x t t R := ⟨⟨le_rfl,le_rfl⟩,hw.le,hc⟩
  obtain ⟨⟨r,z⟩,hz,hm'⟩ := hm.exists_isMaxOn ⟨_,hn⟩
    (show Continuous (fun p : ℝ × Vec3 => ‖p.2‖) from continuous_snd.norm).continuousOn
  obtain ⟨⟨ha,hb⟩,_,hc'⟩ := hz
  change T.Causal (F z) (x r) at hc'
  rw [show r = t from le_antisymm hb ha] at hc'
  have hp : R < ‖z‖ := hw.trans_le (show ‖w‖ ≤ ‖z‖ from isMaxOn_iff.mp hm' (t,w) hn)
  have hh : ∀ y, T.Causal (F y) (x t) → ‖y‖ ≤ ‖z‖ := by
    intro y hy
    by_contra! h
    have hle : (t,y) ∈ visible T F x t t R := ⟨⟨le_rfl,le_rfl⟩,(hp.trans h).le,hy⟩
    exact h.not_ge (isMaxOn_iff.mp hm' (t,y) hle)
  exact ⟨z,hp,hc',hh⟩

include D in
lemma outer_exists (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (hu : u ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo u 1)
    (hr : E.R₀ + 1 ≤ R) (hw : R < ‖w‖)
    (hc : T.Causal (position E m i w) (x u)) :
    ∃ z : Vec3, R < ‖z‖ ∧ T.Causal (position E m i z) (x t) ∧
      position E m i z ≠ x t ∧
      ∀ y, T.Causal (position E m i y) (x t) → ‖y‖ ≤ ‖z‖ := by
  have hm := compact_visible D i hx (hu.1.trans ht.1) ht.2 hr
  have hv := hc.trans_chronological (chronology hx hu.1 ht.2 ht.1)
  obtain ⟨z,hz,hc',hmax⟩ := max_point hm hw hv.causal
  refine ⟨z,hz,hc',fun he => ?_,hmax⟩
  exact D.achronal_slice _ ⟨(E.endChart i).symm w,rfl⟩ _ ⟨(E.endChart i).symm z,he⟩ hv

include D in
lemma start_clock (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (h : distant T (position E m i) x) (hr : E.R₀ + 1 ≤ R) :
    ∃ u ∈ Ioo (0:ℝ) 1, ∃ f, front T (position E m i) x f u R := by
  obtain ⟨u,hu,w,hw,hc⟩ := h R
  have ho := fun t (ht : t ∈ Ioo u 1) => outer_exists D i hx hu ht hr hw hc
  choose! z hz using ho
  have hp := (lt_trans E.hR₀_pos (lt_add_one E.R₀)).trans_le hr
  refine ⟨u,hu,fun t => Real.log (‖z t‖^2),fun t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz t ht
  exact ⟨z t,h₁,hp.trans h₁,h₂,h₃,rfl,h₄⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
