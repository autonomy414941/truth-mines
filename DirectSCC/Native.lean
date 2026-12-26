module

public import Anchor
public import TruthMines.Core.Geometry.Lorentzian.MGHD.Development

/-! # The universal property in the stipulated carrier universe -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {a : VacuumInitialData Vec3 S}
variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {G : LorentzianMetric I₄ M} {T : TimeOrientation G}
  {m : SpacelikeMarking G Vec3 S}

abbrev Dev (a : VacuumInitialData Vec3 S) := GHDevelopment.{0,0,0,0} a Vec4

abbrev package (h : IsGloballyHyperbolicVacuumDevelopment4 a G T m) : Dev a where
  M := M
  metric := G
  vacuum := h.is_vacuum
  orient := T
  marking := m
  future_normal := h.future_normal
  first_form := h.induced_metric_eq
  second_form := h.second_form_eq
  achronal := h.achronal_slice
  cauchy := h.cauchy_slice
  stronglyCausal := h.strongly_causal
  compactDiamonds := h.compact_diamonds

theorem unpack (D : Dev a) :
    IsGloballyHyperbolicVacuumDevelopment4 a D.metric D.orient D.marking :=
  ⟨D.vacuum, D.stronglyCausal, D.compactDiamonds, D.cauchy, D.achronal,
    D.future_normal, D.first_form, D.second_form⟩

structure Comparison (D H : Dev a) (e : D.M → H.M) : Prop where
  smooth : ContMDiff I₄ I₄ ∞ e
  inj : Injective e
  op : IsOpenMap e
  iso : ∀ (x : D.M) (u v : TangentSpace I₄ x),
    H.metric.form (e x) (mfderiv I₄ I₄ e x u) (mfderiv I₄ I₄ e x v) = D.metric.form x u v
  time : ∀ x, H.metric.form (e x) (H.orient.field (e x)) (mfderiv I₄ I₄ e x (D.orient.field x)) < 0
  marking : ∀ s, e (D.marking.map s) = H.marking.map s

variable {D H : Dev a} {e : D.M → H.M}

theorem compare (h : IsCauchyFixingEmbedding D H e) : Comparison D H e :=
  ⟨contMDiffOn_univ.mp h.isometry.1, h.openEmbedding.injective, h.openEmbedding.isOpenMap,
    fun x => h.isometry.2.2 x (mem_univ x), fun x => h.preserves_orient x (mem_univ x),
    h.fixes_marking⟩

def Universal (D : Dev a) : Prop := ∀ H : Dev a, ∃ e, Comparison H D e

lemma universal_iff (D : Dev a) :
    Universal D ↔ IsMaximalGloballyHyperbolicVacuumDevelopment4 a D.metric D.orient D.marking := by
  constructor
  · intro h
    refine ⟨unpack D, ?_⟩
    intro M ts t2 sc c ch hm g T m hM
    obtain ⟨e, he⟩ := h (package hM)
    exact ⟨e, he.smooth, he.inj, he.op, he.iso, he.time, he.marking⟩
  · intro h H
    obtain ⟨e, h1,h2,h3,h4,h5,h6⟩ := h.maximal H.M H.top H.t2 H.secondCountable H.connected
      H.charted H.manifold H.metric H.orient H.marking (unpack H)
    exact ⟨e, h1,h2,h3,h4,h5,h6⟩

end Direct
end TruthMines.Results.StrongCosmicCensorship
