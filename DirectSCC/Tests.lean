module

public import DirectSCC.Runout

/-! # Necessary intrinsic properties with no extra extension conditions -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.WeakNullPatchEnergy
open TruthMines.Results.NullFaceAttachment

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
  [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
  {G : LorentzianMetric I₄ M} {T : TimeOrientation G}
  {G' : ContinuousLorentzianMetric4 N} {ι : M → N} {γ : ℝ → N}

open Bundle
attribute [local instance] GeodesicFlow.tangentProductCharts

omit [T2Space N] [ConnectedSpace N] [SecondCountableTopology N] in
lemma pairing (g : ContinuousLorentzianMetric4 N) (hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ) :
    Continuous (fun s => g.form (γ s) (curveVelocity (I := I₄) γ s)
      (curveVelocity (I := I₄) γ s)) := by
  have hv : Continuous (fun s => TotalSpace.mk' Vec4 (γ s) (curveVelocity (I := I₄) γ s)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (GeodesicFlow.tangentLift_smoothAt hγ.contMDiffAt).continuousAt
  have hf : Continuous (fun s => TotalSpace.mk' ℝ (E := Bundle.Trivial N ℝ) (γ s)
      (g.form (γ s) (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s))) :=
    (g.continuous_form.comp hγ.continuous).clm_bundle_apply₂ hv hv
  exact continuous_snd.comp ((Bundle.Trivial.homeomorphProd N ℝ).continuous.comp hf)

structure Intrinsic (T : TimeOrientation G) (x : ℝ → M) : Prop where
  future : T.IsFutureTimelikeCurveOn (Ioo 0 1) x
  escapes : Tendsto x (𝓝[<] 1) (cocompact M)
  terminal_speed : ∃ a : ℝ, a < 0 ∧ Tendsto
    (fun s => G.form (x s) (curveVelocity (I := I₄) x s) (curveVelocity (I := I₄) x s))
    (𝓝[<] 1) (𝓝 a)
  optical : ∀ (g : Optical) (Φ : OpenPartialHomeomorph Event M),
    OpticalPatch g G Φ → reachesFace x Φ → g.admissible → g.finitePatch

lemma interval : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo 0 1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
    eventually_mem_nhdsWithin] with _ h₁ h₂ using ⟨h₁,h₂⟩

lemma test [Nonempty M] (h : IsProperC0W12LocExtension4 G G' ι)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ) (ho : γ 1 ∉ range ι)
    (ht : ∀ s ∈ Icc (0:ℝ) 1, G'.form (γ s) (curveVelocity (I := I₄) γ s)
      (curveVelocity (I := I₄) γ s) < 0)
    (hf : ∀ s ∈ Ico (0:ℝ) 1, ∃ y, ι y = γ s ∧
      G'.form (ι y) (mfderiv I₄ I₄ ι y (T.field y)) (curveVelocity (I := I₄) γ s) < 0) :
    Intrinsic T (invFun ι ∘ γ) := by
  let x := invFun ι ∘ γ
  have he (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : ι (x s) = γ s :=
    invFun_eq ⟨_,(hf s ⟨hs.1.le, hs.2⟩).choose_spec.1⟩
  have hn (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : ι ∘ x =ᶠ[𝓝 s] γ :=
    (isOpen_Ioo.eventually_mem hs).mono he
  have h1 := ht 1 (right_mem_Icc.mpr zero_le_one)
  have ht' : ∀ᶠ s in 𝓝[<] (1:ℝ), ι (x s) = γ s := interval.mono he
  refine ⟨⟨fun _ hs => (smooth_lift h hγ (hn _ hs)).contMDiffWithinAt, ?_⟩,
    escape h hγ.continuous ho ht', ⟨_, h1, ?_⟩,
    fun _ _ hp ha hg => (finite h hγ h1 ho ht' hg hp ha).2⟩
  · intro s hs
    apply lift_timelike h hγ (hn _ hs) (ht _ (Ioo_subset_Icc_self hs))
    obtain ⟨y, hy, hfy⟩ := hf s ⟨hs.1.le, hs.2⟩
    have hyx := h.injective (hy.trans (he _ hs).symm)
    subst y
    exact hfy
  apply ((pairing G' hγ).continuousWithinAt (s := Iio 1) (x := 1)).tendsto.congr'
  filter_upwards [interval] with s hs
  have hc := mfderiv_comp s (h.smooth_emb.contMDiffAt.mdifferentiableAt (by simp))
    ((smooth_lift h hγ (hn _ hs)).mdifferentiableAt (by simp))
  have hd := (hn _ hs).symm.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := I₄)
  rw [hc] at hd
  dsimp only [curveVelocity]
  rw [hd, ← (hn _ hs).self_of_nhds, ← h.isometry]
  rfl

lemma intrinsic [Nonempty M] (h : IsFutureC0W12LocExtendible4 G T) :
    ∃ x, Intrinsic T x := by
  obtain ⟨N, t, hN, hs, hc, c, hm, g, ι, hi, z, ho, γ, hγ, rfl, ht, hf⟩ := h
  exact ⟨_, test hi hγ ho ht hf⟩

end Direct
end TruthMines.Results.StrongCosmicCensorship
