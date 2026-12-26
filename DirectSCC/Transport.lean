module

public import DirectSCC.Native
public import DirectSCC.Trace
import TruthMines.Results.AsymptoticallyKasnerInextendibility.BoundaryBoxChart

/-! # Transporting the actual smooth boundary curve, including its future direction -/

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
variable {D H : Dev a} {e : D.M → H.M}

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ConnectedSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
  {g : ContinuousLorentzianMetric4 N} {ι : H.M → N}

lemma Comparison.proper (h : Comparison D H e) (hi : IsProperC0W12LocExtension4 H.metric g ι) :
    IsProperC0W12LocExtension4 D.metric g (ι ∘ e) := by
  refine ⟨hi.smooth_emb.comp h.smooth, hi.injective.comp h.inj, hi.isOpenMap.comp h.op,
    ?_, ?_, hi.weak_w12⟩
  · intro hp
    apply hi.proper_range
    exact range_eq_univ.mpr ((range_eq_univ.mp hp).of_comp)
  intro x u v
  rw [mfderiv_comp x (hi.smooth_emb.mdifferentiableAt (by simp))
    (h.smooth.mdifferentiableAt (by simp))]
  exact (hi.isometry _ _ _).trans (h.iso x u v)

lemma Comparison.pull (h : Comparison D H e) (hs : Surjective e)
    (he : IsFutureC0W12LocExtendible4 H.metric H.orient) :
    IsFutureC0W12LocExtendible4 D.metric D.orient := by
  obtain ⟨N, t, hN, sc, cn, c, hm, g, ι, hi, z, ho, γ, hγ, rfl, ht, hf⟩ := he
  refine ⟨N, t, hN, sc, cn, c, hm, g, ι ∘ e, h.proper hi, γ 1, ?_, γ, hγ, rfl, ht, ?_⟩
  · rintro ⟨x, hxe⟩
    exact ho ⟨e x,hxe⟩
  intro s hs'
  obtain ⟨y,hy,hf'⟩ := hf s hs'
  obtain ⟨x,rfl⟩ := hs y
  refine ⟨x,hy,?_⟩
  rw [mfderiv_comp x (hi.smooth_emb.mdifferentiableAt (by simp))
    (h.smooth.mdifferentiableAt (by simp))]
  let L := mfderiv I₄ I₄ e x
  let J := mfderiv I₄ I₄ ι (e x)
  have h1 := (hi.isometry _ (L (D.orient.field x)) (L (D.orient.field x))).trans_lt
    ((h.iso x _ _).trans_lt (D.orient.timelike x))
  have h2 := (hi.isometry _ (H.orient.field (e x)) (H.orient.field (e x))).trans_lt
    (H.orient.timelike (e x))
  have h3 := ht s (Ico_subset_Icc_self hs')
  have h4 := (hi.isometry _ (L (D.orient.field x)) (H.orient.field (e x))).trans_lt
    ((H.metric.symmetric _ _ _).trans_lt (h.time x))
  have h3' : g.form (ι (e x)) (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s) < 0 :=
    (congrArg (fun z => g.form z (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s))
      hy).trans_lt h3
  exact AsymptoticallyKasnerInextendibility.continuousMetric_timelike_same_cone (readForm g)
    h1 h2 h3' h4 hf'

end Direct
end TruthMines.Results.StrongCosmicCensorship
