module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.MirrorOpens

/-!
# Simultaneous simple splitting and openness of the tangent evaluation
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

variable {c d a t : ℂ} {R T : ℂ × ℂ → ℂ} {m n : ℂ → ℂ}
  {P Q X Y : Params → A}

theorem simultaneous_splitting (e : Opens c a R m P Q) (h : Opens d t T n X Y)
    (hne : c ≠ d) :
    ∃ f g, LinearOpening f c ∧ LinearOpening g d ∧
      (∀ᶠ b in 𝓝 0, f b ≠ 0 → g b ≠ 0 → Branches (branchEquation a R m P Q b) ∧
        Branches (branchEquation t T n X Y b)) ∧
      ∀ᶠ w in 𝓝 (0:Params), ∃ b, (f b,g b) = w := by
  obtain ⟨f,hf,he⟩ := e
  obtain ⟨g,hg,hk⟩ := h
  obtain ⟨J,_,_,_,hr⟩ := independent hf hg hne
  exact ⟨f,g,hf,hg,(he.and hk).mono (fun _ h u v => ⟨h.1 u,h.2 v⟩),
    hr.mono fun _ hh => ⟨_,hh⟩⟩

theorem dense_pair {f g : Params → ℂ} (hf : LinearOpening f c) (hg : LinearOpening g d)
    (hne : c ≠ d) (V : Set Params) (hv : V ∈ 𝓝 0) :
    ∃ b ∈ V, ∀ᶠ w in 𝓝 b, f w ≠ 0 ∧ g w ≠ 0 := by
  obtain ⟨J,hj,h₀,_,hr⟩ := independent hf hg hne
  have ht : Tendsto (fun z : ℂ => (z,z)) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_id.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  have hh : Tendsto J (𝓝 0) (𝓝 0) := by simpa only [h₀] using hj.continuousAt.tendsto
  have hu := hh.comp ht
  have hne' : ∀ᶠ z in 𝓝[≠] 0, z ≠ (0:ℂ) := self_mem_nhdsWithin
  obtain ⟨z,hz,he,hv',hf',hg'⟩ :=
    (hne'.and
      ((ht.eventually hr).and ((hu.eventually hv).and
        ((hu.eventually hf.1.eventually_analyticAt).and
          (hu.eventually hg.1.eventually_analyticAt))))).exists
  change (f (J (z,z)),g (J (z,z))) = (z,z) at he
  have hn₁ : f (J (z,z)) ≠ 0 := (congrArg Prod.fst he).trans_ne hz
  have hn₂ : g (J (z,z)) ≠ 0 := (congrArg Prod.snd he).trans_ne hz
  exact ⟨_,hv',(hf'.continuousAt.eventually_ne hn₁).and (hg'.continuousAt.eventually_ne hn₂)⟩

theorem paired_open (e : Opens c a R m P Q) (h : Opens d t T n X Y)
    (hne : c ≠ d) (V : Set Params) (hv : V ∈ 𝓝 0) :
    ∃ b ∈ V, ∀ᶠ w in 𝓝 b, Branches (branchEquation a R m P Q w) ∧
      Branches (branchEquation t T n X Y w) := by
  obtain ⟨f,g,hf,hg,he,_⟩ := simultaneous_splitting e h hne
  obtain ⟨b,⟨hb,hb'⟩,hu⟩ := dense_pair hf hg hne _ (inter_mem hv (eventually_eventually_nhds.mpr he))
  exact ⟨b,hb,(hb'.and hu).mono fun _ hh => hh.1 hh.2.1 hh.2.2⟩

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
