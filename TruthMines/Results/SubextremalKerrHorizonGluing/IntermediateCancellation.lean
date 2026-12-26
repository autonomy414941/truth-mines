module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ZeroIncidence
public import TruthMines.Results.SubextremalKerrHorizonGluing.DoubleMoment

/-!
# Quadratic cancellation excludes the intermediate boundary terms
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


/-- The second channel and a reference direction can be combined so that
the incident moment vanishes exactly at every frequency near resonance. -/
structure Pencil (b : ℝ) (hb : |b| < 1) (c : Bool) (o : Vec4)
    (F G : ℝ → DoubleNullJetData4) : Prop where
  main : Anchored (unitKerrKappa b) (-unitKerrKappa b) o F (unitKerrVacJet b hb c) zeroJetData4
  ref : Arc (unitKerrKappa b) o G (unitKerrVacJet b hb c)
  k₀ : ∀ i, variation (fun x => K (F x) i) (boost (unitKerrKappa b) (-(1/4)) o) = 0
  w₀ : variation (fun x => (F x).w1) (boost (unitKerrKappa b) (-(1/4)) o) = 0
  combine : ∀ᶠ r in 𝓝 (0:ℝ), ∃ L : ℝ → DoubleNullJetData4,
    Anchored (unitKerrKappa b) (r-unitKerrKappa b) o L (unitKerrVacJet b hb c) zeroJetData4 ∧
    ∀ i t, t ∈ spanT →
      variation (fun x => K (L x) i) (boost (unitKerrKappa b) t o) =
        variation (fun x => K (F x) i) (boost (unitKerrKappa b) t o) +
        r^2 * variation (fun x => K (G x) i) (boost (unitKerrKappa b) t o)

variable {b : ℝ} {hb : |b| < 1} {c : Bool} {o : Vec4}
    {F G : ℝ → DoubleNullJetData4}

lemma Pencil.cancel (h : Pencil b hb c o F G) (i : Fin 3) :
    variation (fun x => K (F x) i) (boost (unitKerrKappa b) (1/4) o) = 0 ∧
    moment (unitKerrKappa b) 0 (fun x => K (F x) i) o = 0 := by
  apply double_cancel h.main.center.face (h.main.k i).reg (h.ref.k i).reg (h.k₀ i)
  filter_upwards [h.combine,gt_mem_nhds (unitKerrKappa_pos hb)] with r hr hr'
  obtain ⟨L,a,hs⟩ := hr
  refine ⟨fun x => K (L x) i,(a.k i).reg,?_,hs i⟩
  have hv := a.measure_zero (sub_ne_zero.mpr hr'.ne) i
  rwa [show unitKerrKappa b + (r-unitKerrKappa b) = r by ring] at hv

theorem Pencil.quiet (h : Center o)
    (a : ∀ᶠ z in 𝓝 o, z 0 = 0 → Pencil b hb c z F G) :
    Quiet (unitKerrKappa b) o F := by
  have h0 := a.self_of_nhds h.face
  have hm := neg_ne_zero.mpr (unitKerrKappa_pos hb).ne'
  have hk (i : Fin 3) :
      Pair (unitKerrKappa b) (-unitKerrKappa b) o 3 (unitKerrKappa b)
        (fun x => K (F x) i) (K (unitKerrVacJet b hb c) i) (fun _ => 0) := by
    have hi := h0.main.k i
    apply (hi.pair (-unitKerrKappa b)).extend h.face hi.proj (v := fun _ => 0)
    filter_upwards [a] with z hz h₀
    rw [add_neg_cancel]
    exact ((hz h₀).cancel i).2
  have h₁ := h0.main.first hm
  rw [first_zero] at h₁
  have h₂ : Profile (unitKerrKappa b) (-unitKerrKappa b) o 3
      (fun x => (F x).toStage2) (unitKerrVacJet b hb c).toStage2 zeroJetData4 :=
    ⟨h₁.lapse,h₁.g22,h₁.g23,h₁.g33,h₁.b12,h₁.b13,hk 0,hk 1,hk 2,Pair.zero,
      Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero⟩
  constructor
  · intro i
    filter_upwards [a] with z hz h₀
    exact ⟨(hz h₀).k₀ i,((hz h₀).cancel i).1⟩
  · filter_upwards [a,h0.main.lapse_terminal h₂] with z hz hw h₀
    exact ⟨(hz h₀).w₀,by rw [hw h₀,(hz h₀).w₀,dR_zero,mul_zero,add_zero]⟩


end TruthMines.SubextremalKerrHorizonGluing.Pulse
