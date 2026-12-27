module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KernelPointwise

/-!
# Smooth directions suffice for linear response
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


variable {s : ℕ}

lemma even_smooth (s : ℕ) (f : SmoothSphereFn) :
    ∃ g : SmoothSphereFn, (evenRetractCLM s (smoothToSphereH s f)).1 = smoothToSphereH s g := by
  refine ⟨(1/2 : ℝ) • (f + SmoothSphereFn.halfTurnLinear f), ?_⟩
  simp only [coe_evenRetractCLM_apply,evenProjH,_root_.smul_apply,_root_.add_apply,
    ContinuousLinearMap.id_apply,halfTurnCLM_smooth,smoothToSphereH_smul,smoothToSphereH_add]

lemma compress_smooth (s : ℕ) (f : SmoothSphereFn) :
    ∃ g : SmoothSphereFn, (compress s (smoothToSphereH s f)).1.1 = smoothToSphereH s g := by
  obtain ⟨g,hg⟩ := even_smooth s f
  rw [compress,ContinuousLinearMap.comp_apply,coe_retractEvenL2CLM_apply,
    coe_projEvenL2CLM_apply,hg,← smoothToSphereH_smul,← smoothToSphereH_smul,
    ← smoothToSphereH_sub,← smoothToSphereH_sub]
  exact ⟨_,rfl⟩

def Regular {s : ℕ} (u : SphereEvenL2H s) : Prop :=
  ∃ g : SmoothSphereFn, u.1.1 = smoothToSphereH s g

def RegularPair {s : ℕ} (u : Potentials s) : Prop := Regular u.1 ∧ Regular u.2

lemma approx (u : SphereEvenL2H s) :
    ∃ v : ℕ → SphereEvenL2H s, Tendsto v atTop (𝓝 u) ∧ ∀ n, Regular (v n) := by
  obtain ⟨f,hf⟩ := exists_smooth_seq_tendsto_sphereH u.1.1
  refine ⟨fun n => compress s (smoothToSphereH s (f n)),?_,fun n => compress_smooth s _⟩
  have h := ((compress s).continuous.tendsto _).comp hf
  rwa [show compress s u.1.1 = u by simp [compress]] at h

lemma approx_pair (u : Potentials s) :
    ∃ v : ℕ → Potentials s, Tendsto v atTop (𝓝 u) ∧ ∀ n, RegularPair (v n) := by
  obtain ⟨v,hv,hw⟩ := approx u.1
  obtain ⟨z,hz,hk⟩ := approx u.2
  exact ⟨fun n => (v n,z n),hv.prodMk_nhds hz,fun n => ⟨hw n,hk n⟩⟩

lemma approx_even (u : SphereEvenH s) :
    ∃ v : ℕ → SphereEvenH s, Tendsto v atTop (𝓝 u) ∧
      ∀ n, ∃ f : SmoothSphereFn, (v n).1 = smoothToSphereH s f := by
  obtain ⟨f,hf⟩ := exists_smooth_seq_tendsto_sphereH u.1
  refine ⟨fun n => evenRetractCLM s (smoothToSphereH s (f n)),?_,fun n => even_smooth s _⟩
  have h := ((evenRetractCLM s).continuous.tendsto _).comp hf
  rwa [evenRetractCLM_subtype] at h

variable (b : ℝ) (hb : |b| < 1) (s : ℕ)

lemma shear_smooth {u : Potentials (s+8)} (hu : RegularPair u) :
    ∃ T : Sym2KillingL, shear b hb s u = smoothToSym2KillingH (s+6) T := by
  obtain ⟨⟨f,hf⟩,g,hg⟩ := hu
  change ∃ T, unifPullSym2CLM b hb (s+6)
    (roundSpin2SynthH (s+6) (u.1.1.1,u.2.1.1)) = _
  rw [hf,hg,roundSpin2SynthH_smooth (s+6),unifPullSym2CLM_smooth]
  exact ⟨_,rfl⟩

lemma speed_smooth {u : SphereEvenH (s+6)} (hu : ∃ f, u.1 = smoothToSphereH (s+6) f) :
    ∃ f : SmoothSphereFn, speed b hb s u = smoothToSphereH (s+6) f := by
  obtain ⟨g,hg⟩ := hu
  change ∃ f, (2:ℝ) • unifPullScalarCLM b hb (s+6) u.1 = _
  rw [hg,unifPullScalarCLM_smooth,← smoothToSphereH_smul]
  exact ⟨_,rfl⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
