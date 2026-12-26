module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TransportFields

/-!
# A common propagator for the null hierarchy
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

/-- This total extension agrees with the solver whenever the classical
hypotheses hold. The cutoffs used for the Banach model never enter its definition. -/
def evolve (P : Patch) (a : ℝ) (B : Vec4 → EndVec n) (G I : Vec4 → Fin n → ℝ) :
    Vec4 → Fin n → ℝ := by
  classical
  exact if h : a ∈ Ioo P.lo P.hi ∧ ContinuousOn B (cylH4 P.lo P.hi) ∧
      ContinuousOn G (cylH4 P.lo P.hi) then
    solveLinearVODE h.1 h.2.1 h.2.2 I
  else 0

theorem evolve_eq {a : ℝ} {B : Vec4 → EndVec n} {G : Vec4 → Fin n → ℝ}
    (ha : a ∈ Ioo P.lo P.hi) (hB : ContinuousOn B (cylH4 P.lo P.hi))
    (hG : ContinuousOn G (cylH4 P.lo P.hi)) (I : Vec4 → Fin n → ℝ) :
    evolve P a B G I = solveLinearVODE ha hB hG I := by
  unfold evolve
  rw [dite_eq_left ⟨ha,hB,hG⟩]

def Fixed {Y : Type} (f : X → Vec4 → Y) := ∀ x z, f x (projH4 z) = f x z

lemma Rep.continuous (hf : Rep P s f) (he : Fixed f) :
    ∀ᶠ x in 𝓝 (0 : X), ContinuousOn (f x) (cylH4 P.lo P.hi) := by
  filter_upwards [hf.smooth (k := 0) (by omega)] with x h
  exact h.continuousOn.congr fun z _ => (he x z).symm

lemma VRep.continuous {G : Vector n X} (hg : VRep P s G) (he : Fixed G) :
    ∀ᶠ x in 𝓝 (0 : X), ContinuousOn (G x) (cylH4 P.lo P.hi) := by
  have h (i : Fin n) := (hg i).continuous fun x z => congrFun (he x z) i
  filter_upwards [eventually_all.mpr h] with x hx
  exact continuousOn_pi.mpr hx

lemma MRep.continuous {B : X → Vec4 → EndVec n} (hb : MRep P s B) (he : Fixed B) :
    ∀ᶠ x in 𝓝 (0 : X), ContinuousOn (B x) (cylH4 P.lo P.hi) := by
  obtain ⟨a,ha,heq⟩ := hb
  have h (i j : Fin n) := (ha i j).smooth (k := 0) (by omega)
  have h' := eventually_all.mpr fun i => eventually_all.mpr (h i)
  filter_upwards [h',near_iff.mp heq] with x hx hy
  have hh := contDiffOn_matFinCLMField
    (a := fun i j z => a i j x (projH4 z)) hx
  apply hh.continuousOn.congr
  intro z hz
  rw [← he x z]
  apply ContinuousLinearMap.ext
  intro w
  funext i
  rw [hy _ (Patch.project hz),matFinCLMField_apply]

theorem evolve_rep {a : X → ℝ} {B : X → Vec4 → EndVec n} {G I : Vector n X}
    (ha : ContDiff ℝ ∞ a) (h₀ : a 0 ∈ Ioo P.lo P.hi)
    (hB : MRep P s B) (hG : VRep P s G) (hI : VRep P s I)
    (hb : Fixed B) (hg : Fixed G) :
    VRep P s (fun x => evolve P (a x) (B x) (G x) (I x)) := by
  apply transport ha hB hG hI
  filter_upwards [ha.continuous.continuousAt (isOpen_Ioo.mem_nhds h₀),
    hB.continuous hb,hG.continuous hg] with x hx hx₁ hx₂
  exact ⟨hx,hx₁,hx₂,fun z _ => congrFun (evolve_eq hx hx₁ hx₂ (I x)) z⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar
