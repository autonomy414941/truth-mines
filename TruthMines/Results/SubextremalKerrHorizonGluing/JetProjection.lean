module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JetOperations

/-!
# Extending a trace by constancy in the normal direction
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

def RegularTrace (P : Patch) (n : ℕ) (f : Field X) :=
  ∀ᶠ x in 𝓝 (0 : X), ContDiffOn ℝ (n : WithTop ℕ∞) (f x) (cylH4 P.lo P.hi) ∧
    ∀ z ∈ cylH4 P.lo P.hi, f x (projH4 z) = f x z

omit [NormedSpace ℝ X] in
lemma RegularTrace.regular (h : RegularTrace P (n+1) f) : Regular P f := by
  apply near_iff.mpr
  filter_upwards [h] with x hx
  intro z hz
  filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz.1] with w hw
  exact (hx.1.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt (by simp)

omit [NormedSpace ℝ X] in
lemma RegularTrace.project (h : RegularTrace P (n+1) f) (i : Fin 4) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ z ∈ cylH4 P.lo P.hi,
      pderiv4 i (f x) z = pderiv4 i (fun w => f x (projH4 w)) z := by
  filter_upwards [h] with x hx
  intro z hz
  have he : f x =ᶠ[𝓝 z] fun w => f x (projH4 w) := by
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz] with w hw using (hx.2 w hw).symm
  unfold pderiv4
  rw [he.fderiv_eq]

omit [NormedSpace ℝ X] in
lemma RegularTrace.normal (h : RegularTrace P (n+1) f) :
    GermEq P (fun _ _ => 0) (partialField 0 f) := by
  apply near_iff.mpr
  filter_upwards [h.project 0] with x hx
  intro z hz
  filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz.1] with w hw
  exact ((hx w hw).trans (pderiv4_comp_projH4_zero _ w)).symm

omit [NormedSpace ℝ X] in
lemma RegularTrace.tangent (h : RegularTrace P (n+1) f) {i : Fin 4} (hi : i ≠ 0) :
    RegularTrace P n (partialField i f) := by
  filter_upwards [h,h.project i] with x hx he
  refine ⟨contDiffOn_pderiv4_of_open n i (isOpen_cylH4 _ _) hx.1,?_⟩
  intro z hz
  have hz' := (projH4_mem_cylH4 (z := z)).mpr hz
  exact ((he z hz).trans (pderiv4_comp_projH4_ne_zero
    ((hx.1.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz')).differentiableAt (by simp)) hi)).symm

lemma Order.budget (hf : Order P s a f) (hr : RegularTrace P n f) :
    Budget P s n a f := by
  induction n generalizing a f with
  | zero => exact hf
  | succ n ih =>
    refine Budget.mk hf hr.regular fun i => ?_
    by_cases hi : i = 0
    · subst i
      exact Budget.zero.congr hr.normal
    exact ih (hf.tangent hr.regular.diff hi) (hr.tangent hi)

lemma Order.extend (hf : Order P s a f) (hs : a + n ≤ (s : ℤ)) :
    Budget P s n a (fun x z => f x (projH4 z)) := by
  apply hf.proj.budget
  have h := (hf.rep n (by omega)).smooth (k := n) (by omega)
  filter_upwards [h] with x hx
  exact ⟨hx,fun z _ => by simp⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar
