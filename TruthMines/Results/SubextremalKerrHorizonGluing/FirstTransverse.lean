module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullHistory

/-!
# Torsion and first transverse derivative in the Sobolev scale
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s r : ℕ} {I : X → VacuumJetInitialData4} {J K : X → DoubleNullJetData4}
    {a : X → ℝ}

namespace History

lemma forcing1 (h : History P s J) (hs : 9 ≤ s) :
    VRep P (s-1) (fun x => stage1ODE_F4 (J x)) := by
  have v := ((h.coeff.lapse.lower (r := s-1) (by omega)).squared).scale (-4)
  intro i
  fin_cases i
  · exact v.mul ((h.orders.ricci hs 1 2).rep _ (by simp; omega))
  · exact v.mul ((h.orders.ricci hs 1 3).rep _ (by simp; omega))

lemma firstSystem (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-1) (fun x => evolve P (a x)
      (stage1ODE_A4 (J x).Ω₀ (J x).g22 (J x).g23 (J x).g33)
      (stage1ODE_F4 (J x)) (stage1ODE_y0 (I x) (J x))) := by
  refine evolve_rep ha ha₀ ?_ (h.forcing1 hs) (hi.initialShift h hs) ?_ ?_
  · unfold stage1ODE_A4
    apply MRep.matrix
    intro i j
    by_cases e : i = j
    · simp only [e, ↓reduceIte]
      exact h.coeff.drift.lower (by omega)
    · simp only [e, ↓reduceIte]
      exact Rep.const 0
  · intro x z
    simp only [stage1ODE_A4,matFinCLMField,stage1Drift4,projH4_idem]
  · intro x z
    funext i
    simp only [stage1ODE_F4,projH4_idem,h.fixed.lapse x z]

lemma shift {p : Vector 2 X} (h : History P s J) (hs : 9 ≤ s)
    (hp : VRep P (s-1) p) :
    History P s (fun x => setShift (J x) (p x)) := by
  have c := h.coeff.lower (r := s-1) (by omega)
  have h₁ := ((c.yy.mul (hp 0)).sub (c.xy.mul (hp 1))).neg.div c.determinant c.det
  have h₂ := ((c.xy.neg.mul (hp 0)).add (c.xx.mul (hp 1))).neg.div c.determinant c.det
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,at_order (d := 1) (by omega) h₁, at_order (d := 1) (by omega) h₂,
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

theorem first (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step1 P (a x) (I x) (J x)) :=
  h.shift hs (h.firstSystem hs hi ha ha₀)

lemma forcing2 (h : History P s J) (hs : 9 ≤ s) :
    VRep P (s-2) (fun x => stage2ODE_F4 (J x)) := by
  have v := ((h.coeff.lapse.lower (r := s-2) (by omega)).squared).scale (-2)
  intro i
  fin_cases i
  · exact v.mul ((h.orders.ricci hs 2 2).rep _ (by simp; omega))
  · exact v.mul ((h.orders.ricci hs 2 3).rep _ (by simp; omega))
  · exact v.mul ((h.orders.ricci hs 3 3).rep _ (by simp; omega))

lemma secondSystem (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-2) (fun x => evolve P (a x)
      (stage2ODE_A4 (J x).g22 (J x).g23 (J x).g33)
      (stage2ODE_F4 (J x)) (stage2ODE_y0 (I x))) := by
  refine evolve_rep ha ha₀ ?_ (h.forcing2 hs) (hi.initialK hs) ?_ ?_
  · exact MRep.matrix ((h.coeff.lower (by omega)).kMatrix)
  · intro x z
    simp only [stage2ODE_A4,matFinCLMField,stage2ODE_Mat4,projH4_idem]
  · intro x z
    funext i
    simp only [stage2ODE_F4,projH4_idem,h.fixed.lapse x z]

theorem second (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step2 P (a x) (I x) (J x)) := by
  have hk := h.secondSystem hs hi ha ha₀
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,
      at_order (d := 2) (by omega) (hk 0),at_order (d := 2) (by omega) (hk 1),
      at_order (d := 2) (by omega) (hk 2),
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

end History

end TruthMines.SubextremalKerrHorizonGluing.Collar
