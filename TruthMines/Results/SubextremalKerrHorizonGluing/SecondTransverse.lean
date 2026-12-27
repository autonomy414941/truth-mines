module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TransverseLapse

/-!
# The second transverse metric and the last algebraic constraints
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

lemma forcing5 (h : History P s J) (k : History P s K) (hs : 9 ≤ s) :
    VRep P (s-4) (fun x => stage5ODE_F4 (J x) (K x)) := by
  have c := k.coeff.lower (r := s-4) (by omega)
  have v := c.lapse.squared.scale (-2)
  have p := (h.tau hs).scale (1/2)
  have u := (k.orders.incoming hs 2 2).rep (s-4) (by simp; omega)
  have w := (k.orders.incoming hs 2 3).rep (s-4) (by simp; omega)
  intro i
  fin_cases i
  · exact (v.mul u).sub (p.mul c.dxx.proj)
  · exact (v.mul w).add (p.mul (c.dxy.proj.sub
      (((c.xy.scale 2).mul c.dxx.proj).div c.xx c.elliptic)))

lemma fifthSystem (h : History P s J) (k : History P s K) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-4) (fun x => evolve P (a x)
      (stage5ODE_A4 (K x).g22 (K x).g23 (K x).g33)
      (stage5ODE_F4 (J x) (K x)) (stage5ODE_y0 (I x))) := by
  refine evolve_rep ha ha₀ ?_ (h.forcing5 k hs) (hi.initialH hs) ?_ ?_
  · exact MRep.matrix ((k.coeff.lower (by omega)).hMatrix)
  · intro x z
    simp only [stage5ODE_A4,matFinCLMField,stage5ODE_Mat4,projH4_idem]
  · intro x z
    funext i
    simp only [stage5ODE_F4,stage4Tau2,projH4_idem,k.fixed.lapse x z,
      k.fixed.xx x z,k.fixed.xy x z]

theorem fifth (h : History P s J) (k : History P s K) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step5 P (a x) (I x) (J x) (K x)) := by
  have c := k.coeff.lower (r := s-4) (by omega)
  have p := h.fifthSystem k hs hi ha ha₀
  have t := (c.determinant.scale 2).mul (h.tau hs)
  have hd := ((t.sub (c.yy.mul (p 0))).add ((c.xy.scale 2).mul (p 1))).div c.xx c.elliptic
  exact ⟨k.coeff,⟨k.fixed.lapse,k.fixed.xx,k.fixed.xy,k.fixed.yy⟩,
    ⟨k.orders.seed,k.orders.b12,k.orders.b13,k.orders.k22,k.orders.k23,k.orders.k33,
      k.orders.w1,k.orders.b22,k.orders.b23,at_order (d := 4) (by omega) (p 0),
      at_order (d := 4) (by omega) (p 1),at_order (d := 4) (by omega) hd,
      Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

lemma sixthSystem (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-4) (fun x => evolve P (a x) zeroFin1ODE_A4
      (stage6ODE_F4 (J x)) (stage6ODE_y0 (I x))) := by
  refine evolve_rep ha ha₀ MRep.zero ?_ ?_ (fun _ _ => rfl) ?_
  · exact fun _ => ((h.orders.incoming hs 0 1).rep (s-4) (by simp; omega)).scale (1/2)
  · exact fun _ => (hi.w2.rep (s-4) (by omega)).proj
  · intro x z
    funext i
    simp only [stage6ODE_F4,projH4_idem]

theorem sixth (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step6 P (a x) (I x) (J x)) := by
  have hw := h.sixthSystem hs hi ha ha₀ 0
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,h.orders.k22,h.orders.k23,h.orders.k33,
      h.orders.w1,h.orders.b22,h.orders.b23,h.orders.h22,h.orders.h23,h.orders.h33,
      at_order (d := 4) (by omega) hw,Order.zero,Order.zero,Order.zero⟩⟩

theorem finish (h : History P s J) (hs : 9 ≤ s) :
    History P s (fun x => solveVacuumStage78 (J x)) := by
  have hu := (h.orders.incoming hs 0 2).rep (s-5) (by simp; omega)
  have hv := (h.orders.incoming hs 0 3).rep (s-5) (by simp; omega)
  have hh := h.solveShift (by omega) hu hv
  have ht := ((h.orders.incoming hs 0 0).rep (s-6) (by simp; omega)).scale 2
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,h.orders.k22,h.orders.k23,h.orders.k33,
      h.orders.w1,h.orders.b22,h.orders.b23,h.orders.h22,h.orders.h23,h.orders.h33,h.orders.w2,
      at_order (d := 5) (by omega) hh.1,at_order (d := 5) (by omega) hh.2,
      at_order (d := 6) (by omega) ht⟩⟩

end History

/-- The full nonlinear hierarchy is smooth on the indicated scale.
The physical terminal data lose two angular derivatives at first transverse
order and four at second order. There is no further loss in transport. -/
theorem Initial.run (hi : Initial P s I) (hs : 9 ≤ s)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => Collar.run P (a x) (I x)) := by
  have h₁ := hi.start.first hs hi ha ha₀
  have h₂ := h₁.second hs hi ha ha₀
  have h₃ := h₂.third hs hi ha ha₀
  have h₄ := h₃.fourth hs
  have h₅ := h₃.fifth h₄ hs hi ha ha₀
  exact (h₅.sixth hs hi ha ha₀).finish hs

end TruthMines.SubextremalKerrHorizonGluing.Collar
