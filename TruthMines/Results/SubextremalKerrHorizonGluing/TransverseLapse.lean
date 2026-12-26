module

public import TruthMines.Results.SubextremalKerrHorizonGluing.FirstTransverse

/-!
# Lapse transport and the algebraic shift constraint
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

lemma thirdSystem (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    VRep P (s-2) (fun x => evolve P (a x) zeroFin1ODE_A4
      (stage3ODE_F4 (J x)) (stage3ODE_y0 (I x))) := by
  refine evolve_rep ha ha₀ MRep.zero ?_ ?_ (fun _ _ => rfl) ?_
  · exact fun _ => ((h.orders.ricci hs 0 1).rep (s-2) (by simp; omega)).scale (1/2)
  · exact fun _ => (hi.w1.rep (s-2) (by omega)).proj
  · intro x z
    funext i
    simp only [stage3ODE_F4,projH4_idem]

theorem third (h : History P s J) (hs : 9 ≤ s) (hi : Initial P s I)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => step3 P (a x) (I x) (J x)) := by
  have hw := h.thirdSystem hs hi ha ha₀ 0
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,h.orders.k22,h.orders.k23,h.orders.k33,
      at_order (d := 2) (by omega) hw,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,
      Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

lemma solveShift {u v : Field X} (h : History P s J) (hr : r ≤ s)
    (hu : Rep P r u) (hv : Rep P r v) :
    Rep P r (fun x z => -4 * ((J x).Ω₀ z)^2 *
      ((J x).g33 z * u x z - (J x).g23 z * v x z) /
        ((J x).g22 z * (J x).g33 z - ((J x).g23 z)^2)) ∧
    Rep P r (fun x z => -4 * ((J x).Ω₀ z)^2 *
      (-(J x).g23 z * u x z + (J x).g22 z * v x z) /
        ((J x).g22 z * (J x).g33 z - ((J x).g23 z)^2)) := by
  have c := h.coeff.lower hr
  have m := c.lapse.squared.scale (-4)
  exact ⟨(m.mul ((c.yy.mul hu).sub (c.xy.mul hv))).div c.determinant c.det,
    (m.mul ((c.xy.neg.mul hu).add (c.xx.mul hv))).div c.determinant c.det⟩

theorem fourth (h : History P s J) (hs : 9 ≤ s) :
    History P s (fun x => solveVacuumStage4 (J x)) := by
  have hu := (h.orders.ricci hs 0 2).rep (s-3) (by simp; omega)
  have hv := (h.orders.ricci hs 0 3).rep (s-3) (by simp; omega)
  have hh := h.solveShift (by omega) hu hv
  exact ⟨h.coeff,⟨h.fixed.lapse,h.fixed.xx,h.fixed.xy,h.fixed.yy⟩,
    ⟨h.orders.seed,h.orders.b12,h.orders.b13,h.orders.k22,h.orders.k23,h.orders.k33,h.orders.w1,
      at_order (d := 3) (by omega) hh.1,at_order (d := 3) (by omega) hh.2,
      Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero,Order.zero⟩⟩

lemma tau (h : History P s J) (hs : 9 ≤ s) :
    Rep P (s-4) (fun x => stage4Tau2 (J x)) :=
  (h.orders.ricci hs 0 0).rep (s-4) (by simp; omega)

end History

end TruthMines.SubextremalKerrHorizonGluing.Collar
