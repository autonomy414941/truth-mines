module

public import TruthMines.Results.FiveBody.HistoryAim
public import TruthMines.Results.FiveBody.OuterTorque

/-!
# Backward alternatives on the incoming unit slab

Apply to the reversed Newtonian system starting at the time of the slab.
The binding threshold E, the distance and speed bounds and the projection
test concern the state at the slab. The remote endpoint only contributes
an initial spin bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

def spinLimit (m : Masses) (T D δ R U H : ℝ) :=
  let A := outerAccel m D δ + outerAccel m D δ
  max H (δ*(U+T*A)) + T*((R+T*(U+T*A))*(8*m.total/D^2))

variable {X : System} {m : Masses} {d D δ T τ R U H Y Q E : ℝ}

lemma history_spin (ht : τ ∈ Icc 0 T) (hn : ∀ t ∈ Icc 0 τ, X.Newton m t)
    (ha : ∀ t ∈ Icc 0 τ, X.Apart m D δ t) (hD : 0 < D) (hδ : 0 < δ)
    (hr : ∀ t ∈ Icc 0 τ, ‖X.x.q t‖ ≤ D/2)
    (hR : ‖X.out.q 0‖ ≤ R) (hU : ‖X.out.u 0‖ ≤ U)
    (hend : ‖X.out.orbitSpin τ‖ ≤ H ∨ ‖X.out.q τ‖ ≤ δ) :
    ‖X.out.orbitSpin 0‖ ≤ spinLimit m T D δ R U H := by
  have hh := outerAccel_pos m hD hδ
  have hp := m.total_pos
  exact Motion.outer_spin_bound ht (by positivity) (by positivity)
    ((norm_nonneg _).trans hU) ((norm_nonneg _).trans hR) hδ.le hR hU
    (fun t h => ((ha t h).singles (hn t h) hδ hD (hr t h) (by simp : X.right ∈ _)).sub
      ((ha t h).singles (hn t h) hδ hD (hr t h) (by simp : X.left ∈ _)))
    (fun t h => (ha t h).outer_torque (hn t h) hD (hr t h)) hend

/-- The extra angular or targeting test follows from Newtonian motion.
No encounter history or regularity of a scattering map is assumed. -/
theorem incoming_history (hT : 0 ≤ T) (hn : ∀ t ∈ Icc 0 T, X.Newton m t)
    (hx : ∀ t ∈ Icc 0 T, X.x.q t ≠ 0) (ha : X.Apart m D δ 0)
    (hd : 0 < d) (hD : d ≤ D) (hδ : 0 < δ) (hE : 0 < E)
    (h₁ : m.pair.a*m.pair.b/E ≤ d/2) (h₂ : m.pair.a*m.pair.b/E ≤ 1)
    (hsize : T * energyRate m d < E)
    {e : Space} (he : ‖e‖ = 1) (hq : d < ⟪e,(X.y m).q 0⟫)
    (hu : T * (8*m.total/d^2) ≤ ⟪e,(X.y m).u 0⟫) (hb : X.energy m 0 ≤ -(2*E))
    (hR : ‖X.out.q 0‖ ≤ R) (hU : ‖X.out.u 0‖ ≤ U) (hu' : 0 < U)
    (hY : ‖(X.y m).q 0‖ ≤ Y) (hQ : 0 < Q) (herr : 2*traceError m T Y d D δ ≤ Q)
    (hZ : ∀ Z ∈ ({X.left,X.right} : Set Motion), Q ≤ ‖(Z-X.cluster m).q 0‖ ∧
      ‖(Z-X.binary m).u 0‖ ≤ U ∧ ‖(Z-X.third).u 0‖ ≤ U)
    (hend : ‖X.out.orbitSpin T‖ ≤ H) :
    ‖X.out.orbitSpin 0‖ ≤ spinLimit m T D δ R U H ∨
      ∃ Z ∈ ({X.left,X.right} : Set Motion), X.targeted m Z (2*traceError m T Y d D δ*U/Q) := by
  obtain ⟨τ,ht,hapart,hcase⟩ := trace_time hT hn ha
  have hm : ∀ t ∈ Icc 0 τ, X.Newton m t := fun t h => hn t (Icc_subset_Icc_right ht.2 h)
  have hs := trace_stable ht hm (fun t h => hx t (Icc_subset_Icc_right ht.2 h)) hapart
    hd hD hE h₁ h₂ hsize he hq hu hb
  have hc : ‖X.out.orbitSpin τ‖ ≤ H ∨ ‖X.out.q τ‖ ≤ δ →
      ‖X.out.orbitSpin 0‖ ≤ spinLimit m T D δ R U H :=
    history_spin ht hm hapart (hd.trans_le hD) hδ
      (fun t h => (hs t h).2.2.trans (by gcongr)) hR hU
  rcases hcase with h|h|⟨Z,hz,hit⟩
  · exact Or.inl (hc (Or.inl (by rwa [h])))
  · exact Or.inl (hc (Or.inr h))
  · exact Or.inr ⟨Z,hz,history_aim ht hm hapart hd hD hδ (fun t h => (hs t h).2.2)
      (fun t h => (hs t h).2.1.le) hY hQ hu' herr hz (hZ Z hz).1 (hZ Z hz).2 hit⟩

end System
end TruthMines.FiveBody
