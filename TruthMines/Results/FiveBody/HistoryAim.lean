module

public import TruthMines.Results.FiveBody.Aiming
public import TruthMines.Results.FiveBody.TraceTime

/-!
# An encounter with either member of the incoming split

Both tube axes and offsets are fixed by the exterior variables, namely
the motion of a single relative to the center of the whole triple.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

def traceError (m : Masses) (T Y d D δ : ℝ) :=
  Y + T^2 * (outerAccel m D δ + 4*m.total/d^2) + D

def targeted (X : System) (m : Masses) (Z : Motion) (J : ℝ) :=
  ∃ lam ∈ ({1/m.pair.total,-(1/m.third)} : Set ℝ),
    aimed ((Z-X.cluster m).q 0) ((Z-X.cluster m).u 0) (X.momentum m 0)
      lam (J/|lam|)

lemma exterior_center_gap (X : System) (m : Masses) (Z : Motion) {Y : ℝ}
    (hy : ‖(X.y m).q 0‖ ≤ Y) :
    ‖(Z-X.cluster m).q 0 - (Z-X.binary m).q 0‖ ≤ Y ∧
    ‖(Z-X.cluster m).q 0 - (Z-X.third).q 0‖ ≤ Y := by
  let b := (X.binary m).q 0
  let c := X.third.q 0
  change ‖Z.q 0 - m.triple.center b c - (Z.q 0 - b)‖ ≤ Y ∧
    ‖Z.q 0 - m.triple.center b c - (Z.q 0 - c)‖ ≤ Y
  constructor
  · rw [PairMass.center, show Z.q 0 - (b + m.triple.l • (c-b)) - (Z.q 0 - b) =
      -(m.triple.l • (c-b)) by abel,norm_neg]
    exact (m.triple.left_norm _).trans hy
  · rw [PairMass.right_center, show Z.q 0 - (c + m.triple.r • (c-b)) - (Z.q 0 - c) =
      -(m.triple.r • (c-b)) by abel,norm_neg]
    exact (m.triple.right_norm _).trans hy

variable {X : System} {m : Masses} {d D δ Y τ T Q U : ℝ}

lemma outerAccel_pos (m : Masses) (hD : 0 < D) (hδ : 0 < δ) :
    0 < outerAccel m D δ := by
  have := m.total_pos
  unfold outerAccel
  positivity

lemma history_aim (ht : τ ∈ Icc 0 T) (hn : ∀ t ∈ Icc 0 τ, X.Newton m t)
    (ha : ∀ t ∈ Icc 0 τ, X.Apart m D δ t) (hd : 0 < d) (hD : d ≤ D) (hδ : 0 < δ)
    (hr : ∀ t ∈ Icc 0 τ, ‖X.x.q t‖ ≤ d/2)
    (hy : ∀ t ∈ Icc 0 τ, d ≤ ‖(X.y m).q t‖)
    (hY : ‖(X.y m).q 0‖ ≤ Y) (hQ : 0 < Q) (hU : 0 < U)
    (he : 2*traceError m T Y d D δ ≤ Q)
    {Z : Motion} (hz : Z ∈ ({X.left,X.right} : Set Motion))
    (hq : Q ≤ ‖(Z-X.cluster m).q 0‖)
    (hu : ‖(Z-X.binary m).u 0‖ ≤ U ∧ ‖(Z-X.third).u 0‖ ≤ U)
    (hit : ‖Z.q τ - (X.binary m).q τ‖ ≤ D ∨ ‖Z.q τ - X.third.q τ‖ ≤ D) :
    X.targeted m Z (2*traceError m T Y d D δ*U/Q) := by
  have hD' := hd.trans_le hD
  have hy₀ := (norm_nonneg _).trans hY
  have h₁ := outerAccel_pos m hD' hδ
  have h₂ := m.total_pos
  have hb (t : ℝ) (h : t ∈ Icc 0 τ) := (ha t h).centers (hn t h) hd hD (hr t h) (hy t h)
  have hc t (h : t ∈ Icc 0 τ) := (ha t h).singles (hn t h) hδ hD'
    ((hr t h).trans (by gcongr)) hz
  have hx := X.exterior_center_gap m Z hY
  rcases hit with h|h
  · refine ⟨1/m.pair.total,by simp,?_⟩
    rw [div_div]
    exact aim_from_motion (one_div_ne_zero m.pair.total_pos.ne') (by positivity) hy₀ hD'.le
      hQ hU he hq hu.1 hx.1 (m.triple.binary_velocity _ _ _) ht
      (fun t h' => (hc t h').sub (hb t h').1) h
  · refine ⟨-(1/m.third),by simp,?_⟩
    rw [div_div]
    exact aim_from_motion (neg_ne_zero.mpr (one_div_ne_zero m.positive.ne')) (by positivity)
      hy₀ hD'.le hQ hU he hq hu.2 hx.2 (m.triple.messenger_velocity _ _ _) ht
      (fun t h' => (hc t h').sub (hb t h').2) h

end System
end TruthMines.FiveBody
