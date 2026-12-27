module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonExitReserve

/-!
# Refining the reserve by finite maximization

Evaluate the first few scales with the actual loss and use the
polynomial allowance only from the last scale on. Maximizing over
all allowed dilation factors retains the one-step inequality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge.Geometry

variable (P : Geometry) (C c : ℝ) (D : ℕ)

/-- The scale choices between 2 and D, including both endpoints. -/
def choices (D : ℕ) := Finset.Icc 2 (max 2 D)

theorem choices_nonempty : (choices D).Nonempty :=
  ⟨2, Finset.mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩

/-- Depth zero recovers the closed-form estimate. -/
def envelope : ℕ → ℕ → ℝ
  | 0, s => P.reserve C c s
  | k+1, s => P.tight C c s + (choices D).sup' (choices_nonempty D)
      (fun d => envelope k (d*s))

variable {C c D} {s d : ℕ}

theorem envelope_decreases (hC : 0 ≤ C) (hc : 0 < c) (D k s : ℕ) :
    P.envelope C c D (k+1) s ≤ P.envelope C c D k s := by
  induction k generalizing s with
  | zero =>
    rw [envelope, envelope]
    apply le_sub_iff_add_le'.mp
    apply Finset.sup'_le
    intro d hd
    rw [envelope]
    apply le_sub_iff_add_le'.mpr
    exact (add_le_add_left (P.tight_le_loss hC hc.le) _).trans
      (P.budget hC hc (Finset.mem_Icc.mp hd).1)
  | succ k ih =>
    conv => lhs; rw [envelope]
    conv => rhs; rw [envelope]
    exact add_le_add_right (Finset.sup'_le _ _ (fun d hd =>
      (ih (d*s)).trans (Finset.le_sup' (fun a => P.envelope C c D k (a*s)) hd))) _

theorem envelope_step (hC : 0 ≤ C) (hc : 0 < c) (k : ℕ) (hd : 2 ≤ d) (hD : d ≤ D) :
    P.tight C c s + P.envelope C c D k (d*s) ≤ P.envelope C c D k s := by
  apply le_trans _ (P.envelope_decreases hC hc D k s)
  rw [envelope]
  have h : d ∈ choices D := Finset.mem_Icc.mpr ⟨hd,hD.trans (le_max_right _ _)⟩
  exact add_le_add_right (Finset.le_sup' (fun a => P.envelope C c D k (a*s)) h) _

theorem envelope_nonneg (hC : 0 ≤ C) (hc : 0 ≤ c) (D k s : ℕ) :
    0 ≤ P.envelope C c D k s := by
  induction k generalizing s with
  | zero => exact P.reserve_nonneg hC hc
  | succ k ih =>
    rw [envelope]
    obtain ⟨d,hd⟩ := choices_nonempty D
    exact add_nonneg (by unfold tight volume; positivity)
      ((ih (d*s)).trans (Finset.le_sup' (fun a => P.envelope C c D k (a*s)) hd))

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge.Geometry
