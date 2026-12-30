/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportClosedBound5

@[expose] public noncomputable section

open Finset Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5

/-- The first B equation has only its actual weighted radial derivative
and the frame connection action; no curvature unknown is present. -/
theorem ikTransportOrdinaryRHS_B_eq5 (d : IKTransportData5)
    (rate : ℝ) (conn : Fin 5→Matrix (Fin 5) (Fin 5) ℝ)
    (k : Fin 5) (i : Fin 1→Fin 5) :
    ikTransportOrdinaryRHS5 .B d rate conn k i =
      d .Bd k i - ∑ a : Fin 5,d .L a ![] * frameSlotAction5 (conn a) (d .B) k i := rfl

/-- A derivative-loss-free first-level Frobenius estimate for the
actual two-stage deformation transport, not the six-field bound
which also involves W and its derivative. -/
theorem ikTransportOrdinaryRHS_B_energy_le5
    (d : IKTransportData5) (rate : ℝ) {C : ℝ} (hC : 1≤C)
    (hL : ∀ k i,|d .L k i|≤C)
    (conn : Fin 5→Matrix (Fin 5) (Fin 5) ℝ)
    (hconn : ∀ a b c,|conn a b c|≤C) :
    ikFrameTensorEnergy5 (ikTransportOrdinaryRHS5 .B d rate conn) ≤
      65025*C^4*(ikFrameTensorEnergy5 (d .B)+ikFrameTensorEnergy5 (d .Bd)) := by
  let E := ikFrameTensorEnergy5 (d .B)+ikFrameTensorEnergy5 (d .Bd)
  have hB0 := ikFrameTensorEnergy_nonneg5 (d .B)
  have hBd0 := ikFrameTensorEnergy_nonneg5 (d .Bd)
  have hE : 0≤E := add_nonneg hB0 hBd0
  have hC0 : 0≤C := le_trans zero_le_one hC
  have hB (k : Fin 5) (i : Fin 1→Fin 5) : |d .B k i|≤Real.sqrt E :=
    ikFrameTensor_component_le_sqrt5 _ (by unfold E; linarith only [hBd0]) k i
  have hBd (k : Fin 5) (i : Fin 1→Fin 5) : |d .Bd k i|≤Real.sqrt E :=
    ikFrameTensor_component_le_sqrt5 _ (by unfold E; linarith only [hB0]) k i
  have hslot (a k : Fin 5) (i : Fin 1→Fin 5) :
      |frameSlotAction5 (conn a) (d .B) k i|≤10*C*Real.sqrt E := by
    have h := frameSlotAction_bound5 (conn a) (d .B) hC0 (hconn a) hB k i
    norm_num at h
    exact h
  have hc (k : Fin 5) (i : Fin 1→Fin 5) :
      |∑ a : Fin 5,d .L a ![] * frameSlotAction5 (conn a) (d .B) k i|≤50*C^2*Real.sqrt E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 5,C*(10*C*Real.sqrt E) := Finset.sum_le_sum fun a _=>by
        rw [abs_mul]
        exact mul_le_mul (hL a ![]) (hslot a k i) (abs_nonneg _) hC0
      _ = _ := by simp; ring
  have hsq (k : Fin 5) (i : Fin 1→Fin 5) :
      (ikTransportOrdinaryRHS5 .B d rate conn k i)^2≤(51*C^2*Real.sqrt E)^2 := by
    have h : |ikTransportOrdinaryRHS5 .B d rate conn k i|≤51*C^2*Real.sqrt E := by
      rw [ikTransportOrdinaryRHS_B_eq5]
      refine (abs_sub _ _).trans ((add_le_add (hBd k i) (hc k i)).trans ?_)
      nlinarith only [mul_nonneg (sub_nonneg.mpr (show 1≤C^2 by nlinarith)) (Real.sqrt_nonneg E)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
  unfold ikFrameTensorEnergy5
  change (∑ k : Fin 5, ∑ i : Fin 1→Fin 5,(ikTransportOrdinaryRHS5 .B d rate conn k i)^2)≤65025*C^4*E
  calc
    _ ≤ ∑ _ : Fin 5, ∑ _ : Fin 1→Fin 5,(51*C^2*Real.sqrt E)^2 :=
      Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun i _=>hsq k i
    _ = _ := by simp; rw [mul_pow,mul_pow,Real.sq_sqrt hE]; ring

/-- The estimate for the ordinary derivative of the real deformation
in the moving frame. The second unknown on the right is exactly
the radially weighted covariant derivative Bdot. -/
theorem nativeIKTransport_ordinary_B_energy_le5
    {F : Sym2Field5} (r : Vec5→ℝ)
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z L : VecField5} {A : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ ∞ (fun z=>g z μ ν) U)
    (hZ : ContDiffOn ℝ ∞ Z U) (hL : ContDiffOn ℝ ∞ L U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ ∞ (fun z=>A z μ ν) U)
    (hSymm : ∀ z∈U,(g z).IsSymm) (hdet : ∀ z∈U,(g z).det≠0)
    (hL_geod : ∀ z∈U,covDerivVec5 g L L z=0)
    (hL_gauge : ∀ z∈U,∀ β : Fin 5, ∑ μ : Fin 5,L z μ * lieDerivMetric5 Z g z μ β=0)
    (hA_ode : ∀ z∈U,∀ ν τ : Fin 5,
      ∑ μ : Fin 5,L z μ * covDerivSym2_5 g A z μ ν τ =
        (∑ μ : Fin 5,covDerivVec10_5 g L z τ μ * lieDerivMetric5 Z g z ν μ) -
        (∑ μ : Fin 5,covDerivVec10_5 g L z ν μ * lieDerivMetric5 Z g z τ μ))
    {x : Vec5} (hx : x∈U) (hr : ContDiffOn ℝ ∞ r U)
    (hF : ∀ a b,ContDiffOn ℝ ∞ (fun z=>F z a b) U)
    (hdF : ∀ z∈U,(F z).det≠0)
    {C : ℝ} (hC : 1≤C)
    (hLbd : ∀ k i,|nativeIKMovingData5 g Z L A F r x .L k i|≤C)
    (hconn : ∀ a b c,|movingFrameConnection5 g F x a b c|≤C) :
    ikFrameTensorEnergy5 (nativeIKOrdinaryDerivative5 .B g Z L A F r x) ≤
      65025*C^4*(ikFrameTensorEnergy5 (nativeIKMovingData5 g Z L A F r x .B) +
        ikFrameTensorEnergy5 (nativeIKMovingData5 g Z L A F r x .Bd)) := by
  let d : IKTransportData5 := nativeIKMovingData5 g Z L A F r x
  have he : nativeIKOrdinaryDerivative5 .B g Z L A F r x =
      ikTransportOrdinaryRHS5 .B d (nativeIKRadialRate5 L r x) (movingFrameConnection5 g F x) := by
    funext k i
    exact nativeIKTransport_ordinary_eq5 .B r hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode
      hx hr hF hdF k i
  rw [he]
  exact ikTransportOrdinaryRHS_B_energy_le5 d _ hC hLbd _ hconn

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
