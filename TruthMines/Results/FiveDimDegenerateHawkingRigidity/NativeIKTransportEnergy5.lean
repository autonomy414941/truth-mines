/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportOrdinaryPhysical5

@[expose] public noncomputable section

open Finset Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5

/-- The six actual heterogeneous mixed tensor components, all in the
same weighted frame and with their genuine finite lower slots. -/
abbrev IKTransportBundle5 := ∀ {n : ℕ}, IKTransportEquation5 n → IKTensor5 n

/-- Squared Frobenius norm of all six weighted fields. -/
def ikTransportBundleEnergy5 (Y : IKTransportBundle5) : ℝ :=
  ikFrameTensorEnergy5 (Y .B)+ikFrameTensorEnergy5 (Y .Bd)+
  ikFrameTensorEnergy5 (Y .P)+ikFrameTensorEnergy5 (Y .dB)+
  ikFrameTensorEnergy5 (Y .dBd)+ikFrameTensorEnergy5 (Y .dP)

theorem ikTransportBundleEnergy_nonneg5 (Y : IKTransportBundle5) :
    0 ≤ ikTransportBundleEnergy5 Y := by
  unfold ikTransportBundleEnergy5
  have h0:=ikFrameTensorEnergy_nonneg5 (Y .B)
  have h1:=ikFrameTensorEnergy_nonneg5 (Y .Bd)
  have h2:=ikFrameTensorEnergy_nonneg5 (Y .P)
  have h3:=ikFrameTensorEnergy_nonneg5 (Y .dB)
  have h4:=ikFrameTensorEnergy_nonneg5 (Y .dBd)
  have h5:=ikFrameTensorEnergy_nonneg5 (Y .dP)
  linarith only [h0,h1,h2,h3,h4,h5]

theorem ikTransportBundleEnergy_component5 (Y : IKTransportBundle5)
    {n : ℕ} (q : IKTransportEquation5 n) :
    ikFrameTensorEnergy5 (Y q) ≤ ikTransportBundleEnergy5 Y := by
  unfold ikTransportBundleEnergy5
  have h0:=ikFrameTensorEnergy_nonneg5 (Y .B)
  have h1:=ikFrameTensorEnergy_nonneg5 (Y .Bd)
  have h2:=ikFrameTensorEnergy_nonneg5 (Y .P)
  have h3:=ikFrameTensorEnergy_nonneg5 (Y .dB)
  have h4:=ikFrameTensorEnergy_nonneg5 (Y .dBd)
  have h5:=ikFrameTensorEnergy_nonneg5 (Y .dP)
  cases q <;> linarith only [h0,h1,h2,h3,h4,h5]

def ikTransportSourceEnergy5 (d : IKTransportData5) : ℝ :=
  ikTransportBundleEnergy5 (fun q=>d q.tag)+ikFrameTensorEnergy5 (d .W)+ikFrameTensorEnergy5 (d .dW)

theorem ikTransportSourceEnergy_nonneg5 (d : IKTransportData5) : 0 ≤ ikTransportSourceEnergy5 d := by
  unfold ikTransportSourceEnergy5
  exact add_nonneg (add_nonneg (ikTransportBundleEnergy_nonneg5 _) (ikFrameTensorEnergy_nonneg5 _))
    (ikFrameTensorEnergy_nonneg5 _)

/-- Each ordinary source is uniformly linear in the physical input
component bound. The moving-frame correction costs only a bounded
coefficient (not a radial singularity). -/
theorem ikTransportOrdinaryRHS_abs_le5 {n : ℕ} (q : IKTransportEquation5 n)
    (d : IKTransportData5) {C E rate : ℝ}
    (hC : 1≤C) (hE : 0≤E) (hrate : |rate|≤C)
    (hdata : ∀ {m : ℕ} (t : IKTransportTag5 m) k i,|d t k i|≤fieldBound C E t)
    (conn : Fin 5→Matrix (Fin 5) (Fin 5) ℝ)
    (hconn : ∀ a b c,|conn a b c|≤C)
    (k : Fin 5) (i : Fin n→Fin 5) :
    |ikTransportOrdinaryRHS5 q d rate conn k i| ≤ 100100*C^3*E := by
  have hC0 : 0≤C := le_trans zero_le_one hC
  have hTag : fieldBound C E q.tag=E := by cases q <;> rfl
  have hY (a : Fin 5) (j : Fin n→Fin 5) : |d q.tag a j|≤E := by
    simpa only [hTag] using hdata q.tag a j
  have hn : (n:ℝ)+1≤4 := by cases q <;> norm_num
  have hslot (a : Fin 5) : |frameSlotAction5 (conn a) (d q.tag) k i|≤20*C*E := by
    refine (frameSlotAction_bound5 (conn a) (d q.tag) hC0 (hconn a) hY k i).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hn (show 0≤5*C*E by positivity)]
  have hcorr : |∑ a : Fin 5,d .L a ![]*frameSlotAction5 (conn a) (d q.tag) k i|≤100*C^2*E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ _ : Fin 5,C*(20*C*E) := Finset.sum_le_sum fun a _=>by
        rw [abs_mul]
        exact mul_le_mul (hdata .L a ![]) (hslot a) (abs_nonneg _) hC0
      _ = _ := by simp; ring
  have he := q.rhs_abs_le d hC hE hrate hdata k i
  let u:=eval d (q.rhs rate) k i
  let v:=∑ a : Fin 5,d .L a ![]*frameSlotAction5 (conn a) (d q.tag) k i
  change |u-v|≤_
  have hAbs : |u-v|≤|u|+|v| := by
    simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le u (-v))
  refine hAbs.trans ((add_le_add he hcorr).trans ?_)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (show 0≤C^2*E by positivity)]

/-- The full six-field ordinary transport source obeys a single
Frobenius estimate against Y, W, and ∇W, with actual weighted
background and connection data. -/
theorem ikTransportOrdinaryRHS_energy_le5 (d : IKTransportData5)
    {C rate : ℝ} (hC : 1≤C) (hrate : |rate|≤C)
    (hL : ∀ k i,|d .L k i|≤C)
    (hdL : ∀ k i,|d .dL k i|≤C)
    (hddL : ∀ k i,|d .ddL k i|≤C)
    (hR : ∀ k i,|d .R k i|≤C)
    (hdR : ∀ k i,|d .dR k i|≤C)
    (conn : Fin 5→Matrix (Fin 5) (Fin 5) ℝ)
    (hconn : ∀ a b c,|conn a b c|≤C) :
    ikTransportBundleEnergy5 (fun q=>ikTransportOrdinaryRHS5 q d rate conn)
      ≤ 3750*(100100:ℝ)^2*C^6*ikTransportSourceEnergy5 d := by
  let E:=ikTransportSourceEnergy5 d
  have hY0 := ikTransportBundleEnergy_nonneg5 (fun q=>d q.tag)
  have hW0 := ikFrameTensorEnergy_nonneg5 (d .W)
  have hdW0 := ikFrameTensorEnergy_nonneg5 (d .dW)
  have hE0 : 0≤E := ikTransportSourceEnergy_nonneg5 d
  have hEnY {m : ℕ} (q : IKTransportEquation5 m) :
      ikFrameTensorEnergy5 (d q.tag)≤E := by
    refine (ikTransportBundleEnergy_component5 (fun q=>d q.tag) q).trans ?_
    unfold E ikTransportSourceEnergy5
    linarith only [hW0,hdW0]
  have hY {m : ℕ} (q : IKTransportEquation5 m) (k : Fin 5) (i : Fin m→Fin 5) :
      |d q.tag k i|≤Real.sqrt E := ikFrameTensor_component_le_sqrt5 _ (hEnY q) k i
  have hW : ikFrameTensorEnergy5 (d .W)≤E := by
    unfold E ikTransportSourceEnergy5
    linarith only [hY0,hdW0]
  have hdW : ikFrameTensorEnergy5 (d .dW)≤E := by
    unfold E ikTransportSourceEnergy5
    linarith only [hY0,hW0]
  have hdata {m : ℕ} (t : IKTransportTag5 m) (k : Fin 5) (i : Fin m→Fin 5) :
      |d t k i|≤fieldBound C (Real.sqrt E) t := by
    cases t with
    | L => exact hL k i
    | dL => exact hdL k i
    | ddL => exact hddL k i
    | R => exact hR k i
    | dR => exact hdR k i
    | B => exact hY .B k i
    | Bd => exact hY .Bd k i
    | P => exact hY .P k i
    | dB => exact hY .dB k i
    | dBd => exact hY .dBd k i
    | dP => exact hY .dP k i
    | W => exact ikFrameTensor_component_le_sqrt5 _ hW k i
    | dW => exact ikFrameTensor_component_le_sqrt5 _ hdW k i
  have hC0 : 0≤C := le_trans zero_le_one hC
  have hEach {m : ℕ} (q : IKTransportEquation5 m) :
      ikFrameTensorEnergy5 (ikTransportOrdinaryRHS5 q d rate conn)
        ≤625*(100100:ℝ)^2*C^6*E := by
    have hN : (5:ℝ)*5^m≤625 := by cases q <;> norm_num
    have hsq (k : Fin 5) (i : Fin m→Fin 5) :
        (ikTransportOrdinaryRHS5 q d rate conn k i)^2≤(100100*C^3*Real.sqrt E)^2 := by
      have ha := ikTransportOrdinaryRHS_abs_le5 q d hC (Real.sqrt_nonneg E) hrate hdata conn hconn k i
      have hn : 0≤100100*C^3*Real.sqrt E := by positivity
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hn).mpr ha
    unfold ikFrameTensorEnergy5
    calc
      _ ≤ ∑ _ : Fin 5, ∑ _ : Fin m→Fin 5, (100100*C^3*Real.sqrt E)^2 :=
        Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun i _=>hsq k i
      _ = (5:ℝ)*5^m*(100100*C^3*Real.sqrt E)^2 := by simp; ring
      _ ≤ 625*(100100*C^3*Real.sqrt E)^2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hE0]; ring
  unfold ikTransportBundleEnergy5
  dsimp only
  linarith only [hEach .B,hEach .Bd,hEach .P,hEach .dB,hEach .dBd,hEach .dP]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
