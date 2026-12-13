-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- HorizontalPacket.Robustness, HorizontalPacket.Decoding.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
public import TruthMines.Core.NumberTheory.ABC.Cost.Data
public import TruthMines.Core.NumberTheory.ABC.Witt.Defs
public import TruthMines.Core.NumberTheory.ABC.Polar.Statement
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Polarization
import all TruthMines.Core.NumberTheory.ABC.Decoder.Robust

@[expose] public section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open TruthMines.Core.NumberTheory.ABC TruthMines.Core.NumberTheory.ABC.Witt TruthMines.Core.NumberTheory.ABC.Polar TruthMines.Core.NumberTheory.ABC.Decoder Filter

/-- Given polarization and sufficient jet radius, a packet robustly
decodes probes with certificates. -/
def Robust {d s p : ℕ} [NeZero d] [Fact p.Prime]
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → W p s (ZMod p)} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert z S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)))

/-- For any block shape and aperture, packet systems with robust decoding
and horizontal interpolation exist for all sufficiently large `q`. -/
def RobustPacketExistence : Prop :=
  ∀ {d s : ℕ} [NeZero d] [NeZero s] (S : Shape d s), 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ᶠ q : ℕ in atTop, ∃ P : Families d s,
        P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end


/-!
# Robust decoding

Apply the transfer operator to each entry of the certificate;
it is linear and preserves constants, so probe differences and
identity comparison satisfy the required residual conditions.
Combine `exists_transfer` and `readJets`.
-/

public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open TruthMines.Core.NumberTheory.ABC (HasCert)
open TruthMines.Core.NumberTheory.ABC.Decoder (central HasDecode inflate)
open MvPolynomial TruthMines.Core.NumberTheory.ABC.Witt TruthMines.Core.NumberTheory.ABC.Polar TruthMines.Core.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {Row Col : Type} [Fintype Row]

variable {d s p n q : ℕ} {B : Shape d s} [NeZero d] [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → W p s (ZMod p)}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}

local notation "Out" => MvPolynomial (Fin n × Slot B) (ZMod p)

/-- Product with a probe is the target constant matrix up to residuals. -/
private def Reads (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (F : Matrix Col Row Out) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ e0 e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot B))) e0 e - C (Y e0 e))

private def centers (A : Fin n → σ → ℤ) (z : L → σ → W p s (ZMod p))
    (mask : Fin n → Reduct d s p) (i : L) (j : Fin n) : Reduct d s p :=
  mask j * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)

private theorem reads_certificate
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert z S first target degree radius)
    (o : Orbit p B) (mask : Fin n → Reduct d s p) :
    ∃ F : Matrix Col Row Out,
      (∀ i alt, Reads q o (centers A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q o (centers A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun e0 r => (hdeg e0 r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt e0 e
    rw [← TruthMines.Core.NumberTheory.ABC.Decoder.transfer_entry hT]
    refine ht (z i) _ _ (TruthMines.Core.NumberTheory.ABC.Decoder.deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, TruthMines.Core.NumberTheory.ABC.Decoder.sub_probe, Matrix.sub_apply,
      Jet, sub_zero]
    exact hdiff i alt e0 e
  · intro e0 e
    rw [← TruthMines.Core.NumberTheory.ABC.Decoder.transfer_entry hT]
    refine ht (z target) _ _ (TruthMines.Core.NumberTheory.ABC.Decoder.deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid e0 e

variable {o : Orbit p B}

private theorem hasDecode_frame
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hcert : ∀ target, HasCert z S first target degree radius)
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius) :
    HasDecode β S first (testProj p B q a)
      (fun i j mask => fr.frame (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x))) := by
  intro target mask
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol hD hd target (hcert target) o mask
  refine ⟨inflate Subtype.val (Aperture.embed ha') F, ?_⟩
  intro i P J hJ hP
  constructor
  · intro alt
    rw [readJets fr ha ha' hr (centers A z mask i) F _ 0 P J hJ hP (hdiff i alt)]
    simp
  · rintro rfl
    exact readJets fr ha ha' hr _ F _ _ P J hJ hP hid

/-- Robust decoding, for packets coming from an orbit and frame. -/
theorem FrameData.robust
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Robust fr.packet a q := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pol hcert hD hd _ hr
  exact hasDecode_frame fr ha ha' pol hcert hD hd hr

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
