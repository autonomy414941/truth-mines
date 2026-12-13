-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- Central.CentralShift, Central.GridEnvelope.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Denominators
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
public import TruthMines.Core.NumberTheory.ABC.Transport.BoxSpec
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central.Parameters
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoefficientBounds
import TruthMines.Core.NumberTheory.ABC.Transport.BoxBoundary

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central

open TruthMines.Core.NumberTheory.ABC.Decoder TruthMines.Core.LinearAlgebra Filter Real NumberField HorizontalPacket
open TruthMines.Core.NumberTheory.ABC.Transport (Box)

def box (R : Type) [CommRing R] (d : ℕ) (L : ℝ) : Box d L → G d R :=
  fun x ↦ Unitriangular.map (Int.castRingHom R) x.val

/-- Some size and shape of mask group (depending only on Witt length
and number of encoding variables) permit central transport. The scale
and aperture then determine a constant controlling row costs uniformly
in the field and encoding input; after fixing those, shuttle lengths
may grow polynomially with the interpolation parameter `q`. -/
def ShiftBound : Prop :=
  ∀ (s r : ℕ) [NeZero s], 10^6 ≤ s → 0 < r →
    ∃ d ≥ s, ∃ S : Shape d s, ∀ [NeZero d],
      ∀ {a R L : ℝ}, 0 < a → a ≤ 1 / 4 → (d : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] [NumberField K]
          {y : 𝓞 K} {J budget : ℝ},
        0 ≤ J → 1 ≤ budget → Encoding.Encoded s r y J budget →
        ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
          ∃ D : ℕ, D ≤ q^e ∧
            AlgebraicTransport.Shuttle K P (box (𝓞 K) d L) (fun x ↦ box _ d L x * central d y)
              ((q : ℝ) * C * (J + budget)) (8 * exp (-L / (64 * (d : ℝ)))) D

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central

open Real TruthMines.Core.NumberTheory.ABC.Decoder TruthMines.Core.NumberTheory.ABC.Transport BoxAux TruthMines.Core.LinearAlgebra

variable {d : ℕ} {L T : ℝ}

private theorem envelope (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    {z : G d ℤ} (hz : ∀ e : Root d, |(entry (R := ℤ) z e : ℝ)| ≤ exp (T/2)) :
    Match (fun x : Box d T ↦ x.val) (fun x ↦ x.val * z) (slack d L) := by
  have sc := Scales.of_ge hd hL
  have hT0 : 0 ≤ T := sc.L_nonneg.trans hT
  have small : Bound (dil T z - 1) (-(L / (8 * d))) := by
    refine bound_dil_sub fun e ↦ (hz e).trans <| exp_le_exp.mpr ?_
    have hw : (1 : ℝ) ≤ e.step := by exact_mod_cast e.step_pos
    linarith only [le_mul_of_one_le_left hT0 hw, hT, sc.large_gap, sc.d_nonneg]
  obtain ⟨p, hp⟩ := (Box.match_right sc small).symm
  refine ⟨p, hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))⟩
  linear_combination (3 / 8) * sc.d_nonneg

open MvPolynomial AlgebraicTransport.Hermite
open scoped TruthMines.Core.NumberTheory.Transcendence.MvPolynomialNorm

theorem Parameters.absorb {r s D : ℕ} {a W : ℝ} (p : Parameters r d a L)
    (J : JetIndex s r d) (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2)
    (hs : s ≤ D) (pos : 1 ≤ D) (sq : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (R : Type) [CommRing R]
    (c : Color r (nodes p.σ D) p.M) (j : Node r (nodes p.σ D)) :
    Match (box R d T) (fun x ↦ box R d T x * J.motion (paint f c) (point R j)) (slack d L) := by
  have small := J.palette_bound p.slope_nonneg (p.nodes_le pos) hW hs pos sq deg size c j
  have source := envelope hd hL hT fun e ↦ (small e).trans (exp_le_exp.mpr range)
  have cast : Int.castRingHom R ∘ point ℤ j = point R j := by
    ext; simp [point]
  unfold box
  simpa only [map_mul, J.map_motion, cast]
    using source.map (Unitriangular.map (Int.castRingHom R))

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central
