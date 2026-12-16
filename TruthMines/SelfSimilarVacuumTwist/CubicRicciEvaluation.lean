import TruthMines.SelfSimilarVacuumTwist.NonlinearRicciJets

/-!
# Dynamic-Programming Evaluation of Cubic 4D Ricci Jet `cubicRicci_fg_unitRadius`

Evaluates `cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave` on the compact
unit-radius cross-section `unitRadiusEmbed s u φ ∈ W₁` via bilinear dynamic-programming stages
(`fgEPPFast`, `fgDePPFast`, `fgG2PPFast`).
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

private def fgEPPFast_e00 (s _y1 _y2 u : ℝ) : ℝ :=
  -((9 / 4 : ℝ) * s ^ 6 * u ^ 4) + (9 / 4 : ℝ) * s ^ 6 * u ^ 2 - (9 / 2 : ℝ) * s ^ 4 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * u ^ 2 - (9 / 4 : ℝ) * s ^ 2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 2 * u ^ 2

private def fgEPPCert_e00 (s _y1 _y2 u : ℝ) : ℝ :=
  (9 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 2 : ℝ) * s ^ 4 * u ^ 2 + (9 / 4 : ℝ) * s ^ 2 * u ^ 2

private def fgEPPFast_e01 (s y1 _y2 u : ℝ) : ℝ :=
  -((27 / 4 : ℝ) * s ^ 5 * y1 * u ^ 4) + (27 / 4 : ℝ) * s ^ 5 * y1 * u ^ 2 - (9 / 2 : ℝ) * s ^ 3 * y1 * u ^ 4 + (9 / 2 : ℝ) * s ^ 3 * y1 * u ^ 2 + (9 / 4 : ℝ) * s * y1 * u ^ 4 - (9 / 4 : ℝ) * s * y1 * u ^ 2

private def fgEPPFast_e02 (s _y1 y2 u : ℝ) : ℝ :=
  -((27 / 4 : ℝ) * s ^ 5 * y2 * u ^ 4) + (27 / 4 : ℝ) * s ^ 5 * y2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 3 * y2 * u ^ 4 + (9 / 2 : ℝ) * s ^ 3 * y2 * u ^ 2 + (9 / 4 : ℝ) * s * y2 * u ^ 4 - (9 / 4 : ℝ) * s * y2 * u ^ 2

private def fgEPPCert_e02 (s _y1 y2 u : ℝ) : ℝ :=
  (27 / 2 : ℝ) * s ^ 5 * y2 * u ^ 2 + (9 : ℝ) * s ^ 3 * y2 * u ^ 2 - (9 / 2 : ℝ) * s * y2 * u ^ 2

private def fgEPPFast_e03 (s _y1 _y2 u : ℝ) : ℝ :=
  -((27 / 4 : ℝ) * s ^ 5 * u ^ 5) + (27 / 4 : ℝ) * s ^ 5 * u ^ 3 - (9 / 2 : ℝ) * s ^ 3 * u ^ 5 + (9 / 2 : ℝ) * s ^ 3 * u ^ 3 + (9 / 4 : ℝ) * s * u ^ 5 - (9 / 4 : ℝ) * s * u ^ 3

private def fgEPPCert_e03 (s _y1 _y2 u : ℝ) : ℝ :=
  (27 / 4 : ℝ) * s ^ 5 * u ^ 3 + (9 / 2 : ℝ) * s ^ 3 * u ^ 3 - (9 / 4 : ℝ) * s * u ^ 3

private def fgEPPFast_r0 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgEPPFast_e00 s y1 y2 u) (fgEPPFast_e01 s y1 y2 u) (fgEPPFast_e02 s y1 y2 u) (fgEPPFast_e03 s y1 y2 u)
private def fgEPPCert_r0 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgEPPCert_e00 s y1 y2 u) (0 : ℝ) (fgEPPCert_e02 s y1 y2 u) (fgEPPCert_e03 s y1 y2 u)
private def fgEPPFast_e10 (s y1 _y2 u : ℝ) : ℝ :=
  -((27 / 4 : ℝ) * s ^ 5 * y1 * u ^ 4) + (27 / 4 : ℝ) * s ^ 5 * y1 * u ^ 2 - (9 / 2 : ℝ) * s ^ 3 * y1 * u ^ 4 + (9 / 2 : ℝ) * s ^ 3 * y1 * u ^ 2 + (9 / 4 : ℝ) * s * y1 * u ^ 4 - (9 / 4 : ℝ) * s * y1 * u ^ 2

private def fgEPPFast_e11 (s _y1 y2 u : ℝ) : ℝ :=
  -((9 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 2) + (81 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 - (9 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 + (81 / 4 : ℝ) * s ^ 4 * u ^ 6 - (81 / 2 : ℝ) * s ^ 4 * u ^ 4 + (81 / 4 : ℝ) * s ^ 4 * u ^ 2 - (27 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 - (27 / 2 : ℝ) * s ^ 2 * u ^ 6 + (27 : ℝ) * s ^ 2 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * u ^ 2 + (9 / 4 : ℝ) * y2 ^ 2 * u ^ 4 + (9 / 4 : ℝ) * u ^ 6 - (9 / 2 : ℝ) * u ^ 4 + (9 / 4 : ℝ) * u ^ 2

private def fgEPPCert_e11 (s _y1 y2 u : ℝ) : ℝ :=
  (81 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 + (9 : ℝ) * y2 ^ 2 * u ^ 2

private def fgEPPFast_e12 (s y1 y2 u : ℝ) : ℝ :=
  (9 / 4 : ℝ) * s ^ 6 * y1 * y2 * u ^ 2 - (81 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 2 + (27 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 - (9 / 4 : ℝ) * y1 * y2 * u ^ 4

private def fgEPPFast_e13 (s y1 _y2 u : ℝ) : ℝ :=
  -((81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 5) + (81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 5 - (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 3 - (9 / 4 : ℝ) * y1 * u ^ 5 + (9 / 4 : ℝ) * y1 * u ^ 3

private def fgEPPFast_r1 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgEPPFast_e10 s y1 y2 u) (fgEPPFast_e11 s y1 y2 u) (fgEPPFast_e12 s y1 y2 u) (fgEPPFast_e13 s y1 y2 u)
private def fgEPPCert_r1 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgEPPCert_e11 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgEPPFast_e20 (s _y1 y2 u : ℝ) : ℝ :=
  -((27 / 4 : ℝ) * s ^ 5 * y2 * u ^ 4) + (27 / 4 : ℝ) * s ^ 5 * y2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 3 * y2 * u ^ 4 + (9 / 2 : ℝ) * s ^ 3 * y2 * u ^ 2 + (9 / 4 : ℝ) * s * y2 * u ^ 4 - (9 / 4 : ℝ) * s * y2 * u ^ 2

private def fgEPPCert_e20 (s _y1 y2 u : ℝ) : ℝ :=
  (27 / 2 : ℝ) * s ^ 5 * y2 * u ^ 2 + (9 : ℝ) * s ^ 3 * y2 * u ^ 2 - (9 / 2 : ℝ) * s * y2 * u ^ 2

private def fgEPPFast_e21 (s y1 y2 u : ℝ) : ℝ :=
  (9 / 4 : ℝ) * s ^ 6 * y1 * y2 * u ^ 2 - (81 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 2 + (27 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 - (9 / 4 : ℝ) * y1 * y2 * u ^ 4

private def fgEPPFast_e22 (s _y1 y2 u : ℝ) : ℝ :=
  (9 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 2 + (9 / 4 : ℝ) * s ^ 6 * u ^ 4 - (9 / 4 : ℝ) * s ^ 6 * u ^ 2 - (81 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 - (63 / 4 : ℝ) * s ^ 4 * u ^ 4 + (63 / 4 : ℝ) * s ^ 4 * u ^ 2 + (27 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 + (63 / 4 : ℝ) * s ^ 2 * u ^ 4 - (63 / 4 : ℝ) * s ^ 2 * u ^ 2 - (9 / 4 : ℝ) * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * u ^ 4 + (9 / 4 : ℝ) * u ^ 2

private def fgEPPCert_e22 (s _y1 y2 u : ℝ) : ℝ :=
  -((9 / 4 : ℝ) * s ^ 6 * u ^ 2) + (81 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 + (81 / 4 : ℝ) * s ^ 4 * u ^ 4 - (9 / 2 : ℝ) * s ^ 4 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 - (27 / 2 : ℝ) * s ^ 2 * u ^ 4 - (9 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 : ℝ) * y2 ^ 2 * u ^ 2 + (9 / 4 : ℝ) * u ^ 4

private def fgEPPFast_e23 (s _y1 y2 u : ℝ) : ℝ :=
  -((81 / 4 : ℝ) * s ^ 4 * y2 * u ^ 5) + (81 / 4 : ℝ) * s ^ 4 * y2 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 5 - (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3 - (9 / 4 : ℝ) * y2 * u ^ 5 + (9 / 4 : ℝ) * y2 * u ^ 3

private def fgEPPCert_e23 (s _y1 y2 u : ℝ) : ℝ :=
  (81 / 2 : ℝ) * s ^ 4 * y2 * u ^ 3 - (27 : ℝ) * s ^ 2 * y2 * u ^ 3 + (9 / 2 : ℝ) * y2 * u ^ 3

private def fgEPPFast_r2 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgEPPFast_e20 s y1 y2 u) (fgEPPFast_e21 s y1 y2 u) (fgEPPFast_e22 s y1 y2 u) (fgEPPFast_e23 s y1 y2 u)
private def fgEPPCert_r2 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgEPPCert_e20 s y1 y2 u) (0 : ℝ) (fgEPPCert_e22 s y1 y2 u) (fgEPPCert_e23 s y1 y2 u)
private def fgEPPFast_e30 (s _y1 _y2 u : ℝ) : ℝ :=
  -((27 / 4 : ℝ) * s ^ 5 * u ^ 5) + (27 / 4 : ℝ) * s ^ 5 * u ^ 3 - (9 / 2 : ℝ) * s ^ 3 * u ^ 5 + (9 / 2 : ℝ) * s ^ 3 * u ^ 3 + (9 / 4 : ℝ) * s * u ^ 5 - (9 / 4 : ℝ) * s * u ^ 3

private def fgEPPCert_e30 (s _y1 _y2 u : ℝ) : ℝ :=
  (27 / 4 : ℝ) * s ^ 5 * u ^ 3 + (9 / 2 : ℝ) * s ^ 3 * u ^ 3 - (9 / 4 : ℝ) * s * u ^ 3

private def fgEPPFast_e31 (s y1 _y2 u : ℝ) : ℝ :=
  -((81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 5) + (81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 5 - (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 3 - (9 / 4 : ℝ) * y1 * u ^ 5 + (9 / 4 : ℝ) * y1 * u ^ 3

private def fgEPPFast_e32 (s _y1 y2 u : ℝ) : ℝ :=
  -((81 / 4 : ℝ) * s ^ 4 * y2 * u ^ 5) + (81 / 4 : ℝ) * s ^ 4 * y2 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 5 - (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 3 - (9 / 4 : ℝ) * y2 * u ^ 5 + (9 / 4 : ℝ) * y2 * u ^ 3

private def fgEPPCert_e32 (s _y1 y2 u : ℝ) : ℝ :=
  (81 / 2 : ℝ) * s ^ 4 * y2 * u ^ 3 - (27 : ℝ) * s ^ 2 * y2 * u ^ 3 + (9 / 2 : ℝ) * y2 * u ^ 3

private def fgEPPFast_e33 (s _y1 _y2 u : ℝ) : ℝ :=
  -((81 / 4 : ℝ) * s ^ 4 * u ^ 6) + (81 / 4 : ℝ) * s ^ 4 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * u ^ 6 - (27 / 2 : ℝ) * s ^ 2 * u ^ 4 - (9 / 4 : ℝ) * u ^ 6 + (9 / 4 : ℝ) * u ^ 4

private def fgEPPCert_e33 (s _y1 _y2 u : ℝ) : ℝ :=
  (81 / 4 : ℝ) * s ^ 4 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * u ^ 4 + (9 / 4 : ℝ) * u ^ 4

private def fgEPPFast_r3 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgEPPFast_e30 s y1 y2 u) (fgEPPFast_e31 s y1 y2 u) (fgEPPFast_e32 s y1 y2 u) (fgEPPFast_e33 s y1 y2 u)
private def fgEPPCert_r3 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgEPPCert_e30 s y1 y2 u) (0 : ℝ) (fgEPPCert_e32 s y1 y2 u) (fgEPPCert_e33 s y1 y2 u)
private def fgEPPFast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgEPPFast_r0 s y1 y2 u) (fgEPPFast_r1 s y1 y2 u) (fgEPPFast_r2 s y1 y2 u) (fgEPPFast_r3 s y1 y2 u)
private def fgEPPCert (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgEPPCert_r0 s y1 y2 u) (fgEPPCert_r1 s y1 y2 u) (fgEPPCert_r2 s y1 y2 u) (fgEPPCert_r3 s y1 y2 u)

private def fgDePPFast_e000 (s _y1 _y2 u : ℝ) : ℝ :=
  -((27 / 2 : ℝ) * s ^ 5 * u ^ 4) + (27 / 2 : ℝ) * s ^ 5 * u ^ 2 - (18 : ℝ) * s ^ 3 * u ^ 4 + (18 : ℝ) * s ^ 3 * u ^ 2 - (9 / 2 : ℝ) * s * u ^ 4 + (9 / 2 : ℝ) * s * u ^ 2

private def fgDePPCert_e000 (s _y1 _y2 u : ℝ) : ℝ :=
  (27 / 2 : ℝ) * s ^ 5 * u ^ 2 + (18 : ℝ) * s ^ 3 * u ^ 2 + (9 / 2 : ℝ) * s * u ^ 2

private def fgDePPFast_e001 (s y1 _y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * y1 * u ^ 4 - (18 : ℝ) * s ^ 6 * y1 * u ^ 2 + (36 : ℝ) * s ^ 4 * y1 * u ^ 4 - (27 : ℝ) * s ^ 4 * y1 * u ^ 2 + (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 - (9 : ℝ) * s ^ 2 * y1 * u ^ 2

private def fgDePPFast_e002 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * y2 * u ^ 4 - (18 : ℝ) * s ^ 6 * y2 * u ^ 2 + (36 : ℝ) * s ^ 4 * y2 * u ^ 4 - (27 : ℝ) * s ^ 4 * y2 * u ^ 2 + (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 - (9 : ℝ) * s ^ 2 * y2 * u ^ 2

private def fgDePPCert_e002 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 6 * y2 * u ^ 2) - (36 : ℝ) * s ^ 4 * y2 * u ^ 2 - (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2

private def fgDePPFast_e003 (s _y1 _y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * u ^ 5 - (27 : ℝ) * s ^ 6 * u ^ 3 + (9 / 2 : ℝ) * s ^ 6 * u + (36 : ℝ) * s ^ 4 * u ^ 5 - (45 : ℝ) * s ^ 4 * u ^ 3 + (9 : ℝ) * s ^ 4 * u + (27 / 2 : ℝ) * s ^ 2 * u ^ 5 - (18 : ℝ) * s ^ 2 * u ^ 3 + (9 / 2 : ℝ) * s ^ 2 * u

private def fgDePPCert_e003 (s _y1 _y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 6 * u ^ 3) + (9 / 2 : ℝ) * s ^ 6 * u - (36 : ℝ) * s ^ 4 * u ^ 3 + (9 : ℝ) * s ^ 4 * u - (27 / 2 : ℝ) * s ^ 2 * u ^ 3 + (9 / 2 : ℝ) * s ^ 2 * u

private def fgDePPFast_r00 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e000 s y1 y2 u) (fgDePPFast_e001 s y1 y2 u) (fgDePPFast_e002 s y1 y2 u) (fgDePPFast_e003 s y1 y2 u)
private def fgDePPCert_r00 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e000 s y1 y2 u) (0 : ℝ) (fgDePPCert_e002 s y1 y2 u) (fgDePPCert_e003 s y1 y2 u)
private def fgDePPFast_e010 (s y1 _y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4) + (135 / 4 : ℝ) * s ^ 4 * y1 * u ^ 2 - (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2 + (9 / 4 : ℝ) * y1 * u ^ 4 - (9 / 4 : ℝ) * y1 * u ^ 2

private def fgDePPFast_e011 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4) + (54 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 - (135 / 2 : ℝ) * s ^ 5 * u ^ 6 + (459 / 4 : ℝ) * s ^ 5 * u ^ 4 - (189 / 4 : ℝ) * s ^ 5 * u ^ 2 - (36 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 + (27 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (36 : ℝ) * s ^ 3 * u ^ 6 + (117 / 2 : ℝ) * s ^ 3 * u ^ 4 - (45 / 2 : ℝ) * s ^ 3 * u ^ 2 + (27 / 2 : ℝ) * s * y2 ^ 2 * u ^ 4 - (9 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 2 : ℝ) * s * u ^ 6 - (81 / 4 : ℝ) * s * u ^ 4 + (27 / 4 : ℝ) * s * u ^ 2

private def fgDePPCert_e011 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 4 : ℝ) * s ^ 5 * u ^ 4 - (81 / 4 : ℝ) * s ^ 5 * u ^ 2 + (36 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (27 : ℝ) * s ^ 3 * u ^ 4 - (18 : ℝ) * s ^ 3 * u ^ 2 - (27 / 4 : ℝ) * s * u ^ 4 + (9 / 4 : ℝ) * s * u ^ 2

private def fgDePPFast_e012 (s y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4 - (54 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 + (36 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 - (27 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (27 / 2 : ℝ) * s * y1 * y2 * u ^ 4 + (9 : ℝ) * s * y1 * y2 * u ^ 2

private def fgDePPFast_e013 (s y1 _y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y1 * u ^ 5 - (81 : ℝ) * s ^ 5 * y1 * u ^ 3 + (27 / 2 : ℝ) * s ^ 5 * y1 * u + (36 : ℝ) * s ^ 3 * y1 * u ^ 5 - (45 : ℝ) * s ^ 3 * y1 * u ^ 3 + (9 : ℝ) * s ^ 3 * y1 * u - (27 / 2 : ℝ) * s * y1 * u ^ 5 + (18 : ℝ) * s * y1 * u ^ 3 - (9 / 2 : ℝ) * s * y1 * u

private def fgDePPFast_r01 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e010 s y1 y2 u) (fgDePPFast_e011 s y1 y2 u) (fgDePPFast_e012 s y1 y2 u) (fgDePPFast_e013 s y1 y2 u)
private def fgDePPCert_r01 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgDePPCert_e011 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgDePPFast_e020 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4) + (135 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 - (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 + (9 / 4 : ℝ) * y2 * u ^ 4 - (9 / 4 : ℝ) * y2 * u ^ 2

private def fgDePPCert_e020 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 + (27 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 2 : ℝ) * y2 * u ^ 2

private def fgDePPFast_e021 (s y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4 - (54 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 + (36 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 - (27 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (27 / 2 : ℝ) * s * y1 * y2 * u ^ 4 + (9 : ℝ) * s * y1 * y2 * u ^ 2

private def fgDePPFast_e022 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4 - (54 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 5 * u ^ 4 + (27 / 4 : ℝ) * s ^ 5 * u ^ 2 + (36 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 - (27 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 3 * u ^ 4 + (9 / 2 : ℝ) * s ^ 3 * u ^ 2 - (27 / 2 : ℝ) * s * y2 ^ 2 * u ^ 4 + (9 : ℝ) * s * y2 ^ 2 * u ^ 2 + (9 / 4 : ℝ) * s * u ^ 4 - (9 / 4 : ℝ) * s * u ^ 2

private def fgDePPCert_e022 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2) + (27 / 2 : ℝ) * s ^ 5 * u ^ 2 - (72 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (9 : ℝ) * s ^ 3 * u ^ 2 + (27 : ℝ) * s * y2 ^ 2 * u ^ 2 - (9 / 2 : ℝ) * s * u ^ 2

private def fgDePPFast_e023 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y2 * u ^ 5 - (81 : ℝ) * s ^ 5 * y2 * u ^ 3 + (27 / 2 : ℝ) * s ^ 5 * y2 * u + (36 : ℝ) * s ^ 3 * y2 * u ^ 5 - (45 : ℝ) * s ^ 3 * y2 * u ^ 3 + (9 : ℝ) * s ^ 3 * y2 * u - (27 / 2 : ℝ) * s * y2 * u ^ 5 + (18 : ℝ) * s * y2 * u ^ 3 - (9 / 2 : ℝ) * s * y2 * u

private def fgDePPCert_e023 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 : ℝ) * s ^ 5 * y2 * u ^ 3) + (27 : ℝ) * s ^ 5 * y2 * u - (72 : ℝ) * s ^ 3 * y2 * u ^ 3 + (18 : ℝ) * s ^ 3 * y2 * u + (27 : ℝ) * s * y2 * u ^ 3 - (9 : ℝ) * s * y2 * u

private def fgDePPFast_r02 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e020 s y1 y2 u) (fgDePPFast_e021 s y1 y2 u) (fgDePPFast_e022 s y1 y2 u) (fgDePPFast_e023 s y1 y2 u)
private def fgDePPCert_r02 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e020 s y1 y2 u) (0 : ℝ) (fgDePPCert_e022 s y1 y2 u) (fgDePPCert_e023 s y1 y2 u)
private def fgDePPFast_e030 (s _y1 _y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 4 * u ^ 5) + (135 / 4 : ℝ) * s ^ 4 * u ^ 3 - (27 / 2 : ℝ) * s ^ 2 * u ^ 5 + (27 / 2 : ℝ) * s ^ 2 * u ^ 3 + (9 / 4 : ℝ) * u ^ 5 - (9 / 4 : ℝ) * u ^ 3

private def fgDePPCert_e030 (s _y1 _y2 u : ℝ) : ℝ :=
  (135 / 4 : ℝ) * s ^ 4 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * u ^ 3 - (9 / 4 : ℝ) * u ^ 3

private def fgDePPFast_e031 (s y1 _y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y1 * u ^ 5 - (54 : ℝ) * s ^ 5 * y1 * u ^ 3 + (36 : ℝ) * s ^ 3 * y1 * u ^ 5 - (27 : ℝ) * s ^ 3 * y1 * u ^ 3 - (27 / 2 : ℝ) * s * y1 * u ^ 5 + (9 : ℝ) * s * y1 * u ^ 3

private def fgDePPFast_e032 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y2 * u ^ 5 - (54 : ℝ) * s ^ 5 * y2 * u ^ 3 + (36 : ℝ) * s ^ 3 * y2 * u ^ 5 - (27 : ℝ) * s ^ 3 * y2 * u ^ 3 - (27 / 2 : ℝ) * s * y2 * u ^ 5 + (9 : ℝ) * s * y2 * u ^ 3

private def fgDePPCert_e032 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 2 : ℝ) * s ^ 5 * y2 * u ^ 3) - (36 : ℝ) * s ^ 3 * y2 * u ^ 3 + (27 / 2 : ℝ) * s * y2 * u ^ 3

private def fgDePPFast_e033 (s _y1 _y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * u ^ 6 - (351 / 4 : ℝ) * s ^ 5 * u ^ 4 + (81 / 4 : ℝ) * s ^ 5 * u ^ 2 + (36 : ℝ) * s ^ 3 * u ^ 6 - (99 / 2 : ℝ) * s ^ 3 * u ^ 4 + (27 / 2 : ℝ) * s ^ 3 * u ^ 2 - (27 / 2 : ℝ) * s * u ^ 6 + (81 / 4 : ℝ) * s * u ^ 4 - (27 / 4 : ℝ) * s * u ^ 2

private def fgDePPCert_e033 (s _y1 _y2 u : ℝ) : ℝ :=
  -((135 / 2 : ℝ) * s ^ 5 * u ^ 4) + (81 / 4 : ℝ) * s ^ 5 * u ^ 2 - (36 : ℝ) * s ^ 3 * u ^ 4 + (27 / 2 : ℝ) * s ^ 3 * u ^ 2 + (27 / 2 : ℝ) * s * u ^ 4 - (27 / 4 : ℝ) * s * u ^ 2

private def fgDePPFast_r03 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e030 s y1 y2 u) (fgDePPFast_e031 s y1 y2 u) (fgDePPFast_e032 s y1 y2 u) (fgDePPFast_e033 s y1 y2 u)
private def fgDePPCert_r03 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e030 s y1 y2 u) (0 : ℝ) (fgDePPCert_e032 s y1 y2 u) (fgDePPCert_e033 s y1 y2 u)
private def fgDePPFast_g0 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgDePPFast_r00 s y1 y2 u) (fgDePPFast_r01 s y1 y2 u) (fgDePPFast_r02 s y1 y2 u) (fgDePPFast_r03 s y1 y2 u)
private def fgDePPCert_g0 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgDePPCert_r00 s y1 y2 u) (fgDePPCert_r01 s y1 y2 u) (fgDePPCert_r02 s y1 y2 u) (fgDePPCert_r03 s y1 y2 u)
private def fgDePPFast_e100 (s y1 _y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4) + (135 / 4 : ℝ) * s ^ 4 * y1 * u ^ 2 - (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2 + (9 / 4 : ℝ) * y1 * u ^ 4 - (9 / 4 : ℝ) * y1 * u ^ 2

private def fgDePPFast_e101 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4) + (54 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 - (135 / 2 : ℝ) * s ^ 5 * u ^ 6 + (459 / 4 : ℝ) * s ^ 5 * u ^ 4 - (189 / 4 : ℝ) * s ^ 5 * u ^ 2 - (36 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 + (27 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (36 : ℝ) * s ^ 3 * u ^ 6 + (117 / 2 : ℝ) * s ^ 3 * u ^ 4 - (45 / 2 : ℝ) * s ^ 3 * u ^ 2 + (27 / 2 : ℝ) * s * y2 ^ 2 * u ^ 4 - (9 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 2 : ℝ) * s * u ^ 6 - (81 / 4 : ℝ) * s * u ^ 4 + (27 / 4 : ℝ) * s * u ^ 2

private def fgDePPCert_e101 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 4 : ℝ) * s ^ 5 * u ^ 4 - (81 / 4 : ℝ) * s ^ 5 * u ^ 2 + (36 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (27 : ℝ) * s ^ 3 * u ^ 4 - (18 : ℝ) * s ^ 3 * u ^ 2 - (27 / 4 : ℝ) * s * u ^ 4 + (9 / 4 : ℝ) * s * u ^ 2

private def fgDePPFast_e102 (s y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4 - (54 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 + (36 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 - (27 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (27 / 2 : ℝ) * s * y1 * y2 * u ^ 4 + (9 : ℝ) * s * y1 * y2 * u ^ 2

private def fgDePPFast_e103 (s y1 _y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y1 * u ^ 5 - (81 : ℝ) * s ^ 5 * y1 * u ^ 3 + (27 / 2 : ℝ) * s ^ 5 * y1 * u + (36 : ℝ) * s ^ 3 * y1 * u ^ 5 - (45 : ℝ) * s ^ 3 * y1 * u ^ 3 + (9 : ℝ) * s ^ 3 * y1 * u - (27 / 2 : ℝ) * s * y1 * u ^ 5 + (18 : ℝ) * s * y1 * u ^ 3 - (9 / 2 : ℝ) * s * y1 * u

private def fgDePPFast_r10 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e100 s y1 y2 u) (fgDePPFast_e101 s y1 y2 u) (fgDePPFast_e102 s y1 y2 u) (fgDePPFast_e103 s y1 y2 u)
private def fgDePPCert_r10 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgDePPCert_e101 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgDePPFast_e110 (s _y1 y2 u : ℝ) : ℝ :=
  -((27 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2) + (81 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 - (18 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (81 : ℝ) * s ^ 3 * u ^ 6 - (162 : ℝ) * s ^ 3 * u ^ 4 + (81 : ℝ) * s ^ 3 * u ^ 2 - (27 : ℝ) * s * y2 ^ 2 * u ^ 4 - (9 / 2 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 : ℝ) * s * u ^ 6 + (54 : ℝ) * s * u ^ 4 - (27 : ℝ) * s * u ^ 2

private def fgDePPCert_e110 (s _y1 y2 u : ℝ) : ℝ :=
  (324 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (108 : ℝ) * s * y2 ^ 2 * u ^ 2

private def fgDePPFast_e111 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * y1 * y2 ^ 2 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 4 + (36 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y1 * u ^ 6 + (324 : ℝ) * s ^ 4 * y1 * u ^ 4 - (243 / 2 : ℝ) * s ^ 4 * y1 * u ^ 2 + (108 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 + (108 : ℝ) * s ^ 2 * y1 * u ^ 6 - (162 : ℝ) * s ^ 2 * y1 * u ^ 4 + (54 : ℝ) * s ^ 2 * y1 * u ^ 2 - (27 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 4 - (27 / 2 : ℝ) * y1 * u ^ 6 + (18 : ℝ) * y1 * u ^ 4 - (9 / 2 : ℝ) * y1 * u ^ 2

private def fgDePPFast_e112 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2 - (9 / 2 : ℝ) * s ^ 6 * y2 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 + (36 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 6 + (729 / 2 : ℝ) * s ^ 4 * y2 * u ^ 4 - (261 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 + (108 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (108 : ℝ) * s ^ 2 * y2 * u ^ 6 - (189 : ℝ) * s ^ 2 * y2 * u ^ 4 + (99 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 / 2 : ℝ) * y2 ^ 3 * u ^ 4 - (27 / 2 : ℝ) * y2 * u ^ 6 + (45 / 2 : ℝ) * y2 * u ^ 4 - (9 / 2 : ℝ) * y2 * u ^ 2

private def fgDePPCert_e112 (s _y1 y2 u : ℝ) : ℝ :=
  -((810 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2) + (162 : ℝ) * s ^ 4 * y2 * u ^ 2 + (432 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 - (108 : ℝ) * s ^ 2 * y2 * u ^ 2 - (54 : ℝ) * y2 ^ 3 * u ^ 2 + (18 : ℝ) * y2 * u ^ 2

private def fgDePPFast_e113 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3 - (9 / 2 : ℝ) * s ^ 6 * y2 ^ 2 * u - (405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 + (117 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (9 : ℝ) * s ^ 4 * y2 ^ 2 * u - (405 / 2 : ℝ) * s ^ 4 * u ^ 7 + (891 / 2 : ℝ) * s ^ 4 * u ^ 5 - (567 / 2 : ℝ) * s ^ 4 * u ^ 3 + (81 / 2 : ℝ) * s ^ 4 * u + (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 - (81 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (9 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u + (108 : ℝ) * s ^ 2 * u ^ 7 - (243 : ℝ) * s ^ 2 * u ^ 5 + (162 : ℝ) * s ^ 2 * u ^ 3 - (27 : ℝ) * s ^ 2 * u - (27 / 2 : ℝ) * y2 ^ 2 * u ^ 5 + (9 : ℝ) * y2 ^ 2 * u ^ 3 - (27 / 2 : ℝ) * u ^ 7 + (63 / 2 : ℝ) * u ^ 5 - (45 / 2 : ℝ) * u ^ 3 + (9 / 2 : ℝ) * u

private def fgDePPCert_e113 (s _y1 y2 u : ℝ) : ℝ :=
  -((810 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3) + (162 : ℝ) * s ^ 4 * y2 ^ 2 * u + (432 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (108 : ℝ) * s ^ 2 * y2 ^ 2 * u - (54 : ℝ) * y2 ^ 2 * u ^ 3 + (18 : ℝ) * y2 ^ 2 * u

private def fgDePPFast_r11 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e110 s y1 y2 u) (fgDePPFast_e111 s y1 y2 u) (fgDePPFast_e112 s y1 y2 u) (fgDePPFast_e113 s y1 y2 u)
private def fgDePPCert_r11 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e110 s y1 y2 u) (0 : ℝ) (fgDePPCert_e112 s y1 y2 u) (fgDePPCert_e113 s y1 y2 u)
private def fgDePPFast_e120 (s y1 y2 u : ℝ) : ℝ :=
  (27 / 2 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 - (81 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 + (18 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 + (27 : ℝ) * s * y1 * y2 * u ^ 4 + (9 / 2 : ℝ) * s * y1 * y2 * u ^ 2

private def fgDePPFast_e121 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2 + (45 / 2 : ℝ) * s ^ 6 * y2 * u ^ 4 - (81 / 4 : ℝ) * s ^ 6 * y2 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 + (36 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 6 + (873 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 - (63 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 + (108 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (108 : ℝ) * s ^ 2 * y2 * u ^ 6 - (81 : ℝ) * s ^ 2 * y2 * u ^ 4 - (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 / 2 : ℝ) * y2 ^ 3 * u ^ 4 - (27 / 2 : ℝ) * y2 * u ^ 6 + (45 / 4 : ℝ) * y2 * u ^ 4

private def fgDePPCert_e121 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 6 * y2 * u ^ 2) + (405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 - (18 : ℝ) * s ^ 4 * y2 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 * u ^ 4 - (27 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 4 : ℝ) * y2 * u ^ 4

private def fgDePPFast_e122 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 6 * y1 * y2 ^ 2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 6 * y1 * u ^ 2 + (405 / 2 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 4 - (36 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 2 - (81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * y1 * u ^ 2 - (108 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 + (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 + (9 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 + (27 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * y1 * u ^ 4

private def fgDePPFast_e123 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 6 * y1 * y2 * u ^ 3) + (9 / 2 : ℝ) * s ^ 6 * y1 * y2 * u + (405 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 - (117 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 + (9 : ℝ) * s ^ 4 * y1 * y2 * u - (108 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 + (81 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 + (9 / 2 : ℝ) * s ^ 2 * y1 * y2 * u + (27 / 2 : ℝ) * y1 * y2 * u ^ 5 - (9 : ℝ) * y1 * y2 * u ^ 3

private def fgDePPFast_r12 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e120 s y1 y2 u) (fgDePPFast_e121 s y1 y2 u) (fgDePPFast_e122 s y1 y2 u) (fgDePPFast_e123 s y1 y2 u)
private def fgDePPCert_r12 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgDePPCert_e121 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgDePPFast_e130 (s y1 _y2 u : ℝ) : ℝ :=
  -((81 : ℝ) * s ^ 3 * y1 * u ^ 5) + (81 : ℝ) * s ^ 3 * y1 * u ^ 3 + (27 : ℝ) * s * y1 * u ^ 5 - (27 : ℝ) * s * y1 * u ^ 3

private def fgDePPFast_e131 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5) + (162 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (405 / 2 : ℝ) * s ^ 4 * u ^ 7 + (1377 / 4 : ℝ) * s ^ 4 * u ^ 5 - (567 / 4 : ℝ) * s ^ 4 * u ^ 3 + (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 - (81 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (108 : ℝ) * s ^ 2 * u ^ 7 - (351 / 2 : ℝ) * s ^ 2 * u ^ 5 + (135 / 2 : ℝ) * s ^ 2 * u ^ 3 - (27 / 2 : ℝ) * y2 ^ 2 * u ^ 5 + (9 : ℝ) * y2 ^ 2 * u ^ 3 - (27 / 2 : ℝ) * u ^ 7 + (81 / 4 : ℝ) * u ^ 5 - (27 / 4 : ℝ) * u ^ 3

private def fgDePPCert_e131 (s _y1 _y2 u : ℝ) : ℝ :=
  (405 / 4 : ℝ) * s ^ 4 * u ^ 5 - (243 / 4 : ℝ) * s ^ 4 * u ^ 3 - (54 : ℝ) * s ^ 2 * u ^ 5 + (27 : ℝ) * s ^ 2 * u ^ 3 + (27 / 4 : ℝ) * u ^ 5 - (9 / 4 : ℝ) * u ^ 3

private def fgDePPFast_e132 (s y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 - (162 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (108 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 + (81 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 + (27 / 2 : ℝ) * y1 * y2 * u ^ 5 - (9 : ℝ) * y1 * y2 * u ^ 3

private def fgDePPFast_e133 (s y1 _y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y1 * u ^ 6 - (1053 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4 + (243 / 4 : ℝ) * s ^ 4 * y1 * u ^ 2 - (108 : ℝ) * s ^ 2 * y1 * u ^ 6 + (297 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 - (81 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2 + (27 / 2 : ℝ) * y1 * u ^ 6 - (81 / 4 : ℝ) * y1 * u ^ 4 + (27 / 4 : ℝ) * y1 * u ^ 2

private def fgDePPFast_r13 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e130 s y1 y2 u) (fgDePPFast_e131 s y1 y2 u) (fgDePPFast_e132 s y1 y2 u) (fgDePPFast_e133 s y1 y2 u)
private def fgDePPCert_r13 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgDePPCert_e131 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgDePPFast_g1 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgDePPFast_r10 s y1 y2 u) (fgDePPFast_r11 s y1 y2 u) (fgDePPFast_r12 s y1 y2 u) (fgDePPFast_r13 s y1 y2 u)
private def fgDePPCert_g1 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgDePPCert_r10 s y1 y2 u) (fgDePPCert_r11 s y1 y2 u) (fgDePPCert_r12 s y1 y2 u) (fgDePPCert_r13 s y1 y2 u)
private def fgDePPFast_e200 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4) + (135 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 - (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 + (9 / 4 : ℝ) * y2 * u ^ 4 - (9 / 4 : ℝ) * y2 * u ^ 2

private def fgDePPCert_e200 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 + (27 : ℝ) * s ^ 2 * y2 * u ^ 2 - (9 / 2 : ℝ) * y2 * u ^ 2

private def fgDePPFast_e201 (s y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4 - (54 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 + (36 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 - (27 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (27 / 2 : ℝ) * s * y1 * y2 * u ^ 4 + (9 : ℝ) * s * y1 * y2 * u ^ 2

private def fgDePPFast_e202 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4 - (54 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 5 * u ^ 4 + (27 / 4 : ℝ) * s ^ 5 * u ^ 2 + (36 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 - (27 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 3 * u ^ 4 + (9 / 2 : ℝ) * s ^ 3 * u ^ 2 - (27 / 2 : ℝ) * s * y2 ^ 2 * u ^ 4 + (9 : ℝ) * s * y2 ^ 2 * u ^ 2 + (9 / 4 : ℝ) * s * u ^ 4 - (9 / 4 : ℝ) * s * u ^ 2

private def fgDePPCert_e202 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2) + (27 / 2 : ℝ) * s ^ 5 * u ^ 2 - (72 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (9 : ℝ) * s ^ 3 * u ^ 2 + (27 : ℝ) * s * y2 ^ 2 * u ^ 2 - (9 / 2 : ℝ) * s * u ^ 2

private def fgDePPFast_e203 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y2 * u ^ 5 - (81 : ℝ) * s ^ 5 * y2 * u ^ 3 + (27 / 2 : ℝ) * s ^ 5 * y2 * u + (36 : ℝ) * s ^ 3 * y2 * u ^ 5 - (45 : ℝ) * s ^ 3 * y2 * u ^ 3 + (9 : ℝ) * s ^ 3 * y2 * u - (27 / 2 : ℝ) * s * y2 * u ^ 5 + (18 : ℝ) * s * y2 * u ^ 3 - (9 / 2 : ℝ) * s * y2 * u

private def fgDePPCert_e203 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 : ℝ) * s ^ 5 * y2 * u ^ 3) + (27 : ℝ) * s ^ 5 * y2 * u - (72 : ℝ) * s ^ 3 * y2 * u ^ 3 + (18 : ℝ) * s ^ 3 * y2 * u + (27 : ℝ) * s * y2 * u ^ 3 - (9 : ℝ) * s * y2 * u

private def fgDePPFast_r20 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e200 s y1 y2 u) (fgDePPFast_e201 s y1 y2 u) (fgDePPFast_e202 s y1 y2 u) (fgDePPFast_e203 s y1 y2 u)
private def fgDePPCert_r20 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e200 s y1 y2 u) (0 : ℝ) (fgDePPCert_e202 s y1 y2 u) (fgDePPCert_e203 s y1 y2 u)
private def fgDePPFast_e210 (s y1 y2 u : ℝ) : ℝ :=
  (27 / 2 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 - (81 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 + (18 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 + (27 : ℝ) * s * y1 * y2 * u ^ 4 + (9 / 2 : ℝ) * s * y1 * y2 * u ^ 2

private def fgDePPFast_e211 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2 + (45 / 2 : ℝ) * s ^ 6 * y2 * u ^ 4 - (81 / 4 : ℝ) * s ^ 6 * y2 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 + (36 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 6 + (873 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 - (63 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 + (108 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (108 : ℝ) * s ^ 2 * y2 * u ^ 6 - (81 : ℝ) * s ^ 2 * y2 * u ^ 4 - (45 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 / 2 : ℝ) * y2 ^ 3 * u ^ 4 - (27 / 2 : ℝ) * y2 * u ^ 6 + (45 / 4 : ℝ) * y2 * u ^ 4

private def fgDePPCert_e211 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 6 * y2 * u ^ 2) + (405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 - (18 : ℝ) * s ^ 4 * y2 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 * u ^ 4 - (27 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 4 : ℝ) * y2 * u ^ 4

private def fgDePPFast_e212 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 6 * y1 * y2 ^ 2 * u ^ 2) + (9 / 4 : ℝ) * s ^ 6 * y1 * u ^ 2 + (405 / 2 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 4 - (36 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 2 - (81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * y1 * u ^ 2 - (108 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 + (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 + (9 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 + (27 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * y1 * u ^ 4

private def fgDePPFast_e213 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 6 * y1 * y2 * u ^ 3) + (9 / 2 : ℝ) * s ^ 6 * y1 * y2 * u + (405 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 - (117 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 + (9 : ℝ) * s ^ 4 * y1 * y2 * u - (108 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 + (81 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 + (9 / 2 : ℝ) * s ^ 2 * y1 * y2 * u + (27 / 2 : ℝ) * y1 * y2 * u ^ 5 - (9 : ℝ) * y1 * y2 * u ^ 3

private def fgDePPFast_r21 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e210 s y1 y2 u) (fgDePPFast_e211 s y1 y2 u) (fgDePPFast_e212 s y1 y2 u) (fgDePPFast_e213 s y1 y2 u)
private def fgDePPCert_r21 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgDePPCert_e211 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgDePPFast_e220 (s _y1 y2 u : ℝ) : ℝ :=
  (27 / 2 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 + (27 / 2 : ℝ) * s ^ 5 * u ^ 4 - (27 / 2 : ℝ) * s ^ 5 * u ^ 2 - (81 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 + (18 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (63 : ℝ) * s ^ 3 * u ^ 4 + (63 : ℝ) * s ^ 3 * u ^ 2 + (27 : ℝ) * s * y2 ^ 2 * u ^ 4 + (9 / 2 : ℝ) * s * y2 ^ 2 * u ^ 2 + (63 / 2 : ℝ) * s * u ^ 4 - (63 / 2 : ℝ) * s * u ^ 2

private def fgDePPCert_e220 (s _y1 y2 u : ℝ) : ℝ :=
  -((27 / 2 : ℝ) * s ^ 5 * u ^ 2) + (324 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (81 : ℝ) * s ^ 3 * u ^ 4 - (18 : ℝ) * s ^ 3 * u ^ 2 - (108 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 : ℝ) * s * u ^ 4 - (9 / 2 : ℝ) * s * u ^ 2

private def fgDePPFast_e221 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 6 * y1 * y2 ^ 2 * u ^ 2) - (45 / 2 : ℝ) * s ^ 6 * y1 * u ^ 4 + (18 : ℝ) * s ^ 6 * y1 * u ^ 2 + (405 / 2 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 4 - (36 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 2 + (126 : ℝ) * s ^ 4 * y1 * u ^ 4 - (189 / 2 : ℝ) * s ^ 4 * y1 * u ^ 2 - (108 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 - (189 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 + (63 : ℝ) * s ^ 2 * y1 * u ^ 2 + (27 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 4 + (9 : ℝ) * y1 * u ^ 4 - (9 / 2 : ℝ) * y1 * u ^ 2

private def fgDePPFast_e222 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2) - (45 / 2 : ℝ) * s ^ 6 * y2 * u ^ 4 + (45 / 2 : ℝ) * s ^ 6 * y2 * u ^ 2 + (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 - (36 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 + (171 / 2 : ℝ) * s ^ 4 * y2 * u ^ 4 - (171 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 - (108 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 - (135 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 + (135 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 2 : ℝ) * y2 ^ 3 * u ^ 4 + (9 / 2 : ℝ) * y2 * u ^ 4 - (9 / 2 : ℝ) * y2 * u ^ 2

private def fgDePPCert_e222 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * y2 * u ^ 2 - (810 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 4 + (198 : ℝ) * s ^ 4 * y2 * u ^ 2 + (432 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (108 : ℝ) * s ^ 2 * y2 * u ^ 4 - (189 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 - (54 : ℝ) * y2 ^ 3 * u ^ 2 - (27 / 2 : ℝ) * y2 * u ^ 4 + (18 : ℝ) * y2 * u ^ 2

private def fgDePPFast_e223 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 2 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3) + (9 / 2 : ℝ) * s ^ 6 * y2 ^ 2 * u - (45 / 2 : ℝ) * s ^ 6 * u ^ 5 + (27 : ℝ) * s ^ 6 * u ^ 3 - (9 / 2 : ℝ) * s ^ 6 * u + (405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 - (117 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 + (9 : ℝ) * s ^ 4 * y2 ^ 2 * u + (126 : ℝ) * s ^ 4 * u ^ 5 - (315 / 2 : ℝ) * s ^ 4 * u ^ 3 + (63 / 2 : ℝ) * s ^ 4 * u - (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 + (81 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (9 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u - (189 / 2 : ℝ) * s ^ 2 * u ^ 5 + (126 : ℝ) * s ^ 2 * u ^ 3 - (63 / 2 : ℝ) * s ^ 2 * u + (27 / 2 : ℝ) * y2 ^ 2 * u ^ 5 - (9 : ℝ) * y2 ^ 2 * u ^ 3 + (9 : ℝ) * u ^ 5 - (27 / 2 : ℝ) * u ^ 3 + (9 / 2 : ℝ) * u

private def fgDePPCert_e223 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 2 : ℝ) * s ^ 6 * u ^ 3 - (9 / 2 : ℝ) * s ^ 6 * u - (810 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 + (162 : ℝ) * s ^ 4 * y2 ^ 2 * u - (405 / 2 : ℝ) * s ^ 4 * u ^ 5 + (117 : ℝ) * s ^ 4 * u ^ 3 - (9 : ℝ) * s ^ 4 * u + (432 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (108 : ℝ) * s ^ 2 * y2 ^ 2 * u + (108 : ℝ) * s ^ 2 * u ^ 5 - (81 / 2 : ℝ) * s ^ 2 * u ^ 3 - (9 / 2 : ℝ) * s ^ 2 * u - (54 : ℝ) * y2 ^ 2 * u ^ 3 + (18 : ℝ) * y2 ^ 2 * u - (27 / 2 : ℝ) * u ^ 5 + (9 : ℝ) * u ^ 3

private def fgDePPFast_r22 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e220 s y1 y2 u) (fgDePPFast_e221 s y1 y2 u) (fgDePPFast_e222 s y1 y2 u) (fgDePPFast_e223 s y1 y2 u)
private def fgDePPCert_r22 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e220 s y1 y2 u) (0 : ℝ) (fgDePPCert_e222 s y1 y2 u) (fgDePPCert_e223 s y1 y2 u)
private def fgDePPFast_e230 (s _y1 y2 u : ℝ) : ℝ :=
  -((81 : ℝ) * s ^ 3 * y2 * u ^ 5) + (81 : ℝ) * s ^ 3 * y2 * u ^ 3 + (27 : ℝ) * s * y2 * u ^ 5 - (27 : ℝ) * s * y2 * u ^ 3

private def fgDePPCert_e230 (s _y1 y2 u : ℝ) : ℝ :=
  (162 : ℝ) * s ^ 3 * y2 * u ^ 3 - (54 : ℝ) * s * y2 * u ^ 3

private def fgDePPFast_e231 (s y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 - (162 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (108 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 + (81 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 + (27 / 2 : ℝ) * y1 * y2 * u ^ 5 - (9 : ℝ) * y1 * y2 * u ^ 3

private def fgDePPFast_e232 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 - (162 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (81 / 4 : ℝ) * s ^ 4 * u ^ 5 + (81 / 4 : ℝ) * s ^ 4 * u ^ 3 - (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 + (81 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * u ^ 5 - (27 / 2 : ℝ) * s ^ 2 * u ^ 3 + (27 / 2 : ℝ) * y2 ^ 2 * u ^ 5 - (9 : ℝ) * y2 ^ 2 * u ^ 3 - (9 / 4 : ℝ) * u ^ 5 + (9 / 4 : ℝ) * u ^ 3

private def fgDePPCert_e232 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3) + (81 / 2 : ℝ) * s ^ 4 * u ^ 3 + (216 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (27 : ℝ) * s ^ 2 * u ^ 3 - (27 : ℝ) * y2 ^ 2 * u ^ 3 + (9 / 2 : ℝ) * u ^ 3

private def fgDePPFast_e233 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 6 - (1053 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 + (243 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 - (108 : ℝ) * s ^ 2 * y2 * u ^ 6 + (297 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 - (81 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 2 : ℝ) * y2 * u ^ 6 - (81 / 4 : ℝ) * y2 * u ^ 4 + (27 / 4 : ℝ) * y2 * u ^ 2

private def fgDePPCert_e233 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 : ℝ) * s ^ 4 * y2 * u ^ 4) + (243 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 + (216 : ℝ) * s ^ 2 * y2 * u ^ 4 - (81 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 : ℝ) * y2 * u ^ 4 + (27 / 2 : ℝ) * y2 * u ^ 2

private def fgDePPFast_r23 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e230 s y1 y2 u) (fgDePPFast_e231 s y1 y2 u) (fgDePPFast_e232 s y1 y2 u) (fgDePPFast_e233 s y1 y2 u)
private def fgDePPCert_r23 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e230 s y1 y2 u) (0 : ℝ) (fgDePPCert_e232 s y1 y2 u) (fgDePPCert_e233 s y1 y2 u)
private def fgDePPFast_g2 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgDePPFast_r20 s y1 y2 u) (fgDePPFast_r21 s y1 y2 u) (fgDePPFast_r22 s y1 y2 u) (fgDePPFast_r23 s y1 y2 u)
private def fgDePPCert_g2 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgDePPCert_r20 s y1 y2 u) (fgDePPCert_r21 s y1 y2 u) (fgDePPCert_r22 s y1 y2 u) (fgDePPCert_r23 s y1 y2 u)
private def fgDePPFast_e300 (s _y1 _y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 4 * u ^ 5) + (135 / 4 : ℝ) * s ^ 4 * u ^ 3 - (27 / 2 : ℝ) * s ^ 2 * u ^ 5 + (27 / 2 : ℝ) * s ^ 2 * u ^ 3 + (9 / 4 : ℝ) * u ^ 5 - (9 / 4 : ℝ) * u ^ 3

private def fgDePPCert_e300 (s _y1 _y2 u : ℝ) : ℝ :=
  (135 / 4 : ℝ) * s ^ 4 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * u ^ 3 - (9 / 4 : ℝ) * u ^ 3

private def fgDePPFast_e301 (s y1 _y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y1 * u ^ 5 - (54 : ℝ) * s ^ 5 * y1 * u ^ 3 + (36 : ℝ) * s ^ 3 * y1 * u ^ 5 - (27 : ℝ) * s ^ 3 * y1 * u ^ 3 - (27 / 2 : ℝ) * s * y1 * u ^ 5 + (9 : ℝ) * s * y1 * u ^ 3

private def fgDePPFast_e302 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * y2 * u ^ 5 - (54 : ℝ) * s ^ 5 * y2 * u ^ 3 + (36 : ℝ) * s ^ 3 * y2 * u ^ 5 - (27 : ℝ) * s ^ 3 * y2 * u ^ 3 - (27 / 2 : ℝ) * s * y2 * u ^ 5 + (9 : ℝ) * s * y2 * u ^ 3

private def fgDePPCert_e302 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 2 : ℝ) * s ^ 5 * y2 * u ^ 3) - (36 : ℝ) * s ^ 3 * y2 * u ^ 3 + (27 / 2 : ℝ) * s * y2 * u ^ 3

private def fgDePPFast_e303 (s _y1 _y2 u : ℝ) : ℝ :=
  (135 / 2 : ℝ) * s ^ 5 * u ^ 6 - (351 / 4 : ℝ) * s ^ 5 * u ^ 4 + (81 / 4 : ℝ) * s ^ 5 * u ^ 2 + (36 : ℝ) * s ^ 3 * u ^ 6 - (99 / 2 : ℝ) * s ^ 3 * u ^ 4 + (27 / 2 : ℝ) * s ^ 3 * u ^ 2 - (27 / 2 : ℝ) * s * u ^ 6 + (81 / 4 : ℝ) * s * u ^ 4 - (27 / 4 : ℝ) * s * u ^ 2

private def fgDePPCert_e303 (s _y1 _y2 u : ℝ) : ℝ :=
  -((135 / 2 : ℝ) * s ^ 5 * u ^ 4) + (81 / 4 : ℝ) * s ^ 5 * u ^ 2 - (36 : ℝ) * s ^ 3 * u ^ 4 + (27 / 2 : ℝ) * s ^ 3 * u ^ 2 + (27 / 2 : ℝ) * s * u ^ 4 - (27 / 4 : ℝ) * s * u ^ 2

private def fgDePPFast_r30 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e300 s y1 y2 u) (fgDePPFast_e301 s y1 y2 u) (fgDePPFast_e302 s y1 y2 u) (fgDePPFast_e303 s y1 y2 u)
private def fgDePPCert_r30 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e300 s y1 y2 u) (0 : ℝ) (fgDePPCert_e302 s y1 y2 u) (fgDePPCert_e303 s y1 y2 u)
private def fgDePPFast_e310 (s y1 _y2 u : ℝ) : ℝ :=
  -((81 : ℝ) * s ^ 3 * y1 * u ^ 5) + (81 : ℝ) * s ^ 3 * y1 * u ^ 3 + (27 : ℝ) * s * y1 * u ^ 5 - (27 : ℝ) * s * y1 * u ^ 3

private def fgDePPFast_e311 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5) + (162 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (405 / 2 : ℝ) * s ^ 4 * u ^ 7 + (1377 / 4 : ℝ) * s ^ 4 * u ^ 5 - (567 / 4 : ℝ) * s ^ 4 * u ^ 3 + (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 - (81 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (108 : ℝ) * s ^ 2 * u ^ 7 - (351 / 2 : ℝ) * s ^ 2 * u ^ 5 + (135 / 2 : ℝ) * s ^ 2 * u ^ 3 - (27 / 2 : ℝ) * y2 ^ 2 * u ^ 5 + (9 : ℝ) * y2 ^ 2 * u ^ 3 - (27 / 2 : ℝ) * u ^ 7 + (81 / 4 : ℝ) * u ^ 5 - (27 / 4 : ℝ) * u ^ 3

private def fgDePPCert_e311 (s _y1 _y2 u : ℝ) : ℝ :=
  (405 / 4 : ℝ) * s ^ 4 * u ^ 5 - (243 / 4 : ℝ) * s ^ 4 * u ^ 3 - (54 : ℝ) * s ^ 2 * u ^ 5 + (27 : ℝ) * s ^ 2 * u ^ 3 + (27 / 4 : ℝ) * u ^ 5 - (9 / 4 : ℝ) * u ^ 3

private def fgDePPFast_e312 (s y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 - (162 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (108 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 + (81 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 + (27 / 2 : ℝ) * y1 * y2 * u ^ 5 - (9 : ℝ) * y1 * y2 * u ^ 3

private def fgDePPFast_e313 (s y1 _y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y1 * u ^ 6 - (1053 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4 + (243 / 4 : ℝ) * s ^ 4 * y1 * u ^ 2 - (108 : ℝ) * s ^ 2 * y1 * u ^ 6 + (297 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 - (81 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2 + (27 / 2 : ℝ) * y1 * u ^ 6 - (81 / 4 : ℝ) * y1 * u ^ 4 + (27 / 4 : ℝ) * y1 * u ^ 2

private def fgDePPFast_r31 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e310 s y1 y2 u) (fgDePPFast_e311 s y1 y2 u) (fgDePPFast_e312 s y1 y2 u) (fgDePPFast_e313 s y1 y2 u)
private def fgDePPCert_r31 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgDePPCert_e311 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgDePPFast_e320 (s _y1 y2 u : ℝ) : ℝ :=
  -((81 : ℝ) * s ^ 3 * y2 * u ^ 5) + (81 : ℝ) * s ^ 3 * y2 * u ^ 3 + (27 : ℝ) * s * y2 * u ^ 5 - (27 : ℝ) * s * y2 * u ^ 3

private def fgDePPCert_e320 (s _y1 y2 u : ℝ) : ℝ :=
  (162 : ℝ) * s ^ 3 * y2 * u ^ 3 - (54 : ℝ) * s * y2 * u ^ 3

private def fgDePPFast_e321 (s y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 - (162 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (108 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 + (81 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 + (27 / 2 : ℝ) * y1 * y2 * u ^ 5 - (9 : ℝ) * y1 * y2 * u ^ 3

private def fgDePPFast_e322 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 - (162 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (81 / 4 : ℝ) * s ^ 4 * u ^ 5 + (81 / 4 : ℝ) * s ^ 4 * u ^ 3 - (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 + (81 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * u ^ 5 - (27 / 2 : ℝ) * s ^ 2 * u ^ 3 + (27 / 2 : ℝ) * y2 ^ 2 * u ^ 5 - (9 : ℝ) * y2 ^ 2 * u ^ 3 - (9 / 4 : ℝ) * u ^ 5 + (9 / 4 : ℝ) * u ^ 3

private def fgDePPCert_e322 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3) + (81 / 2 : ℝ) * s ^ 4 * u ^ 3 + (216 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (27 : ℝ) * s ^ 2 * u ^ 3 - (27 : ℝ) * y2 ^ 2 * u ^ 3 + (9 / 2 : ℝ) * u ^ 3

private def fgDePPFast_e323 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 6 - (1053 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 + (243 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 - (108 : ℝ) * s ^ 2 * y2 * u ^ 6 + (297 / 2 : ℝ) * s ^ 2 * y2 * u ^ 4 - (81 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 2 : ℝ) * y2 * u ^ 6 - (81 / 4 : ℝ) * y2 * u ^ 4 + (27 / 4 : ℝ) * y2 * u ^ 2

private def fgDePPCert_e323 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 : ℝ) * s ^ 4 * y2 * u ^ 4) + (243 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 + (216 : ℝ) * s ^ 2 * y2 * u ^ 4 - (81 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 : ℝ) * y2 * u ^ 4 + (27 / 2 : ℝ) * y2 * u ^ 2

private def fgDePPFast_r32 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e320 s y1 y2 u) (fgDePPFast_e321 s y1 y2 u) (fgDePPFast_e322 s y1 y2 u) (fgDePPFast_e323 s y1 y2 u)
private def fgDePPCert_r32 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e320 s y1 y2 u) (0 : ℝ) (fgDePPCert_e322 s y1 y2 u) (fgDePPCert_e323 s y1 y2 u)
private def fgDePPFast_e330 (s _y1 _y2 u : ℝ) : ℝ :=
  -((81 : ℝ) * s ^ 3 * u ^ 6) + (81 : ℝ) * s ^ 3 * u ^ 4 + (27 : ℝ) * s * u ^ 6 - (27 : ℝ) * s * u ^ 4

private def fgDePPCert_e330 (s _y1 _y2 u : ℝ) : ℝ :=
  (81 : ℝ) * s ^ 3 * u ^ 4 - (27 : ℝ) * s * u ^ 4

private def fgDePPFast_e331 (s y1 _y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y1 * u ^ 6 - (162 : ℝ) * s ^ 4 * y1 * u ^ 4 - (108 : ℝ) * s ^ 2 * y1 * u ^ 6 + (81 : ℝ) * s ^ 2 * y1 * u ^ 4 + (27 / 2 : ℝ) * y1 * u ^ 6 - (9 : ℝ) * y1 * u ^ 4

private def fgDePPFast_e332 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 6 - (162 : ℝ) * s ^ 4 * y2 * u ^ 4 - (108 : ℝ) * s ^ 2 * y2 * u ^ 6 + (81 : ℝ) * s ^ 2 * y2 * u ^ 4 + (27 / 2 : ℝ) * y2 * u ^ 6 - (9 : ℝ) * y2 * u ^ 4

private def fgDePPCert_e332 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 4) + (108 : ℝ) * s ^ 2 * y2 * u ^ 4 - (27 / 2 : ℝ) * y2 * u ^ 4

private def fgDePPFast_e333 (s _y1 _y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * u ^ 7 - (567 / 2 : ℝ) * s ^ 4 * u ^ 5 + (81 : ℝ) * s ^ 4 * u ^ 3 - (108 : ℝ) * s ^ 2 * u ^ 7 + (162 : ℝ) * s ^ 2 * u ^ 5 - (54 : ℝ) * s ^ 2 * u ^ 3 + (27 / 2 : ℝ) * u ^ 7 - (45 / 2 : ℝ) * u ^ 5 + (9 : ℝ) * u ^ 3

private def fgDePPCert_e333 (s _y1 _y2 u : ℝ) : ℝ :=
  -((405 / 2 : ℝ) * s ^ 4 * u ^ 5) + (81 : ℝ) * s ^ 4 * u ^ 3 + (108 : ℝ) * s ^ 2 * u ^ 5 - (54 : ℝ) * s ^ 2 * u ^ 3 - (27 / 2 : ℝ) * u ^ 5 + (9 : ℝ) * u ^ 3

private def fgDePPFast_r33 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPFast_e330 s y1 y2 u) (fgDePPFast_e331 s y1 y2 u) (fgDePPFast_e332 s y1 y2 u) (fgDePPFast_e333 s y1 y2 u)
private def fgDePPCert_r33 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgDePPCert_e330 s y1 y2 u) (0 : ℝ) (fgDePPCert_e332 s y1 y2 u) (fgDePPCert_e333 s y1 y2 u)
private def fgDePPFast_g3 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgDePPFast_r30 s y1 y2 u) (fgDePPFast_r31 s y1 y2 u) (fgDePPFast_r32 s y1 y2 u) (fgDePPFast_r33 s y1 y2 u)
private def fgDePPCert_g3 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgDePPCert_r30 s y1 y2 u) (fgDePPCert_r31 s y1 y2 u) (fgDePPCert_r32 s y1 y2 u) (fgDePPCert_r33 s y1 y2 u)
private def fgDePPFast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ := fin4R3 (fgDePPFast_g0 s y1 y2 u) (fgDePPFast_g1 s y1 y2 u) (fgDePPFast_g2 s y1 y2 u) (fgDePPFast_g3 s y1 y2 u)
private def fgDePPCert (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ := fin4R3 (fgDePPCert_g0 s y1 y2 u) (fgDePPCert_g1 s y1 y2 u) (fgDePPCert_g2 s y1 y2 u) (fgDePPCert_g3 s y1 y2 u)

private def fgG2PPFast_e000 (s _y1 _y2 u : ℝ) : ℝ :=
  -((27 / 4 : ℝ) * s ^ 5 * u ^ 4) + (27 / 4 : ℝ) * s ^ 5 * u ^ 2 - (9 : ℝ) * s ^ 3 * u ^ 4 + (9 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s * u ^ 4 + (9 / 4 : ℝ) * s * u ^ 2

private def fgG2PPCert_e000 (s _y1 _y2 u : ℝ) : ℝ :=
  (27 / 4 : ℝ) * s ^ 5 * u ^ 2 + (9 : ℝ) * s ^ 3 * u ^ 2 + (9 / 4 : ℝ) * s * u ^ 2

private def fgG2PPFast_e001 (s y1 _y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y1 * u ^ 4 - (27 / 8 : ℝ) * s ^ 6 * y1 * u ^ 2 + (63 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4 - (45 / 4 : ℝ) * s ^ 4 * y1 * u ^ 2 + (81 / 8 : ℝ) * s ^ 2 * y1 * u ^ 4 - (63 / 8 : ℝ) * s ^ 2 * y1 * u ^ 2

private def fgG2PPFast_e002 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y2 * u ^ 4 - (27 / 8 : ℝ) * s ^ 6 * y2 * u ^ 2 + (63 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 - (45 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 + (81 / 8 : ℝ) * s ^ 2 * y2 * u ^ 4 - (63 / 8 : ℝ) * s ^ 2 * y2 * u ^ 2

private def fgG2PPCert_e002 (s _y1 y2 u : ℝ) : ℝ :=
  -((27 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2) - (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2

private def fgG2PPFast_e003 (s _y1 _y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * u ^ 5 - (27 / 4 : ℝ) * s ^ 6 * u ^ 3 + (9 / 8 : ℝ) * s ^ 6 * u + (63 / 4 : ℝ) * s ^ 4 * u ^ 5 - (18 : ℝ) * s ^ 4 * u ^ 3 + (9 / 4 : ℝ) * s ^ 4 * u + (81 / 8 : ℝ) * s ^ 2 * u ^ 5 - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (9 / 8 : ℝ) * s ^ 2 * u

private def fgG2PPCert_e003 (s _y1 _y2 u : ℝ) : ℝ :=
  -((45 / 8 : ℝ) * s ^ 6 * u ^ 3) + (9 / 8 : ℝ) * s ^ 6 * u - (63 / 4 : ℝ) * s ^ 4 * u ^ 3 + (9 / 4 : ℝ) * s ^ 4 * u - (81 / 8 : ℝ) * s ^ 2 * u ^ 3 + (9 / 8 : ℝ) * s ^ 2 * u

private def fgG2PPFast_r00 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e000 s y1 y2 u) (fgG2PPFast_e001 s y1 y2 u) (fgG2PPFast_e002 s y1 y2 u) (fgG2PPFast_e003 s y1 y2 u)
private def fgG2PPCert_r00 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e000 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e002 s y1 y2 u) (fgG2PPCert_e003 s y1 y2 u)
private def fgG2PPFast_e010 (s y1 _y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y1 * u ^ 4 - (27 / 8 : ℝ) * s ^ 6 * y1 * u ^ 2 + (63 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4 - (45 / 4 : ℝ) * s ^ 4 * y1 * u ^ 2 + (81 / 8 : ℝ) * s ^ 2 * y1 * u ^ 4 - (63 / 8 : ℝ) * s ^ 2 * y1 * u ^ 2

private def fgG2PPFast_e011 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 4 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4 - (81 / 4 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 + (135 / 4 : ℝ) * s ^ 5 * u ^ 6 - (189 / 4 : ℝ) * s ^ 5 * u ^ 4 + (27 / 2 : ℝ) * s ^ 5 * u ^ 2 + (27 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 - (18 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (27 : ℝ) * s ^ 3 * u ^ 6 - (81 / 2 : ℝ) * s ^ 3 * u ^ 4 + (27 / 2 : ℝ) * s ^ 3 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 * u ^ 4 + (9 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * u ^ 6 + (27 / 4 : ℝ) * s * u ^ 4

private def fgG2PPCert_e011 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2) - (135 / 4 : ℝ) * s ^ 5 * u ^ 4 + (27 / 2 : ℝ) * s ^ 5 * u ^ 2 - (27 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (27 : ℝ) * s ^ 3 * u ^ 4 + (27 / 2 : ℝ) * s ^ 3 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s * u ^ 4

private def fgG2PPFast_e012 (s y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4) + (81 / 4 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 - (27 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 + (18 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2 * u ^ 4 - (9 / 4 : ℝ) * s * y1 * y2 * u ^ 2

private def fgG2PPFast_e013 (s y1 _y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y1 * u ^ 5) + (243 / 8 : ℝ) * s ^ 5 * y1 * u ^ 3 - (27 / 8 : ℝ) * s ^ 5 * y1 * u - (27 : ℝ) * s ^ 3 * y1 * u ^ 5 + (99 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (9 / 4 : ℝ) * s ^ 3 * y1 * u + (27 / 4 : ℝ) * s * y1 * u ^ 5 - (45 / 8 : ℝ) * s * y1 * u ^ 3 + (9 / 8 : ℝ) * s * y1 * u

private def fgG2PPFast_r01 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e010 s y1 y2 u) (fgG2PPFast_e011 s y1 y2 u) (fgG2PPFast_e012 s y1 y2 u) (fgG2PPFast_e013 s y1 y2 u)
private def fgG2PPCert_r01 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgG2PPCert_e011 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgG2PPFast_e020 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y2 * u ^ 4 - (27 / 8 : ℝ) * s ^ 6 * y2 * u ^ 2 + (63 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 - (45 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 + (81 / 8 : ℝ) * s ^ 2 * y2 * u ^ 4 - (63 / 8 : ℝ) * s ^ 2 * y2 * u ^ 2

private def fgG2PPCert_e020 (s _y1 y2 u : ℝ) : ℝ :=
  -((27 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2) - (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2

private def fgG2PPFast_e021 (s y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4) + (81 / 4 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 - (27 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 + (18 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 + (27 / 4 : ℝ) * s * y1 * y2 * u ^ 4 - (9 / 4 : ℝ) * s * y1 * y2 * u ^ 2

private def fgG2PPFast_e022 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4) + (81 / 4 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s ^ 5 * u ^ 4 - (27 / 4 : ℝ) * s ^ 5 * u ^ 2 - (27 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 + (18 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (9 / 2 : ℝ) * s ^ 3 * u ^ 4 - (9 / 2 : ℝ) * s ^ 3 * u ^ 2 + (27 / 4 : ℝ) * s * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 - (9 / 4 : ℝ) * s * u ^ 4 + (9 / 4 : ℝ) * s * u ^ 2

private def fgG2PPCert_e022 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 4 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 5 * u ^ 2 + (27 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (9 / 2 : ℝ) * s ^ 3 * u ^ 2 - (27 / 4 : ℝ) * s * y2 ^ 2 * u ^ 2 + (9 / 4 : ℝ) * s * u ^ 2

private def fgG2PPFast_e023 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y2 * u ^ 5) + (243 / 8 : ℝ) * s ^ 5 * y2 * u ^ 3 - (27 / 8 : ℝ) * s ^ 5 * y2 * u - (27 : ℝ) * s ^ 3 * y2 * u ^ 5 + (99 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (9 / 4 : ℝ) * s ^ 3 * y2 * u + (27 / 4 : ℝ) * s * y2 * u ^ 5 - (45 / 8 : ℝ) * s * y2 * u ^ 3 + (9 / 8 : ℝ) * s * y2 * u

private def fgG2PPCert_e023 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 4 : ℝ) * s ^ 5 * y2 * u ^ 3 - (27 / 4 : ℝ) * s ^ 5 * y2 * u + (27 : ℝ) * s ^ 3 * y2 * u ^ 3 - (9 / 2 : ℝ) * s ^ 3 * y2 * u - (27 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

private def fgG2PPFast_r02 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e020 s y1 y2 u) (fgG2PPFast_e021 s y1 y2 u) (fgG2PPFast_e022 s y1 y2 u) (fgG2PPFast_e023 s y1 y2 u)
private def fgG2PPCert_r02 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e020 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e022 s y1 y2 u) (fgG2PPCert_e023 s y1 y2 u)
private def fgG2PPFast_e030 (s _y1 _y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * u ^ 5 - (27 / 4 : ℝ) * s ^ 6 * u ^ 3 + (9 / 8 : ℝ) * s ^ 6 * u + (63 / 4 : ℝ) * s ^ 4 * u ^ 5 - (18 : ℝ) * s ^ 4 * u ^ 3 + (9 / 4 : ℝ) * s ^ 4 * u + (81 / 8 : ℝ) * s ^ 2 * u ^ 5 - (45 / 4 : ℝ) * s ^ 2 * u ^ 3 + (9 / 8 : ℝ) * s ^ 2 * u

private def fgG2PPCert_e030 (s _y1 _y2 u : ℝ) : ℝ :=
  -((45 / 8 : ℝ) * s ^ 6 * u ^ 3) + (9 / 8 : ℝ) * s ^ 6 * u - (63 / 4 : ℝ) * s ^ 4 * u ^ 3 + (9 / 4 : ℝ) * s ^ 4 * u - (81 / 8 : ℝ) * s ^ 2 * u ^ 3 + (9 / 8 : ℝ) * s ^ 2 * u

private def fgG2PPFast_e031 (s y1 _y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y1 * u ^ 5) + (243 / 8 : ℝ) * s ^ 5 * y1 * u ^ 3 - (27 / 8 : ℝ) * s ^ 5 * y1 * u - (27 : ℝ) * s ^ 3 * y1 * u ^ 5 + (99 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (9 / 4 : ℝ) * s ^ 3 * y1 * u + (27 / 4 : ℝ) * s * y1 * u ^ 5 - (45 / 8 : ℝ) * s * y1 * u ^ 3 + (9 / 8 : ℝ) * s * y1 * u

private def fgG2PPFast_e032 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y2 * u ^ 5) + (243 / 8 : ℝ) * s ^ 5 * y2 * u ^ 3 - (27 / 8 : ℝ) * s ^ 5 * y2 * u - (27 : ℝ) * s ^ 3 * y2 * u ^ 5 + (99 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (9 / 4 : ℝ) * s ^ 3 * y2 * u + (27 / 4 : ℝ) * s * y2 * u ^ 5 - (45 / 8 : ℝ) * s * y2 * u ^ 3 + (9 / 8 : ℝ) * s * y2 * u

private def fgG2PPCert_e032 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 4 : ℝ) * s ^ 5 * y2 * u ^ 3 - (27 / 4 : ℝ) * s ^ 5 * y2 * u + (27 : ℝ) * s ^ 3 * y2 * u ^ 3 - (9 / 2 : ℝ) * s ^ 3 * y2 * u - (27 / 4 : ℝ) * s * y2 * u ^ 3 + (9 / 4 : ℝ) * s * y2 * u

private def fgG2PPFast_e033 (s _y1 _y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * u ^ 6) + (189 / 4 : ℝ) * s ^ 5 * u ^ 4 - (27 / 2 : ℝ) * s ^ 5 * u ^ 2 - (27 : ℝ) * s ^ 3 * u ^ 6 + (36 : ℝ) * s ^ 3 * u ^ 4 - (9 : ℝ) * s ^ 3 * u ^ 2 + (27 / 4 : ℝ) * s * u ^ 6 - (45 / 4 : ℝ) * s * u ^ 4 + (9 / 2 : ℝ) * s * u ^ 2

private def fgG2PPCert_e033 (s _y1 _y2 u : ℝ) : ℝ :=
  (135 / 4 : ℝ) * s ^ 5 * u ^ 4 - (27 / 2 : ℝ) * s ^ 5 * u ^ 2 + (27 : ℝ) * s ^ 3 * u ^ 4 - (9 : ℝ) * s ^ 3 * u ^ 2 - (27 / 4 : ℝ) * s * u ^ 4 + (9 / 2 : ℝ) * s * u ^ 2

private def fgG2PPFast_r03 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e030 s y1 y2 u) (fgG2PPFast_e031 s y1 y2 u) (fgG2PPFast_e032 s y1 y2 u) (fgG2PPFast_e033 s y1 y2 u)
private def fgG2PPCert_r03 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e030 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e032 s y1 y2 u) (fgG2PPCert_e033 s y1 y2 u)
private def fgG2PPFast_g0 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgG2PPFast_r00 s y1 y2 u) (fgG2PPFast_r01 s y1 y2 u) (fgG2PPFast_r02 s y1 y2 u) (fgG2PPFast_r03 s y1 y2 u)
private def fgG2PPCert_g0 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgG2PPCert_r00 s y1 y2 u) (fgG2PPCert_r01 s y1 y2 u) (fgG2PPCert_r02 s y1 y2 u) (fgG2PPCert_r03 s y1 y2 u)
private def fgG2PPFast_e100 (s y1 _y2 u : ℝ) : ℝ :=
  -((81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4) + (81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 2 + (9 / 4 : ℝ) * y1 * u ^ 4 - (9 / 4 : ℝ) * y1 * u ^ 2

private def fgG2PPFast_e101 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 8 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4) + (135 / 8 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 - (135 / 8 : ℝ) * s ^ 5 * u ^ 6 + (27 : ℝ) * s ^ 5 * u ^ 4 - (81 / 8 : ℝ) * s ^ 5 * u ^ 2 - (99 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (99 / 4 : ℝ) * s ^ 3 * u ^ 6 + (45 : ℝ) * s ^ 3 * u ^ 4 - (81 / 4 : ℝ) * s ^ 3 * u ^ 2 + (81 / 8 : ℝ) * s * y2 ^ 2 * u ^ 4 - (9 / 8 : ℝ) * s * y2 ^ 2 * u ^ 2 + (81 / 8 : ℝ) * s * u ^ 6 - (18 : ℝ) * s * u ^ 4 + (63 / 8 : ℝ) * s * u ^ 2

private def fgG2PPCert_e101 (s _y1 y2 u : ℝ) : ℝ :=
  -((81 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (27 : ℝ) * s * y2 ^ 2 * u ^ 2

private def fgG2PPFast_e102 (s y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4 - (135 / 8 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 + (99 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (81 / 8 : ℝ) * s * y1 * y2 * u ^ 4 + (9 / 8 : ℝ) * s * y1 * y2 * u ^ 2

private def fgG2PPFast_e103 (s y1 _y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y1 * u ^ 5 - (81 / 4 : ℝ) * s ^ 5 * y1 * u ^ 3 + (27 / 8 : ℝ) * s ^ 5 * y1 * u + (99 / 4 : ℝ) * s ^ 3 * y1 * u ^ 5 - (27 : ℝ) * s ^ 3 * y1 * u ^ 3 + (9 / 4 : ℝ) * s ^ 3 * y1 * u - (81 / 8 : ℝ) * s * y1 * u ^ 5 + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 8 : ℝ) * s * y1 * u

private def fgG2PPFast_r10 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e100 s y1 y2 u) (fgG2PPFast_e101 s y1 y2 u) (fgG2PPFast_e102 s y1 y2 u) (fgG2PPFast_e103 s y1 y2 u)
private def fgG2PPCert_r10 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgG2PPCert_e101 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgG2PPFast_e110 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 8 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4) + (135 / 8 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 - (135 / 8 : ℝ) * s ^ 5 * u ^ 6 + (27 : ℝ) * s ^ 5 * u ^ 4 - (81 / 8 : ℝ) * s ^ 5 * u ^ 2 - (99 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (99 / 4 : ℝ) * s ^ 3 * u ^ 6 + (45 : ℝ) * s ^ 3 * u ^ 4 - (81 / 4 : ℝ) * s ^ 3 * u ^ 2 + (81 / 8 : ℝ) * s * y2 ^ 2 * u ^ 4 - (9 / 8 : ℝ) * s * y2 ^ 2 * u ^ 2 + (81 / 8 : ℝ) * s * u ^ 6 - (18 : ℝ) * s * u ^ 4 + (63 / 8 : ℝ) * s * u ^ 2

private def fgG2PPCert_e110 (s _y1 y2 u : ℝ) : ℝ :=
  -((81 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2) + (27 : ℝ) * s * y2 ^ 2 * u ^ 2

private def fgG2PPFast_e111 (s y1 y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 6 * y1 * y2 ^ 2 * u ^ 2) + (405 / 4 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 4 - (9 / 2 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 2 + (405 / 4 : ℝ) * s ^ 4 * y1 * u ^ 6 - (567 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4 + (81 / 2 : ℝ) * s ^ 4 * y1 * u ^ 2 - (54 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 4 - (27 / 4 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 - (54 : ℝ) * s ^ 2 * y1 * u ^ 6 + (135 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2 + (27 / 4 : ℝ) * y1 * y2 ^ 2 * u ^ 4 + (9 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * y1 * u ^ 6 - (27 / 4 : ℝ) * y1 * u ^ 4

private def fgG2PPFast_e112 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2) - (45 / 8 : ℝ) * s ^ 6 * y2 * u ^ 4 + (45 / 8 : ℝ) * s ^ 6 * y2 * u ^ 2 + (405 / 4 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 - (9 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 + (405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 6 - (1071 / 8 : ℝ) * s ^ 4 * y2 * u ^ 4 + (261 / 8 : ℝ) * s ^ 4 * y2 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 - (27 / 4 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 * u ^ 6 + (513 / 8 : ℝ) * s ^ 2 * y2 * u ^ 4 - (81 / 8 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 4 : ℝ) * y2 ^ 3 * u ^ 4 + (9 / 2 : ℝ) * y2 ^ 3 * u ^ 2 + (27 / 4 : ℝ) * y2 * u ^ 6 - (45 / 8 : ℝ) * y2 * u ^ 4 - (9 / 8 : ℝ) * y2 * u ^ 2

private def fgG2PPCert_e112 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (81 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 - (108 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (27 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 2 : ℝ) * y2 ^ 3 * u ^ 2 - (9 / 2 : ℝ) * y2 * u ^ 2

private def fgG2PPFast_e113 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3) + (9 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u + (405 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 - (63 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 + (9 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u + (405 / 4 : ℝ) * s ^ 4 * u ^ 7 - (1539 / 8 : ℝ) * s ^ 4 * u ^ 5 + (405 / 4 : ℝ) * s ^ 4 * u ^ 3 - (81 / 8 : ℝ) * s ^ 4 * u - (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 + (243 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (9 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u - (54 : ℝ) * s ^ 2 * u ^ 7 + (405 / 4 : ℝ) * s ^ 2 * u ^ 5 - (54 : ℝ) * s ^ 2 * u ^ 3 + (27 / 4 : ℝ) * s ^ 2 * u + (27 / 4 : ℝ) * y2 ^ 2 * u ^ 5 - (9 / 4 : ℝ) * y2 ^ 2 * u ^ 3 + (27 / 4 : ℝ) * u ^ 7 - (99 / 8 : ℝ) * u ^ 5 + (27 / 4 : ℝ) * u ^ 3 - (9 / 8 : ℝ) * u

private def fgG2PPCert_e113 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (81 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u - (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (27 : ℝ) * s ^ 2 * y2 ^ 2 * u + (27 / 2 : ℝ) * y2 ^ 2 * u ^ 3 - (9 / 2 : ℝ) * y2 ^ 2 * u

private def fgG2PPFast_r11 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e110 s y1 y2 u) (fgG2PPFast_e111 s y1 y2 u) (fgG2PPFast_e112 s y1 y2 u) (fgG2PPFast_e113 s y1 y2 u)
private def fgG2PPCert_r11 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e110 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e112 s y1 y2 u) (fgG2PPCert_e113 s y1 y2 u)
private def fgG2PPFast_e120 (s y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4 - (135 / 8 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 + (99 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (81 / 8 : ℝ) * s * y1 * y2 * u ^ 4 + (9 / 8 : ℝ) * s * y1 * y2 * u ^ 2

private def fgG2PPFast_e121 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2) - (45 / 8 : ℝ) * s ^ 6 * y2 * u ^ 4 + (45 / 8 : ℝ) * s ^ 6 * y2 * u ^ 2 + (405 / 4 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 - (9 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 + (405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 6 - (1071 / 8 : ℝ) * s ^ 4 * y2 * u ^ 4 + (261 / 8 : ℝ) * s ^ 4 * y2 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 - (27 / 4 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 * u ^ 6 + (513 / 8 : ℝ) * s ^ 2 * y2 * u ^ 4 - (81 / 8 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 4 : ℝ) * y2 ^ 3 * u ^ 4 + (9 / 2 : ℝ) * y2 ^ 3 * u ^ 2 + (27 / 4 : ℝ) * y2 * u ^ 6 - (45 / 8 : ℝ) * y2 * u ^ 4 - (9 / 8 : ℝ) * y2 * u ^ 2

private def fgG2PPCert_e121 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (81 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 - (108 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (27 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 2 : ℝ) * y2 ^ 3 * u ^ 2 - (9 / 2 : ℝ) * y2 * u ^ 2

private def fgG2PPFast_e122 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 6 * y1 * y2 ^ 2 * u ^ 2 - (405 / 4 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 2 + (81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4 - (81 / 4 : ℝ) * s ^ 4 * y1 * u ^ 2 + (54 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 4 + (27 / 4 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 - (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y1 * u ^ 2 - (27 / 4 : ℝ) * y1 * y2 ^ 2 * u ^ 4 - (9 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 2 + (9 / 4 : ℝ) * y1 * u ^ 4 - (9 / 4 : ℝ) * y1 * u ^ 2

private def fgG2PPFast_e123 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 6 * y1 * y2 * u - (405 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 + (63 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (9 / 4 : ℝ) * s ^ 4 * y1 * y2 * u + (54 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 - (243 / 8 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 2 * y1 * y2 * u - (27 / 4 : ℝ) * y1 * y2 * u ^ 5 + (9 / 4 : ℝ) * y1 * y2 * u ^ 3

private def fgG2PPFast_r12 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e120 s y1 y2 u) (fgG2PPFast_e121 s y1 y2 u) (fgG2PPFast_e122 s y1 y2 u) (fgG2PPFast_e123 s y1 y2 u)
private def fgG2PPCert_r12 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgG2PPCert_e121 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgG2PPFast_e130 (s y1 _y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y1 * u ^ 5 - (81 / 4 : ℝ) * s ^ 5 * y1 * u ^ 3 + (27 / 8 : ℝ) * s ^ 5 * y1 * u + (99 / 4 : ℝ) * s ^ 3 * y1 * u ^ 5 - (27 : ℝ) * s ^ 3 * y1 * u ^ 3 + (9 / 4 : ℝ) * s ^ 3 * y1 * u - (81 / 8 : ℝ) * s * y1 * u ^ 5 + (45 / 4 : ℝ) * s * y1 * u ^ 3 - (9 / 8 : ℝ) * s * y1 * u

private def fgG2PPFast_e131 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3) + (9 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u + (405 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 - (63 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 + (9 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u + (405 / 4 : ℝ) * s ^ 4 * u ^ 7 - (1539 / 8 : ℝ) * s ^ 4 * u ^ 5 + (405 / 4 : ℝ) * s ^ 4 * u ^ 3 - (81 / 8 : ℝ) * s ^ 4 * u - (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 + (243 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (9 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u - (54 : ℝ) * s ^ 2 * u ^ 7 + (405 / 4 : ℝ) * s ^ 2 * u ^ 5 - (54 : ℝ) * s ^ 2 * u ^ 3 + (27 / 4 : ℝ) * s ^ 2 * u + (27 / 4 : ℝ) * y2 ^ 2 * u ^ 5 - (9 / 4 : ℝ) * y2 ^ 2 * u ^ 3 + (27 / 4 : ℝ) * u ^ 7 - (99 / 8 : ℝ) * u ^ 5 + (27 / 4 : ℝ) * u ^ 3 - (9 / 8 : ℝ) * u

private def fgG2PPCert_e131 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (81 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u - (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (27 : ℝ) * s ^ 2 * y2 ^ 2 * u + (27 / 2 : ℝ) * y2 ^ 2 * u ^ 3 - (9 / 2 : ℝ) * y2 ^ 2 * u

private def fgG2PPFast_e132 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 6 * y1 * y2 * u - (405 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 + (63 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (9 / 4 : ℝ) * s ^ 4 * y1 * y2 * u + (54 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 - (243 / 8 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 2 * y1 * y2 * u - (27 / 4 : ℝ) * y1 * y2 * u ^ 5 + (9 / 4 : ℝ) * y1 * y2 * u ^ 3

private def fgG2PPFast_e133 (s y1 _y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y1 * u ^ 6) + (567 / 4 : ℝ) * s ^ 4 * y1 * u ^ 4 - (81 / 2 : ℝ) * s ^ 4 * y1 * u ^ 2 + (54 : ℝ) * s ^ 2 * y1 * u ^ 6 - (81 : ℝ) * s ^ 2 * y1 * u ^ 4 + (27 : ℝ) * s ^ 2 * y1 * u ^ 2 - (27 / 4 : ℝ) * y1 * u ^ 6 + (45 / 4 : ℝ) * y1 * u ^ 4 - (9 / 2 : ℝ) * y1 * u ^ 2

private def fgG2PPFast_r13 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e130 s y1 y2 u) (fgG2PPFast_e131 s y1 y2 u) (fgG2PPFast_e132 s y1 y2 u) (fgG2PPFast_e133 s y1 y2 u)
private def fgG2PPCert_r13 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgG2PPCert_e131 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgG2PPFast_g1 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgG2PPFast_r10 s y1 y2 u) (fgG2PPFast_r11 s y1 y2 u) (fgG2PPFast_r12 s y1 y2 u) (fgG2PPFast_r13 s y1 y2 u)
private def fgG2PPCert_g1 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgG2PPCert_r10 s y1 y2 u) (fgG2PPCert_r11 s y1 y2 u) (fgG2PPCert_r12 s y1 y2 u) (fgG2PPCert_r13 s y1 y2 u)
private def fgG2PPFast_e200 (s _y1 y2 u : ℝ) : ℝ :=
  -((81 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4) + (81 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 + (9 / 4 : ℝ) * y2 * u ^ 4 - (9 / 4 : ℝ) * y2 * u ^ 2

private def fgG2PPCert_e200 (s _y1 y2 u : ℝ) : ℝ :=
  (81 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 - (9 / 2 : ℝ) * y2 * u ^ 2

private def fgG2PPFast_e201 (s y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4 - (135 / 8 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 + (99 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (81 / 8 : ℝ) * s * y1 * y2 * u ^ 4 + (9 / 8 : ℝ) * s * y1 * y2 * u ^ 2

private def fgG2PPFast_e202 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4 - (135 / 8 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 5 * u ^ 4 + (27 / 4 : ℝ) * s ^ 5 * u ^ 2 + (99 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (45 / 2 : ℝ) * s ^ 3 * u ^ 4 - (45 / 2 : ℝ) * s ^ 3 * u ^ 2 - (81 / 8 : ℝ) * s * y2 ^ 2 * u ^ 4 + (9 / 8 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * u ^ 4 + (27 / 4 : ℝ) * s * u ^ 2

private def fgG2PPCert_e202 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * u ^ 4 - (27 / 8 : ℝ) * s ^ 5 * u ^ 2 - (81 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (63 / 4 : ℝ) * s ^ 3 * u ^ 4 - (9 / 4 : ℝ) * s ^ 3 * u ^ 2 + (27 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 8 : ℝ) * s * u ^ 4 + (9 / 8 : ℝ) * s * u ^ 2

private def fgG2PPFast_e203 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y2 * u ^ 5 - (81 / 4 : ℝ) * s ^ 5 * y2 * u ^ 3 + (27 / 8 : ℝ) * s ^ 5 * y2 * u + (99 / 4 : ℝ) * s ^ 3 * y2 * u ^ 5 - (27 : ℝ) * s ^ 3 * y2 * u ^ 3 + (9 / 4 : ℝ) * s ^ 3 * y2 * u - (81 / 8 : ℝ) * s * y2 * u ^ 5 + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 8 : ℝ) * s * y2 * u

private def fgG2PPCert_e203 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y2 * u ^ 3) + (27 / 4 : ℝ) * s ^ 5 * y2 * u - (99 / 2 : ℝ) * s ^ 3 * y2 * u ^ 3 + (9 / 2 : ℝ) * s ^ 3 * y2 * u + (81 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

private def fgG2PPFast_r20 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e200 s y1 y2 u) (fgG2PPFast_e201 s y1 y2 u) (fgG2PPFast_e202 s y1 y2 u) (fgG2PPFast_e203 s y1 y2 u)
private def fgG2PPCert_r20 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e200 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e202 s y1 y2 u) (fgG2PPCert_e203 s y1 y2 u)
private def fgG2PPFast_e210 (s y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y1 * y2 * u ^ 4 - (135 / 8 : ℝ) * s ^ 5 * y1 * y2 * u ^ 2 + (99 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * y1 * y2 * u ^ 2 - (81 / 8 : ℝ) * s * y1 * y2 * u ^ 4 + (9 / 8 : ℝ) * s * y1 * y2 * u ^ 2

private def fgG2PPFast_e211 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2) - (45 / 4 : ℝ) * s ^ 6 * y2 * u ^ 4 + (45 / 4 : ℝ) * s ^ 6 * y2 * u ^ 2 + (405 / 4 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 - (9 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 + (405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 6 - (171 / 2 : ℝ) * s ^ 4 * y2 * u ^ 4 - (63 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 - (27 / 4 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 * u ^ 6 + (135 / 4 : ℝ) * s ^ 2 * y2 * u ^ 4 + (81 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 4 : ℝ) * y2 ^ 3 * u ^ 4 + (9 / 2 : ℝ) * y2 ^ 3 * u ^ 2 + (27 / 4 : ℝ) * y2 * u ^ 6 - (27 / 4 : ℝ) * y2 * u ^ 2

private def fgG2PPCert_e211 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 6 * y2 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 4 + (261 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 + (108 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (108 : ℝ) * s ^ 2 * y2 * u ^ 4 - (81 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 / 2 : ℝ) * y2 ^ 3 * u ^ 2 - (27 / 2 : ℝ) * y2 * u ^ 4 - (9 / 4 : ℝ) * y2 * u ^ 2

private def fgG2PPFast_e212 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 6 * y1 * y2 ^ 2 * u ^ 2 + (45 / 8 : ℝ) * s ^ 6 * y1 * u ^ 4 - (45 / 8 : ℝ) * s ^ 6 * y1 * u ^ 2 - (405 / 4 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 2 - (225 / 8 : ℝ) * s ^ 4 * y1 * u ^ 4 + (225 / 8 : ℝ) * s ^ 4 * y1 * u ^ 2 + (54 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 4 + (27 / 4 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 + (135 / 8 : ℝ) * s ^ 2 * y1 * u ^ 4 - (135 / 8 : ℝ) * s ^ 2 * y1 * u ^ 2 - (27 / 4 : ℝ) * y1 * y2 ^ 2 * u ^ 4 - (9 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 2 - (27 / 8 : ℝ) * y1 * u ^ 4 + (27 / 8 : ℝ) * y1 * u ^ 2

private def fgG2PPFast_e213 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 6 * y1 * y2 * u - (405 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 + (63 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (9 / 4 : ℝ) * s ^ 4 * y1 * y2 * u + (54 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 - (243 / 8 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 2 * y1 * y2 * u - (27 / 4 : ℝ) * y1 * y2 * u ^ 5 + (9 / 4 : ℝ) * y1 * y2 * u ^ 3

private def fgG2PPFast_r21 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e210 s y1 y2 u) (fgG2PPFast_e211 s y1 y2 u) (fgG2PPFast_e212 s y1 y2 u) (fgG2PPFast_e213 s y1 y2 u)
private def fgG2PPCert_r21 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgG2PPCert_e211 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgG2PPFast_e220 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 4 - (135 / 8 : ℝ) * s ^ 5 * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 5 * u ^ 4 + (27 / 4 : ℝ) * s ^ 5 * u ^ 2 + (99 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 + (45 / 2 : ℝ) * s ^ 3 * u ^ 4 - (45 / 2 : ℝ) * s ^ 3 * u ^ 2 - (81 / 8 : ℝ) * s * y2 ^ 2 * u ^ 4 + (9 / 8 : ℝ) * s * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s * u ^ 4 + (27 / 4 : ℝ) * s * u ^ 2

private def fgG2PPCert_e220 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * u ^ 4 - (27 / 8 : ℝ) * s ^ 5 * u ^ 2 - (81 : ℝ) * s ^ 3 * y2 ^ 2 * u ^ 2 - (63 / 4 : ℝ) * s ^ 3 * u ^ 4 - (9 / 4 : ℝ) * s ^ 3 * u ^ 2 + (27 : ℝ) * s * y2 ^ 2 * u ^ 2 + (27 / 8 : ℝ) * s * u ^ 4 + (9 / 8 : ℝ) * s * u ^ 2

private def fgG2PPFast_e221 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 6 * y1 * y2 ^ 2 * u ^ 2 + (45 / 8 : ℝ) * s ^ 6 * y1 * u ^ 4 - (45 / 8 : ℝ) * s ^ 6 * y1 * u ^ 2 - (405 / 4 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * y1 * y2 ^ 2 * u ^ 2 - (225 / 8 : ℝ) * s ^ 4 * y1 * u ^ 4 + (225 / 8 : ℝ) * s ^ 4 * y1 * u ^ 2 + (54 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 4 + (27 / 4 : ℝ) * s ^ 2 * y1 * y2 ^ 2 * u ^ 2 + (135 / 8 : ℝ) * s ^ 2 * y1 * u ^ 4 - (135 / 8 : ℝ) * s ^ 2 * y1 * u ^ 2 - (27 / 4 : ℝ) * y1 * y2 ^ 2 * u ^ 4 - (9 / 2 : ℝ) * y1 * y2 ^ 2 * u ^ 2 - (27 / 8 : ℝ) * y1 * u ^ 4 + (27 / 8 : ℝ) * y1 * u ^ 2

private def fgG2PPFast_e222 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 4 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2 + (45 / 4 : ℝ) * s ^ 6 * y2 * u ^ 4 - (45 / 4 : ℝ) * s ^ 6 * y2 * u ^ 2 - (405 / 4 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 + (9 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (36 : ℝ) * s ^ 4 * y2 * u ^ 4 + (36 : ℝ) * s ^ 4 * y2 * u ^ 2 + (54 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 + (27 / 4 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (81 / 4 : ℝ) * s ^ 2 * y2 * u ^ 4 - (81 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 / 4 : ℝ) * y2 ^ 3 * u ^ 4 - (9 / 2 : ℝ) * y2 ^ 3 * u ^ 2 - (9 / 2 : ℝ) * y2 * u ^ 4 + (9 / 2 : ℝ) * y2 * u ^ 2

private def fgG2PPCert_e222 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 4 : ℝ) * s ^ 6 * y2 * u ^ 2) + (405 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (99 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 - (108 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (81 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 2 : ℝ) * y2 ^ 3 * u ^ 2 - (9 / 4 : ℝ) * y2 * u ^ 2

private def fgG2PPFast_e223 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u + (45 / 8 : ℝ) * s ^ 6 * u ^ 5 - (27 / 4 : ℝ) * s ^ 6 * u ^ 3 + (9 / 8 : ℝ) * s ^ 6 * u - (405 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 + (63 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (9 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u - (225 / 8 : ℝ) * s ^ 4 * u ^ 5 + (36 : ℝ) * s ^ 4 * u ^ 3 - (63 / 8 : ℝ) * s ^ 4 * u + (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 - (243 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u + (135 / 8 : ℝ) * s ^ 2 * u ^ 5 - (99 / 4 : ℝ) * s ^ 2 * u ^ 3 + (63 / 8 : ℝ) * s ^ 2 * u - (27 / 4 : ℝ) * y2 ^ 2 * u ^ 5 + (9 / 4 : ℝ) * y2 ^ 2 * u ^ 3 - (27 / 8 : ℝ) * u ^ 5 + (9 / 2 : ℝ) * u ^ 3 - (9 / 8 : ℝ) * u

private def fgG2PPCert_e223 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 8 : ℝ) * s ^ 6 * u ^ 3) + (9 / 8 : ℝ) * s ^ 6 * u + (405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (81 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u - (9 / 4 : ℝ) * s ^ 4 * u ^ 3 + (9 / 4 : ℝ) * s ^ 4 * u - (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (27 : ℝ) * s ^ 2 * y2 ^ 2 * u + (27 / 8 : ℝ) * s ^ 2 * u ^ 3 + (9 / 8 : ℝ) * s ^ 2 * u + (27 / 2 : ℝ) * y2 ^ 2 * u ^ 3 - (9 / 2 : ℝ) * y2 ^ 2 * u

private def fgG2PPFast_r22 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e220 s y1 y2 u) (fgG2PPFast_e221 s y1 y2 u) (fgG2PPFast_e222 s y1 y2 u) (fgG2PPFast_e223 s y1 y2 u)
private def fgG2PPCert_r22 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e220 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e222 s y1 y2 u) (fgG2PPCert_e223 s y1 y2 u)
private def fgG2PPFast_e230 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y2 * u ^ 5 - (81 / 4 : ℝ) * s ^ 5 * y2 * u ^ 3 + (27 / 8 : ℝ) * s ^ 5 * y2 * u + (99 / 4 : ℝ) * s ^ 3 * y2 * u ^ 5 - (27 : ℝ) * s ^ 3 * y2 * u ^ 3 + (9 / 4 : ℝ) * s ^ 3 * y2 * u - (81 / 8 : ℝ) * s * y2 * u ^ 5 + (45 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 8 : ℝ) * s * y2 * u

private def fgG2PPCert_e230 (s _y1 y2 u : ℝ) : ℝ :=
  -((135 / 4 : ℝ) * s ^ 5 * y2 * u ^ 3) + (27 / 4 : ℝ) * s ^ 5 * y2 * u - (99 / 2 : ℝ) * s ^ 3 * y2 * u ^ 3 + (9 / 2 : ℝ) * s ^ 3 * y2 * u + (81 / 4 : ℝ) * s * y2 * u ^ 3 - (9 / 4 : ℝ) * s * y2 * u

private def fgG2PPFast_e231 (s y1 y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 6 * y1 * y2 * u - (405 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 + (63 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (9 / 4 : ℝ) * s ^ 4 * y1 * y2 * u + (54 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 - (243 / 8 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 2 * y1 * y2 * u - (27 / 4 : ℝ) * y1 * y2 * u ^ 5 + (9 / 4 : ℝ) * y1 * y2 * u ^ 3

private def fgG2PPFast_e232 (s _y1 y2 u : ℝ) : ℝ :=
  (45 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u + (45 / 8 : ℝ) * s ^ 6 * u ^ 5 - (27 / 4 : ℝ) * s ^ 6 * u ^ 3 + (9 / 8 : ℝ) * s ^ 6 * u - (405 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 + (63 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (9 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u - (225 / 8 : ℝ) * s ^ 4 * u ^ 5 + (36 : ℝ) * s ^ 4 * u ^ 3 - (63 / 8 : ℝ) * s ^ 4 * u + (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 - (243 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u + (135 / 8 : ℝ) * s ^ 2 * u ^ 5 - (99 / 4 : ℝ) * s ^ 2 * u ^ 3 + (63 / 8 : ℝ) * s ^ 2 * u - (27 / 4 : ℝ) * y2 ^ 2 * u ^ 5 + (9 / 4 : ℝ) * y2 ^ 2 * u ^ 3 - (27 / 8 : ℝ) * u ^ 5 + (9 / 2 : ℝ) * u ^ 3 - (9 / 8 : ℝ) * u

private def fgG2PPCert_e232 (s _y1 y2 u : ℝ) : ℝ :=
  -((45 / 8 : ℝ) * s ^ 6 * u ^ 3) + (9 / 8 : ℝ) * s ^ 6 * u + (405 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (81 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u - (9 / 4 : ℝ) * s ^ 4 * u ^ 3 + (9 / 4 : ℝ) * s ^ 4 * u - (108 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (27 : ℝ) * s ^ 2 * y2 ^ 2 * u + (27 / 8 : ℝ) * s ^ 2 * u ^ 3 + (9 / 8 : ℝ) * s ^ 2 * u + (27 / 2 : ℝ) * y2 ^ 2 * u ^ 3 - (9 / 2 : ℝ) * y2 ^ 2 * u

private def fgG2PPFast_e233 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 6) + (567 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 - (81 / 2 : ℝ) * s ^ 4 * y2 * u ^ 2 + (54 : ℝ) * s ^ 2 * y2 * u ^ 6 - (81 : ℝ) * s ^ 2 * y2 * u ^ 4 + (27 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 / 4 : ℝ) * y2 * u ^ 6 + (45 / 4 : ℝ) * y2 * u ^ 4 - (9 / 2 : ℝ) * y2 * u ^ 2

private def fgG2PPCert_e233 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 2 : ℝ) * s ^ 4 * y2 * u ^ 4 - (81 : ℝ) * s ^ 4 * y2 * u ^ 2 - (108 : ℝ) * s ^ 2 * y2 * u ^ 4 + (54 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 2 : ℝ) * y2 * u ^ 4 - (9 : ℝ) * y2 * u ^ 2

private def fgG2PPFast_r23 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e230 s y1 y2 u) (fgG2PPFast_e231 s y1 y2 u) (fgG2PPFast_e232 s y1 y2 u) (fgG2PPFast_e233 s y1 y2 u)
private def fgG2PPCert_r23 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e230 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e232 s y1 y2 u) (fgG2PPCert_e233 s y1 y2 u)
private def fgG2PPFast_g2 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgG2PPFast_r20 s y1 y2 u) (fgG2PPFast_r21 s y1 y2 u) (fgG2PPFast_r22 s y1 y2 u) (fgG2PPFast_r23 s y1 y2 u)
private def fgG2PPCert_g2 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgG2PPCert_r20 s y1 y2 u) (fgG2PPCert_r21 s y1 y2 u) (fgG2PPCert_r22 s y1 y2 u) (fgG2PPCert_r23 s y1 y2 u)
private def fgG2PPFast_e300 (s _y1 _y2 u : ℝ) : ℝ :=
  -((81 / 4 : ℝ) * s ^ 4 * u ^ 5) + (81 / 4 : ℝ) * s ^ 4 * u ^ 3 + (9 / 4 : ℝ) * u ^ 5 - (9 / 4 : ℝ) * u ^ 3

private def fgG2PPCert_e300 (s _y1 _y2 u : ℝ) : ℝ :=
  (81 / 4 : ℝ) * s ^ 4 * u ^ 3 - (9 / 4 : ℝ) * u ^ 3

private def fgG2PPFast_e301 (s y1 _y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y1 * u ^ 5 - (81 / 8 : ℝ) * s ^ 5 * y1 * u ^ 3 + (99 / 4 : ℝ) * s ^ 3 * y1 * u ^ 5 - (81 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (81 / 8 : ℝ) * s * y1 * u ^ 5 + (63 / 8 : ℝ) * s * y1 * u ^ 3

private def fgG2PPFast_e302 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y2 * u ^ 5 - (81 / 8 : ℝ) * s ^ 5 * y2 * u ^ 3 + (99 / 4 : ℝ) * s ^ 3 * y2 * u ^ 5 - (81 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (81 / 8 : ℝ) * s * y2 * u ^ 5 + (63 / 8 : ℝ) * s * y2 * u ^ 3

private def fgG2PPCert_e302 (s _y1 y2 u : ℝ) : ℝ :=
  -((81 / 2 : ℝ) * s ^ 3 * y2 * u ^ 3) + (27 / 2 : ℝ) * s * y2 * u ^ 3

private def fgG2PPFast_e303 (s _y1 _y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * u ^ 6 - (81 / 4 : ℝ) * s ^ 5 * u ^ 4 + (27 / 8 : ℝ) * s ^ 5 * u ^ 2 + (99 / 4 : ℝ) * s ^ 3 * u ^ 6 - (27 : ℝ) * s ^ 3 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * u ^ 2 - (81 / 8 : ℝ) * s * u ^ 6 + (45 / 4 : ℝ) * s * u ^ 4 - (9 / 8 : ℝ) * s * u ^ 2

private def fgG2PPCert_e303 (s _y1 _y2 u : ℝ) : ℝ :=
  -((135 / 8 : ℝ) * s ^ 5 * u ^ 4) + (27 / 8 : ℝ) * s ^ 5 * u ^ 2 - (99 / 4 : ℝ) * s ^ 3 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * u ^ 2 + (81 / 8 : ℝ) * s * u ^ 4 - (9 / 8 : ℝ) * s * u ^ 2

private def fgG2PPFast_r30 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e300 s y1 y2 u) (fgG2PPFast_e301 s y1 y2 u) (fgG2PPFast_e302 s y1 y2 u) (fgG2PPFast_e303 s y1 y2 u)
private def fgG2PPCert_r30 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e300 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e302 s y1 y2 u) (fgG2PPCert_e303 s y1 y2 u)
private def fgG2PPFast_e310 (s y1 _y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y1 * u ^ 5 - (81 / 8 : ℝ) * s ^ 5 * y1 * u ^ 3 + (99 / 4 : ℝ) * s ^ 3 * y1 * u ^ 5 - (81 / 4 : ℝ) * s ^ 3 * y1 * u ^ 3 - (81 / 8 : ℝ) * s * y1 * u ^ 5 + (63 / 8 : ℝ) * s * y1 * u ^ 3

private def fgG2PPFast_e311 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 - (243 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 + (405 / 4 : ℝ) * s ^ 4 * u ^ 7 - (567 / 4 : ℝ) * s ^ 4 * u ^ 5 + (81 / 2 : ℝ) * s ^ 4 * u ^ 3 - (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 + (27 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (54 : ℝ) * s ^ 2 * u ^ 7 + (135 / 2 : ℝ) * s ^ 2 * u ^ 5 - (27 / 2 : ℝ) * s ^ 2 * u ^ 3 + (27 / 4 : ℝ) * y2 ^ 2 * u ^ 5 - (9 / 4 : ℝ) * y2 ^ 2 * u ^ 3 + (27 / 4 : ℝ) * u ^ 7 - (27 / 4 : ℝ) * u ^ 5

private def fgG2PPCert_e311 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3) - (405 / 4 : ℝ) * s ^ 4 * u ^ 5 + (81 / 2 : ℝ) * s ^ 4 * u ^ 3 + (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (54 : ℝ) * s ^ 2 * u ^ 5 - (27 / 2 : ℝ) * s ^ 2 * u ^ 3 - (27 / 4 : ℝ) * y2 ^ 2 * u ^ 3 - (27 / 4 : ℝ) * u ^ 5

private def fgG2PPFast_e312 (s y1 y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5) + (243 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 + (54 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 - (27 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (27 / 4 : ℝ) * y1 * y2 * u ^ 5 + (9 / 4 : ℝ) * y1 * y2 * u ^ 3

private def fgG2PPFast_e313 (s y1 _y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y1 * u ^ 6) + (729 / 8 : ℝ) * s ^ 4 * y1 * u ^ 4 - (81 / 8 : ℝ) * s ^ 4 * y1 * u ^ 2 + (54 : ℝ) * s ^ 2 * y1 * u ^ 6 - (189 / 4 : ℝ) * s ^ 2 * y1 * u ^ 4 + (27 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (27 / 4 : ℝ) * y1 * u ^ 6 + (45 / 8 : ℝ) * y1 * u ^ 4 - (9 / 8 : ℝ) * y1 * u ^ 2

private def fgG2PPFast_r31 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e310 s y1 y2 u) (fgG2PPFast_e311 s y1 y2 u) (fgG2PPFast_e312 s y1 y2 u) (fgG2PPFast_e313 s y1 y2 u)
private def fgG2PPCert_r31 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgG2PPCert_e311 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgG2PPFast_e320 (s _y1 y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * y2 * u ^ 5 - (81 / 8 : ℝ) * s ^ 5 * y2 * u ^ 3 + (99 / 4 : ℝ) * s ^ 3 * y2 * u ^ 5 - (81 / 4 : ℝ) * s ^ 3 * y2 * u ^ 3 - (81 / 8 : ℝ) * s * y2 * u ^ 5 + (63 / 8 : ℝ) * s * y2 * u ^ 3

private def fgG2PPCert_e320 (s _y1 y2 u : ℝ) : ℝ :=
  -((81 / 2 : ℝ) * s ^ 3 * y2 * u ^ 3) + (27 / 2 : ℝ) * s * y2 * u ^ 3

private def fgG2PPFast_e321 (s y1 y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5) + (243 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 + (54 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 - (27 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (27 / 4 : ℝ) * y1 * y2 * u ^ 5 + (9 / 4 : ℝ) * y1 * y2 * u ^ 3

private def fgG2PPFast_e322 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5) + (243 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 + (81 / 4 : ℝ) * s ^ 4 * u ^ 5 - (81 / 4 : ℝ) * s ^ 4 * u ^ 3 + (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 - (27 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (27 / 2 : ℝ) * s ^ 2 * u ^ 5 + (27 / 2 : ℝ) * s ^ 2 * u ^ 3 - (27 / 4 : ℝ) * y2 ^ 2 * u ^ 5 + (9 / 4 : ℝ) * y2 ^ 2 * u ^ 3 + (9 / 4 : ℝ) * u ^ 5 - (9 / 4 : ℝ) * u ^ 3

private def fgG2PPCert_e322 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (81 / 4 : ℝ) * s ^ 4 * u ^ 3 - (54 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (27 / 2 : ℝ) * s ^ 2 * u ^ 3 + (27 / 4 : ℝ) * y2 ^ 2 * u ^ 3 - (9 / 4 : ℝ) * u ^ 3

private def fgG2PPFast_e323 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 6) + (729 / 8 : ℝ) * s ^ 4 * y2 * u ^ 4 - (81 / 8 : ℝ) * s ^ 4 * y2 * u ^ 2 + (54 : ℝ) * s ^ 2 * y2 * u ^ 6 - (189 / 4 : ℝ) * s ^ 2 * y2 * u ^ 4 + (27 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 / 4 : ℝ) * y2 * u ^ 6 + (45 / 8 : ℝ) * y2 * u ^ 4 - (9 / 8 : ℝ) * y2 * u ^ 2

private def fgG2PPCert_e323 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 - (81 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 4 : ℝ) * y2 * u ^ 4 - (9 / 4 : ℝ) * y2 * u ^ 2

private def fgG2PPFast_r32 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e320 s y1 y2 u) (fgG2PPFast_e321 s y1 y2 u) (fgG2PPFast_e322 s y1 y2 u) (fgG2PPFast_e323 s y1 y2 u)
private def fgG2PPCert_r32 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e320 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e322 s y1 y2 u) (fgG2PPCert_e323 s y1 y2 u)
private def fgG2PPFast_e330 (s _y1 _y2 u : ℝ) : ℝ :=
  (135 / 8 : ℝ) * s ^ 5 * u ^ 6 - (81 / 4 : ℝ) * s ^ 5 * u ^ 4 + (27 / 8 : ℝ) * s ^ 5 * u ^ 2 + (99 / 4 : ℝ) * s ^ 3 * u ^ 6 - (27 : ℝ) * s ^ 3 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * u ^ 2 - (81 / 8 : ℝ) * s * u ^ 6 + (45 / 4 : ℝ) * s * u ^ 4 - (9 / 8 : ℝ) * s * u ^ 2

private def fgG2PPCert_e330 (s _y1 _y2 u : ℝ) : ℝ :=
  -((135 / 8 : ℝ) * s ^ 5 * u ^ 4) + (27 / 8 : ℝ) * s ^ 5 * u ^ 2 - (99 / 4 : ℝ) * s ^ 3 * u ^ 4 + (9 / 4 : ℝ) * s ^ 3 * u ^ 2 + (81 / 8 : ℝ) * s * u ^ 4 - (9 / 8 : ℝ) * s * u ^ 2

private def fgG2PPFast_e331 (s y1 _y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y1 * u ^ 6) + (729 / 8 : ℝ) * s ^ 4 * y1 * u ^ 4 - (81 / 8 : ℝ) * s ^ 4 * y1 * u ^ 2 + (54 : ℝ) * s ^ 2 * y1 * u ^ 6 - (189 / 4 : ℝ) * s ^ 2 * y1 * u ^ 4 + (27 / 4 : ℝ) * s ^ 2 * y1 * u ^ 2 - (27 / 4 : ℝ) * y1 * u ^ 6 + (45 / 8 : ℝ) * y1 * u ^ 4 - (9 / 8 : ℝ) * y1 * u ^ 2

private def fgG2PPFast_e332 (s _y1 y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 6) + (729 / 8 : ℝ) * s ^ 4 * y2 * u ^ 4 - (81 / 8 : ℝ) * s ^ 4 * y2 * u ^ 2 + (54 : ℝ) * s ^ 2 * y2 * u ^ 6 - (189 / 4 : ℝ) * s ^ 2 * y2 * u ^ 4 + (27 / 4 : ℝ) * s ^ 2 * y2 * u ^ 2 - (27 / 4 : ℝ) * y2 * u ^ 6 + (45 / 8 : ℝ) * y2 * u ^ 4 - (9 / 8 : ℝ) * y2 * u ^ 2

private def fgG2PPCert_e332 (s _y1 y2 u : ℝ) : ℝ :=
  (405 / 4 : ℝ) * s ^ 4 * y2 * u ^ 4 - (81 / 4 : ℝ) * s ^ 4 * y2 * u ^ 2 - (54 : ℝ) * s ^ 2 * y2 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y2 * u ^ 2 + (27 / 4 : ℝ) * y2 * u ^ 4 - (9 / 4 : ℝ) * y2 * u ^ 2

private def fgG2PPFast_e333 (s _y1 _y2 u : ℝ) : ℝ :=
  -((405 / 4 : ℝ) * s ^ 4 * u ^ 7) + (567 / 4 : ℝ) * s ^ 4 * u ^ 5 - (81 / 2 : ℝ) * s ^ 4 * u ^ 3 + (54 : ℝ) * s ^ 2 * u ^ 7 - (81 : ℝ) * s ^ 2 * u ^ 5 + (27 : ℝ) * s ^ 2 * u ^ 3 - (27 / 4 : ℝ) * u ^ 7 + (45 / 4 : ℝ) * u ^ 5 - (9 / 2 : ℝ) * u ^ 3

private def fgG2PPCert_e333 (s _y1 _y2 u : ℝ) : ℝ :=
  (405 / 4 : ℝ) * s ^ 4 * u ^ 5 - (81 / 2 : ℝ) * s ^ 4 * u ^ 3 - (54 : ℝ) * s ^ 2 * u ^ 5 + (27 : ℝ) * s ^ 2 * u ^ 3 + (27 / 4 : ℝ) * u ^ 5 - (9 / 2 : ℝ) * u ^ 3

private def fgG2PPFast_r33 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPFast_e330 s y1 y2 u) (fgG2PPFast_e331 s y1 y2 u) (fgG2PPFast_e332 s y1 y2 u) (fgG2PPFast_e333 s y1 y2 u)
private def fgG2PPCert_r33 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgG2PPCert_e330 s y1 y2 u) (0 : ℝ) (fgG2PPCert_e332 s y1 y2 u) (fgG2PPCert_e333 s y1 y2 u)
private def fgG2PPFast_g3 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgG2PPFast_r30 s y1 y2 u) (fgG2PPFast_r31 s y1 y2 u) (fgG2PPFast_r32 s y1 y2 u) (fgG2PPFast_r33 s y1 y2 u)
private def fgG2PPCert_g3 (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgG2PPCert_r30 s y1 y2 u) (fgG2PPCert_r31 s y1 y2 u) (fgG2PPCert_r32 s y1 y2 u) (fgG2PPCert_r33 s y1 y2 u)
private def fgG2PPFast (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ := fin4R3 (fgG2PPFast_g0 s y1 y2 u) (fgG2PPFast_g1 s y1 y2 u) (fgG2PPFast_g2 s y1 y2 u) (fgG2PPFast_g3 s y1 y2 u)
private def fgG2PPCert (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ := fin4R3 (fgG2PPCert_g0 s y1 y2 u) (fgG2PPCert_g1 s y1 y2 u) (fgG2PPCert_g2 s y1 y2 u) (fgG2PPCert_g3 s y1 y2 u)

private def fgR3BilinCert_e01 (s _y1 y2 u : ℝ) : ℝ :=
  -((2565 / 32 : ℝ) * s ^ 9 * y2 * u ^ 5) + (135 / 4 : ℝ) * s ^ 9 * y2 * u ^ 3 - (27 / 32 : ℝ) * s ^ 9 * y2 * u + (6075 / 8 : ℝ) * s ^ 7 * y2 ^ 3 * u ^ 5 - (7695 / 8 : ℝ) * s ^ 7 * y2 ^ 3 * u ^ 3 + (6075 / 8 : ℝ) * s ^ 7 * y2 * u ^ 7 - (25515 / 32 : ℝ) * s ^ 7 * y2 * u ^ 5 + (6345 / 16 : ℝ) * s ^ 7 * y2 * u ^ 3 + (405 / 32 : ℝ) * s ^ 7 * y2 * u + (22275 / 8 : ℝ) * s ^ 5 * y2 ^ 3 * u ^ 5 - (2511 / 8 : ℝ) * s ^ 5 * y2 ^ 3 * u ^ 3 + (22275 / 8 : ℝ) * s ^ 5 * y2 * u ^ 7 - (108891 / 32 : ℝ) * s ^ 5 * y2 * u ^ 5 + (8235 / 16 : ℝ) * s ^ 5 * y2 * u ^ 3 + (81 / 32 : ℝ) * s ^ 5 * y2 * u - (13203 / 8 : ℝ) * s ^ 3 * y2 ^ 3 * u ^ 5 - (729 / 8 : ℝ) * s ^ 3 * y2 ^ 3 * u ^ 3 - (13203 / 8 : ℝ) * s ^ 3 * y2 * u ^ 7 + (49383 / 32 : ℝ) * s ^ 3 * y2 * u ^ 5 + (675 / 16 : ℝ) * s ^ 3 * y2 * u ^ 3 - (297 / 32 : ℝ) * s ^ 3 * y2 * u + (1701 / 8 : ℝ) * s * y2 ^ 3 * u ^ 5 - (729 / 8 : ℝ) * s * y2 ^ 3 * u ^ 3 + (1701 / 8 : ℝ) * s * y2 * u ^ 7 - (2025 / 8 : ℝ) * s * y2 * u ^ 5 + (837 / 16 : ℝ) * s * y2 * u ^ 3 + (27 / 16 : ℝ) * s * y2 * u

private def fgR3BilinCert_r0 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgR3BilinCert_e01 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgR3BilinCert_e10 (s _y1 y2 u : ℝ) : ℝ :=
  -((2565 / 32 : ℝ) * s ^ 9 * y2 * u ^ 5) + (135 / 4 : ℝ) * s ^ 9 * y2 * u ^ 3 - (27 / 32 : ℝ) * s ^ 9 * y2 * u + (6075 / 8 : ℝ) * s ^ 7 * y2 ^ 3 * u ^ 5 + (405 / 8 : ℝ) * s ^ 7 * y2 ^ 3 * u ^ 3 + (6075 / 8 : ℝ) * s ^ 7 * y2 * u ^ 7 + (8505 / 32 : ℝ) * s ^ 7 * y2 * u ^ 5 - (7101 / 16 : ℝ) * s ^ 7 * y2 * u ^ 3 + (405 / 32 : ℝ) * s ^ 7 * y2 * u - (36045 / 8 : ℝ) * s ^ 5 * y2 ^ 3 * u ^ 5 + (8181 / 8 : ℝ) * s ^ 5 * y2 ^ 3 * u ^ 3 - (36045 / 8 : ℝ) * s ^ 5 * y2 * u ^ 7 + (115641 / 32 : ℝ) * s ^ 5 * y2 * u ^ 5 - (6507 / 16 : ℝ) * s ^ 5 * y2 * u ^ 3 + (81 / 32 : ℝ) * s ^ 5 * y2 * u + (17901 / 8 : ℝ) * s ^ 3 * y2 ^ 3 * u ^ 5 + (1539 / 8 : ℝ) * s ^ 3 * y2 ^ 3 * u ^ 3 + (17901 / 8 : ℝ) * s ^ 3 * y2 * u ^ 7 - (38205 / 32 : ℝ) * s ^ 3 * y2 * u ^ 5 - (1863 / 16 : ℝ) * s ^ 3 * y2 * u ^ 3 - (297 / 32 : ℝ) * s ^ 3 * y2 * u - (2187 / 8 : ℝ) * s * y2 ^ 3 * u ^ 5 - (1053 / 8 : ℝ) * s * y2 ^ 3 * u ^ 3 - (2187 / 8 : ℝ) * s * y2 * u ^ 7 + (81 / 4 : ℝ) * s * y2 * u ^ 5 + (1323 / 16 : ℝ) * s * y2 * u ^ 3 + (27 / 16 : ℝ) * s * y2 * u

private def fgR3BilinCert_e12 (s _y1 y2 u : ℝ) : ℝ :=
  -((2025 / 2 : ℝ) * s ^ 8 * y2 ^ 4 * u ^ 3) - (2025 / 2 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 5 + (3645 / 4 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 3 + (7695 / 32 : ℝ) * s ^ 8 * u ^ 7 - (7695 / 32 : ℝ) * s ^ 8 * u ^ 5 + (1377 / 32 : ℝ) * s ^ 8 * u ^ 3 - (81 / 32 : ℝ) * s ^ 8 * u + (18225 / 2 : ℝ) * s ^ 6 * y2 ^ 4 * u ^ 5 - (2835 / 2 : ℝ) * s ^ 6 * y2 ^ 4 * u ^ 3 + (18225 / 2 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 7 - (37935 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 5 + (3645 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3 - (21465 / 32 : ℝ) * s ^ 6 * u ^ 7 + (9747 / 32 : ℝ) * s ^ 6 * u ^ 5 + (2349 / 32 : ℝ) * s ^ 6 * u ^ 3 - (135 / 32 : ℝ) * s ^ 6 * u - (13365 / 2 : ℝ) * s ^ 4 * y2 ^ 4 * u ^ 5 - (567 / 2 : ℝ) * s ^ 4 * y2 ^ 4 * u ^ 3 - (13365 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 7 + (22761 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 + (1107 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 + (15687 / 32 : ℝ) * s ^ 4 * u ^ 7 - (513 / 32 : ℝ) * s ^ 4 * u ^ 5 - (3051 / 32 : ℝ) * s ^ 4 * u ^ 3 - (27 / 32 : ℝ) * s ^ 4 * u + (3159 / 2 : ℝ) * s ^ 2 * y2 ^ 4 * u ^ 5 + (243 / 2 : ℝ) * s ^ 2 * y2 ^ 4 * u ^ 3 + (3159 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 7 - (4941 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 - (729 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (4779 / 32 : ℝ) * s ^ 2 * u ^ 7 - (567 / 32 : ℝ) * s ^ 2 * u ^ 5 + (999 / 32 : ℝ) * s ^ 2 * u ^ 3 + (27 / 32 : ℝ) * s ^ 2 * u - (243 / 2 : ℝ) * y2 ^ 4 * u ^ 5 - (243 / 2 : ℝ) * y2 ^ 2 * u ^ 7 + (405 / 4 : ℝ) * y2 ^ 2 * u ^ 5 + (27 : ℝ) * y2 ^ 2 * u ^ 3 + (243 / 16 : ℝ) * u ^ 7 + (27 / 8 : ℝ) * u ^ 5 - (81 / 16 : ℝ) * u ^ 3

private def fgR3BilinCert_e13 (s _y1 y2 u : ℝ) : ℝ :=
  -((10125 / 8 : ℝ) * s ^ 8 * y2 ^ 3 * u ^ 4) + (2025 / 8 : ℝ) * s ^ 8 * y2 ^ 3 * u ^ 2 - (48195 / 32 : ℝ) * s ^ 8 * y2 * u ^ 6 + (6075 / 4 : ℝ) * s ^ 8 * y2 * u ^ 4 - (7533 / 32 : ℝ) * s ^ 8 * y2 * u ^ 2 + (18225 / 2 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 6 - (26325 / 8 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 4 + (2241 / 8 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2 + (18225 / 2 : ℝ) * s ^ 6 * y2 * u ^ 8 - (341955 / 32 : ℝ) * s ^ 6 * y2 * u ^ 6 + (45657 / 16 : ℝ) * s ^ 6 * y2 * u ^ 4 - (8559 / 32 : ℝ) * s ^ 6 * y2 * u ^ 2 - (13365 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 6 + (11745 / 8 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 + (1107 / 8 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 - (13365 / 2 : ℝ) * s ^ 4 * y2 * u ^ 8 + (222453 / 32 : ℝ) * s ^ 4 * y2 * u ^ 6 - (21681 / 16 : ℝ) * s ^ 4 * y2 * u ^ 4 + (2349 / 32 : ℝ) * s ^ 4 * y2 * u ^ 2 + (3159 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 6 - (2835 / 8 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 - (729 / 8 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 + (3159 / 2 : ℝ) * s ^ 2 * y2 * u ^ 8 - (49977 / 32 : ℝ) * s ^ 2 * y2 * u ^ 6 + (3483 / 16 : ℝ) * s ^ 2 * y2 * u ^ 4 - (189 / 32 : ℝ) * s ^ 2 * y2 * u ^ 2 - (243 / 2 : ℝ) * y2 ^ 3 * u ^ 6 + (81 / 2 : ℝ) * y2 ^ 3 * u ^ 4 + (27 / 2 : ℝ) * y2 ^ 3 * u ^ 2 - (243 / 2 : ℝ) * y2 * u ^ 8 + (2025 / 16 : ℝ) * y2 * u ^ 6 - (135 / 16 : ℝ) * y2 * u ^ 4 - (27 / 8 : ℝ) * y2 * u ^ 2

private def fgR3BilinCert_r1 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (fgR3BilinCert_e10 s y1 y2 u) (0 : ℝ) (fgR3BilinCert_e12 s y1 y2 u) (fgR3BilinCert_e13 s y1 y2 u)
private def fgR3BilinCert_e21 (s _y1 y2 u : ℝ) : ℝ :=
  (2025 / 2 : ℝ) * s ^ 8 * y2 ^ 4 * u ^ 3 + (2025 / 2 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 5 - (3645 / 4 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 3 + (7695 / 32 : ℝ) * s ^ 8 * u ^ 7 - (12555 / 32 : ℝ) * s ^ 8 * u ^ 5 + (4941 / 32 : ℝ) * s ^ 8 * u ^ 3 - (81 / 32 : ℝ) * s ^ 8 * u - (18225 / 2 : ℝ) * s ^ 6 * y2 ^ 4 * u ^ 5 + (2835 / 2 : ℝ) * s ^ 6 * y2 ^ 4 * u ^ 3 - (18225 / 2 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 7 + (37935 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 5 - (5589 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3 + (22275 / 32 : ℝ) * s ^ 6 * u ^ 7 - (29349 / 32 : ℝ) * s ^ 6 * u ^ 5 + (7209 / 32 : ℝ) * s ^ 6 * u ^ 3 - (135 / 32 : ℝ) * s ^ 6 * u + (13365 / 2 : ℝ) * s ^ 4 * y2 ^ 4 * u ^ 5 + (567 / 2 : ℝ) * s ^ 4 * y2 ^ 4 * u ^ 3 + (13365 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 7 - (22761 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 - (459 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 - (22221 / 32 : ℝ) * s ^ 4 * u ^ 7 + (24543 / 32 : ℝ) * s ^ 4 * u ^ 5 - (2295 / 32 : ℝ) * s ^ 4 * u ^ 3 - (27 / 32 : ℝ) * s ^ 4 * u - (3159 / 2 : ℝ) * s ^ 2 * y2 ^ 4 * u ^ 5 - (243 / 2 : ℝ) * s ^ 2 * y2 ^ 4 * u ^ 3 - (3159 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 7 + (4941 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 + (81 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 + (5913 / 32 : ℝ) * s ^ 2 * u ^ 7 - (6399 / 32 : ℝ) * s ^ 2 * u ^ 5 + (459 / 32 : ℝ) * s ^ 2 * u ^ 3 + (27 / 32 : ℝ) * s ^ 2 * u + (243 / 2 : ℝ) * y2 ^ 4 * u ^ 5 + (243 / 2 : ℝ) * y2 ^ 2 * u ^ 7 - (405 / 4 : ℝ) * y2 ^ 2 * u ^ 5 + (27 : ℝ) * y2 ^ 2 * u ^ 3 - (243 / 16 : ℝ) * u ^ 7 + (81 / 4 : ℝ) * u ^ 5 - (81 / 16 : ℝ) * u ^ 3

private def fgR3BilinCert_r2 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgR3BilinCert_e21 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgR3BilinCert_e31 (s _y1 y2 u : ℝ) : ℝ :=
  (6075 / 8 : ℝ) * s ^ 8 * y2 ^ 3 * u ^ 4 - (1215 / 8 : ℝ) * s ^ 8 * y2 ^ 3 * u ^ 2 + (16605 / 32 : ℝ) * s ^ 8 * y2 * u ^ 6 - (2025 / 4 : ℝ) * s ^ 8 * y2 * u ^ 4 + (2835 / 32 : ℝ) * s ^ 8 * y2 * u ^ 2 - (18225 / 2 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 6 + (40095 / 8 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 4 - (2727 / 8 : ℝ) * s ^ 6 * y2 ^ 3 * u ^ 2 - (18225 / 2 : ℝ) * s ^ 6 * y2 * u ^ 8 + (396225 / 32 : ℝ) * s ^ 6 * y2 * u ^ 6 - (70173 / 16 : ℝ) * s ^ 6 * y2 * u ^ 4 + (6129 / 32 : ℝ) * s ^ 6 * y2 * u ^ 2 + (13365 / 2 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 6 - (21627 / 8 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 4 + (27 / 8 : ℝ) * s ^ 4 * y2 ^ 3 * u ^ 2 + (13365 / 2 : ℝ) * s ^ 4 * y2 * u ^ 8 - (255447 / 32 : ℝ) * s ^ 4 * y2 * u ^ 6 + (33129 / 16 : ℝ) * s ^ 4 * y2 * u ^ 4 + (4941 / 32 : ℝ) * s ^ 4 * y2 * u ^ 2 - (3159 / 2 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 6 + (5913 / 8 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 4 - (81 / 8 : ℝ) * s ^ 2 * y2 ^ 3 * u ^ 2 - (3159 / 2 : ℝ) * s ^ 2 * y2 * u ^ 8 + (61155 / 32 : ℝ) * s ^ 2 * y2 * u ^ 6 - (8991 / 16 : ℝ) * s ^ 2 * y2 * u ^ 4 - (1917 / 32 : ℝ) * s ^ 2 * y2 * u ^ 2 + (243 / 2 : ℝ) * y2 ^ 3 * u ^ 6 - (81 : ℝ) * y2 ^ 3 * u ^ 4 + (27 / 2 : ℝ) * y2 ^ 3 * u ^ 2 + (243 / 2 : ℝ) * y2 * u ^ 8 - (2673 / 16 : ℝ) * y2 * u ^ 6 + (1215 / 16 : ℝ) * y2 * u ^ 4 - (27 / 8 : ℝ) * y2 * u ^ 2

private def fgR3BilinCert_r3 (s y1 y2 u : ℝ) : Fin 4 → ℝ := fin4R (0 : ℝ) (fgR3BilinCert_e31 s y1 y2 u) (0 : ℝ) (0 : ℝ)
private def fgR3BilinCert (s y1 y2 u : ℝ) : Fin 4 → Fin 4 → ℝ := fin4R2 (fgR3BilinCert_r0 s y1 y2 u) (fgR3BilinCert_r1 s y1 y2 u) (fgR3BilinCert_r2 s y1 y2 u) (fgR3BilinCert_r3 s y1 y2 u)

private lemma fgEPPFast_eq {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (γ δ : Fin 4) :
    (∑ μ : Fin 4, etaDiag γ * fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u γ μ *
      etaDiag μ * fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ * etaDiag δ) =
    fgEPPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u γ δ := by
  refine eq_of_sub_eq_mul_hsph
    (Q := fgEPPCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u γ δ)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases γ <;> fin_cases δ <;>
    (dsimp only [etaDiag, fgHFast, fgEPPFast, fgEPPFast_e00, fgEPPFast_e01, fgEPPFast_e02, fgEPPFast_e03, fgEPPFast_r0, fgEPPFast_e10, fgEPPFast_e11, fgEPPFast_e12, fgEPPFast_e13, fgEPPFast_r1, fgEPPFast_e20, fgEPPFast_e21, fgEPPFast_e22, fgEPPFast_e23, fgEPPFast_r2, fgEPPFast_e30, fgEPPFast_e31, fgEPPFast_e32, fgEPPFast_e33, fgEPPFast_r3, fgEPPCert, fgEPPCert_e00, fgEPPCert_e02, fgEPPCert_e03, fgEPPCert_r0, fgEPPCert_e11, fgEPPCert_r1, fgEPPCert_e20, fgEPPCert_e22, fgEPPCert_e23, fgEPPCert_r2, fgEPPCert_e30, fgEPPCert_e32, fgEPPCert_e33, fgEPPCert_r3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgDePPFast_eq_0 {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (δ σ : Fin 4) :
    (∑ μ : Fin 4, etaDiag 0 *
      (fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 μ σ *
        fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ +
       fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 μ *
        fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ σ) *
      etaDiag μ * etaDiag δ) =
    fgDePPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 δ σ := by
  refine eq_of_sub_eq_mul_hsph
    (Q := fgDePPCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 δ σ)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases δ <;> fin_cases σ <;>
    (dsimp only [etaDiag, fgHFast, fgD1Fast, fgD1Fast_s0_e10, fgD1Fast_s0_e11, fgD1Fast_s0_e12, fgD1Fast_s0_e13, fgD1Fast_s0_e20, fgD1Fast_s0_e21, fgD1Fast_s0_e22, fgD1Fast_s0_e23, fgD1Fast_s0, fgD1Fast_s1_e00, fgD1Fast_s1_e01, fgD1Fast_s1_e02, fgD1Fast_s1_e03, fgD1Fast_s1_e10, fgD1Fast_s1_e11, fgD1Fast_s1_e12, fgD1Fast_s1_e13, fgD1Fast_s1_e20, fgD1Fast_s1_e21, fgD1Fast_s1_e22, fgD1Fast_s1_e23, fgD1Fast_s1_e30, fgD1Fast_s1_e31, fgD1Fast_s1_e32, fgD1Fast_s1_e33, fgD1Fast_s1, fgD1Fast_s2_e00, fgD1Fast_s2_e01, fgD1Fast_s2_e02, fgD1Fast_s2_e03, fgD1Fast_s2_e10, fgD1Fast_s2_e11, fgD1Fast_s2_e12, fgD1Fast_s2_e13, fgD1Fast_s2_e20, fgD1Fast_s2_e21, fgD1Fast_s2_e22, fgD1Fast_s2_e23, fgD1Fast_s2_e30, fgD1Fast_s2_e31, fgD1Fast_s2_e32, fgD1Fast_s2_e33, fgD1Fast_s2, fgD1Fast_s3_e10, fgD1Fast_s3_e11, fgD1Fast_s3_e12, fgD1Fast_s3_e13, fgD1Fast_s3_e20, fgD1Fast_s3_e21, fgD1Fast_s3_e22, fgD1Fast_s3_e23, fgD1Fast_s3, fgDePPFast, fgDePPCert, fgDePPFast_e000, fgDePPFast_e001, fgDePPFast_e002, fgDePPFast_e003, fgDePPFast_r00, fgDePPFast_e010, fgDePPFast_e011, fgDePPFast_e012, fgDePPFast_e013, fgDePPFast_r01, fgDePPFast_e020, fgDePPFast_e021, fgDePPFast_e022, fgDePPFast_e023, fgDePPFast_r02, fgDePPFast_e030, fgDePPFast_e031, fgDePPFast_e032, fgDePPFast_e033, fgDePPFast_r03, fgDePPFast_g0, fgDePPCert_e000, fgDePPCert_e002, fgDePPCert_e003, fgDePPCert_r00, fgDePPCert_e011, fgDePPCert_r01, fgDePPCert_e020, fgDePPCert_e022, fgDePPCert_e023, fgDePPCert_r02, fgDePPCert_e030, fgDePPCert_e032, fgDePPCert_e033, fgDePPCert_r03, fgDePPCert_g0, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgDePPFast_eq_1 {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (δ σ : Fin 4) :
    (∑ μ : Fin 4, etaDiag 1 *
      (fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 μ σ *
        fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ +
       fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 μ *
        fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ σ) *
      etaDiag μ * etaDiag δ) =
    fgDePPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 δ σ := by
  refine eq_of_sub_eq_mul_hsph
    (Q := fgDePPCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 δ σ)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases δ <;> fin_cases σ <;>
    (dsimp only [etaDiag, fgHFast, fgD1Fast, fgD1Fast_s0_e10, fgD1Fast_s0_e11, fgD1Fast_s0_e12, fgD1Fast_s0_e13, fgD1Fast_s0_e20, fgD1Fast_s0_e21, fgD1Fast_s0_e22, fgD1Fast_s0_e23, fgD1Fast_s0, fgD1Fast_s1_e00, fgD1Fast_s1_e01, fgD1Fast_s1_e02, fgD1Fast_s1_e03, fgD1Fast_s1_e10, fgD1Fast_s1_e11, fgD1Fast_s1_e12, fgD1Fast_s1_e13, fgD1Fast_s1_e20, fgD1Fast_s1_e21, fgD1Fast_s1_e22, fgD1Fast_s1_e23, fgD1Fast_s1_e30, fgD1Fast_s1_e31, fgD1Fast_s1_e32, fgD1Fast_s1_e33, fgD1Fast_s1, fgD1Fast_s2_e00, fgD1Fast_s2_e01, fgD1Fast_s2_e02, fgD1Fast_s2_e03, fgD1Fast_s2_e10, fgD1Fast_s2_e11, fgD1Fast_s2_e12, fgD1Fast_s2_e13, fgD1Fast_s2_e20, fgD1Fast_s2_e21, fgD1Fast_s2_e22, fgD1Fast_s2_e23, fgD1Fast_s2_e30, fgD1Fast_s2_e31, fgD1Fast_s2_e32, fgD1Fast_s2_e33, fgD1Fast_s2, fgD1Fast_s3_e10, fgD1Fast_s3_e11, fgD1Fast_s3_e12, fgD1Fast_s3_e13, fgD1Fast_s3_e20, fgD1Fast_s3_e21, fgD1Fast_s3_e22, fgD1Fast_s3_e23, fgD1Fast_s3, fgDePPFast, fgDePPCert, fgDePPFast_e100, fgDePPFast_e101, fgDePPFast_e102, fgDePPFast_e103, fgDePPFast_r10, fgDePPFast_e110, fgDePPFast_e111, fgDePPFast_e112, fgDePPFast_e113, fgDePPFast_r11, fgDePPFast_e120, fgDePPFast_e121, fgDePPFast_e122, fgDePPFast_e123, fgDePPFast_r12, fgDePPFast_e130, fgDePPFast_e131, fgDePPFast_e132, fgDePPFast_e133, fgDePPFast_r13, fgDePPFast_g1, fgDePPCert_e101, fgDePPCert_r10, fgDePPCert_e110, fgDePPCert_e112, fgDePPCert_e113, fgDePPCert_r11, fgDePPCert_e121, fgDePPCert_r12, fgDePPCert_e131, fgDePPCert_r13, fgDePPCert_g1, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgDePPFast_eq_2 {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (δ σ : Fin 4) :
    (∑ μ : Fin 4, etaDiag 2 *
      (fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 μ σ *
        fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ +
       fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 μ *
        fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ σ) *
      etaDiag μ * etaDiag δ) =
    fgDePPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 δ σ := by
  refine eq_of_sub_eq_mul_hsph
    (Q := fgDePPCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 δ σ)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases δ <;> fin_cases σ <;>
    (dsimp only [etaDiag, fgHFast, fgD1Fast, fgD1Fast_s0_e10, fgD1Fast_s0_e11, fgD1Fast_s0_e12, fgD1Fast_s0_e13, fgD1Fast_s0_e20, fgD1Fast_s0_e21, fgD1Fast_s0_e22, fgD1Fast_s0_e23, fgD1Fast_s0, fgD1Fast_s1_e00, fgD1Fast_s1_e01, fgD1Fast_s1_e02, fgD1Fast_s1_e03, fgD1Fast_s1_e10, fgD1Fast_s1_e11, fgD1Fast_s1_e12, fgD1Fast_s1_e13, fgD1Fast_s1_e20, fgD1Fast_s1_e21, fgD1Fast_s1_e22, fgD1Fast_s1_e23, fgD1Fast_s1_e30, fgD1Fast_s1_e31, fgD1Fast_s1_e32, fgD1Fast_s1_e33, fgD1Fast_s1, fgD1Fast_s2_e00, fgD1Fast_s2_e01, fgD1Fast_s2_e02, fgD1Fast_s2_e03, fgD1Fast_s2_e10, fgD1Fast_s2_e11, fgD1Fast_s2_e12, fgD1Fast_s2_e13, fgD1Fast_s2_e20, fgD1Fast_s2_e21, fgD1Fast_s2_e22, fgD1Fast_s2_e23, fgD1Fast_s2_e30, fgD1Fast_s2_e31, fgD1Fast_s2_e32, fgD1Fast_s2_e33, fgD1Fast_s2, fgD1Fast_s3_e10, fgD1Fast_s3_e11, fgD1Fast_s3_e12, fgD1Fast_s3_e13, fgD1Fast_s3_e20, fgD1Fast_s3_e21, fgD1Fast_s3_e22, fgD1Fast_s3_e23, fgD1Fast_s3, fgDePPFast, fgDePPCert, fgDePPFast_e200, fgDePPFast_e201, fgDePPFast_e202, fgDePPFast_e203, fgDePPFast_r20, fgDePPFast_e210, fgDePPFast_e211, fgDePPFast_e212, fgDePPFast_e213, fgDePPFast_r21, fgDePPFast_e220, fgDePPFast_e221, fgDePPFast_e222, fgDePPFast_e223, fgDePPFast_r22, fgDePPFast_e230, fgDePPFast_e231, fgDePPFast_e232, fgDePPFast_e233, fgDePPFast_r23, fgDePPFast_g2, fgDePPCert_e200, fgDePPCert_e202, fgDePPCert_e203, fgDePPCert_r20, fgDePPCert_e211, fgDePPCert_r21, fgDePPCert_e220, fgDePPCert_e222, fgDePPCert_e223, fgDePPCert_r22, fgDePPCert_e230, fgDePPCert_e232, fgDePPCert_e233, fgDePPCert_r23, fgDePPCert_g2, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgDePPFast_eq_3 {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (δ σ : Fin 4) :
    (∑ μ : Fin 4, etaDiag 3 *
      (fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 μ σ *
        fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ +
       fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 μ *
        fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ σ) *
      etaDiag μ * etaDiag δ) =
    fgDePPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 δ σ := by
  refine eq_of_sub_eq_mul_hsph
    (Q := fgDePPCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 δ σ)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases δ <;> fin_cases σ <;>
    (dsimp only [etaDiag, fgHFast, fgD1Fast, fgD1Fast_s0_e10, fgD1Fast_s0_e11, fgD1Fast_s0_e12, fgD1Fast_s0_e13, fgD1Fast_s0_e20, fgD1Fast_s0_e21, fgD1Fast_s0_e22, fgD1Fast_s0_e23, fgD1Fast_s0, fgD1Fast_s1_e00, fgD1Fast_s1_e01, fgD1Fast_s1_e02, fgD1Fast_s1_e03, fgD1Fast_s1_e10, fgD1Fast_s1_e11, fgD1Fast_s1_e12, fgD1Fast_s1_e13, fgD1Fast_s1_e20, fgD1Fast_s1_e21, fgD1Fast_s1_e22, fgD1Fast_s1_e23, fgD1Fast_s1_e30, fgD1Fast_s1_e31, fgD1Fast_s1_e32, fgD1Fast_s1_e33, fgD1Fast_s1, fgD1Fast_s2_e00, fgD1Fast_s2_e01, fgD1Fast_s2_e02, fgD1Fast_s2_e03, fgD1Fast_s2_e10, fgD1Fast_s2_e11, fgD1Fast_s2_e12, fgD1Fast_s2_e13, fgD1Fast_s2_e20, fgD1Fast_s2_e21, fgD1Fast_s2_e22, fgD1Fast_s2_e23, fgD1Fast_s2_e30, fgD1Fast_s2_e31, fgD1Fast_s2_e32, fgD1Fast_s2_e33, fgD1Fast_s2, fgD1Fast_s3_e10, fgD1Fast_s3_e11, fgD1Fast_s3_e12, fgD1Fast_s3_e13, fgD1Fast_s3_e20, fgD1Fast_s3_e21, fgD1Fast_s3_e22, fgD1Fast_s3_e23, fgD1Fast_s3, fgDePPFast, fgDePPCert, fgDePPFast_e300, fgDePPFast_e301, fgDePPFast_e302, fgDePPFast_e303, fgDePPFast_r30, fgDePPFast_e310, fgDePPFast_e311, fgDePPFast_e312, fgDePPFast_e313, fgDePPFast_r31, fgDePPFast_e320, fgDePPFast_e321, fgDePPFast_e322, fgDePPFast_e323, fgDePPFast_r32, fgDePPFast_e330, fgDePPFast_e331, fgDePPFast_e332, fgDePPFast_e333, fgDePPFast_r33, fgDePPFast_g3, fgDePPCert_e300, fgDePPCert_e302, fgDePPCert_e303, fgDePPCert_r30, fgDePPCert_e311, fgDePPCert_r31, fgDePPCert_e320, fgDePPCert_e322, fgDePPCert_e323, fgDePPCert_r32, fgDePPCert_e330, fgDePPCert_e332, fgDePPCert_e333, fgDePPCert_r33, fgDePPCert_g3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgDePPFast_eq {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (γ δ σ : Fin 4) :
    (∑ μ : Fin 4, etaDiag γ *
      (fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u γ μ σ *
        fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ +
       fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u γ μ *
        fgD1Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u μ δ σ) *
      etaDiag μ * etaDiag δ) =
    fgDePPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u γ δ σ := by
  fin_cases γ
  · exact fgDePPFast_eq_0 hu φ δ σ
  · exact fgDePPFast_eq_1 hu φ δ σ
  · exact fgDePPFast_eq_2 hu φ δ σ
  · exact fgDePPFast_eq_3 hu φ δ σ

private lemma fgG2PPFast_eq_0 {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (a b : Fin 4) :
    (-∑ δ : Fin 4, etaDiag 0 * fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 δ *
      etaDiag δ * fgPreCFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ a b) =
    fgG2PPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 a b := by
  refine eq_of_sub_eq_mul_hsph
    (Q := fgG2PPCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 a b)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    (dsimp only [etaDiag, fgHFast, fgPreCFast, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s0, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s1, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s2, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22, fgPreCFast_s3, fgG2PPFast, fgG2PPCert, fgG2PPFast_e000, fgG2PPFast_e001, fgG2PPFast_e002, fgG2PPFast_e003, fgG2PPFast_r00, fgG2PPFast_e010, fgG2PPFast_e011, fgG2PPFast_e012, fgG2PPFast_e013, fgG2PPFast_r01, fgG2PPFast_e020, fgG2PPFast_e021, fgG2PPFast_e022, fgG2PPFast_e023, fgG2PPFast_r02, fgG2PPFast_e030, fgG2PPFast_e031, fgG2PPFast_e032, fgG2PPFast_e033, fgG2PPFast_r03, fgG2PPFast_g0, fgG2PPCert_e000, fgG2PPCert_e002, fgG2PPCert_e003, fgG2PPCert_r00, fgG2PPCert_e011, fgG2PPCert_r01, fgG2PPCert_e020, fgG2PPCert_e022, fgG2PPCert_e023, fgG2PPCert_r02, fgG2PPCert_e030, fgG2PPCert_e032, fgG2PPCert_e033, fgG2PPCert_r03, fgG2PPCert_g0, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgG2PPFast_eq_1 {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (a b : Fin 4) :
    (-∑ δ : Fin 4, etaDiag 1 * fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 δ *
      etaDiag δ * fgPreCFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ a b) =
    fgG2PPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 a b := by
  refine eq_of_sub_eq_mul_hsph
    (Q := fgG2PPCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 a b)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    (dsimp only [etaDiag, fgHFast, fgPreCFast, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s0, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s1, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s2, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22, fgPreCFast_s3, fgG2PPFast, fgG2PPCert, fgG2PPFast_e100, fgG2PPFast_e101, fgG2PPFast_e102, fgG2PPFast_e103, fgG2PPFast_r10, fgG2PPFast_e110, fgG2PPFast_e111, fgG2PPFast_e112, fgG2PPFast_e113, fgG2PPFast_r11, fgG2PPFast_e120, fgG2PPFast_e121, fgG2PPFast_e122, fgG2PPFast_e123, fgG2PPFast_r12, fgG2PPFast_e130, fgG2PPFast_e131, fgG2PPFast_e132, fgG2PPFast_e133, fgG2PPFast_r13, fgG2PPFast_g1, fgG2PPCert_e101, fgG2PPCert_r10, fgG2PPCert_e110, fgG2PPCert_e112, fgG2PPCert_e113, fgG2PPCert_r11, fgG2PPCert_e121, fgG2PPCert_r12, fgG2PPCert_e131, fgG2PPCert_r13, fgG2PPCert_g1, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgG2PPFast_eq_2 {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (a b : Fin 4) :
    (-∑ δ : Fin 4, etaDiag 2 * fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 δ *
      etaDiag δ * fgPreCFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ a b) =
    fgG2PPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 a b := by
  refine eq_of_sub_eq_mul_hsph
    (Q := fgG2PPCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 a b)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    (dsimp only [etaDiag, fgHFast, fgPreCFast, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s0, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s1, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s2, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22, fgPreCFast_s3, fgG2PPFast, fgG2PPCert, fgG2PPFast_e200, fgG2PPFast_e201, fgG2PPFast_e202, fgG2PPFast_e203, fgG2PPFast_r20, fgG2PPFast_e210, fgG2PPFast_e211, fgG2PPFast_e212, fgG2PPFast_e213, fgG2PPFast_r21, fgG2PPFast_e220, fgG2PPFast_e221, fgG2PPFast_e222, fgG2PPFast_e223, fgG2PPFast_r22, fgG2PPFast_e230, fgG2PPFast_e231, fgG2PPFast_e232, fgG2PPFast_e233, fgG2PPFast_r23, fgG2PPFast_g2, fgG2PPCert_e200, fgG2PPCert_e202, fgG2PPCert_e203, fgG2PPCert_r20, fgG2PPCert_e211, fgG2PPCert_r21, fgG2PPCert_e220, fgG2PPCert_e222, fgG2PPCert_e223, fgG2PPCert_r22, fgG2PPCert_e230, fgG2PPCert_e232, fgG2PPCert_e233, fgG2PPCert_r23, fgG2PPCert_g2, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgG2PPFast_eq_3 {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (a b : Fin 4) :
    (-∑ δ : Fin 4, etaDiag 3 * fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 δ *
      etaDiag δ * fgPreCFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ a b) =
    fgG2PPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 a b := by
  refine eq_of_sub_eq_mul_hsph
    (Q := fgG2PPCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 a b)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    (dsimp only [etaDiag, fgHFast, fgPreCFast, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s0, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s1, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s2, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22, fgPreCFast_s3, fgG2PPFast, fgG2PPCert, fgG2PPFast_e300, fgG2PPFast_e301, fgG2PPFast_e302, fgG2PPFast_e303, fgG2PPFast_r30, fgG2PPFast_e310, fgG2PPFast_e311, fgG2PPFast_e312, fgG2PPFast_e313, fgG2PPFast_r31, fgG2PPFast_e320, fgG2PPFast_e321, fgG2PPFast_e322, fgG2PPFast_e323, fgG2PPFast_r32, fgG2PPFast_e330, fgG2PPFast_e331, fgG2PPFast_e332, fgG2PPFast_e333, fgG2PPFast_r33, fgG2PPFast_g3, fgG2PPCert_e300, fgG2PPCert_e302, fgG2PPCert_e303, fgG2PPCert_r30, fgG2PPCert_e311, fgG2PPCert_r31, fgG2PPCert_e320, fgG2PPCert_e322, fgG2PPCert_e323, fgG2PPCert_r32, fgG2PPCert_e330, fgG2PPCert_e332, fgG2PPCert_e333, fgG2PPCert_r33, fgG2PPCert_g3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgG2PPFast_eq {s u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (ρ a b : Fin 4) :
    (-∑ δ : Fin 4, etaDiag ρ * fgHFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u ρ δ *
      etaDiag δ * fgPreCFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u δ a b) =
    fgG2PPFast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u ρ a b := by
  fin_cases ρ
  · exact fgG2PPFast_eq_0 hu φ a b
  · exact fgG2PPFast_eq_1 hu φ a b
  · exact fgG2PPFast_eq_2 hu φ a b
  · exact fgG2PPFast_eq_3 hu φ a b

private lemma cubicRicci_fg_row0 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (β : Fin 4) :
    cubicRicciWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 0 β =
      fgR3Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 β := by
  rw [cubicRicciWithin_cone_eq_jet]
  unfold cubRicJet
  dsimp only []
  simp only [jetHWithin_fg_unitRadius hs hu φ, jetD1Within_fg_unitRadius hs hu φ,
    preCJet_fg_unitRadius hs hu φ, dPreCJet_diff_fg_unitRadius hs hu φ,
    fgEPPFast_eq hu φ, fgDePPFast_eq hu φ, fgG2PPFast_eq hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgR3BilinCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 0 β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases β <;>
    (dsimp only [etaDiag, fgEPPFast, fgEPPFast_e00, fgEPPFast_e01, fgEPPFast_e02, fgEPPFast_e03, fgEPPFast_r0, fgEPPFast_e10, fgEPPFast_e11, fgEPPFast_e12, fgEPPFast_e13, fgEPPFast_r1, fgEPPFast_e20, fgEPPFast_e21, fgEPPFast_e22, fgEPPFast_e23, fgEPPFast_r2, fgEPPFast_e30, fgEPPFast_e31, fgEPPFast_e32, fgEPPFast_e33, fgEPPFast_r3, fgDePPFast, fgDePPFast_e000, fgDePPFast_e001, fgDePPFast_e002, fgDePPFast_e003, fgDePPFast_r00, fgDePPFast_e010, fgDePPFast_e011, fgDePPFast_e012, fgDePPFast_e013, fgDePPFast_r01, fgDePPFast_e020, fgDePPFast_e021, fgDePPFast_e022, fgDePPFast_e023, fgDePPFast_r02, fgDePPFast_e030, fgDePPFast_e031, fgDePPFast_e032, fgDePPFast_e033, fgDePPFast_r03, fgDePPFast_g0, fgDePPFast_e100, fgDePPFast_e101, fgDePPFast_e102, fgDePPFast_e103, fgDePPFast_r10, fgDePPFast_e110, fgDePPFast_e111, fgDePPFast_e112, fgDePPFast_e113, fgDePPFast_r11, fgDePPFast_e120, fgDePPFast_e121, fgDePPFast_e122, fgDePPFast_e123, fgDePPFast_r12, fgDePPFast_e130, fgDePPFast_e131, fgDePPFast_e132, fgDePPFast_e133, fgDePPFast_r13, fgDePPFast_g1, fgDePPFast_e200, fgDePPFast_e201, fgDePPFast_e202, fgDePPFast_e203, fgDePPFast_r20, fgDePPFast_e210, fgDePPFast_e211, fgDePPFast_e212, fgDePPFast_e213, fgDePPFast_r21, fgDePPFast_e220, fgDePPFast_e221, fgDePPFast_e222, fgDePPFast_e223, fgDePPFast_r22, fgDePPFast_e230, fgDePPFast_e231, fgDePPFast_e232, fgDePPFast_e233, fgDePPFast_r23, fgDePPFast_g2, fgDePPFast_e300, fgDePPFast_e301, fgDePPFast_e302, fgDePPFast_e303, fgDePPFast_r30, fgDePPFast_e310, fgDePPFast_e311, fgDePPFast_e312, fgDePPFast_e313, fgDePPFast_r31, fgDePPFast_e320, fgDePPFast_e321, fgDePPFast_e322, fgDePPFast_e323, fgDePPFast_r32, fgDePPFast_e330, fgDePPFast_e331, fgDePPFast_e332, fgDePPFast_e333, fgDePPFast_r33, fgDePPFast_g3, fgG2PPFast, fgG2PPFast_e000, fgG2PPFast_e001, fgG2PPFast_e002, fgG2PPFast_e003, fgG2PPFast_r00, fgG2PPFast_e010, fgG2PPFast_e011, fgG2PPFast_e012, fgG2PPFast_e013, fgG2PPFast_r01, fgG2PPFast_e020, fgG2PPFast_e021, fgG2PPFast_e022, fgG2PPFast_e023, fgG2PPFast_r02, fgG2PPFast_e030, fgG2PPFast_e031, fgG2PPFast_e032, fgG2PPFast_e033, fgG2PPFast_r03, fgG2PPFast_g0, fgG2PPFast_e100, fgG2PPFast_e101, fgG2PPFast_e102, fgG2PPFast_e103, fgG2PPFast_r10, fgG2PPFast_e110, fgG2PPFast_e111, fgG2PPFast_e112, fgG2PPFast_e113, fgG2PPFast_r11, fgG2PPFast_e120, fgG2PPFast_e121, fgG2PPFast_e122, fgG2PPFast_e123, fgG2PPFast_r12, fgG2PPFast_e130, fgG2PPFast_e131, fgG2PPFast_e132, fgG2PPFast_e133, fgG2PPFast_r13, fgG2PPFast_g1, fgG2PPFast_e200, fgG2PPFast_e201, fgG2PPFast_e202, fgG2PPFast_e203, fgG2PPFast_r20, fgG2PPFast_e210, fgG2PPFast_e211, fgG2PPFast_e212, fgG2PPFast_e213, fgG2PPFast_r21, fgG2PPFast_e220, fgG2PPFast_e221, fgG2PPFast_e222, fgG2PPFast_e223, fgG2PPFast_r22, fgG2PPFast_e230, fgG2PPFast_e231, fgG2PPFast_e232, fgG2PPFast_e233, fgG2PPFast_r23, fgG2PPFast_g2, fgG2PPFast_e300, fgG2PPFast_e301, fgG2PPFast_e302, fgG2PPFast_e303, fgG2PPFast_r30, fgG2PPFast_e310, fgG2PPFast_e311, fgG2PPFast_e312, fgG2PPFast_e313, fgG2PPFast_r31, fgG2PPFast_e320, fgG2PPFast_e321, fgG2PPFast_e322, fgG2PPFast_e323, fgG2PPFast_r32, fgG2PPFast_e330, fgG2PPFast_e331, fgG2PPFast_e332, fgG2PPFast_e333, fgG2PPFast_r33, fgG2PPFast_g3, fgPreCFast, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s0, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s1, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s2, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22, fgPreCFast_s3, fgDPreCDiffFast, fgDPreCDiffFast_s00, fgDPreCDiffFast_s01_e01, fgDPreCDiffFast_s01_e02, fgDPreCDiffFast_s01_e03, fgDPreCDiffFast_s01_e10, fgDPreCDiffFast_s01_e12, fgDPreCDiffFast_s01_e13, fgDPreCDiffFast_s01_e20, fgDPreCDiffFast_s01_e21, fgDPreCDiffFast_s01_e23, fgDPreCDiffFast_s01_e30, fgDPreCDiffFast_s01_e31, fgDPreCDiffFast_s01_e32, fgDPreCDiffFast_s01, fgDPreCDiffFast_s02_e01, fgDPreCDiffFast_s02_e02, fgDPreCDiffFast_s02_e03, fgDPreCDiffFast_s02_e10, fgDPreCDiffFast_s02_e12, fgDPreCDiffFast_s02_e13, fgDPreCDiffFast_s02_e20, fgDPreCDiffFast_s02_e21, fgDPreCDiffFast_s02_e23, fgDPreCDiffFast_s02_e30, fgDPreCDiffFast_s02_e31, fgDPreCDiffFast_s02_e32, fgDPreCDiffFast_s02, fgDPreCDiffFast_s03_e01, fgDPreCDiffFast_s03_e02, fgDPreCDiffFast_s03_e10, fgDPreCDiffFast_s03_e12, fgDPreCDiffFast_s03_e13, fgDPreCDiffFast_s03_e20, fgDPreCDiffFast_s03_e21, fgDPreCDiffFast_s03_e23, fgDPreCDiffFast_s03_e31, fgDPreCDiffFast_s03_e32, fgDPreCDiffFast_s03, fgDPreCDiffFast_s10_e01, fgDPreCDiffFast_s10_e02, fgDPreCDiffFast_s10_e03, fgDPreCDiffFast_s10_e10, fgDPreCDiffFast_s10_e12, fgDPreCDiffFast_s10_e13, fgDPreCDiffFast_s10_e20, fgDPreCDiffFast_s10_e21, fgDPreCDiffFast_s10_e23, fgDPreCDiffFast_s10_e30, fgDPreCDiffFast_s10_e31, fgDPreCDiffFast_s10_e32, fgDPreCDiffFast_s10, fgDPreCDiffFast_s11, fgDPreCDiffFast_s12_e01, fgDPreCDiffFast_s12_e02, fgDPreCDiffFast_s12_e03, fgDPreCDiffFast_s12_e10, fgDPreCDiffFast_s12_e13, fgDPreCDiffFast_s12_e20, fgDPreCDiffFast_s12_e23, fgDPreCDiffFast_s12_e30, fgDPreCDiffFast_s12_e31, fgDPreCDiffFast_s12_e32, fgDPreCDiffFast_s12, fgDPreCDiffFast_s13_e01, fgDPreCDiffFast_s13_e02, fgDPreCDiffFast_s13_e03, fgDPreCDiffFast_s13_e10, fgDPreCDiffFast_s13_e12, fgDPreCDiffFast_s13_e13, fgDPreCDiffFast_s13_e20, fgDPreCDiffFast_s13_e21, fgDPreCDiffFast_s13_e23, fgDPreCDiffFast_s13_e30, fgDPreCDiffFast_s13_e31, fgDPreCDiffFast_s13_e32, fgDPreCDiffFast_s13, fgDPreCDiffFast_s20_e01, fgDPreCDiffFast_s20_e02, fgDPreCDiffFast_s20_e03, fgDPreCDiffFast_s20_e10, fgDPreCDiffFast_s20_e12, fgDPreCDiffFast_s20_e13, fgDPreCDiffFast_s20_e20, fgDPreCDiffFast_s20_e21, fgDPreCDiffFast_s20_e23, fgDPreCDiffFast_s20_e30, fgDPreCDiffFast_s20_e31, fgDPreCDiffFast_s20_e32, fgDPreCDiffFast_s20, fgDPreCDiffFast_s21_e01, fgDPreCDiffFast_s21_e02, fgDPreCDiffFast_s21_e03, fgDPreCDiffFast_s21_e10, fgDPreCDiffFast_s21_e13, fgDPreCDiffFast_s21_e20, fgDPreCDiffFast_s21_e23, fgDPreCDiffFast_s21_e30, fgDPreCDiffFast_s21_e31, fgDPreCDiffFast_s21_e32, fgDPreCDiffFast_s21, fgDPreCDiffFast_s22, fgDPreCDiffFast_s23_e01, fgDPreCDiffFast_s23_e02, fgDPreCDiffFast_s23_e03, fgDPreCDiffFast_s23_e10, fgDPreCDiffFast_s23_e12, fgDPreCDiffFast_s23_e13, fgDPreCDiffFast_s23_e20, fgDPreCDiffFast_s23_e21, fgDPreCDiffFast_s23_e23, fgDPreCDiffFast_s23_e30, fgDPreCDiffFast_s23_e31, fgDPreCDiffFast_s23_e32, fgDPreCDiffFast_s23, fgDPreCDiffFast_s30_e01, fgDPreCDiffFast_s30_e02, fgDPreCDiffFast_s30_e10, fgDPreCDiffFast_s30_e12, fgDPreCDiffFast_s30_e13, fgDPreCDiffFast_s30_e20, fgDPreCDiffFast_s30_e21, fgDPreCDiffFast_s30_e23, fgDPreCDiffFast_s30_e31, fgDPreCDiffFast_s30_e32, fgDPreCDiffFast_s30, fgDPreCDiffFast_s31_e01, fgDPreCDiffFast_s31_e02, fgDPreCDiffFast_s31_e03, fgDPreCDiffFast_s31_e10, fgDPreCDiffFast_s31_e12, fgDPreCDiffFast_s31_e13, fgDPreCDiffFast_s31_e20, fgDPreCDiffFast_s31_e21, fgDPreCDiffFast_s31_e23, fgDPreCDiffFast_s31_e30, fgDPreCDiffFast_s31_e31, fgDPreCDiffFast_s31_e32, fgDPreCDiffFast_s31, fgDPreCDiffFast_s32_e01, fgDPreCDiffFast_s32_e02, fgDPreCDiffFast_s32_e03, fgDPreCDiffFast_s32_e10, fgDPreCDiffFast_s32_e12, fgDPreCDiffFast_s32_e13, fgDPreCDiffFast_s32_e20, fgDPreCDiffFast_s32_e21, fgDPreCDiffFast_s32_e23, fgDPreCDiffFast_s32_e30, fgDPreCDiffFast_s32_e31, fgDPreCDiffFast_s32_e32, fgDPreCDiffFast_s32, fgDPreCDiffFast_s33, fgR3Fast, fgR3Fast_s0_e1, fgR3Fast_s0_e2, fgR3Fast_s0, fgR3Fast_s1_e0, fgR3Fast_s1_e1, fgR3Fast_s1_e2, fgR3Fast_s1_e3, fgR3Fast_s1, fgR3Fast_s2_e0, fgR3Fast_s2_e1, fgR3Fast_s2_e2, fgR3Fast_s2_e3, fgR3Fast_s2, fgR3Fast_s3_e1, fgR3Fast_s3_e2, fgR3Fast_s3, fgR3BilinCert, fgR3BilinCert_e01, fgR3BilinCert_r0, fgR3BilinCert_e10, fgR3BilinCert_e12, fgR3BilinCert_e13, fgR3BilinCert_r1, fgR3BilinCert_e21, fgR3BilinCert_r2, fgR3BilinCert_e31, fgR3BilinCert_r3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma cubicRicci_fg_row1 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (β : Fin 4) :
    cubicRicciWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 1 β =
      fgR3Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 β := by
  rw [cubicRicciWithin_cone_eq_jet]
  unfold cubRicJet
  dsimp only []
  simp only [jetHWithin_fg_unitRadius hs hu φ, jetD1Within_fg_unitRadius hs hu φ,
    preCJet_fg_unitRadius hs hu φ, dPreCJet_diff_fg_unitRadius hs hu φ,
    fgEPPFast_eq hu φ, fgDePPFast_eq hu φ, fgG2PPFast_eq hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgR3BilinCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 1 β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases β <;>
    (dsimp only [etaDiag, fgEPPFast, fgEPPFast_e00, fgEPPFast_e01, fgEPPFast_e02, fgEPPFast_e03, fgEPPFast_r0, fgEPPFast_e10, fgEPPFast_e11, fgEPPFast_e12, fgEPPFast_e13, fgEPPFast_r1, fgEPPFast_e20, fgEPPFast_e21, fgEPPFast_e22, fgEPPFast_e23, fgEPPFast_r2, fgEPPFast_e30, fgEPPFast_e31, fgEPPFast_e32, fgEPPFast_e33, fgEPPFast_r3, fgDePPFast, fgDePPFast_e000, fgDePPFast_e001, fgDePPFast_e002, fgDePPFast_e003, fgDePPFast_r00, fgDePPFast_e010, fgDePPFast_e011, fgDePPFast_e012, fgDePPFast_e013, fgDePPFast_r01, fgDePPFast_e020, fgDePPFast_e021, fgDePPFast_e022, fgDePPFast_e023, fgDePPFast_r02, fgDePPFast_e030, fgDePPFast_e031, fgDePPFast_e032, fgDePPFast_e033, fgDePPFast_r03, fgDePPFast_g0, fgDePPFast_e100, fgDePPFast_e101, fgDePPFast_e102, fgDePPFast_e103, fgDePPFast_r10, fgDePPFast_e110, fgDePPFast_e111, fgDePPFast_e112, fgDePPFast_e113, fgDePPFast_r11, fgDePPFast_e120, fgDePPFast_e121, fgDePPFast_e122, fgDePPFast_e123, fgDePPFast_r12, fgDePPFast_e130, fgDePPFast_e131, fgDePPFast_e132, fgDePPFast_e133, fgDePPFast_r13, fgDePPFast_g1, fgDePPFast_e200, fgDePPFast_e201, fgDePPFast_e202, fgDePPFast_e203, fgDePPFast_r20, fgDePPFast_e210, fgDePPFast_e211, fgDePPFast_e212, fgDePPFast_e213, fgDePPFast_r21, fgDePPFast_e220, fgDePPFast_e221, fgDePPFast_e222, fgDePPFast_e223, fgDePPFast_r22, fgDePPFast_e230, fgDePPFast_e231, fgDePPFast_e232, fgDePPFast_e233, fgDePPFast_r23, fgDePPFast_g2, fgDePPFast_e300, fgDePPFast_e301, fgDePPFast_e302, fgDePPFast_e303, fgDePPFast_r30, fgDePPFast_e310, fgDePPFast_e311, fgDePPFast_e312, fgDePPFast_e313, fgDePPFast_r31, fgDePPFast_e320, fgDePPFast_e321, fgDePPFast_e322, fgDePPFast_e323, fgDePPFast_r32, fgDePPFast_e330, fgDePPFast_e331, fgDePPFast_e332, fgDePPFast_e333, fgDePPFast_r33, fgDePPFast_g3, fgG2PPFast, fgG2PPFast_e000, fgG2PPFast_e001, fgG2PPFast_e002, fgG2PPFast_e003, fgG2PPFast_r00, fgG2PPFast_e010, fgG2PPFast_e011, fgG2PPFast_e012, fgG2PPFast_e013, fgG2PPFast_r01, fgG2PPFast_e020, fgG2PPFast_e021, fgG2PPFast_e022, fgG2PPFast_e023, fgG2PPFast_r02, fgG2PPFast_e030, fgG2PPFast_e031, fgG2PPFast_e032, fgG2PPFast_e033, fgG2PPFast_r03, fgG2PPFast_g0, fgG2PPFast_e100, fgG2PPFast_e101, fgG2PPFast_e102, fgG2PPFast_e103, fgG2PPFast_r10, fgG2PPFast_e110, fgG2PPFast_e111, fgG2PPFast_e112, fgG2PPFast_e113, fgG2PPFast_r11, fgG2PPFast_e120, fgG2PPFast_e121, fgG2PPFast_e122, fgG2PPFast_e123, fgG2PPFast_r12, fgG2PPFast_e130, fgG2PPFast_e131, fgG2PPFast_e132, fgG2PPFast_e133, fgG2PPFast_r13, fgG2PPFast_g1, fgG2PPFast_e200, fgG2PPFast_e201, fgG2PPFast_e202, fgG2PPFast_e203, fgG2PPFast_r20, fgG2PPFast_e210, fgG2PPFast_e211, fgG2PPFast_e212, fgG2PPFast_e213, fgG2PPFast_r21, fgG2PPFast_e220, fgG2PPFast_e221, fgG2PPFast_e222, fgG2PPFast_e223, fgG2PPFast_r22, fgG2PPFast_e230, fgG2PPFast_e231, fgG2PPFast_e232, fgG2PPFast_e233, fgG2PPFast_r23, fgG2PPFast_g2, fgG2PPFast_e300, fgG2PPFast_e301, fgG2PPFast_e302, fgG2PPFast_e303, fgG2PPFast_r30, fgG2PPFast_e310, fgG2PPFast_e311, fgG2PPFast_e312, fgG2PPFast_e313, fgG2PPFast_r31, fgG2PPFast_e320, fgG2PPFast_e321, fgG2PPFast_e322, fgG2PPFast_e323, fgG2PPFast_r32, fgG2PPFast_e330, fgG2PPFast_e331, fgG2PPFast_e332, fgG2PPFast_e333, fgG2PPFast_r33, fgG2PPFast_g3, fgPreCFast, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s0, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s1, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s2, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22, fgPreCFast_s3, fgDPreCDiffFast, fgDPreCDiffFast_s00, fgDPreCDiffFast_s01_e01, fgDPreCDiffFast_s01_e02, fgDPreCDiffFast_s01_e03, fgDPreCDiffFast_s01_e10, fgDPreCDiffFast_s01_e12, fgDPreCDiffFast_s01_e13, fgDPreCDiffFast_s01_e20, fgDPreCDiffFast_s01_e21, fgDPreCDiffFast_s01_e23, fgDPreCDiffFast_s01_e30, fgDPreCDiffFast_s01_e31, fgDPreCDiffFast_s01_e32, fgDPreCDiffFast_s01, fgDPreCDiffFast_s02_e01, fgDPreCDiffFast_s02_e02, fgDPreCDiffFast_s02_e03, fgDPreCDiffFast_s02_e10, fgDPreCDiffFast_s02_e12, fgDPreCDiffFast_s02_e13, fgDPreCDiffFast_s02_e20, fgDPreCDiffFast_s02_e21, fgDPreCDiffFast_s02_e23, fgDPreCDiffFast_s02_e30, fgDPreCDiffFast_s02_e31, fgDPreCDiffFast_s02_e32, fgDPreCDiffFast_s02, fgDPreCDiffFast_s03_e01, fgDPreCDiffFast_s03_e02, fgDPreCDiffFast_s03_e10, fgDPreCDiffFast_s03_e12, fgDPreCDiffFast_s03_e13, fgDPreCDiffFast_s03_e20, fgDPreCDiffFast_s03_e21, fgDPreCDiffFast_s03_e23, fgDPreCDiffFast_s03_e31, fgDPreCDiffFast_s03_e32, fgDPreCDiffFast_s03, fgDPreCDiffFast_s10_e01, fgDPreCDiffFast_s10_e02, fgDPreCDiffFast_s10_e03, fgDPreCDiffFast_s10_e10, fgDPreCDiffFast_s10_e12, fgDPreCDiffFast_s10_e13, fgDPreCDiffFast_s10_e20, fgDPreCDiffFast_s10_e21, fgDPreCDiffFast_s10_e23, fgDPreCDiffFast_s10_e30, fgDPreCDiffFast_s10_e31, fgDPreCDiffFast_s10_e32, fgDPreCDiffFast_s10, fgDPreCDiffFast_s11, fgDPreCDiffFast_s12_e01, fgDPreCDiffFast_s12_e02, fgDPreCDiffFast_s12_e03, fgDPreCDiffFast_s12_e10, fgDPreCDiffFast_s12_e13, fgDPreCDiffFast_s12_e20, fgDPreCDiffFast_s12_e23, fgDPreCDiffFast_s12_e30, fgDPreCDiffFast_s12_e31, fgDPreCDiffFast_s12_e32, fgDPreCDiffFast_s12, fgDPreCDiffFast_s13_e01, fgDPreCDiffFast_s13_e02, fgDPreCDiffFast_s13_e03, fgDPreCDiffFast_s13_e10, fgDPreCDiffFast_s13_e12, fgDPreCDiffFast_s13_e13, fgDPreCDiffFast_s13_e20, fgDPreCDiffFast_s13_e21, fgDPreCDiffFast_s13_e23, fgDPreCDiffFast_s13_e30, fgDPreCDiffFast_s13_e31, fgDPreCDiffFast_s13_e32, fgDPreCDiffFast_s13, fgDPreCDiffFast_s20_e01, fgDPreCDiffFast_s20_e02, fgDPreCDiffFast_s20_e03, fgDPreCDiffFast_s20_e10, fgDPreCDiffFast_s20_e12, fgDPreCDiffFast_s20_e13, fgDPreCDiffFast_s20_e20, fgDPreCDiffFast_s20_e21, fgDPreCDiffFast_s20_e23, fgDPreCDiffFast_s20_e30, fgDPreCDiffFast_s20_e31, fgDPreCDiffFast_s20_e32, fgDPreCDiffFast_s20, fgDPreCDiffFast_s21_e01, fgDPreCDiffFast_s21_e02, fgDPreCDiffFast_s21_e03, fgDPreCDiffFast_s21_e10, fgDPreCDiffFast_s21_e13, fgDPreCDiffFast_s21_e20, fgDPreCDiffFast_s21_e23, fgDPreCDiffFast_s21_e30, fgDPreCDiffFast_s21_e31, fgDPreCDiffFast_s21_e32, fgDPreCDiffFast_s21, fgDPreCDiffFast_s22, fgDPreCDiffFast_s23_e01, fgDPreCDiffFast_s23_e02, fgDPreCDiffFast_s23_e03, fgDPreCDiffFast_s23_e10, fgDPreCDiffFast_s23_e12, fgDPreCDiffFast_s23_e13, fgDPreCDiffFast_s23_e20, fgDPreCDiffFast_s23_e21, fgDPreCDiffFast_s23_e23, fgDPreCDiffFast_s23_e30, fgDPreCDiffFast_s23_e31, fgDPreCDiffFast_s23_e32, fgDPreCDiffFast_s23, fgDPreCDiffFast_s30_e01, fgDPreCDiffFast_s30_e02, fgDPreCDiffFast_s30_e10, fgDPreCDiffFast_s30_e12, fgDPreCDiffFast_s30_e13, fgDPreCDiffFast_s30_e20, fgDPreCDiffFast_s30_e21, fgDPreCDiffFast_s30_e23, fgDPreCDiffFast_s30_e31, fgDPreCDiffFast_s30_e32, fgDPreCDiffFast_s30, fgDPreCDiffFast_s31_e01, fgDPreCDiffFast_s31_e02, fgDPreCDiffFast_s31_e03, fgDPreCDiffFast_s31_e10, fgDPreCDiffFast_s31_e12, fgDPreCDiffFast_s31_e13, fgDPreCDiffFast_s31_e20, fgDPreCDiffFast_s31_e21, fgDPreCDiffFast_s31_e23, fgDPreCDiffFast_s31_e30, fgDPreCDiffFast_s31_e31, fgDPreCDiffFast_s31_e32, fgDPreCDiffFast_s31, fgDPreCDiffFast_s32_e01, fgDPreCDiffFast_s32_e02, fgDPreCDiffFast_s32_e03, fgDPreCDiffFast_s32_e10, fgDPreCDiffFast_s32_e12, fgDPreCDiffFast_s32_e13, fgDPreCDiffFast_s32_e20, fgDPreCDiffFast_s32_e21, fgDPreCDiffFast_s32_e23, fgDPreCDiffFast_s32_e30, fgDPreCDiffFast_s32_e31, fgDPreCDiffFast_s32_e32, fgDPreCDiffFast_s32, fgDPreCDiffFast_s33, fgR3Fast, fgR3Fast_s0_e1, fgR3Fast_s0_e2, fgR3Fast_s0, fgR3Fast_s1_e0, fgR3Fast_s1_e1, fgR3Fast_s1_e2, fgR3Fast_s1_e3, fgR3Fast_s1, fgR3Fast_s2_e0, fgR3Fast_s2_e1, fgR3Fast_s2_e2, fgR3Fast_s2_e3, fgR3Fast_s2, fgR3Fast_s3_e1, fgR3Fast_s3_e2, fgR3Fast_s3, fgR3BilinCert, fgR3BilinCert_e01, fgR3BilinCert_r0, fgR3BilinCert_e10, fgR3BilinCert_e12, fgR3BilinCert_e13, fgR3BilinCert_r1, fgR3BilinCert_e21, fgR3BilinCert_r2, fgR3BilinCert_e31, fgR3BilinCert_r3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma cubicRicci_fg_row2 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (β : Fin 4) :
    cubicRicciWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 2 β =
      fgR3Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 β := by
  rw [cubicRicciWithin_cone_eq_jet]
  unfold cubRicJet
  dsimp only []
  simp only [jetHWithin_fg_unitRadius hs hu φ, jetD1Within_fg_unitRadius hs hu φ,
    preCJet_fg_unitRadius hs hu φ, dPreCJet_diff_fg_unitRadius hs hu φ,
    fgEPPFast_eq hu φ, fgDePPFast_eq hu φ, fgG2PPFast_eq hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgR3BilinCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 2 β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases β <;>
    (dsimp only [etaDiag, fgEPPFast, fgEPPFast_e00, fgEPPFast_e01, fgEPPFast_e02, fgEPPFast_e03, fgEPPFast_r0, fgEPPFast_e10, fgEPPFast_e11, fgEPPFast_e12, fgEPPFast_e13, fgEPPFast_r1, fgEPPFast_e20, fgEPPFast_e21, fgEPPFast_e22, fgEPPFast_e23, fgEPPFast_r2, fgEPPFast_e30, fgEPPFast_e31, fgEPPFast_e32, fgEPPFast_e33, fgEPPFast_r3, fgDePPFast, fgDePPFast_e000, fgDePPFast_e001, fgDePPFast_e002, fgDePPFast_e003, fgDePPFast_r00, fgDePPFast_e010, fgDePPFast_e011, fgDePPFast_e012, fgDePPFast_e013, fgDePPFast_r01, fgDePPFast_e020, fgDePPFast_e021, fgDePPFast_e022, fgDePPFast_e023, fgDePPFast_r02, fgDePPFast_e030, fgDePPFast_e031, fgDePPFast_e032, fgDePPFast_e033, fgDePPFast_r03, fgDePPFast_g0, fgDePPFast_e100, fgDePPFast_e101, fgDePPFast_e102, fgDePPFast_e103, fgDePPFast_r10, fgDePPFast_e110, fgDePPFast_e111, fgDePPFast_e112, fgDePPFast_e113, fgDePPFast_r11, fgDePPFast_e120, fgDePPFast_e121, fgDePPFast_e122, fgDePPFast_e123, fgDePPFast_r12, fgDePPFast_e130, fgDePPFast_e131, fgDePPFast_e132, fgDePPFast_e133, fgDePPFast_r13, fgDePPFast_g1, fgDePPFast_e200, fgDePPFast_e201, fgDePPFast_e202, fgDePPFast_e203, fgDePPFast_r20, fgDePPFast_e210, fgDePPFast_e211, fgDePPFast_e212, fgDePPFast_e213, fgDePPFast_r21, fgDePPFast_e220, fgDePPFast_e221, fgDePPFast_e222, fgDePPFast_e223, fgDePPFast_r22, fgDePPFast_e230, fgDePPFast_e231, fgDePPFast_e232, fgDePPFast_e233, fgDePPFast_r23, fgDePPFast_g2, fgDePPFast_e300, fgDePPFast_e301, fgDePPFast_e302, fgDePPFast_e303, fgDePPFast_r30, fgDePPFast_e310, fgDePPFast_e311, fgDePPFast_e312, fgDePPFast_e313, fgDePPFast_r31, fgDePPFast_e320, fgDePPFast_e321, fgDePPFast_e322, fgDePPFast_e323, fgDePPFast_r32, fgDePPFast_e330, fgDePPFast_e331, fgDePPFast_e332, fgDePPFast_e333, fgDePPFast_r33, fgDePPFast_g3, fgG2PPFast, fgG2PPFast_e000, fgG2PPFast_e001, fgG2PPFast_e002, fgG2PPFast_e003, fgG2PPFast_r00, fgG2PPFast_e010, fgG2PPFast_e011, fgG2PPFast_e012, fgG2PPFast_e013, fgG2PPFast_r01, fgG2PPFast_e020, fgG2PPFast_e021, fgG2PPFast_e022, fgG2PPFast_e023, fgG2PPFast_r02, fgG2PPFast_e030, fgG2PPFast_e031, fgG2PPFast_e032, fgG2PPFast_e033, fgG2PPFast_r03, fgG2PPFast_g0, fgG2PPFast_e100, fgG2PPFast_e101, fgG2PPFast_e102, fgG2PPFast_e103, fgG2PPFast_r10, fgG2PPFast_e110, fgG2PPFast_e111, fgG2PPFast_e112, fgG2PPFast_e113, fgG2PPFast_r11, fgG2PPFast_e120, fgG2PPFast_e121, fgG2PPFast_e122, fgG2PPFast_e123, fgG2PPFast_r12, fgG2PPFast_e130, fgG2PPFast_e131, fgG2PPFast_e132, fgG2PPFast_e133, fgG2PPFast_r13, fgG2PPFast_g1, fgG2PPFast_e200, fgG2PPFast_e201, fgG2PPFast_e202, fgG2PPFast_e203, fgG2PPFast_r20, fgG2PPFast_e210, fgG2PPFast_e211, fgG2PPFast_e212, fgG2PPFast_e213, fgG2PPFast_r21, fgG2PPFast_e220, fgG2PPFast_e221, fgG2PPFast_e222, fgG2PPFast_e223, fgG2PPFast_r22, fgG2PPFast_e230, fgG2PPFast_e231, fgG2PPFast_e232, fgG2PPFast_e233, fgG2PPFast_r23, fgG2PPFast_g2, fgG2PPFast_e300, fgG2PPFast_e301, fgG2PPFast_e302, fgG2PPFast_e303, fgG2PPFast_r30, fgG2PPFast_e310, fgG2PPFast_e311, fgG2PPFast_e312, fgG2PPFast_e313, fgG2PPFast_r31, fgG2PPFast_e320, fgG2PPFast_e321, fgG2PPFast_e322, fgG2PPFast_e323, fgG2PPFast_r32, fgG2PPFast_e330, fgG2PPFast_e331, fgG2PPFast_e332, fgG2PPFast_e333, fgG2PPFast_r33, fgG2PPFast_g3, fgPreCFast, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s0, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s1, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s2, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22, fgPreCFast_s3, fgDPreCDiffFast, fgDPreCDiffFast_s00, fgDPreCDiffFast_s01_e01, fgDPreCDiffFast_s01_e02, fgDPreCDiffFast_s01_e03, fgDPreCDiffFast_s01_e10, fgDPreCDiffFast_s01_e12, fgDPreCDiffFast_s01_e13, fgDPreCDiffFast_s01_e20, fgDPreCDiffFast_s01_e21, fgDPreCDiffFast_s01_e23, fgDPreCDiffFast_s01_e30, fgDPreCDiffFast_s01_e31, fgDPreCDiffFast_s01_e32, fgDPreCDiffFast_s01, fgDPreCDiffFast_s02_e01, fgDPreCDiffFast_s02_e02, fgDPreCDiffFast_s02_e03, fgDPreCDiffFast_s02_e10, fgDPreCDiffFast_s02_e12, fgDPreCDiffFast_s02_e13, fgDPreCDiffFast_s02_e20, fgDPreCDiffFast_s02_e21, fgDPreCDiffFast_s02_e23, fgDPreCDiffFast_s02_e30, fgDPreCDiffFast_s02_e31, fgDPreCDiffFast_s02_e32, fgDPreCDiffFast_s02, fgDPreCDiffFast_s03_e01, fgDPreCDiffFast_s03_e02, fgDPreCDiffFast_s03_e10, fgDPreCDiffFast_s03_e12, fgDPreCDiffFast_s03_e13, fgDPreCDiffFast_s03_e20, fgDPreCDiffFast_s03_e21, fgDPreCDiffFast_s03_e23, fgDPreCDiffFast_s03_e31, fgDPreCDiffFast_s03_e32, fgDPreCDiffFast_s03, fgDPreCDiffFast_s10_e01, fgDPreCDiffFast_s10_e02, fgDPreCDiffFast_s10_e03, fgDPreCDiffFast_s10_e10, fgDPreCDiffFast_s10_e12, fgDPreCDiffFast_s10_e13, fgDPreCDiffFast_s10_e20, fgDPreCDiffFast_s10_e21, fgDPreCDiffFast_s10_e23, fgDPreCDiffFast_s10_e30, fgDPreCDiffFast_s10_e31, fgDPreCDiffFast_s10_e32, fgDPreCDiffFast_s10, fgDPreCDiffFast_s11, fgDPreCDiffFast_s12_e01, fgDPreCDiffFast_s12_e02, fgDPreCDiffFast_s12_e03, fgDPreCDiffFast_s12_e10, fgDPreCDiffFast_s12_e13, fgDPreCDiffFast_s12_e20, fgDPreCDiffFast_s12_e23, fgDPreCDiffFast_s12_e30, fgDPreCDiffFast_s12_e31, fgDPreCDiffFast_s12_e32, fgDPreCDiffFast_s12, fgDPreCDiffFast_s13_e01, fgDPreCDiffFast_s13_e02, fgDPreCDiffFast_s13_e03, fgDPreCDiffFast_s13_e10, fgDPreCDiffFast_s13_e12, fgDPreCDiffFast_s13_e13, fgDPreCDiffFast_s13_e20, fgDPreCDiffFast_s13_e21, fgDPreCDiffFast_s13_e23, fgDPreCDiffFast_s13_e30, fgDPreCDiffFast_s13_e31, fgDPreCDiffFast_s13_e32, fgDPreCDiffFast_s13, fgDPreCDiffFast_s20_e01, fgDPreCDiffFast_s20_e02, fgDPreCDiffFast_s20_e03, fgDPreCDiffFast_s20_e10, fgDPreCDiffFast_s20_e12, fgDPreCDiffFast_s20_e13, fgDPreCDiffFast_s20_e20, fgDPreCDiffFast_s20_e21, fgDPreCDiffFast_s20_e23, fgDPreCDiffFast_s20_e30, fgDPreCDiffFast_s20_e31, fgDPreCDiffFast_s20_e32, fgDPreCDiffFast_s20, fgDPreCDiffFast_s21_e01, fgDPreCDiffFast_s21_e02, fgDPreCDiffFast_s21_e03, fgDPreCDiffFast_s21_e10, fgDPreCDiffFast_s21_e13, fgDPreCDiffFast_s21_e20, fgDPreCDiffFast_s21_e23, fgDPreCDiffFast_s21_e30, fgDPreCDiffFast_s21_e31, fgDPreCDiffFast_s21_e32, fgDPreCDiffFast_s21, fgDPreCDiffFast_s22, fgDPreCDiffFast_s23_e01, fgDPreCDiffFast_s23_e02, fgDPreCDiffFast_s23_e03, fgDPreCDiffFast_s23_e10, fgDPreCDiffFast_s23_e12, fgDPreCDiffFast_s23_e13, fgDPreCDiffFast_s23_e20, fgDPreCDiffFast_s23_e21, fgDPreCDiffFast_s23_e23, fgDPreCDiffFast_s23_e30, fgDPreCDiffFast_s23_e31, fgDPreCDiffFast_s23_e32, fgDPreCDiffFast_s23, fgDPreCDiffFast_s30_e01, fgDPreCDiffFast_s30_e02, fgDPreCDiffFast_s30_e10, fgDPreCDiffFast_s30_e12, fgDPreCDiffFast_s30_e13, fgDPreCDiffFast_s30_e20, fgDPreCDiffFast_s30_e21, fgDPreCDiffFast_s30_e23, fgDPreCDiffFast_s30_e31, fgDPreCDiffFast_s30_e32, fgDPreCDiffFast_s30, fgDPreCDiffFast_s31_e01, fgDPreCDiffFast_s31_e02, fgDPreCDiffFast_s31_e03, fgDPreCDiffFast_s31_e10, fgDPreCDiffFast_s31_e12, fgDPreCDiffFast_s31_e13, fgDPreCDiffFast_s31_e20, fgDPreCDiffFast_s31_e21, fgDPreCDiffFast_s31_e23, fgDPreCDiffFast_s31_e30, fgDPreCDiffFast_s31_e31, fgDPreCDiffFast_s31_e32, fgDPreCDiffFast_s31, fgDPreCDiffFast_s32_e01, fgDPreCDiffFast_s32_e02, fgDPreCDiffFast_s32_e03, fgDPreCDiffFast_s32_e10, fgDPreCDiffFast_s32_e12, fgDPreCDiffFast_s32_e13, fgDPreCDiffFast_s32_e20, fgDPreCDiffFast_s32_e21, fgDPreCDiffFast_s32_e23, fgDPreCDiffFast_s32_e30, fgDPreCDiffFast_s32_e31, fgDPreCDiffFast_s32_e32, fgDPreCDiffFast_s32, fgDPreCDiffFast_s33, fgR3Fast, fgR3Fast_s0_e1, fgR3Fast_s0_e2, fgR3Fast_s0, fgR3Fast_s1_e0, fgR3Fast_s1_e1, fgR3Fast_s1_e2, fgR3Fast_s1_e3, fgR3Fast_s1, fgR3Fast_s2_e0, fgR3Fast_s2_e1, fgR3Fast_s2_e2, fgR3Fast_s2_e3, fgR3Fast_s2, fgR3Fast_s3_e1, fgR3Fast_s3_e2, fgR3Fast_s3, fgR3BilinCert, fgR3BilinCert_e01, fgR3BilinCert_r0, fgR3BilinCert_e10, fgR3BilinCert_e12, fgR3BilinCert_e13, fgR3BilinCert_r1, fgR3BilinCert_e21, fgR3BilinCert_r2, fgR3BilinCert_e31, fgR3BilinCert_r3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma cubicRicci_fg_row3 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (β : Fin 4) :
    cubicRicciWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) 3 β =
      fgR3Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 β := by
  rw [cubicRicciWithin_cone_eq_jet]
  unfold cubRicJet
  dsimp only []
  simp only [jetHWithin_fg_unitRadius hs hu φ, jetD1Within_fg_unitRadius hs hu φ,
    preCJet_fg_unitRadius hs hu φ, dPreCJet_diff_fg_unitRadius hs hu φ,
    fgEPPFast_eq hu φ, fgDePPFast_eq hu φ, fgG2PPFast_eq hu φ]
  refine eq_of_sub_eq_mul_hsph
    (Q := fgR3BilinCert s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u 3 β)
    (sphere_rel_unitRadiusEmbed s hu φ) ?_
  simp only [Fin.sum_univ_four]
  fin_cases β <;>
    (dsimp only [etaDiag, fgEPPFast, fgEPPFast_e00, fgEPPFast_e01, fgEPPFast_e02, fgEPPFast_e03, fgEPPFast_r0, fgEPPFast_e10, fgEPPFast_e11, fgEPPFast_e12, fgEPPFast_e13, fgEPPFast_r1, fgEPPFast_e20, fgEPPFast_e21, fgEPPFast_e22, fgEPPFast_e23, fgEPPFast_r2, fgEPPFast_e30, fgEPPFast_e31, fgEPPFast_e32, fgEPPFast_e33, fgEPPFast_r3, fgDePPFast, fgDePPFast_e000, fgDePPFast_e001, fgDePPFast_e002, fgDePPFast_e003, fgDePPFast_r00, fgDePPFast_e010, fgDePPFast_e011, fgDePPFast_e012, fgDePPFast_e013, fgDePPFast_r01, fgDePPFast_e020, fgDePPFast_e021, fgDePPFast_e022, fgDePPFast_e023, fgDePPFast_r02, fgDePPFast_e030, fgDePPFast_e031, fgDePPFast_e032, fgDePPFast_e033, fgDePPFast_r03, fgDePPFast_g0, fgDePPFast_e100, fgDePPFast_e101, fgDePPFast_e102, fgDePPFast_e103, fgDePPFast_r10, fgDePPFast_e110, fgDePPFast_e111, fgDePPFast_e112, fgDePPFast_e113, fgDePPFast_r11, fgDePPFast_e120, fgDePPFast_e121, fgDePPFast_e122, fgDePPFast_e123, fgDePPFast_r12, fgDePPFast_e130, fgDePPFast_e131, fgDePPFast_e132, fgDePPFast_e133, fgDePPFast_r13, fgDePPFast_g1, fgDePPFast_e200, fgDePPFast_e201, fgDePPFast_e202, fgDePPFast_e203, fgDePPFast_r20, fgDePPFast_e210, fgDePPFast_e211, fgDePPFast_e212, fgDePPFast_e213, fgDePPFast_r21, fgDePPFast_e220, fgDePPFast_e221, fgDePPFast_e222, fgDePPFast_e223, fgDePPFast_r22, fgDePPFast_e230, fgDePPFast_e231, fgDePPFast_e232, fgDePPFast_e233, fgDePPFast_r23, fgDePPFast_g2, fgDePPFast_e300, fgDePPFast_e301, fgDePPFast_e302, fgDePPFast_e303, fgDePPFast_r30, fgDePPFast_e310, fgDePPFast_e311, fgDePPFast_e312, fgDePPFast_e313, fgDePPFast_r31, fgDePPFast_e320, fgDePPFast_e321, fgDePPFast_e322, fgDePPFast_e323, fgDePPFast_r32, fgDePPFast_e330, fgDePPFast_e331, fgDePPFast_e332, fgDePPFast_e333, fgDePPFast_r33, fgDePPFast_g3, fgG2PPFast, fgG2PPFast_e000, fgG2PPFast_e001, fgG2PPFast_e002, fgG2PPFast_e003, fgG2PPFast_r00, fgG2PPFast_e010, fgG2PPFast_e011, fgG2PPFast_e012, fgG2PPFast_e013, fgG2PPFast_r01, fgG2PPFast_e020, fgG2PPFast_e021, fgG2PPFast_e022, fgG2PPFast_e023, fgG2PPFast_r02, fgG2PPFast_e030, fgG2PPFast_e031, fgG2PPFast_e032, fgG2PPFast_e033, fgG2PPFast_r03, fgG2PPFast_g0, fgG2PPFast_e100, fgG2PPFast_e101, fgG2PPFast_e102, fgG2PPFast_e103, fgG2PPFast_r10, fgG2PPFast_e110, fgG2PPFast_e111, fgG2PPFast_e112, fgG2PPFast_e113, fgG2PPFast_r11, fgG2PPFast_e120, fgG2PPFast_e121, fgG2PPFast_e122, fgG2PPFast_e123, fgG2PPFast_r12, fgG2PPFast_e130, fgG2PPFast_e131, fgG2PPFast_e132, fgG2PPFast_e133, fgG2PPFast_r13, fgG2PPFast_g1, fgG2PPFast_e200, fgG2PPFast_e201, fgG2PPFast_e202, fgG2PPFast_e203, fgG2PPFast_r20, fgG2PPFast_e210, fgG2PPFast_e211, fgG2PPFast_e212, fgG2PPFast_e213, fgG2PPFast_r21, fgG2PPFast_e220, fgG2PPFast_e221, fgG2PPFast_e222, fgG2PPFast_e223, fgG2PPFast_r22, fgG2PPFast_e230, fgG2PPFast_e231, fgG2PPFast_e232, fgG2PPFast_e233, fgG2PPFast_r23, fgG2PPFast_g2, fgG2PPFast_e300, fgG2PPFast_e301, fgG2PPFast_e302, fgG2PPFast_e303, fgG2PPFast_r30, fgG2PPFast_e310, fgG2PPFast_e311, fgG2PPFast_e312, fgG2PPFast_e313, fgG2PPFast_r31, fgG2PPFast_e320, fgG2PPFast_e321, fgG2PPFast_e322, fgG2PPFast_e323, fgG2PPFast_r32, fgG2PPFast_e330, fgG2PPFast_e331, fgG2PPFast_e332, fgG2PPFast_e333, fgG2PPFast_r33, fgG2PPFast_g3, fgPreCFast, fgPreCFast_s0_e11, fgPreCFast_s0_e12, fgPreCFast_s0_e13, fgPreCFast_s0_e21, fgPreCFast_s0_e22, fgPreCFast_s0_e23, fgPreCFast_s0_e31, fgPreCFast_s0_e32, fgPreCFast_s0, fgPreCFast_s1_e00, fgPreCFast_s1_e01, fgPreCFast_s1_e02, fgPreCFast_s1_e03, fgPreCFast_s1_e10, fgPreCFast_s1_e11, fgPreCFast_s1_e12, fgPreCFast_s1_e13, fgPreCFast_s1_e20, fgPreCFast_s1_e21, fgPreCFast_s1_e22, fgPreCFast_s1_e23, fgPreCFast_s1_e30, fgPreCFast_s1_e31, fgPreCFast_s1_e32, fgPreCFast_s1_e33, fgPreCFast_s1, fgPreCFast_s2_e00, fgPreCFast_s2_e01, fgPreCFast_s2_e02, fgPreCFast_s2_e03, fgPreCFast_s2_e10, fgPreCFast_s2_e11, fgPreCFast_s2_e12, fgPreCFast_s2_e13, fgPreCFast_s2_e20, fgPreCFast_s2_e21, fgPreCFast_s2_e22, fgPreCFast_s2_e23, fgPreCFast_s2_e30, fgPreCFast_s2_e31, fgPreCFast_s2_e32, fgPreCFast_s2_e33, fgPreCFast_s2, fgPreCFast_s3_e01, fgPreCFast_s3_e02, fgPreCFast_s3_e10, fgPreCFast_s3_e11, fgPreCFast_s3_e12, fgPreCFast_s3_e20, fgPreCFast_s3_e21, fgPreCFast_s3_e22, fgPreCFast_s3, fgDPreCDiffFast, fgDPreCDiffFast_s00, fgDPreCDiffFast_s01_e01, fgDPreCDiffFast_s01_e02, fgDPreCDiffFast_s01_e03, fgDPreCDiffFast_s01_e10, fgDPreCDiffFast_s01_e12, fgDPreCDiffFast_s01_e13, fgDPreCDiffFast_s01_e20, fgDPreCDiffFast_s01_e21, fgDPreCDiffFast_s01_e23, fgDPreCDiffFast_s01_e30, fgDPreCDiffFast_s01_e31, fgDPreCDiffFast_s01_e32, fgDPreCDiffFast_s01, fgDPreCDiffFast_s02_e01, fgDPreCDiffFast_s02_e02, fgDPreCDiffFast_s02_e03, fgDPreCDiffFast_s02_e10, fgDPreCDiffFast_s02_e12, fgDPreCDiffFast_s02_e13, fgDPreCDiffFast_s02_e20, fgDPreCDiffFast_s02_e21, fgDPreCDiffFast_s02_e23, fgDPreCDiffFast_s02_e30, fgDPreCDiffFast_s02_e31, fgDPreCDiffFast_s02_e32, fgDPreCDiffFast_s02, fgDPreCDiffFast_s03_e01, fgDPreCDiffFast_s03_e02, fgDPreCDiffFast_s03_e10, fgDPreCDiffFast_s03_e12, fgDPreCDiffFast_s03_e13, fgDPreCDiffFast_s03_e20, fgDPreCDiffFast_s03_e21, fgDPreCDiffFast_s03_e23, fgDPreCDiffFast_s03_e31, fgDPreCDiffFast_s03_e32, fgDPreCDiffFast_s03, fgDPreCDiffFast_s10_e01, fgDPreCDiffFast_s10_e02, fgDPreCDiffFast_s10_e03, fgDPreCDiffFast_s10_e10, fgDPreCDiffFast_s10_e12, fgDPreCDiffFast_s10_e13, fgDPreCDiffFast_s10_e20, fgDPreCDiffFast_s10_e21, fgDPreCDiffFast_s10_e23, fgDPreCDiffFast_s10_e30, fgDPreCDiffFast_s10_e31, fgDPreCDiffFast_s10_e32, fgDPreCDiffFast_s10, fgDPreCDiffFast_s11, fgDPreCDiffFast_s12_e01, fgDPreCDiffFast_s12_e02, fgDPreCDiffFast_s12_e03, fgDPreCDiffFast_s12_e10, fgDPreCDiffFast_s12_e13, fgDPreCDiffFast_s12_e20, fgDPreCDiffFast_s12_e23, fgDPreCDiffFast_s12_e30, fgDPreCDiffFast_s12_e31, fgDPreCDiffFast_s12_e32, fgDPreCDiffFast_s12, fgDPreCDiffFast_s13_e01, fgDPreCDiffFast_s13_e02, fgDPreCDiffFast_s13_e03, fgDPreCDiffFast_s13_e10, fgDPreCDiffFast_s13_e12, fgDPreCDiffFast_s13_e13, fgDPreCDiffFast_s13_e20, fgDPreCDiffFast_s13_e21, fgDPreCDiffFast_s13_e23, fgDPreCDiffFast_s13_e30, fgDPreCDiffFast_s13_e31, fgDPreCDiffFast_s13_e32, fgDPreCDiffFast_s13, fgDPreCDiffFast_s20_e01, fgDPreCDiffFast_s20_e02, fgDPreCDiffFast_s20_e03, fgDPreCDiffFast_s20_e10, fgDPreCDiffFast_s20_e12, fgDPreCDiffFast_s20_e13, fgDPreCDiffFast_s20_e20, fgDPreCDiffFast_s20_e21, fgDPreCDiffFast_s20_e23, fgDPreCDiffFast_s20_e30, fgDPreCDiffFast_s20_e31, fgDPreCDiffFast_s20_e32, fgDPreCDiffFast_s20, fgDPreCDiffFast_s21_e01, fgDPreCDiffFast_s21_e02, fgDPreCDiffFast_s21_e03, fgDPreCDiffFast_s21_e10, fgDPreCDiffFast_s21_e13, fgDPreCDiffFast_s21_e20, fgDPreCDiffFast_s21_e23, fgDPreCDiffFast_s21_e30, fgDPreCDiffFast_s21_e31, fgDPreCDiffFast_s21_e32, fgDPreCDiffFast_s21, fgDPreCDiffFast_s22, fgDPreCDiffFast_s23_e01, fgDPreCDiffFast_s23_e02, fgDPreCDiffFast_s23_e03, fgDPreCDiffFast_s23_e10, fgDPreCDiffFast_s23_e12, fgDPreCDiffFast_s23_e13, fgDPreCDiffFast_s23_e20, fgDPreCDiffFast_s23_e21, fgDPreCDiffFast_s23_e23, fgDPreCDiffFast_s23_e30, fgDPreCDiffFast_s23_e31, fgDPreCDiffFast_s23_e32, fgDPreCDiffFast_s23, fgDPreCDiffFast_s30_e01, fgDPreCDiffFast_s30_e02, fgDPreCDiffFast_s30_e10, fgDPreCDiffFast_s30_e12, fgDPreCDiffFast_s30_e13, fgDPreCDiffFast_s30_e20, fgDPreCDiffFast_s30_e21, fgDPreCDiffFast_s30_e23, fgDPreCDiffFast_s30_e31, fgDPreCDiffFast_s30_e32, fgDPreCDiffFast_s30, fgDPreCDiffFast_s31_e01, fgDPreCDiffFast_s31_e02, fgDPreCDiffFast_s31_e03, fgDPreCDiffFast_s31_e10, fgDPreCDiffFast_s31_e12, fgDPreCDiffFast_s31_e13, fgDPreCDiffFast_s31_e20, fgDPreCDiffFast_s31_e21, fgDPreCDiffFast_s31_e23, fgDPreCDiffFast_s31_e30, fgDPreCDiffFast_s31_e31, fgDPreCDiffFast_s31_e32, fgDPreCDiffFast_s31, fgDPreCDiffFast_s32_e01, fgDPreCDiffFast_s32_e02, fgDPreCDiffFast_s32_e03, fgDPreCDiffFast_s32_e10, fgDPreCDiffFast_s32_e12, fgDPreCDiffFast_s32_e13, fgDPreCDiffFast_s32_e20, fgDPreCDiffFast_s32_e21, fgDPreCDiffFast_s32_e23, fgDPreCDiffFast_s32_e30, fgDPreCDiffFast_s32_e31, fgDPreCDiffFast_s32_e32, fgDPreCDiffFast_s32, fgDPreCDiffFast_s33, fgR3Fast, fgR3Fast_s0_e1, fgR3Fast_s0_e2, fgR3Fast_s0, fgR3Fast_s1_e0, fgR3Fast_s1_e1, fgR3Fast_s1_e2, fgR3Fast_s1_e3, fgR3Fast_s1, fgR3Fast_s2_e0, fgR3Fast_s2_e1, fgR3Fast_s2_e2, fgR3Fast_s2_e3, fgR3Fast_s2, fgR3Fast_s3_e1, fgR3Fast_s3_e2, fgR3Fast_s3, fgR3BilinCert, fgR3BilinCert_e01, fgR3BilinCert_r0, fgR3BilinCert_e10, fgR3BilinCert_e12, fgR3BilinCert_e13, fgR3BilinCert_r1, fgR3BilinCert_e21, fgR3BilinCert_r2, fgR3BilinCert_e31, fgR3BilinCert_r3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

theorem cubicRicci_fg_unitRadius {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) (α β : Fin 4) :
    cubicRicciWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave (unitRadiusEmbed s u φ) α β =
      fgR3Fast s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u α β := by
  fin_cases α
  · exact cubicRicci_fg_row0 hs hu φ β
  · exact cubicRicci_fg_row1 hs hu φ β
  · exact cubicRicci_fg_row2 hs hu φ β
  · exact cubicRicci_fg_row3 hs hu φ β

end

end TruthMines.SelfSimilarVacuumTwist
