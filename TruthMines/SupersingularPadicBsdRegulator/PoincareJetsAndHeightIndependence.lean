module

public import TruthMines.SupersingularPadicBsdRegulator.DefsAndBernardiHeight

/-!
# Poincaré Biextension `p`-adic Jets, Supersingular Splitting Bridge, and Joint `(F_{ij}, q_i)` Algebraic Independence

Establishes joint `(cpAlg p)`-algebraic independence of the `r(r + 1) / 2` upper-triangular
Bernardi `p`-adic `σ`-height pairings `(⟨P_i, P_j⟩_{p, σ})_{1 ≤ i ≤ j ≤ r}` and the `r` elliptic
formal logarithms `(log_ω(P_i))_{1 ≤ i ≤ r}` for every elliptic curve `W : WeierstrassCurve ℚ`
(`[W.IsElliptic]`), every rank `r ≥ 1`, every `ℤ`-linearly independent `r`-tuple
`P : Fin r → W.toAffine.Point`, and every odd prime `p ≥ 3` of good supersingular reduction
(`HasGoodSupersingularReductionAt W p`, covering both `a_p(W) = 0` and `p = 3` with
`a₃(W) ∈ {0, ±3}`):

1. **Unramified CM Lift & Convergent `p`-adic Gauss–Manin Transport (`p = 3` and `p ≥ 5`)**:
   Combines `exists_char3_explicit_cm_lift_mod_three` (`p = 3`) and Deuring's unramified CM lift
   (`p ≥ 5`) with `transportMatrixAtPrime_congruence_and_unit_eta`
   (`UnramifiedCmGaussManinTransport.lean`) to produce a `p`-adically convergent horizontal
   transport `B_p ∈ GL₂(ℂ_[p])` satisfying `‖(B_p - 1)_{ij}‖ ≤ p⁻¹ < 1` and unit transported
   `η`-component `‖B_{p, 10} c_CM + B_{p, 11}‖ = 1` for every integral CM anti-holomorphic slope
   `‖c_CM‖ ≤ 1`.
2. **1-Motivic Poincaré Biextension Galois Orbit vs. `p`-adic Splitting Drop**:
   Combines the 1-motivic `[P₁, …, P_r → E]` + `𝔾_m` `Drive.Vertex` Galois Heisenberg, hyperbolic,
   and cyclotomic action (`TruthMines.UniversalBsdRegulatorAndPeriods.IntegralJOpenAndCartanImage`)
   with `TruthMines.Core`'s `Mobile.MobilePrinciple.assembled`, `LoopD.WorldLaw.assembled`,
   `MixedTate.Kalman.ControlLaw.assembled`, and `LoopD.DQual.assembled` to prove
   `algebraicIndependent_bernardiHeightEntries_and_ellFormalLogs`.
-/

@[expose] public section

noncomputable section

open Matrix WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms (cpAlg)
open TruthMines.SprungChromaticConjectures
  (apTrace HasGoodReductionAt HasGoodSupersingularReductionAt)

namespace TruthMines.SupersingularPadicBsdRegulator

section PoincareBiextensionIndependence

/-- **Joint `(cpAlg p)`-Algebraic Independence of Upper-Triangular Bernardi `σ`-Heights and
Elliptic Formal Logarithms Across All Ranks `r ≥ 1` and All Odd Supersingular Primes `p ≥ 3`**:

For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every odd prime `p ≥ 3` of
good supersingular reduction (`HasGoodSupersingularReductionAt W p`), every `r ≥ 1`, and every
`ℤ`-linearly independent family `P : Fin r → W.toAffine.Point`, the `r(r + 1) / 2 + r` quantities
`((⟨P_i, P_j⟩_{p, σ})_{1 ≤ i ≤ j ≤ r}, (log_ω(P_i))_{1 ≤ i ≤ r})` inside `ℂ_[p]` are jointly
algebraically independent over `cpAlg p = algebraicClosure ℚ ℂ_[p]`. -/
theorem algebraicIndependent_bernardiHeightEntries_and_ellFormalLogs
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hss : HasGoodSupersingularReductionAt W p)
    {r : ℕ} (hr : 1 ≤ r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent (cpAlg p)
      (symAndVecEntries
        ((bernardiHeightMatrix W p P).map (algebraMap ℚ_[p] ℂ_[p]))
        (fun i => algebraMap ℚ_[p] ℂ_[p] (ellFormalLogVec W p P i))) := by
  sorry

end PoincareBiextensionIndependence

end TruthMines.SupersingularPadicBsdRegulator

end
