/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailWeightedIntegral
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicBandIntegrationAlgebra
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFinalAbsorb

/-!
# Literal energies in the final coupled cutoff argument

These are the actual full and curvature-only field energies on
the compact angular supports, with the two precise radial
boundary annuli. The weights are the genuine phase and radial
cutoff; no comparison to an auxiliary unknown is used.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def cutoffPhaseWeight (α β ε T:ℝ) (N:ℕ) (t:ℝ):ℝ:=
  Real.exp (subsonicLogPhase α β ε t)^2*(tailCutoff T N t)^2

lemma cutoffPhaseWeight_nonneg (α β ε T:ℝ) (N:ℕ) (t:ℝ):
    0≤cutoffPhaseWeight α β ε T N t:=mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma cutoffPhaseWeight_zero_upper (α β ε T:ℝ) (N:ℕ) {t:ℝ} (h:(N:ℝ)<t):
    cutoffPhaseWeight α β ε T N t=0:=by
  rw [cutoffPhaseWeight,tailCutoff_zero_upper h.le];ring

lemma cutoffPhaseWeight_smooth (α β ε T:ℝ) (N:ℕ) (hε:0<ε):
    ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoffPhaseWeight α β ε T N):=by
  have hs:ContDiff ℝ (↑(⊤ : ℕ∞)) (subsonicLogPhase α β ε):=by
    unfold subsonicLogPhase
    exact (contDiff_const.mul Real.contDiff_exp).add
      (contDiff_const.mul ((contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).log
        (fun _=>(subsonicLog_den_pos hε.le).ne')))
  exact (hs.exp.pow 2).mul ((tailCutoff_smooth T N).pow 2)

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

def fullTailMass (Γ:E4→ℝ) (sgn:ℝ) (T:ℝ) (w:ℝ→ℝ):ℝ:=
  ∫ z in A.tailRegion T,w (z 1)*A.P.logFieldEnergy Γ sgn z

def weightedFullTailMass (Γ:E4→ℝ) (sgn:ℝ) (T:ℝ) (w:ℝ→ℝ):ℝ:=
  ∫ z in A.tailRegion T,w (z 1)*(A.angularWeight z)^2*A.P.logFieldEnergy Γ sgn z

def curvatureTailMass (Γ:E4→ℝ) (sgn:ℝ) (T:ℝ) (w:ℝ→ℝ):ℝ:=
  ∫ z in A.tailRegion T,w (z 1)*A.P.logCurvatureEnergy Γ sgn z

def weightedCurvatureTailMass (Γ:E4→ℝ) (sgn:ℝ) (T:ℝ) (w:ℝ→ℝ):ℝ:=
  ∫ z in A.tailRegion T,w (z 1)*(A.angularWeight z)^2*A.P.logCurvatureEnergy Γ sgn z

def lowerTailBoundary (Γ:E4→ℝ) (sgn α β ε T:ℝ):ℝ:=
  ∫ z in A.tailRegion T∩{z:E|z 1≤T+1},
    Real.exp (subsonicLogPhase α β ε (z 1))^2*A.P.logFieldEnergy Γ sgn z

def upperTailBoundary (Γ:E4→ℝ) (sgn α β ε T:ℝ) (N:ℕ):ℝ:=
  ∫ z in A.tailRegion T∩{z:E|z 1∈Icc ((N:ℝ)-1) N},
    Real.exp (subsonicLogPhase α β ε (z 1))^2*A.P.logFieldEnergy Γ sgn z

def tailBoundaryEnergy (Γ:E4→ℝ) (sgn α β ε T:ℝ) (N:ℕ):ℝ:=
  A.lowerTailBoundary Γ sgn α β ε T+A.upperTailBoundary Γ sgn α β ε T N

lemma tailBoundaryEnergy_nonneg (Γ:E4→ℝ) (sgn α β ε T:ℝ) (N:ℕ):
    0≤A.tailBoundaryEnergy Γ sgn α β ε T N:=
  add_nonneg (integral_nonneg (fun z=>mul_nonneg (sq_nonneg _) (A.P.logFieldEnergy_nonneg Γ sgn z)))
    (integral_nonneg (fun z=>mul_nonneg (sq_nonneg _) (A.P.logFieldEnergy_nonneg Γ sgn z)))

lemma cutoff_tail_integral_band {T:ℝ} {N:ℕ} {w:ℝ→ℝ} {F:E→ℝ}
    (hzero:∀ t>(N:ℝ),w t=0):
    (∫ z in A.tailRegion T,w (z 1)*F z)=∫ z in A.bandRegion T N,w (z 1)*F z:=by
  apply A.tailIntegral_eq_band
  intro z hz hb
  rw [hzero _ (lt_of_not_ge (fun h=>hb ⟨hz,h⟩)),zero_mul]

end HorizonShell4.AngularPartition.PreparedPiece

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
