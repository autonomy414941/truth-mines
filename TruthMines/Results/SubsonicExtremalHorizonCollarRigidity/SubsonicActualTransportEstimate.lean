/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLocalizedEnergyAlgebra
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailIntegral
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPartitionTailEnergy

/-!
# Genuine radial mass estimate for every transported component

The transport equation is estimated with the constant cylinder
density, so no mean-zero condition or angular density extension
is required for the transported fields. The exact localized
radial identity gives only a radial-cutoff boundary error.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open PreparedRadialFrame
open TruthMines.Core.Geometry.Lorentzian

theorem radialTransport_unweighted {P α β ε:ℝ} (hP:0<P) (hα:0≤α) (hβ:0<β) (hε:0≤ε)
    (u:CylTestFn P):
    let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
    cylIntegral P (fun z=>(a z)^2*(u z)^2)≤
      cylIntegral P (fun z=>(D 1 u z-a z*u z)^2):=by
  intro a
  have hdiv:∀ z:E,u z≠0→cylHalfDiv (fun _=>1) (fun _=>e 1) z=0:=by
    intro z _
    unfold cylHalfDiv cylDiv cylPlainDiv
    rw [cylDirection_e]
    simp [D,Coordinate.partialAlong_const]
  simpa only [one_mul] using radialTransport_weighted hP hα hβ hε (fun _=>1)
    ⟨contDiff_const,fun _ _=>rfl⟩ (fun _=>zero_lt_one) u hdiv

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

lemma angularWeight_le_one {T:ℝ} {z:E} (hz:z∈A.tailRegion T):
    A.angularWeight z≤1:=by
  let q:=(p.chart i).horizonSectionPoint z
  have hq:q∈p.supportSection i:=(A.tailRegion_point hz).1
  change p.weight i q≤1
  rw [←p.sum_one q hq.1]
  exact Finset.single_le_sum (fun j _=>p.nonneg j q) (Finset.mem_univ i)

theorem localizedTransport_pointwise {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (α β ε:ℝ) (hε:0<ε)
    (T:ℝ) (N:ℕ) (ws:TransportedIndex→E→ℝ)
    (hw:∀ q,EqOn (ws q) (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) q.toVariation) (A.P.logDomain Γ))
    {z:E} (hz:z∈A.P.logDomain Γ) (ht:z∈A.tailRegion T) {C:ℝ} (_hC:0≤C)
    (hsource:A.P.logTransportSourceEnergy Γ sgn z≤C*A.P.logFieldEnergy Γ sgn z):
    let er:=Real.exp (subsonicLogPhase α β ε (z 1))
    let a:=subsonicLogSlope α β ε (z 1)
    (∑ q:TransportedIndex,(D 1 (ws q) z-a*ws q z)^2)≤
      2*er^2*(C*(tailCutoff T N (z 1))^2+(deriv (tailCutoff T N) (z 1))^2)*
        A.P.logFieldEnergy Γ sgn z:=by
  intro er a
  let χ:=A.angularWeight z
  let b:=tailCutoff T N (z 1)
  let b':=deriv (tailCutoff T N) (z 1)
  let F:=A.P.logFieldEnergy Γ sgn z
  let v:=fun q:TransportedIndex=>A.P.logVariation Γ sgn q.toVariation z
  let v':=fun q:TransportedIndex=>D 1 (A.P.logVariation Γ sgn q.toVariation) z
  have hχ:χ^2≤1:=by
    have hn:=A.angularWeight_nonneg z
    have h1:=A.angularWeight_le_one ht
    nlinarith only [hn,h1,mul_nonneg hn (sub_nonneg.mpr h1)]
  have hF:0≤F:=A.P.logFieldEnergy_nonneg Γ sgn z
  have hV:(∑ q:TransportedIndex,(v q)^2)≤F:=by
    unfold F
    rw [A.P.logFieldEnergy_split]
    exact le_add_of_nonneg_left (add_nonneg (A.P.logCurvatureEnergy_nonneg Γ sgn z)
      (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _))
  have hv':(∑ q:TransportedIndex,(v' q)^2)≤C*F:=hsource
  have hterm(q:TransportedIndex):(D 1 (ws q) z-a*ws q z)^2≤
      2*er^2*(b^2*(v' q)^2+b'^2*(v q)^2):=by
    rw [A.localizedVariation_radial_eq hg hΩ hs α β ε hε T N q.toVariation (hw q) hz]
    change (er*χ*(b*v' q+b'*v q))^2≤_
    rw [mul_pow,mul_pow]
    have h:=cutoff_two_term_square (b*v' q) (b'*v q)
    have hh:(b*v' q+b'*v q)^2≤2*(b^2*(v' q)^2+b'^2*(v q)^2):=by
      simpa only [mul_pow] using h
    calc
      _≤(er^2*1)*(2*(b^2*(v' q)^2+b'^2*(v q)^2)):=
        mul_le_mul (mul_le_mul_of_nonneg_left hχ (sq_nonneg er)) hh (sq_nonneg _) (by positivity)
      _=_:=by ring
  calc
    _≤∑ q:TransportedIndex,2*er^2*(b^2*(v' q)^2+b'^2*(v q)^2):=
      Finset.sum_le_sum fun q _=>hterm q
    _=2*er^2*(b^2*(∑ q:TransportedIndex,(v' q)^2)+b'^2*(∑ q:TransportedIndex,(v q)^2)):=by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    _≤2*er^2*(b^2*(C*F)+b'^2*F):=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hv' (sq_nonneg b))
          (mul_le_mul_of_nonneg_left hV (sq_nonneg b'))) (by positivity)
    _=_:=by ring

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
