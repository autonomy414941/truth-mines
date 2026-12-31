/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicNormalizedSourceEnergy
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualTransportEstimate

/-!
# Localized wave-source estimate for the actual curvature

The exact commutator of the physical normalized wave with the
angular and radial cutoff multiplies only U and its five true
scaled derivatives. This converts the componentwise commutator
coefficient bound to the square sum needed for the genuine
finite-system Carleman estimate.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

lemma option_square_sum_bound (x:ℝ) (f:I→ℝ):
    (|x|+∑ a:I,|f a|)^2≤6*(x^2+∑ a:I,(f a)^2):=by
  have h:=finite_abs_sum_sq_bound (fun q:Option I=>q.elim x f)
  simpa [Fintype.sum_option] using h

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

lemma curvature_component_jet_sq_le (Γ:E4→ℝ) (sgn:ℝ) (z:E) (q:CurvatureIndex):
    (|P.logVariation Γ sgn (.curv q.1 q.2) z|+
      ∑ a:I,|P.logVariation Γ sgn (.curvD a q.1 q.2) z|)^2≤
      6*P.logFieldEnergy Γ sgn z:=by
  refine (option_square_sum_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [P.logFieldEnergy_split]
  refine (add_le_add ?_ ?_).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _=>sq_nonneg _))
  · exact Finset.single_le_sum (fun q' _=>sq_nonneg (P.logVariation Γ sgn (.curv q'.1 q'.2) z))
      (Finset.mem_univ q)
  · exact Finset.sum_le_sum fun a _=>Finset.single_le_sum
      (fun q' _=>sq_nonneg (P.logVariation Γ sgn (.curvD a q'.1 q'.2) z)) (Finset.mem_univ q)

end PreparedRadialFrame

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem localizedWave_pointwise {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (α β ε:ℝ) (T:ℝ) (N:ℕ)
    (us:CurvatureIndex→E→ℝ)
    (hu:∀ q,EqOn (us q) (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) (.curv q.1 q.2)) (A.P.logDomain Γ))
    {z:E} (hz:z∈A.P.logDomain Γ) (ht:z∈A.tailRegion T)
    {C B bnd:ℝ} (_hC:0≤C) (_hB:0≤B) (hbnd:0≤bnd) (hbnd2:bnd^2=bnd)
    (hsrc:let M:=(p.chart i).chartLogMetric g Γ sgn
      (∑ q:CurvatureIndex,(coordinateScalarWave M (A.P.logVariation Γ sgn (.curv q.1 q.2)) z/(M z)⁻¹ 1 1)^2)≤
        C*A.P.logFieldEnergy Γ sgn z)
    (hcomm:∀ q:CurvatureIndex,
      let M:=(p.chart i).chartLogMetric g Γ sgn
      let U:=A.P.logVariation Γ sgn (.curv q.1 q.2)
      |coordinateScalarWave M (fun y=>A.localCutoff T N y*U y) z/(M z)⁻¹ 1 1-
        A.localCutoff T N z*(coordinateScalarWave M U z/(M z)⁻¹ 1 1)|≤
          B*(|tailCutoff T N (z 1)|+bnd)*
            (|U z|+∑ a:I,|logBasisScale z a*D a U z|)):
    let er:=Real.exp (subsonicLogPhase α β ε (z 1))
    let M:=(p.chart i).chartLogMetric g Γ sgn
    let J:=(tailCutoff T N (z 1))^2+bnd
    (∑ q:CurvatureIndex,(er*(coordinateScalarWave M
      (fun y=>Real.exp (-subsonicLogPhase α β ε (y 1))*us q y) z/(M z)⁻¹ 1 1))^2)≤
      2*(C+12*(Fintype.card CurvatureIndex:ℝ)*B^2)*er^2*J*A.P.logFieldEnergy Γ sgn z:=by
  intro er M J
  let φ:=A.localCutoff T N z
  let η:=tailCutoff T N (z 1)
  let G:=A.P.logFieldEnergy Γ sgn z
  let W:=fun q:CurvatureIndex=>coordinateScalarWave M (A.P.logVariation Γ sgn (.curv q.1 q.2)) z/(M z)⁻¹ 1 1
  let D:=fun q:CurvatureIndex=>coordinateScalarWave M
    (fun y=>A.localCutoff T N y*A.P.logVariation Γ sgn (.curv q.1 q.2) y) z/(M z)⁻¹ 1 1-φ*W q
  have hG:0≤G:=A.P.logFieldEnergy_nonneg Γ sgn z
  have hJ:0≤J:=add_nonneg (sq_nonneg η) hbnd
  have hφ:φ^2≤J:=by
    have hc:A.angularWeight z^2≤1:=by
      have hn:=A.angularWeight_nonneg z
      have h1:=A.angularWeight_le_one ht
      nlinarith only [hn,h1,mul_nonneg hn (sub_nonneg.mpr h1)]
    unfold φ localCutoff
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg η)).trans (by unfold J η;linarith)
  have hW:(∑ q:CurvatureIndex,(W q)^2)≤C*G:=hsrc
  have hD(q:CurvatureIndex):(D q)^2≤12*B^2*J*G:=by
    have h:=hcomm q
    change |D q|≤_ at h
    simp_rw [A.P.logVariation_curvD hg hΩ A.periodic hs hz] at h
    have hsquare:=pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow,mul_pow] at hsquare
    have hη:(|η|+bnd)^2≤2*J:=by
      have hh:=cutoff_two_term_square |η| bnd
      rw [sq_abs,hbnd2] at hh
      exact hh
    let V:=|A.P.logVariation Γ sgn (.curv q.1 q.2) z|+
      ∑ a:I,|A.P.logVariation Γ sgn (.curvD a q.1 q.2) z|
    have hjet:V^2≤6*G:=A.P.curvature_component_jet_sq_le Γ sgn z q
    change (D q)^2≤B^2*(|η|+bnd)^2*V^2 at hsquare
    calc
      _≤B^2*(|η|+bnd)^2*V^2:=hsquare
      _≤B^2*(2*J)*V^2:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hη (sq_nonneg B)) (sq_nonneg V)
      _≤B^2*(2*J)*(6*G):=mul_le_mul_of_nonneg_left hjet (by positivity)
      _=_:=by ring
  have hDsum:∑ q:CurvatureIndex,(D q)^2≤12*(Fintype.card CurvatureIndex:ℝ)*B^2*J*G:=by
    calc
      _≤∑ q:CurvatureIndex,12*B^2*J*G:=Finset.sum_le_sum fun q _=>hD q
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring
  have he(q:CurvatureIndex):coordinateScalarWave M
      (fun y=>Real.exp (-subsonicLogPhase α β ε (y 1))*us q y) z/(M z)⁻¹ 1 1=φ*W q+D q:=by
    rw [A.localizedVariation_wave_eq hg sgn α β ε T N (.curv q.1 q.2) (hu q) hz]
    unfold W D φ;ring
  simp_rw [he,mul_pow]
  calc
    _≤∑ q:CurvatureIndex,er^2*(2*(φ^2*(W q)^2+(D q)^2)):=
      Finset.sum_le_sum fun q _=>mul_le_mul_of_nonneg_left
        (by simpa only [mul_pow] using cutoff_two_term_square (φ*W q) (D q)) (sq_nonneg er)
    _=er^2*2*(φ^2*∑ q:CurvatureIndex,(W q)^2+∑ q:CurvatureIndex,(D q)^2):=by
      rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
      ring
    _≤er^2*2*(J*(C*G)+12*(Fintype.card CurvatureIndex:ℝ)*B^2*J*G):=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul hφ hW (Finset.sum_nonneg fun _ _=>sq_nonneg _) hJ) hDsum)
        (by positivity)
    _=_:=by ring

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
