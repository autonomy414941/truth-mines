/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLocalizedEnergyAlgebra
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanWave

/-!
# The actual normalized wave source on a positive affine tube

The inverse radial principal coefficient of the logarithmic metric
is the same coefficient of the regular scaled metric. Compactness
and its genuine strict positivity give a uniform reciprocal bound.
The differentiated vacuum-wave estimate thus controls exactly
the normalized physical wave source in the Carleman identity.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem normalizedSourceEnergy_bound {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    (hp:∀ z∈radialCylinder A.U A.R,0<((p.chart i).chartScaledBlock g Γ z)⁻¹ 1 1):
    ∃ C≥0,∀ sgn:ℝ,sgn=1∨sgn= -1→
      ∀ z∈(p.chart i).chartLogDomain Γ A.U A.R,z∈A.P.logDomain Γ→
        (p.chart i).chartAffineFromLog Γ sgn z∈A.compactTube→
      let M:=(p.chart i).chartLogMetric g Γ sgn
      (∑ q:CurvatureIndex,(coordinateScalarWave M (A.P.logVariation Γ sgn (.curv q.1 q.2)) z/(M z)⁻¹ 1 1)^2)
         ≤C*A.P.logFieldEnergy Γ sgn z:=by
  let c:=p.chart i
  let W:=radialCylinder A.U A.R
  let Maff:=c.chartScaledBlock g Γ
  have ho:=radialCylinder_open A.open_U A.R
  have hsub:W⊆c.spacetimeDomain:=A.sub.trans A.P.W_sub
  have htrans:∀ s:ℝ,∀ x:E,x∈A.U↔HorizonShell4.vTranslationFlow s x∈A.U:=by
    intro s x;rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add s) x]
    exact A.time_invariant x s
  have hsm:=regularMatrix_inverse_smooth ho (c.chartScaledBlock_smooth hg A.open_U hsub)
    (fun z hz=>(c.chartScaledBlock_det_neg hg hsub hz).ne) 1 1
  have hsinv:ContDiffOn ℝ ∞ (fun z=>((Maff z)⁻¹ 1 1)⁻¹) W:=
    hsm.inv (fun z hz=>(hp z hz).ne')
  obtain ⟨B,hB⟩:=A.compactTube_compact.exists_bound_of_continuousOn
    (hsinv.continuousOn.mono A.compactTube_sub_piece)
  let B':ℝ:=max 1 B
  have hB':0<B':=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C,hC,hsrc⟩:=A.P.logSourceEnergy_bound hg hΩ A.periodic A.compactTube_compact A.compactTube_sub
  refine ⟨B'^2*C,by positivity,?_⟩
  intro sgn hs z hz hzP hk M
  let y:=c.chartAffineFromLog Γ sgn z
  have hM:(M z)⁻¹ 1 1=(Maff y)⁻¹ 1 1:=by
    rw [c.chartLogMetric_inverse hg A.R_pos hsub htrans hs hz]
    simp [Maff,y,Matrix.diagonal_mul,Matrix.mul_diagonal,logBasisScale,show (1:I)≠0 by decide]
  have hrec:|((M z)⁻¹ 1 1)⁻¹|≤B':=by
    rw [hM,←Real.norm_eq_abs]
    exact (hB y hk).trans (le_max_right _ _)
  have hW0:0≤A.P.logTransportSourceEnergy Γ sgn z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hW:A.P.logWaveSourceEnergy Γ sgn z≤C*A.P.logFieldEnergy Γ sgn z:=
    (le_add_of_nonneg_right hW0).trans (hsrc sgn hs z hzP hk)
  have hsum:∑ q:CurvatureIndex,(coordinateScalarWave M (A.P.logVariation Γ sgn (.curv q.1 q.2)) z)^2=
      A.P.logWaveSourceEnergy Γ sgn z:=by rw [Fintype.sum_prod_type];rfl
  calc
    _≤∑ q:CurvatureIndex,B'^2*(coordinateScalarWave M (A.P.logVariation Γ sgn (.curv q.1 q.2)) z)^2:=
      Finset.sum_le_sum fun q _=>by
        rw [div_eq_mul_inv,mul_pow,mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa only [sq_abs] using pow_le_pow_left₀
          (abs_nonneg _) hrec 2) (sq_nonneg _)
    _=B'^2*A.P.logWaveSourceEnergy Γ sgn z:=by rw [←Finset.mul_sum,hsum]
    _≤B'^2*(C*A.P.logFieldEnergy Γ sgn z):=mul_le_mul_of_nonneg_left hW (sq_nonneg _)
    _=_:=by ring

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
