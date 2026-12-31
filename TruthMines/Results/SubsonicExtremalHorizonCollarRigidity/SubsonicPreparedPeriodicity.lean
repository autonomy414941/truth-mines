/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedPeriodicFrame
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualTransportVariation

/-!
# Exact generator periodicity of the prepared fields

All periodicity here follows from the true periodically extended
parallel frame and the actual traveling-wave metric. The
derivative operators commute with translation on their open
domain. The regular coefficients agree off the horizon with the
true inverse basis, moving connection and actual curvature, so
their derivatives and the transported variations are periodic.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

open TruthMines.Core.Geometry.Lorentzian

lemma D_translate_on_open {U:Set E} (hU:IsOpen U) {b:E} {f:E→ℝ}
    (hmap:∀ z∈U,z+b∈U) (hf:ContDiffOn ℝ ∞ f U)
    (hper:∀ z∈U,f (z+b)=f z) {z:E} (hz:z∈U) (i:I):
    D i f (z+b)=D i f z := by
  have hd:=((hf.contDiffAt (hU.mem_nhds (hmap z hz))).differentiableAt (by simp)).hasFDerivAt
  have hb:HasFDerivAt (fun y:E=>y+b) (ContinuousLinearMap.id ℝ E) z:=
    (hasFDerivAt_id z).add_const b
  have he:(fun y:E=>f (y+b))=ᶠ[𝓝 z]f:=by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hper y hy
  have h:=D_congr_nhds he i
  unfold D Coordinate.partialAlong at h ⊢
  have hd':fderiv ℝ (fun y:E=>f (y+b)) z=
      fderiv ℝ f (z+b):=by
    change fderiv ℝ (f ∘ (fun y:E=>y+b)) z=fderiv ℝ f (z+b)
    simpa only [ContinuousLinearMap.comp_id] using (hd.comp z hb).fderiv
  rw [hd'] at h
  exact h

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField}
    (P:PreparedRadialFrame c g)

def periodShift (_P:PreparedRadialFrame c g) (Ω:ℝ) (z:E):E := z+HorizonShell4.period Ω • e 0

lemma periodShift_mem {Ω:ℝ} (hP:P.Periodic Ω) {z:E} (hz:z∈P.V):
    P.periodShift Ω z∈P.V := (P.V_time hP z _).mp hz

lemma boost_periodic {Ω:ℝ} (hP:P.Periodic Ω) (Γ:E4→ℝ) (z:E):
    P.boost Γ (P.periodShift Ω z)=P.boost Γ z := by
  have hG:c.chartCalibration Γ (P.periodShift Ω z)=c.chartCalibration Γ z:=by
    rw [periodShift,←congrFun (HorizonShell4.vTranslationFlow_eq_add _) z,
      c.chartCalibration_timeShift]
  have hr:P.periodShift Ω z 1=z 1:=by simp [periodShift,e]
  ext a i
  unfold boost boostedParallelFrame
  rw [show P.frame (P.periodShift Ω z) i a=P.frame z i a from
    congrFun (congrFun (P.frame_time hP z) i) a]
  simp only [parallelScale,hG,hr]

lemma scaledField_periodic {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hP:P.Periodic Ω) {z:E}
    (hz:z∈P.V) (i:I):
    c.chartScaledFrame Γ (P.periodShift Ω z) i=c.chartScaledFrame Γ z i := by
  have hG:c.chartCalibration Γ (P.periodShift Ω z)=c.chartCalibration Γ z:=by
    rw [periodShift,←congrFun (HorizonShell4.vTranslationFlow_eq_add _) z,c.chartCalibration_timeShift]
  have hr:P.periodShift Ω z 1=z 1:=by simp [periodShift,e]
  have hD:D i (c.chartCalibration Γ) (P.periodShift Ω z)=D i (c.chartCalibration Γ) z:=
    c.chartCalibration_D_time_shift Γ z _ (((c.chartCalibration_smooth hg.smooth_Γ P.W_sub).contDiffAt
      (P.W_open.mem_nhds (P.periodShift_mem hP hz).1)).differentiableAt (by simp)) i
  unfold chartScaledFrame
  simp only [hG,hr,hD]

lemma invBasis_periodic {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hP:P.Periodic Ω)
    {z:E} (hz:z∈P.V):
    P.invBasis Γ (P.periodShift Ω z)=P.invBasis Γ z := by
  ext i j
  have h:=congrFun (P.inverseColumn_eq hg (P.periodShift Ω z) (P.periodShift_mem hP hz) j) i
  have h0:=congrFun (P.inverseColumn_eq hg z hz j) i
  unfold frameComponents at h h0
  change ((P.boost Γ (P.periodShift Ω z))⁻¹ *ᵥ c.chartScaledFrame Γ (P.periodShift Ω z) j) i=
    P.inverseColumn Γ j (P.periodShift Ω z) i at h
  rw [P.boost_periodic hP Γ z,P.scaledField_periodic hg hP hz j,
    P.inverseColumn_entry] at h
  rw [P.inverseColumn_entry] at h0
  exact h.symm.trans h0

lemma D_periodic {Ω:ℝ} (hP:P.Periodic Ω) {f:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f P.V) (h:∀ z∈P.V,f (P.periodShift Ω z)=f z)
    {z:E} (hz:z∈P.V) (a:I):
    D a f (P.periodShift Ω z)=D a f z :=
  D_translate_on_open P.V_open (fun _ hy=>P.periodShift_mem hP hy) hf h hz a

lemma direction_periodic {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hP:P.Periodic Ω)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f P.V) (h:∀ z∈P.V,f (P.periodShift Ω z)=f z)
    {z:E} (hz:z∈P.V) (a:I):
    cylDirection (fun y=>c.chartScaledFrame Γ y a) f (P.periodShift Ω z)=
      cylDirection (fun y=>c.chartScaledFrame Γ y a) f z := by
  unfold cylDirection
  simp_rw [P.scaledField_periodic hg hP hz a,P.D_periodic hP hf h hz]

lemma conn_periodic {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {z:E} (hz:z∈P.V) (a:I):
    P.conn Γ a (P.periodShift Ω z)=P.conn Γ a z := by
  rw [←P.conn_eq hg hΩ _ (P.periodShift_mem hP hz) a,←P.conn_eq hg hΩ _ hz a]
  have hD(j:I):matrixPartial j (P.boost Γ) (P.periodShift Ω z)=matrixPartial j (P.boost Γ) z:=by
    ext i l
    exact P.D_periodic hP (P.boost_smooth hg hΩ i l)
      (fun y _=>congrFun (congrFun (P.boost_periodic hP Γ y) i) l) hz j
  have hLC(j:I):coordinateLCMatrix (c.metric g) j (P.periodShift Ω z)=
      coordinateLCMatrix (c.metric g) j z:=by
    ext i l
    rw [periodShift,←congrFun (HorizonShell4.vTranslationFlow_eq_add _) z]
    exact c.connection_periodic_translation hg.toGaussianNullVacuumData4 hΩ (P.W_sub hz.1) i j l
  unfold connectionAlong coordinateMovingConnection
  simp only [P.scaledField_periodic hg hP hz a,P.boost_periodic hP Γ z,hD,hLC]
  rfl

lemma curv_periodic {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {z:E} (hz:z∈P.V):
    P.curv Γ (P.periodShift Ω z)=P.curv Γ z := by
  rw [P.curv_eq hg hΩ _ (P.periodShift_mem hP hz),P.curv_eq hg hΩ _ hz]
  have h:=c.affineFrameRiemann_periodic hg.toGaussianNullVacuumData4 hΩ
    (B:=P.boost Γ) (P.W_sub hz.1) (by
      rw [HorizonShell4.vTranslationFlow_eq_add];exact P.boost_periodic hP Γ z)
  rw [periodShift,←congrFun (HorizonShell4.vTranslationFlow_eq_add _) z]
  exact h

theorem variation_periodic {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {z:E} (hz:z∈P.V):
    P.variation Γ (P.periodShift Ω z)=P.variation Γ z := by
  have hd {f:E→ℝ} (hf:AllGeneratorFlat P.W f)
      (h:∀ y∈P.V,f (P.periodShift Ω y)=f y):
      D 0 f (P.periodShift Ω z)=D 0 f z ∧
      (∀ a:I,c.regularScaledDerivative Γ a (D 0 f) (P.periodShift Ω z)=
        c.regularScaledDerivative Γ a (D 0 f) z) := by
    have hs:ContDiffOn ℝ ∞ f P.V:=((allGeneratorFlat_iff P.W_open).mp hf).1.mono inter_subset_left
    refine ⟨P.D_periodic hP hs h hz 0,?_⟩
    intro a
    have hv:=P.periodShift_mem hP hz
    rw [c.regularScaledDerivative_eq P.open_U (hf.D P.W_open 0) hv.1 hv.2 a,
      c.regularScaledDerivative_eq P.open_U (hf.D P.W_open 0) hz.1 hz.2 a]
    exact P.direction_periodic hg hP (D_smooth P.V_open hs 0)
      (fun y hy=>P.D_periodic hP hs h hy 0) hz a
  have hL(i j:I):=hd (P.invBasis_flat hg hΩ i j)
    (fun y hy=>congrFun (congrFun (P.invBasis_periodic hg hP hy) i) j)
  have hA(a i j:I):=hd (P.conn_flat hg hΩ a i j)
    (fun y hy=>congrFun (congrFun (P.conn_periodic hg hΩ hP hy a) i) j)
  have hT(i:I)(j:Fin 3→I):=hd (P.curv_flat hg hΩ i j)
    (fun y hy=>congrFun (congrFun (P.curv_periodic hg hΩ hP hy) i) j)
  funext s
  cases s with
  | invBasis i j=>exact (hL i j).1
  | conn a i j=>exact (hA a i j).1
  | curv i j=>exact (hT i j).1
  | invBasisD a i j=>exact (hL i j).2 a
  | connD a b i j=>exact (hA b i j).2 a
  | curvD a i j=>exact (hT i j).2 a

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
