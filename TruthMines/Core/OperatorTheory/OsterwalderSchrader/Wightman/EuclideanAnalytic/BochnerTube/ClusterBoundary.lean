module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativeSpatialPackets

/-! Transfer of genuine corrected Euclidean E4 to the full
distributional Wightman cluster condition, without interchanging
infinite translation and removal of regulator. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology BigOperators NNReal InnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

/-- A double genuine Schwartz adjoint is the original word. -/
theorem Word.adjoint_adjoint (x : Word) : x.adjoint.adjoint=x := by
  rcases x with ⟨n,f⟩
  change Word.mk n (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4)
    (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f))=Word.mk n f
  apply congrArg (Word.mk n)
  ext y
  rw [reflectedAdjoint_apply,reflectedAdjoint_apply]
  simp

/-- Any spacelike vector has a proper Lorentz boost into the zero-time
hyperplane. Reuse the actual null-coordinate boost formula. -/
theorem exists_Lorentz_spatial (b : Euclidean4) (hb : minkowskiSq b<0) :
    ∃ L : Lorentz,(L.linear b) 0=0 ∧ L.linear b≠0 := by
  let s := ‖spatialPart b‖
  let t := b 0
  have hs : |t|<s := by
    rw [minkowskiSq_time_space] at hb
    have h1 : 0≤s := norm_nonneg _
    dsimp [s,t] at *
    nlinarith [sq_abs (b 0),abs_nonneg (b 0)]
  have hs0 : 0<s := (abs_nonneg t).trans_lt hs
  let u := s⁻¹ • spatialPart b
  have hu : inner ℝ u u=1 := by
    dsimp [u]
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    dsimp [s] at *
    field_simp
  have hUs : inner ℝ u (spatialPart b)=s := by
    dsimp [u]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,←show s=‖spatialPart b‖ from rfl]
    field_simp
  let r := Real.sqrt ((s-t)/(s+t))
  have hp : 0<s+t := by linarith [neg_abs_le t]
  have hm : 0<s-t := by linarith [le_abs_self t]
  have hr : 0<r := Real.sqrt_pos.2 (div_pos hm hp)
  have hr2 : r^2*(s+t)=s-t := by
    dsimp [r]
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hp.ne']
  let L := Lorentz.boost u hu r hr
  have htime : (L.linear b) 0=0 := by
    rw [show L.linear b=(Lorentz.boost u hu r hr).linear b from rfl,
      Lorentz.boost_formula,spacetimePoint_time,hUs]
    change ((r+r⁻¹)/2)*t+((r-r⁻¹)/2)*s=0
    field_simp [hr.ne']
    nlinarith [hr2]
  refine ⟨L,htime,?_⟩
  intro hzero
  rw [←L.metric b,hzero] at hb
  simp [minkowskiSq] at hb

/-- The spacelike cluster condition reduces to zero-time displacement
by genuine relativistic covariance, for arbitrary full test factors. -/
theorem distributionCluster_of_spatial {U : DistributionFamily}
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n), U n (actTest g n f)=U n f)
    (hS : ∀ (m n : ℕ) (f : Test m) (g : Test n) (b : Euclidean4), b 0=0 → b≠0 →
      Tendsto (fun t : ℝ=>U (m+n) (combineTests f (actTest (Poincare.translate (t • b)) n g)))
        atTop (𝓝 (U m f*U n g))) :
    DistributionCluster U := by
  intro m n f g b hb
  obtain ⟨L,hL,hne⟩ := exists_Lorentz_spatial b hb
  let R : Poincare := ⟨L,0⟩
  have hT (t : ℝ) :
      U (m+n) (combineTests f (actTest (Poincare.translate (t • b)) n g))=
      U (m+n) (combineTests (actTest R m f)
        (actTest (Poincare.translate (t • L.linear b)) n (actTest R n g))) := by
    rw [←hCov R]
    congr 1
    ext x
    simp only [actTest_apply,combineTests_apply,Poincare.inverse_apply,
      Poincare.translate,Lorentz.identity,ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply,R,sub_zero]
    congr 2
    funext i
    rw [L.linear.symm.map_sub,L.linear.symm.map_smul,L.linear.symm_apply_apply]
  simpa only [←hT,hCov] using hS m n (actTest R m f) (actTest R n g) (L.linear b) hL hne

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

/-- From the actual spatial covariance at positive cutoff, strong convergence gives
the corresponding genuine physical action on every Wightman word. -/
theorem boundary_word_spatial {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hHol : ∀ m a,0<a → ∀ p,DifferentiableOn ℂ (W m a p) (positiveProductTube m))
    (hReal : ∀ m a p t,0<a → (∀ i,0<t i) →
      W m a p (realVectorCutoff t)=realSharpPacket h V a p t)
    (Z : Wightman.Word→Hilb h.reflectedTimeData)
    (hZ : ∀ w,Tendsto (regulatedWord h W w) (𝓝[>] (0:ℝ)) (𝓝 (Z w)))
    (b : Euclidean4) (hb : b 0=0) (w : Wightman.Word) :
    intrinsicSpatialUnitary h.reflectedTimeData b hb (Z w)=Z (w.act (Poincare.translate b)) := by
  have : (𝓝[>] (0:ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  apply tendsto_nhds_unique ?_ (hZ (w.act (Poincare.translate b)))
  refine (((intrinsicSpatialUnitary h.reflectedTimeData b hb).continuous.tendsto _).comp (hZ w)).congr' ?_
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with e he
  exact regulated_schwartz_spatial h hV hHol hReal he b hb w.degree w.test

private theorem actual_boundary_vacuum {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (Z : Wightman.Word→Hilb h.reflectedTimeData)
    (hZ : ∀ w,Tendsto (regulatedWord h W w) (𝓝[>] (0:ℝ)) (𝓝 (Z w))) :
    Z Wightman.vacuumWord=intrinsicVacuum_reflected h.reflectedTimeData := by
  have : (𝓝[>] (0:ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  apply tendsto_nhds_unique (hZ Wightman.vacuumWord)
  change Tendsto (fun _ : ℝ=>vacuumTest 0 • intrinsicVacuum_reflected h.reflectedTimeData)
    (𝓝[>] (0:ℝ)) (𝓝 (intrinsicVacuum_reflected h.reflectedTimeData))
  simp

/-- Corrected E4 gives every spacelike distribution cluster coefficient.
All cutoff passage was already a strong norm limit for each vector. -/
theorem actual_boundary_cluster {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hR : PrimitiveOSRealSliceData S h)
    (hE4 : FlatSpatialClustering S)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hHol : ∀ m a,0<a → ∀ p,DifferentiableOn ℂ (W m a p) (positiveProductTube m))
    (hReal : ∀ m a p t,0<a → (∀ i,0<t i) →
      W m a p (realVectorCutoff t)=realSharpPacket h V a p t)
    (Z : Wightman.Word→Hilb h.reflectedTimeData)
    (hZ : ∀ w,Tendsto (regulatedWord h W w) (𝓝[>] (0:ℝ)) (𝓝 (Z w)))
    {U : DistributionFamily} (hGram : ∀ p q : Wightman.Polynomial,
      inner ℂ (Wightman.realize Z p) (Wightman.realize Z q)=Wightman.pair U p q)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n), U n (actTest g n f)=U n f) :
    DistributionCluster U := by
  apply distributionCluster_of_spatial hCov
  intro m n f g b hb hne
  let x : Wightman.Word := ⟨m,f⟩
  let y : Wightman.Word := ⟨n,g⟩
  have hv := actual_boundary_vacuum h Z hZ
  have hG (p q : Wightman.Word) : inner ℂ (Z p) (Z q)=Wightman.kernel U p q := by
    simpa [Wightman.basis] using hGram (Wightman.basis p) (Wightman.basis q)
  have hT (t : ℝ) :
      inner ℂ (Z x.adjoint) (intrinsicSpatialUnitary h.reflectedTimeData (t • b) (by simp [hb]) (Z y))=
      U (m+n) (combineTests f (actTest (Poincare.translate (t • b)) n g)) := by
    rw [boundary_word_spatial h hV hHol hReal Z hZ _ _ y,hG]
    rw [Wightman.kernel,Wightman.Word.adjoint_adjoint]
    rfl
  have h₁ : inner ℂ (Z x.adjoint) (intrinsicVacuum_reflected h.reflectedTimeData)=U m f := by
    rw [←hv,hG,Wightman.kernel,Wightman.Word.adjoint_adjoint,Wightman.Word.tensor_vacuum]
    rfl
  have h₂ : inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (Z y)=U n g := by
    rw [←hv,hG,Wightman.kernel,Wightman.Word.adjoint_vacuum,Wightman.Word.vacuum_tensor]
    rfl
  simpa only [hT,h₁,h₂] using intrinsicSpatial_weak_cluster h hR hE4 (Z x.adjoint) (Z y) b hb hne

/-- Genuine corrected E4 is inherited by the unique full relativistic
Wightman boundary of the original primitive Euclidean data. In
particular its positivity and cluster condition are obtained through
the same actual original OS realization, not independent assumptions. -/
theorem primitive_OS_wightman_cluster {S : FlatScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE4 : FlatSpatialClustering S) :
    ∃ (F : ScalarFamily) (h : ScalarOSAnalyticInput F) (T : TimeTubeFamily),
      PrimitiveOSRealSliceData S h ∧
      (∀ k x,AnalyticOnNhd ℂ (fun z=>T.eval k z x) (positiveProductTube k)) ∧
      (∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x) ∧
      EuclideanTrace T F ∧
      ∃! U : DistributionFamily, FourierLaplaceBoundary T U ∧
        (∀ (g : Poincare) (n : ℕ) (f : Test n), U n (actTest g n f)=U n f) ∧
        DistributionSpectrum U ∧ Wightman.PositiveData U ∧ DistributionCluster U := by
  obtain ⟨F,h,T,hR,hTa,hTr,hTrace,U,hU,hUnique⟩ := primitive_OS_full_time_tube hS
  obtain ⟨V,hV⟩ := corrected_OS_native_real_packets h
  obtain ⟨W,hW,hHol,hReal⟩ := full_native_packets_with_real_trace h hV T hTa hTr
  obtain ⟨Z,hZ,hGram,hPos⟩ := positive_boundary_from_native h hR hW hTr hU.1
  have hCluster := actual_boundary_cluster h hR hE4 hV hHol hReal Z hZ hGram hU.2.1
  refine ⟨F,h,T,hR,hTa,hTr,hTrace,U,⟨hU.1,hU.2.1,hU.2.2,hPos,hCluster⟩,?_⟩
  intro U' hU'
  exact hUnique U' ⟨hU'.1,hU'.2.1,hU'.2.2.1⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
