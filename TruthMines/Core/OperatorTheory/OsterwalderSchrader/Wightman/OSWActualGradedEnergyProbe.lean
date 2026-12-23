import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualNativeVacuum
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualAbsoluteBoundaryLegacy
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Prod
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickEnergySpectrum
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private def packetPhysicalAnchor {m : ℕ} (X : Tuples (m+1)) : PacketSpace m :=
  (WithLp.toLp 2 (fun i : Fin 3 => X 0 i.succ),spaceGaps X)

private def packetPhysicalTimes {m : ℕ} (a : ℝ≥0) (X : Tuples (m+1)) : Fin m→ℂ :=
  fun i => realComplex a-I*timeGaps X i

private theorem packetPhysicalTimes_mem {m : ℕ} {a : ℝ≥0} (ha : 0<a) (X : Tuples (m+1)) :
    packetPhysicalTimes a X∈positiveProductTube m := by
  intro i
  simpa [packetPhysicalTimes,timeGaps,realComplex,Complex.mul_re] using (show (0:ℝ)<a from ha)

private def reversedJoin {E : Type*} {m n : ℕ}
    (X : Fin (m+1)→E) (Y : Fin (n+1)→E) : Fin ((m+(n+1))+1)→E :=
  fun i => Fin.append (fun j => X j.rev) Y (Fin.cast (by omega) i)

private def pairedCutoff {m n : ℕ} (a b : ℝ≥0) : Fin (m+(n+1))→ℝ :=
  Fin.append (fun _ : Fin m => (a:ℝ)) (Fin.cons ((a:ℝ)+(b:ℝ)) (fun _ : Fin n => (b:ℝ)))

private theorem reversedJoin_gaps {E : Type*} [AddGroup E] {m n : ℕ}
    (X : Fin (m+1)→E) (Y : Fin (n+1)→E) :
    let Z := reversedJoin X Y
    (fun i : Fin (m+(n+1)) => Z i.succ-Z i.castSucc)=
      Fin.append (fun i : Fin m => -(X i.rev.succ-X i.rev.castSucc))
        (Fin.cons (Y 0-X 0) (fun i : Fin n => Y i.succ-Y i.castSucc)) := by
  dsimp only
  funext i
  let e : (m+(n+1))+1=(m+1)+(n+1) := by omega
  change Fin.append (fun j => X j.rev) Y (Fin.cast e i.succ)-
    Fin.append (fun j => X j.rev) Y (Fin.cast e i.castSucc)=_
  refine Fin.addCases (fun j : Fin m => ?_) (fun j : Fin (n+1) => ?_) i
  · have e₀ : Fin.cast e (Fin.castAdd (n+1) j).castSucc=Fin.castAdd (n+1) j.castSucc := Fin.ext rfl
    have e₁ : Fin.cast e (Fin.castAdd (n+1) j).succ=Fin.castAdd (n+1) j.succ := Fin.ext rfl
    have h₀ : j.succ.rev=j.rev.castSucc := by apply Fin.ext; simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]; omega
    have h₁ : j.castSucc.rev=j.rev.succ := by apply Fin.ext; simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]; omega
    rw [e₀,e₁,Fin.append_left,Fin.append_left,Fin.append_left,h₀,h₁,neg_sub]
  · refine Fin.cases ?_ (fun j : Fin n => ?_) j
    · have e₀ : Fin.cast e (Fin.natAdd m (0:Fin (n+1))).castSucc=Fin.castAdd (n+1) (Fin.last m) := by
        apply Fin.ext; change m+0=m; omega
      have e₁ : Fin.cast e (Fin.natAdd m (0:Fin (n+1))).succ=Fin.natAdd (m+1) (0:Fin (n+1)) := by
        apply Fin.ext; change m+0+1=m+1+0; omega
      rw [e₀,e₁,Fin.append_right,Fin.append_left,Fin.append_right,Fin.cons_zero,Fin.rev_last]
    · have e₀ : Fin.cast e (Fin.natAdd m j.succ).castSucc=Fin.natAdd (m+1) j.castSucc := by
        apply Fin.ext; change m+(j.val+1)=m+1+j.val; omega
      have e₁ : Fin.cast e (Fin.natAdd m j.succ).succ=Fin.natAdd (m+1) j.succ := by
        apply Fin.ext; change m+(j.val+1)+1=m+1+(j.val+1); omega
      rw [e₀,e₁,Fin.append_right,Fin.append_right,Fin.append_right,Fin.cons_succ]

private theorem reversedJoin_physical_space {m n : ℕ} (X : Tuples (m+1)) (Y : Tuples (n+1)) :
    spaceGaps (reversedJoin X Y) = independentCutSpace (spaceGaps X)
      ((packetPhysicalAnchor Y).1-(packetPhysicalAnchor X).1) (spaceGaps Y) := by
  have hg := reversedJoin_gaps X Y
  funext i
  ext j
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i
  · have e' := congrArg (fun f : Fin (m+(n+1))→Euclidean4 => f (Fin.castAdd (n+1) q) j.succ) hg
    simpa only [spaceGaps,independentCutSpace,Fin.append_left,WithLp.ofLp_toLp,PiLp.sub_apply,PiLp.neg_apply] using e'
  · refine Fin.cases ?_ (fun q => ?_) q
    · have e' := congrArg (fun f : Fin (m+(n+1))→Euclidean4 => f (Fin.natAdd m 0) j.succ) hg
      simpa only [spaceGaps,independentCutSpace,Fin.append_right,Fin.cons_zero,packetPhysicalAnchor,
        WithLp.ofLp_toLp,PiLp.sub_apply,PiLp.neg_apply] using e'
    · have e' := congrArg (fun f : Fin (m+(n+1))→Euclidean4 => f (Fin.natAdd m q.succ) j.succ) hg
      simpa only [spaceGaps,independentCutSpace,Fin.append_right,Fin.cons_succ,WithLp.ofLp_toLp,
        PiLp.sub_apply,PiLp.neg_apply] using e'

private theorem reversedJoin_physical_times {m n : ℕ} (a b : ℝ≥0) (X : Tuples (m+1)) (Y : Tuples (n+1)) :
    let Z := reversedJoin X Y
    let c := realComplex a+realComplex b-I*((Y 0 0-X 0 0:ℝ):ℂ)
    independentCutTime (packetPhysicalTimes a X) c (packetPhysicalTimes b Y) =
      fun i => ((pairedCutoff (m:=m) (n:=n) a b i:ℝ):ℂ)-I*timeGaps Z i := by
  dsimp only
  have hg := reversedJoin_gaps X Y
  funext i
  refine Fin.addCases (fun q : Fin m => ?_) (fun q : Fin (n+1) => ?_) i
  · have e := congrArg (fun f : Fin (m+(n+1))→Euclidean4 => f (Fin.castAdd (n+1) q) 0) hg
    simp only [Fin.append_left,PiLp.sub_apply,PiLp.neg_apply] at e
    simp only [independentCutTime,Fin.append_left,packetPhysicalTimes,pairedCutoff,timeGaps,e,realComplex,
      Complex.ofReal_neg]
    change (starRingEnd ℂ) (_-I*(_ : ℂ))=_
    rw [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofReal]
    ring
  · refine Fin.cases ?_ (fun q => ?_) q
    · have e := congrArg (fun f : Fin (m+(n+1))→Euclidean4 => f (Fin.natAdd m 0) 0) hg
      simp only [Fin.append_right,Fin.cons_zero,PiLp.sub_apply] at e
      simp only [independentCutTime,Fin.append_right,Fin.cons_zero,packetPhysicalTimes,pairedCutoff,
        timeGaps,e,realComplex,Complex.ofReal_add]
    · have e := congrArg (fun f : Fin (m+(n+1))→Euclidean4 => f (Fin.natAdd m q.succ) 0) hg
      simp only [Fin.append_right,Fin.cons_succ,PiLp.sub_apply] at e
      simp only [independentCutTime,Fin.append_right,Fin.cons_succ,packetPhysicalTimes,pairedCutoff,
        timeGaps,e,realComplex]

/-- Actual physical packet at kinematic cutoff a, not an abstract
exponential test vector. The real first time is carried by the
same earlier intrinsic phase with the chosen spectrum sign. -/
def physicalSpacetimePacket {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (W : NativeWholeTimeStates h.analyticInput K)
    {m : ℕ} (a : ℝ≥0) (X : Tuples (m+1)) : Hilb h.reflectedTimeData :=
  intrinsicPhysicalTime h.reflectedTimeData (X 0 0)
    (W.val m a (packetPhysicalAnchor X) (packetPhysicalTimes a X))

theorem actual_spacetime_packet_Gram {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (W : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m n : ℕ} {a b : ℝ≥0} (ha : 0<a) (hb : 0<b) (X : Tuples (m+1)) (Y : Tuples (n+1)) :
    let Z := reversedJoin X Y
    inner ℂ (physicalSpacetimePacket h W a X) (physicalSpacetimePacket h W b Y)=
      K.eval (m+(n+1)) (fun i => ((pairedCutoff (m:=m) (n:=n) a b i:ℝ):ℂ)-I*timeGaps Z i)
        (spaceGaps Z) := by
  let Z := reversedJoin X Y
  change _=K.eval _ (fun i => ((pairedCutoff (m:=m) (n:=n) a b i:ℝ):ℂ)-I*timeGaps Z i) (spaceGaps Z)
  rw [reversedJoin_physical_space,←reversedJoin_physical_times a b X Y]
  exact (actual_mixed_native_packets_physical_Gram h.analyticInput K W hTrace (packetPhysicalAnchor X) (packetPhysicalAnchor Y)
    (packetPhysicalTimes_mem ha X) (packetPhysicalTimes_mem hb Y) ha hb (X 0 0) (Y 0 0)).symm

#print axioms actual_spacetime_packet_Gram
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private def timeGapsLinear (k : ℕ) : Tuples (k+1)→ₗ[ℝ](Fin k→ℂ) where
  toFun := timeGaps
  map_add' X Y := by
    funext j
    simp only [timeGaps,Pi.add_apply,PiLp.add_apply,Complex.ofReal_add,Complex.ofReal_sub]
    ring
  map_smul' c X := by
    funext j
    simp only [timeGaps,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.real_smul,RingHom.id_apply]
    ring

private def spaceGapsLinear (k : ℕ) : Tuples (k+1)→ₗ[ℝ](Fin k→SpatialGap) where
  toFun := spaceGaps
  map_add' X Y := by
    funext i
    ext j
    simp only [spaceGaps,Pi.add_apply,PiLp.add_apply,WithLp.ofLp_toLp]
    ring
  map_smul' c X := by
    funext i
    ext j
    simp only [spaceGaps,Pi.smul_apply,PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul,RingHom.id_apply]
    ring

private def spacetimeAnchorLinear (m : ℕ) : Tuples (m+1)→ₗ[ℝ] SpatialGap where
  toFun := fun X => WithLp.toLp 2 (fun i : Fin 3 => X 0 i.succ)
  map_add' X Y := by ext j; rfl
  map_smul' c X := by ext j; rfl

private theorem physicalSpacetimePacket_continuous {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (W : NativeWholeTimeStates h.analyticInput K) {m : ℕ} {a : ℝ≥0} (ha : 0<a) :
    Continuous (physicalSpacetimePacket h W (m:=m) a) := by
  have hA : Continuous (packetPhysicalAnchor (m:=m)) :=
    (spacetimeAnchorLinear m).toContinuousLinearMap.continuous.prodMk
      (spaceGapsLinear m).toContinuousLinearMap.continuous
  have hZ : Continuous (packetPhysicalTimes (m:=m) a) := by
    apply continuous_pi
    intro i
    change Continuous (fun X : Tuples (m+1) => realComplex a-I*timeGaps X i)
    exact continuous_const.sub (continuous_const.mul
      ((continuous_apply i).comp (timeGapsLinear m).toContinuousLinearMap.continuous))
  have hW : Continuous (fun X : Tuples (m+1) => W.val m a (packetPhysicalAnchor X) (packetPhysicalTimes a X)) :=
    continuousOn_univ.1 ((W.joint m a ha).comp (hA.prodMk hZ).continuousOn
      (show MapsTo (fun X : Tuples (m+1) => (packetPhysicalAnchor X,packetPhysicalTimes a X)) univ _ from
        fun X _ => ⟨mem_univ _,packetPhysicalTimes_mem ha X⟩))
  have hT : Continuous (fun X : Tuples (m+1) => X 0 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (continuous_apply 0)
  exact (intrinsicPhysicalTime_joint_continuous h.reflectedTimeData).comp (hT.prodMk hW)

private def reversedJoinDiagonalLinear (m : ℕ) : Tuples (m+1)→ₗ[ℝ]Tuples ((m+(m+1))+1) where
  toFun := fun X => reversedJoin X X
  map_add' X Y := by
    funext i
    let e : (m+(m+1))+1=(m+1)+(m+1) := by omega
    change Fin.append (fun j => (X+Y) j.rev) (X+Y) (Fin.cast e i) =
      Fin.append (fun j => X j.rev) X (Fin.cast e i)+Fin.append (fun j => Y j.rev) Y (Fin.cast e i)
    refine Fin.addCases (fun j : Fin (m+1) => ?_) (fun j : Fin (m+1) => ?_) (Fin.cast e i)
    · simp only [Fin.append_left,Pi.add_apply]
    · simp only [Fin.append_right,Pi.add_apply]
  map_smul' c X := by
    funext i
    let e : (m+(m+1))+1=(m+1)+(m+1) := by omega
    change Fin.append (fun j => (c•X) j.rev) (c•X) (Fin.cast e i) =
      c • Fin.append (fun j => X j.rev) X (Fin.cast e i)
    refine Fin.addCases (fun j : Fin (m+1) => ?_) (fun j : Fin (m+1) => ?_) (Fin.cast e i)
    · simp only [Fin.append_left,Pi.smul_apply]
    · simp only [Fin.append_right,Pi.smul_apply]

private theorem physicalSpacetimePacket_polynomial_bound {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (W : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m : ℕ} {a : ℝ≥0} (ha : 0<a) :
    ∃ (C : ℝ) (p : ℕ),0<C ∧ ∀ X : Tuples (m+1), ‖physicalSpacetimePacket h W a X‖≤C*(1+‖X‖)^p := by
  obtain ⟨M,A,B,hM,hA,hB,hG⟩ := K.linear_tube_growth
  let k := m+(m+1)
  let R := reversedJoinDiagonalLinear m
  let S := ((spaceGapsLinear k).comp R).toContinuousLinearMap
  let T := ((timeGapsLinear k).comp R).toContinuousLinearMap
  let e := pairedCutoff (m:=m) (n:=m) a a
  have hlo (i : Fin k) : (a:ℝ)≤e i := by
    refine Fin.addCases (fun j : Fin m => ?_) (fun j : Fin (m+1) => ?_) i
    · simp only [e,pairedCutoff,Fin.append_left,le_rfl]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [e,pairedCutoff,Fin.append_right,Fin.cons_zero]
        exact le_add_of_nonneg_right (show (0:ℝ)≤a from a.property)
      · simp only [e,pairedCutoff,Fin.append_right,Fin.cons_succ,le_rfl]
  have hhi (i : Fin k) : e i≤2*(a:ℝ) := by
    rw [two_mul]
    refine Fin.addCases (fun j : Fin m => ?_) (fun j : Fin (m+1) => ?_) i
    · simp only [e,pairedCutoff,Fin.append_left]
      exact le_add_of_nonneg_right (show (0:ℝ)≤a from a.property)
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [e,pairedCutoff,Fin.append_right,Fin.cons_zero,le_rfl]
      · simp only [e,pairedCutoff,Fin.append_right,Fin.cons_succ]
        exact le_add_of_nonneg_right (show (0:ℝ)≤a from a.property)
  let D := (1+‖S‖)*(1+(k:ℝ)*(2*(a:ℝ)+‖T‖))*(1+(k:ℝ)*(a:ℝ)⁻¹)
  let C₀ := A*Real.exp (B*(k:ℝ)^2)*D^(M*k)
  have hD : 0<D := by unfold D; positivity
  have hC : 0<C₀ := by unfold C₀; positivity
  refine ⟨1+C₀,2*M*k,by positivity,?_⟩
  intro X
  let z : Fin k→ℂ := fun i => (e i:ℂ)-I*T X i
  let x : Fin k→SpatialGap := S X
  have hzR (i : Fin k) : (z i).re=e i := by
    change ((e i:ℂ)-I*timeGaps (reversedJoin X X) i).re=e i
    simp [timeGaps,Complex.mul_re]
  have hz (i : Fin k) : 0<(z i).re := by rw [hzR]; exact (show (0:ℝ)<a from ha).trans_le (hlo i)
  have hx : 1+‖x‖ ≤ (1+‖S‖)*(1+‖X‖) := by
    have hx := S.le_opNorm X
    nlinarith [norm_nonneg S,norm_nonneg X]
  have ht (i : Fin k) : ‖z i‖≤2*(a:ℝ)+‖T‖*‖X‖ := by
    change ‖(e i:ℂ)-I*T X i‖≤_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (a.property.trans (hlo i))]
    exact add_le_add (hhi i) ((norm_le_pi_norm (T X) i).trans (T.le_opNorm X))
  have hSum : 1+∑ i,‖z i‖ ≤ (1+(k:ℝ)*(2*(a:ℝ)+‖T‖))*(1+‖X‖) := by
    have h0 := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
    have h1 (i : Fin k) : 2*(a:ℝ)+‖T‖*‖X‖ ≤ (2*(a:ℝ)+‖T‖)*(1+‖X‖) := by
      nlinarith [a.property,norm_nonneg T,norm_nonneg X,mul_nonneg a.property (norm_nonneg X)]
    have h2 := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (ht i).trans (h1 i))
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at h2
    nlinarith [norm_nonneg X]
  have hInv : 1+∑ i,(z i).re⁻¹≤1+(k:ℝ)*(a:ℝ)⁻¹ := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => inv_anti₀ (show (0:ℝ)<a from ha) (hlo i))
    simpa only [hzR,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,add_le_add_iff_left] using h
  have hIn0 : 0≤1+∑ i,(z i).re⁻¹ :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hz i).le)
  have hProd : (1+‖x‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹)≤D*(1+‖X‖)^2 := by
    refine (mul_le_mul (mul_le_mul hx hSum (by positivity) (by positivity)) hInv hIn0 (by positivity)).trans_eq ?_
    unfold D
    ring
  have hZ : ‖K.eval k z x‖≤C₀*(1+‖X‖)^(2*M*k) := by
    refine ((hG k z hz x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hProd _) (by positivity))).trans_eq ?_
    unfold C₀
    rw [mul_pow,←pow_mul]
    ring
  let v := physicalSpacetimePacket h W a X
  have hv : ‖v‖^2=‖K.eval k z x‖ := by
    have e' := actual_spacetime_packet_Gram h W hTrace ha ha X X
    change inner ℂ v v=K.eval k z x at e'
    have en := congrArg norm e'
    rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ), norm_pow, RCLike.norm_ofReal, abs_norm] at en
    exact en
  have hV : ‖v‖≤1+‖v‖^2 := by nlinarith [sq_nonneg (‖v‖-(1/2:ℝ))]
  have hPow : 1≤(1+‖X‖)^(2*M*k) := one_le_pow₀ (by linarith [norm_nonneg X])
  exact hV.trans (by rw [hv,add_mul,one_mul]; exact add_le_add hPow hZ)

/-- Positive regulators give actual Bochner-smeared physical
packet vectors for every Schwartz test; no compact-support or
separability hypothesis is imposed on the Wightman packet. -/
theorem actual_physical_packet_smeared_integrable {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (W : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m : ℕ} {a : ℝ≥0} (ha : 0<a) (f : Test (m+1)) :
    Integrable (fun X => f X • physicalSpacetimePacket h W a X) := by
  letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
    rw [←(EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    infer_instance
  letI : (volume : Measure (Tuples (m+1))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  obtain ⟨C,p,hC,hBound⟩ := physicalSpacetimePacket_polynomial_bound h W hTrace (m:=m) ha
  have hI₀ : Integrable (fun X => ‖f X‖) := f.integrable.norm
  have hI₁ : Integrable (fun X => ‖X‖^p*‖f X‖) := f.integrable_pow_mul volume p
  apply ((hI₀.add hI₁).const_mul (C*(2:ℝ)^(p-1))).mono'
    ((f.continuous.smul (physicalSpacetimePacket_continuous h W ha)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro X
  change ‖f X • physicalSpacetimePacket h W a X‖ ≤ C*(2:ℝ)^(p-1)*(‖f X‖+‖X‖^p*‖f X‖)
  rw [norm_smul]
  have hx := add_pow_le (zero_le_one : (0:ℝ)≤1) (norm_nonneg X) p
  refine (mul_le_mul_of_nonneg_left (hBound X) (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hC.le) (norm_nonneg _)).trans_eq ?_
  rw [one_pow]
  ring

#print axioms actual_physical_packet_smeared_integrable
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private theorem inner_integral_integral {A B H : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SigmaFinite ν]
    {f : A→H} {g : B→H} (hf : Integrable f μ) (hg : Integrable g ν)
    (hfc : Continuous f) (hgc : Continuous g) :
    inner ℂ (∫ x,f x ∂μ) (∫ y,g y ∂ν) =
      ∫ xy : A×B,inner ℂ (f xy.1) (g xy.2) ∂(μ.prod ν) := by
  have hInt : Integrable (fun xy : A×B => inner ℂ (f xy.1) (g xy.2)) (μ.prod ν) := by
    apply (hf.norm.mul_prod hg.norm).mono'
      (((hfc.comp continuous_fst).inner (hgc.comp continuous_snd)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun xy => norm_inner_le_norm _ _
  rw [integral_prod _ hInt]
  simp_rw [show ∀ x, (∫ y,inner ℂ (f x) (g y) ∂ν) = inner ℂ (f x) (∫ y,g y ∂ν) from
    fun x => (innerSL ℂ (f x)).integral_comp_comm hg]
  exact ((innerSLFlip ℂ (∫ y,g y ∂ν)).integral_comp_commSL
    (by intro r z; simp [Complex.real_smul]) hf).symm

private def packetJoinSlots (m n : ℕ) :
    Fin (m+1) ⊕ Fin (n+1) ≃ Fin ((m+(n+1))+1) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

private def packetJoinEquiv (m n : ℕ) :
    (Tuples (m+1)×Tuples (n+1)) ≃ᵐ Tuples ((m+(n+1))+1) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (m+1) ⊕ Fin (n+1) => Euclidean4)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m+(n+1))+1) => Euclidean4) (packetJoinSlots m n))

private theorem packetJoinEquiv_apply {m n : ℕ} (X : Tuples (m+1)) (Y : Tuples (n+1)) :
    packetJoinEquiv m n (X,Y)=reversedJoin X Y := by
  funext i
  let e : ((m+(n+1))+1)=(m+1)+(n+1) := by omega
  let j := Fin.cast e i
  change _=Fin.append (fun k => X k.rev) Y j
  have hj : i=Fin.cast e.symm j := Fin.ext rfl
  conv_lhs => rw [hj]
  refine Fin.addCases (fun q : Fin (m+1) => ?_) (fun q : Fin (n+1) => ?_) j
  · have hs : Fin.cast e.symm (Fin.castAdd (n+1) q)=packetJoinSlots m n (Sum.inl q.rev) := by
      apply Fin.ext
      simp [packetJoinSlots,Fin.revPerm]
    simp only [packetJoinEquiv,MeasurableEquiv.trans_apply]
    rw [hs,MeasurableEquiv.piCongrLeft_apply_apply,Fin.append_left]
    rfl
  · have hs : Fin.cast e.symm (Fin.natAdd (m+1) q)=packetJoinSlots m n (Sum.inr q) := by
      apply Fin.ext
      simp [packetJoinSlots]
    simp only [packetJoinEquiv,MeasurableEquiv.trans_apply]
    rw [hs,MeasurableEquiv.piCongrLeft_apply_apply,Fin.append_right]
    rfl

private theorem packetJoinEquiv_preserves (m n : ℕ) :
    MeasurePreserving (packetJoinEquiv m n) (volume.prod volume) volume := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin ((m+(n+1))+1) => Euclidean4) (packetJoinSlots m n)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin (m+1) ⊕ Fin (n+1) => Euclidean4))

private def absolutePacketPairTest {m n : ℕ} (f : Test (m+1)) (g : Test (n+1)) :
    Test ((m+(n+1))+1) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin ((m+1)+(n+1)) => Euclidean4) (finCongr (by omega)))
    (reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) f g)

private theorem absolutePacketPairTest_join {m n : ℕ} (f : Test (m+1)) (g : Test (n+1))
    (X : Tuples (m+1)) (Y : Tuples (n+1)) :
    absolutePacketPairTest f g (reversedJoin X Y)=star (f X)*g Y := by
  let e : ((m+(n+1))+1)=(m+1)+(n+1) := by omega
  let L := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin ((m+1)+(n+1)) => Euclidean4) (finCongr e)
  have hL : L (reversedJoin X Y)=Fin.append (fun j => X j.rev) Y := by
    funext i
    change Fin.append (fun j => X j.rev) Y (Fin.cast e (Fin.cast e.symm i))=Fin.append (fun j => X j.rev) Y i
    rw [show Fin.cast e (Fin.cast e.symm i)=i from Fin.ext rfl]
  change reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) f g (L (reversedJoin X Y))=_
  rw [hL,reflectedTestPair_apply]
  have hX : (fun i : Fin (m+1) => (LinearIsometryEquiv.refl ℝ Euclidean4)
      (Fin.append (fun j => X j.rev) Y (Fin.castAdd (n+1) i.rev)))=X := by
    funext i
    change Fin.append (fun j => X j.rev) Y (Fin.castAdd (n+1) i.rev)=X i
    rw [Fin.append_left,Fin.rev_rev]
  have hY : (fun i : Fin (n+1) => Fin.append (fun j => X j.rev) Y (Fin.natAdd (m+1) i))=Y := by
    funext i
    rw [Fin.append_right]
  rw [hX,hY]

/-- The exact mixed Gram after Bochner smearing on absolute spacetime,
with reversal-conjugation on the first block and no reflection in
Minkowski time. Both positive cutoffs are independent. -/
theorem actual_smeared_packet_cross_Gram {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (W : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m n : ℕ} {a b : ℝ≥0} (ha : 0<a) (hb : 0<b) (f : Test (m+1)) (g : Test (n+1)) :
    inner ℂ (∫ X,f X • physicalSpacetimePacket h W a X) (∫ Y,g Y • physicalSpacetimePacket h W b Y) =
      ∫ Z,K.eval (m+(n+1)) (fun i => ((pairedCutoff (m:=m) (n:=n) a b i:ℝ):ℂ)-I*timeGaps Z i)
        (spaceGaps Z)*absolutePacketPairTest f g Z := by
  rw [inner_integral_integral (actual_physical_packet_smeared_integrable h W hTrace ha f)
    (actual_physical_packet_smeared_integrable h W hTrace hb g)
    (f.continuous.smul (physicalSpacetimePacket_continuous h W ha))
    (g.continuous.smul (physicalSpacetimePacket_continuous h W hb))]
  let Q (Z : Tuples ((m+(n+1))+1)) :=
    K.eval (m+(n+1)) (fun i => ((pairedCutoff (m:=m) (n:=n) a b i:ℝ):ℂ)-I*timeGaps Z i)
      (spaceGaps Z)*absolutePacketPairTest f g Z
  change _=∫ Z,Q Z
  rw [← (packetJoinEquiv_preserves m n).integral_comp (packetJoinEquiv m n).measurableEmbedding Q]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun xy => by
    rcases xy with ⟨X,Y⟩
    change inner ℂ (f X • physicalSpacetimePacket h W a X) (g Y • physicalSpacetimePacket h W b Y)=
      Q (packetJoinEquiv m n (X,Y))
    rw [packetJoinEquiv_apply]
    dsimp only [Q]
    rw [absolutePacketPairTest_join,inner_smul_left,inner_smul_right,
      actual_spacetime_packet_Gram h W hTrace ha hb]
    let Z := reversedJoin X Y
    let c := K.eval (m+(n+1)) (fun i => ((pairedCutoff (m:=m) (n:=n) a b i:ℝ):ℂ)-I*timeGaps Z i) (spaceGaps Z)
    change star (f X)*(g Y*c)=c*(star (f X)*g Y)
    ring

#print axioms actual_smeared_packet_cross_Gram
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap OSWActualTemporalBoundary
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private def regulatedSmearedPacket {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (W : NativeWholeTimeStates h.analyticInput K) {m : ℕ}
    (f : Test (m+1)) (a : ℝ) : Hilb h.reflectedTimeData :=
  ∫ X,f X • physicalSpacetimePacket h W (Real.toNNReal a) X

/-- All nonempty, fully nonseparated Minkowski Schwartz words admit
strong Hilbert-space boundary vectors. Each mixed Gram is the actual
whole independently regularized Wick distribution, not a separately
chosen form on a test subspace. -/
theorem actual_positive_degree_boundary_vectors {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    (W : ScalarFamily)
    (hW : ∀ (k : ℕ) (f : Test (k+1)),
      Tendsto (fun e : Fin k→ℝ =>
        ∫ x,K.eval k (fun i => (e i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) (fun _ => PUnit.unit) f))) :
    ∃ Q : ∀ m, Test (m+1)→ Hilb h.reflectedTimeData,
      (∀ m f,Tendsto (regulatedSmearedPacket h V f) (𝓝[>] (0:ℝ)) (𝓝 (Q m f))) ∧
      ∀ {m n : ℕ} (f : Test (m+1)) (g : Test (n+1)),
        inner ℂ (Q m f) (Q n g)=W ((m+(n+1))+1) (fun _ => PUnit.unit) (absolutePacketPairTest f g) := by
  let B := Σ m,Test (m+1)
  let q (f : B) := regulatedSmearedPacket h V f.2
  let G (f g : B) := W ((f.1+(g.1+1))+1) (fun _ => PUnit.unit) (absolutePacketPairTest f.2 g.2)
  have hG (f g : B) : Tendsto (fun u : ℝ×ℝ => inner ℂ (q f u.1) (q g u.2))
      ((𝓝[>] (0:ℝ))×ˢ(𝓝[>] (0:ℝ))) (𝓝 (G f g)) := by
    let m := f.1
    let n := g.1
    apply ((hW (m+(n+1)) (absolutePacketPairTest f.2 g.2)).comp (pairCutoffR_tendsto m n)).congr'
    filter_upwards [tendsto_fst.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0),
      tendsto_snd.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with u hu hv
    change 0 < u.1 at hu
    change 0 < u.2 at hv
    have ha : 0<Real.toNNReal u.1 := Real.toNNReal_pos.mpr hu
    have hb : 0<Real.toNNReal u.2 := Real.toNNReal_pos.mpr hv
    have e := (actual_smeared_packet_cross_Gram h V hTrace ha hb f.2 g.2).symm
    change _=inner ℂ (∫ X,f.2 X • physicalSpacetimePacket h V (Real.toNNReal u.1) X)
      (∫ Y,g.2 Y • physicalSpacetimePacket h V (Real.toNNReal u.2) Y)
    simpa only [Function.comp_apply,pairCutoffR,pairedCutoff,Real.coe_toNNReal _ hu.le,Real.coe_toNNReal _ hv.le] using e
  choose q' hq' using fun f : B => OSWBoundaryGramProbe.has_norm_limit_of_double_gram (q f) (G f f) (hG f f)
  have hCross (f g : B) : inner ℂ (q' f) (q' g)=G f g :=
    tendsto_nhds_unique (((hq' f).comp tendsto_fst).inner ((hq' g).comp tendsto_snd)) (hG f g)
  exact ⟨fun m f => q' ⟨m,f⟩, fun m f => hq' ⟨m,f⟩, fun f g => hCross ⟨_,f⟩ ⟨_,g⟩⟩

#print axioms actual_positive_degree_boundary_vectors
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap OSWActualTemporalBoundary
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

theorem intrinsicPhysicalTime_vacuum {F : ScalarFamily} (h : ReflectedOSTimeData F) (t : ℝ) :
    intrinsicPhysicalTime h t (intrinsicVacuum h)=intrinsicVacuum h := by
  unfold intrinsicPhysicalTime intrinsicHol
  exact evolution_fixes (intrinsicT h 1) (intrinsicT_isPositive h 1) (intrinsicT_norm h 1)
    (intrinsicT_vacuum h 1) (by
      change 0≤(-I*(t:ℂ)).re
      simp [Complex.mul_re])

private theorem actual_spacetime_packet_vacuum {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (W : NativeWholeTimeStates h.analyticInput K) {m : ℕ} {a : ℝ≥0}
    (ha : 0<a) (X : Tuples (m+1)) :
    inner ℂ (intrinsicVacuum h.reflectedTimeData) (physicalSpacetimePacket h W a X)=
      K.eval m (fun i => ((a:ℝ):ℂ)-I*timeGaps X i) (spaceGaps X) := by
  let t := X 0 0
  let d := h.reflectedTimeData
  let u := W.val m a (packetPhysicalAnchor X) (packetPhysicalTimes a X)
  have e := intrinsicPhysicalTime_inner_sub d t t (intrinsicVacuum d) u
  rw [intrinsicPhysicalTime_vacuum,sub_self,intrinsicPhysicalTime_zero,ContinuousLinearMap.one_apply] at e
  change inner ℂ (intrinsicVacuum d) (intrinsicPhysicalTime d t u)=_
  refine e.trans ?_
  exact W.vacuum m a ha (packetPhysicalAnchor X) (packetPhysicalTimes a X) (packetPhysicalTimes_mem ha X)

private theorem actual_smeared_packet_vacuum {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (W : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m : ℕ} {a : ℝ≥0} (ha : 0<a) (f : Test (m+1)) :
    inner ℂ (intrinsicVacuum h.reflectedTimeData) (∫ X,f X • physicalSpacetimePacket h W a X)=
      ∫ X,K.eval m (fun i => ((a:ℝ):ℂ)-I*timeGaps X i) (spaceGaps X)*f X := by
  let L := innerSL ℂ (intrinsicVacuum h.reflectedTimeData)
  change L (∫ X,f X • physicalSpacetimePacket h W a X)=_
  rw [← L.integral_comp_comm (actual_physical_packet_smeared_integrable h W hTrace ha f)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun X => by
    change inner ℂ (intrinsicVacuum h.reflectedTimeData) (f X • physicalSpacetimePacket h W a X)=_
    rw [inner_smul_right,actual_spacetime_packet_vacuum h W ha,mul_comm]

private theorem constantCutoff_tendsto (m : ℕ) :
    Tendsto (fun a : ℝ => fun _ : Fin m => a) (𝓝[>] (0:ℝ))
      (𝓝[positiveRealCutoffs m] (0:Fin m→ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_pi_nhds.2 (fun _ => nhdsWithin_le_nhds),?_⟩
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with a ha
  exact fun _ => ha

/-- The scalar vacuum appears in the same strongly reconstructed
Minkowski Hilbert packet space. Its one-sided amplitude is the
original normalized Wick functional, not an auxiliary constant. -/
theorem actual_boundary_packet_vacuum {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m : ℕ} (f : Test (m+1)) {v : Hilb h.reflectedTimeData}
    (hv : Tendsto (regulatedSmearedPacket h V f) (𝓝[>] (0:ℝ)) (𝓝 v))
    {w : ℂ} (hw : Tendsto (fun e : Fin m→ℝ =>
      ∫ X,K.eval m (fun i => (e i:ℂ)-I*timeGaps X i) (spaceGaps X)*f X)
      (𝓝[positiveRealCutoffs m] (0:Fin m→ℝ)) (𝓝 w)) :
    inner ℂ (intrinsicVacuum h.reflectedTimeData) v=w := by
  apply tendsto_nhds_unique (tendsto_const_nhds.inner hv)
  apply (hw.comp (constantCutoff_tendsto m)).congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with a ha
  have hPos : 0<Real.toNNReal a := Real.toNNReal_pos.mpr ha
  simpa only [regulatedSmearedPacket,Function.comp_apply,Real.coe_toNNReal _ (le_of_lt ha)]
    using (actual_smeared_packet_vacuum h V hTrace hPos f).symm

#print axioms intrinsicPhysicalTime_vacuum
#print axioms actual_boundary_packet_vacuum
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private theorem tube_eval_reindex {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k l : ℕ} (e : k=l) (z : Fin k→ℂ) (x : Fin k→SpatialGap) :
    K.eval k z x=K.eval l (fun i => z (Fin.cast e.symm i)) (fun i => x (Fin.cast e.symm i)) := by
  subst l
  rfl

private theorem zeroLeftTime {k : ℕ} (l : Fin 0→ℂ) (c : ℂ) (r : Fin k→ℂ) :
    (fun i : Fin (k+1) => independentCutTime l c r (Fin.cast (Nat.zero_add (k+1)).symm i))=Fin.cons c r := by
  funext i
  rw [show Fin.cast (Nat.zero_add (k+1)).symm i=Fin.natAdd 0 i from Fin.ext (by simp)]
  rw [independentCutTime,Fin.append_right]

private theorem zeroLeftSpace {k : ℕ} (l : Fin 0→SpatialGap) (c : SpatialGap) (r : Fin k→SpatialGap) :
    (fun i : Fin (k+1) => independentCutSpace l c r (Fin.cast (Nat.zero_add (k+1)).symm i))=Fin.cons c r := by
  funext i
  rw [show Fin.cast (Nat.zero_add (k+1)).symm i=Fin.natAdd 0 i from Fin.ext (by simp)]
  rw [independentCutSpace,Fin.append_right]

private theorem lastRev {k : ℕ} :
    (0 : Fin (k+1)).rev=(Fin.last k : Fin (k+1)) := by
  apply Fin.ext
  simp [Fin.val_rev]

private theorem succRevCast {k : ℕ} (i : Fin k) :
    i.succ.rev=Fin.castAdd 1 i.rev := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_succ,Fin.val_castAdd]
  omega

/-- Hermitian reversal of every nontrivial time tube. The positive
middle gap is realized by two positive outer times and arbitrary
physical phase, so conjugating and reversing is a true Hilbert
adjoint identity at every complex point, not just a Euclidean slice. -/
theorem actual_time_tube_hermitian_nonempty_gaps {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F) (W : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {k : ℕ} (z : Fin (k+1)→ℂ) (x : Fin (k+1)→SpatialGap) (hz : z∈positiveProductTube (k+1)) :
    K.eval (k+1) (fun i => star (z i.rev)) (fun i => -x i.rev)=star (K.eval (k+1) z x) := by
  let L : Fin k→ℂ := fun i => star (z (Fin.castAdd 1 i.rev))
  let R : Fin 0→ℂ := Fin.elim0
  let p : PacketSpace k := (0,fun i=>-x (Fin.castAdd 1 i.rev))
  let q : PacketSpace 0 := (x (Fin.last k), Fin.elim0)
  have hz0 : 0 < (z (Fin.last k)).re := hz (Fin.last k)
  let a : ℝ≥0 := ⟨(z (Fin.last k)).re/2,(half_pos hz0).le⟩
  have ha : 0<a := half_pos hz0
  let t : ℝ := -(z (Fin.last k)).im
  have hL : L∈positiveProductTube k := by
    intro i
    change 0<(starRingEnd ℂ (z (Fin.castAdd 1 i.rev))).re
    simpa only [Complex.conj_re] using hz (Fin.castAdd 1 i.rev)
  have hR : R∈positiveProductTube 0 := fun i => i.elim0
  have hca : (a:ℝ)=(z (Fin.last k)).re/2 := rfl
  have hc : realComplex a+realComplex a-I*((t-0:ℝ):ℂ)=z (Fin.last k) := by
    apply Complex.ext <;> simp [hca,t,realComplex,Complex.mul_re,Complex.mul_im] <;> ring
  have hcr : realComplex a+realComplex a-I*((0-t:ℝ):ℂ)=star (z (Fin.last k)) := by
    apply Complex.ext <;> simp [hca,t,realComplex,Complex.mul_re,Complex.mul_im] <;> ring
  have hZ : independentCutTime L (z (Fin.last k)) R=z := by
    funext i
    refine Fin.addCases (fun j : Fin k => ?_) (fun j : Fin (0+1) => ?_) i
    · simp only [independentCutTime,Fin.append_left,L,Fin.rev_rev,star_star]
    · have hj : j=0 := by
        apply Fin.ext
        change j.val=0
        have := j.isLt
        omega
      subst j
      rw [independentCutTime,Fin.append_right,Fin.cons_zero]
      rfl
  have hX : independentCutSpace p.2 (q.1-p.1) q.2=x := by
    funext i
    refine Fin.addCases (fun j : Fin k => ?_) (fun j : Fin (0+1) => ?_) i
    · simp only [independentCutSpace,Fin.append_left,p,Fin.rev_rev,neg_neg]
    · have hj : j=0 := by
        apply Fin.ext
        change j.val=0
        have := j.isLt
        omega
      subst j
      rw [independentCutSpace,Fin.append_right,Fin.cons_zero]
      change x (Fin.last k)-0=x (Fin.last k)
      exact sub_zero _
  have hZR : Fin.cons (star (z (Fin.last k))) L=fun i=>star (z i.rev) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero,lastRev]
    · simp only [Fin.cons_succ,succRevCast,L]
  have hXR : Fin.cons (p.1-q.1) p.2=fun i=>-x i.rev := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero,lastRev]
      exact zero_sub _
    · simp only [Fin.cons_succ,succRevCast,p]
  have e := actual_mixed_native_packets_physical_Gram h.analyticInput K W hTrace p q hL hR ha ha 0 t
  dsimp only at e
  rw [hc,hZ,hX] at e
  have er := actual_mixed_native_packets_physical_Gram h.analyticInput K W hTrace q p hR hL ha ha t 0
  dsimp only at er
  rw [hcr,tube_eval_reindex K (Nat.zero_add (k+1)),zeroLeftTime,zeroLeftSpace,hZR,hXR] at er
  rw [er,e]
  exact (inner_conj_symm _ _).symm

#print axioms actual_time_tube_hermitian_nonempty_gaps
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWRotatedCut OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization OSWPointGramGeometry

private theorem singleTest_chronological (f : Test 1) : ChronologicalFlat f := by
  intro X hn
  exfalso
  apply hn
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have e : i.val<j.val := hij
  omega

private theorem singleQuantizePair {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {m n : ℕ} (a : Test m) (b : Test n) (ha : PositiveOrdered a) (hb : PositiveOrdered b) :
    inner ℂ (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord a ha)))
      (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord b hb))) =
      F (m+n) (fun _ => PUnit.unit) (reflectedTestPair timeFlip a b) := by
  rw [FormDomain.inner_quantize]
  change schwingerPair F (wordPolynomial (makeWord a ha)) (wordPolynomial (makeWord b hb)) = _
  have hp := jointAdvance_word (F := F) a b ha hb 0
  have hz : shiftSecondBlock m n (0:ℝ) = 0 := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [shiftSecondBlock]
    · intro j
      ext k
      simp [shiftSecondBlock,timeVector,EuclideanSpace.single]
  have h0 : jointAdvance m n 0 (reflectedTestPair timeFlip a b) = reflectedTestPair timeFlip a b := by
    ext y
    simp only [jointAdvance, SchwartzMap.compSubConstCLM_apply, NNReal.coe_zero, hz, sub_zero]
  rw [h0,advancePolynomial_zero] at hp
  exact hp.symm

/-- The zero-gap (one-point) scalar coefficient is real. This is a
consequence of reflection positivity and the real volume-normalized
test in the original distribution; it is not a normalization axiom
on the one-point function. -/
theorem actual_one_point_tube_real {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x) :
    K.eval 0 Fin.elim0 Fin.elim0=star (K.eval 0 Fin.elim0 Fin.elim0) := by
  let w := positiveRelativePointWord (k:=0) 1 0 Fin.elim0 Fin.elim0 (by norm_num) (fun i => i.elim0)
  let A := PointMasks.const w.config w.2.property
  let f : Test 1 := A.test 0
  have hfr (X : Tuples 1) : (f X).im=0 := by
    have e := A.real 0 (flat 1 X)
    change (f ((flat 1).symm (flat 1 X))).im=0 at e
    rw [ContinuousLinearEquiv.symm_apply_apply] at e
    exact e
  have hfstar (X : Tuples 1) : star (f X)=f X := by
    apply Complex.ext <;> simp [hfr X]
  have hMass : (∫ X : Tuples 1,(f X).re)=1 := by
    have e := (OSWPhysicalFlatVolume.flat_preserves_actual_volume 1).integral_comp
      (flat 1).toHomeomorph.measurableEmbedding (fun z : Flat 1 => (f ((flat 1).symm z)).re)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at e
    exact e.trans (A.mass 0)
  have hFint : (∫ X,f X)=1 := by
    calc
      (∫ X,f X) = ∫ X,((f X).re:ℂ) := integral_congr_ae (Eventually.of_forall fun X => by
        apply Complex.ext <;> simp [hfr X])
      _ = ((∫ X,(f X).re:ℝ):ℂ) := integral_complex_ofReal
      _ = 1 := by rw [hMass,Complex.ofReal_one]
  let g := reflectedAdjoint timeFlip f
  let E : Tuples 1 ≃ᵐ Tuples 1 := MeasurableEquiv.piCongrRight
    (fun _ : Fin 1 => timeFlip.toHomeomorph.toMeasurableEquiv)
  have hE : MeasurePreserving E := volume_preserving_pi (fun _ => timeFlip.measurePreserving)
  have hFrev (X : Tuples 1) : g X=f (E X) := by
    rw [show g X=star (f (fun i => timeFlip (X i.rev))) from reflectedAdjoint_apply _ _ _]
    rw [hfstar]
    congr 1
    funext i
    change timeFlip (X i.rev)=timeFlip (X i)
    rw [show i.rev=i by apply Fin.ext; simp]
  have hGint : (∫ X,g X)=1 := by
    simp_rw [hFrev]
    exact (hE.integral_comp E.measurableEmbedding f).trans hFint
  let c := K.eval 0 Fin.elim0 Fin.elim0
  have hC (X : Tuples 1) : actualRealSchwinger h.analyticInput (relativeTimes X) (spaceGaps X)=c := by
    have h0 := hTrace 0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
    rw [show relativeTimes X=(Fin.elim0 : Fin 0→ℝ) from Subsingleton.elim _ _,
      show spaceGaps X=(Fin.elim0 : Fin 0→SpatialGap) from Subsingleton.elim _ _]
    rw [show OSWPhysicalChartGlue.realPoint (Fin.elim0 : Fin 0→ℝ)=(Fin.elim0 : Fin 0→ℂ)
      from Subsingleton.elim _ _] at h0
    exact h0.symm
  have hVal (p : Test 1) (hp : (∫ X,p X)=1) : F 1 (fun _ => PUnit.unit) p=c := by
    rw [(corrected_OS_exact_ordered_distribution h.analyticInput OSWActualAnalyticSeed.intWeight_summable p
      (singleTest_chronological p)).2]
    simp only [hC,integral_const_mul,hp,mul_one]
  let d := h.reflectedTimeData
  let u : Hilb d := FormDomain.quantize (schwingerForm F d.reflected) (wordPolynomial (makeWord f (A.forward 0)))
  let v := vacuumWord PUnit.{1}
  have hv : PositiveOrdered (vacuumTest : Test 0) := v.future
  let v' : Hilb d :=
    FormDomain.quantize (schwingerForm F d.reflected) (wordPolynomial (makeWord vacuumTest hv))
  have hRG : (reflectedTestPair timeFlip vacuumTest f : Test 1)=f := by
    ext X
    rw [reflectedTestPair_apply,vacuumTest_apply,star_one,one_mul]
    apply congrArg (fun y : Tuples 1 => f y)
    funext i
    exact congrArg X (Fin.ext (by simp))
  have hLG : (reflectedTestPair timeFlip f vacuumTest : Test 1)=g := by
    ext X
    change reflectedTestPair timeFlip f vacuumTest X=reflectedAdjoint timeFlip f X
    rw [reflectedTestPair_apply,reflectedAdjoint_apply,vacuumTest_apply,mul_one]
    apply congrArg (fun y : Tuples 1 => star (f y))
    funext i
    exact congrArg (fun j => timeFlip (X j)) (Fin.ext (by simp))
  have eR := singleQuantizePair d vacuumTest f hv (A.forward 0)
  have eL := singleQuantizePair d f vacuumTest (A.forward 0) hv
  change inner ℂ v' u=F 1 (fun _ => PUnit.unit) (reflectedTestPair timeFlip vacuumTest f) at eR
  change inner ℂ u v'=F 1 (fun _ => PUnit.unit) (reflectedTestPair timeFlip f vacuumTest) at eL
  rw [hRG,hVal f hFint] at eR
  rw [hLG,hVal g hGint] at eL
  exact eL.symm.trans ((inner_conj_symm _ _).symm.trans (congrArg star eR))

theorem actual_time_tube_hermitian {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F) (W : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {k : ℕ} (z : Fin k→ℂ) (x : Fin k→SpatialGap) (hz : z∈positiveProductTube k) :
    K.eval k (fun i => star (z i.rev)) (fun i => -x i.rev)=star (K.eval k z x) := by
  cases k with
  | zero =>
    rw [show (fun i => star (z (Fin.rev i)))=(Fin.elim0 : Fin 0→ℂ) from Subsingleton.elim _ _,
      show (fun i => -x (Fin.rev i))=(Fin.elim0 : Fin 0→SpatialGap) from Subsingleton.elim _ _,
      show z=(Fin.elim0 : Fin 0→ℂ) from Subsingleton.elim _ _,show x=(Fin.elim0 : Fin 0→SpatialGap) from Subsingleton.elim _ _]
    exact actual_one_point_tube_real h K hTrace
  | succ k => exact actual_time_tube_hermitian_nonempty_gaps h K W hTrace z x hz

#print axioms actual_one_point_tube_real
#print axioms actual_time_tube_hermitian
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap OSWActualTemporalBoundary
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private def wholeSlotReverse (n : ℕ) : Tuples n ≃ᵐ Tuples n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => Euclidean4) Fin.revPerm

private theorem wholeSlotReverse_apply {n : ℕ} (X : Tuples n) (i : Fin n) :
    wholeSlotReverse n X i=X i.rev := by
  have e := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n => Euclidean4) Fin.revPerm X i.rev
  change wholeSlotReverse n X i.rev.rev=X i.rev at e
  simpa only [Fin.rev_rev] using e

private theorem wholeSlotReverse_preserves (n : ℕ) : MeasurePreserving (wholeSlotReverse n) :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin n => Euclidean4) Fin.revPerm

private theorem slotReverse_index_left {k : ℕ} (i : Fin k) :
    i.succ.rev=i.rev.castSucc := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
  omega

private theorem slotReverse_index_right {k : ℕ} (i : Fin k) :
    i.castSucc.rev=i.rev.succ := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
  omega

private theorem slotReverse_time {k : ℕ} (X : Tuples (k+1)) (i : Fin k) :
    timeGaps (wholeSlotReverse (k+1) X) i=-timeGaps X i.rev := by
  simp only [timeGaps,wholeSlotReverse_apply,slotReverse_index_left,slotReverse_index_right,←Complex.ofReal_neg,neg_sub]

private theorem slotReverse_space {k : ℕ} (X : Tuples (k+1)) :
    spaceGaps (wholeSlotReverse (k+1) X)=(fun i => -spaceGaps X i.rev) := by
  funext i
  ext j
  simp only [spaceGaps,wholeSlotReverse_apply,slotReverse_index_left,slotReverse_index_right,
    PiLp.neg_apply,WithLp.ofLp_toLp,neg_sub]

private def physicalEqualCutoff {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (a : ℝ) (f : Test (k+1)) : ℂ :=
  ∫ X,K.eval k (fun i => (a:ℂ)-I*timeGaps X i) (spaceGaps X)*f X

private theorem slotReverse_adjoint {n : ℕ} (f : Test n) (X : Tuples n) :
    reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f (wholeSlotReverse n X)=star (f X) := by
  rw [reflectedAdjoint_apply]
  apply congrArg (fun Y : Tuples n => star (f Y))
  funext i
  rw [wholeSlotReverse_apply,Fin.rev_rev]
  rfl

private theorem expect_physicalEqualCutoff_adjoint {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {a : ℝ} (ha : 0<a) {k : ℕ} (f : Test (k+1)) :
    physicalEqualCutoff K a (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)=
      star (physicalEqualCutoff K a f) := by
  let G (X : Tuples (k+1)) := K.eval k (fun i => (a:ℂ)-I*timeGaps X i) (spaceGaps X)
  let g := reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f
  change (∫ X,G X*g X)=star (∫ X,G X*f X)
  rw [← (wholeSlotReverse_preserves (k+1)).integral_comp (wholeSlotReverse (k+1)).measurableEmbedding
    (fun X => G X*g X)]
  change (∫ X,G (wholeSlotReverse (k+1) X)*g (wholeSlotReverse (k+1) X))=
    Complex.conjCLE (∫ X,G X*f X)
  rw [← Complex.conjCLE.integral_comp_comm]
  apply integral_congr_ae
  exact Eventually.of_forall fun X => by
    dsimp only [g]
    rw [slotReverse_adjoint]
    change G (wholeSlotReverse (k+1) X)*star (f X)=star (G X*f X)
    have hz : (fun i : Fin k => (a:ℂ)-I*timeGaps X i)∈positiveProductTube k := by
      intro i
      simpa [timeGaps,Complex.mul_re] using ha
    have e := actual_time_tube_hermitian h K V hTrace (fun i : Fin k => (a:ℂ)-I*timeGaps X i) (spaceGaps X) hz
    have hR : (fun i : Fin k => ((a:ℂ)-I*timeGaps (wholeSlotReverse (k+1) X) i))=
        (fun i : Fin k => star ((a:ℂ)-I*timeGaps X i.rev)) := by
      funext i
      rw [slotReverse_time]
      change (a:ℂ)-I*(-timeGaps X i.rev)=(starRingEnd ℂ) ((a:ℂ)-I*timeGaps X i.rev)
      rw [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
      rw [show (starRingEnd ℂ) (timeGaps X i.rev)=timeGaps X i.rev by exact Complex.conj_ofReal _]
      ring
    change K.eval k (fun i => (a:ℂ)-I*timeGaps (wholeSlotReverse (k+1) X) i)
      (spaceGaps (wholeSlotReverse (k+1) X))*star (f X)=star (G X*f X)
    rw [hR,slotReverse_space,e,star_mul]
    change star (G X)*star (f X)=star (f X)*star (G X)
    exact mul_comm _ _

/-- The actual absolute Wick boundary has the Borchers involution on
the original nonseparated Schwartz tests in every positive degree.
The joint limit permits the common ray used in this identity. -/
theorem actual_absolute_Wick_hermitian {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    (W : ScalarFamily)
    (hW : ∀ (k : ℕ) (f : Test (k+1)),
      Tendsto (fun e : Fin k→ℝ =>
        ∫ x,K.eval k (fun i => (e i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) (fun _ => PUnit.unit) f))) :
    ∀ k (f : Test (k+1)),W (k+1) (fun _ => PUnit.unit)
      (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)=star (W (k+1) (fun _ => PUnit.unit) f) := by
  intro k f
  let g := reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f
  have h1 : Tendsto (fun a => physicalEqualCutoff K a g) (𝓝[>] (0:ℝ))
      (𝓝 (W (k+1) (fun _ => PUnit.unit) g)) :=
    (hW k g).comp (constantCutoff_tendsto k)
  have h2 : Tendsto (fun a => star (physicalEqualCutoff K a f)) (𝓝[>] (0:ℝ))
      (𝓝 (star (W (k+1) (fun _ => PUnit.unit) f))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp ((hW k f).comp (constantCutoff_tendsto k))
  apply tendsto_nhds_unique h1
  apply h2.congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with a ha
  exact (expect_physicalEqualCutoff_adjoint h V hTrace ha f).symm

#print axioms actual_absolute_Wick_hermitian
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap OSWActualTemporalBoundary
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private theorem regulatedSmearedPacket_add {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m : ℕ} (f g : Test (m+1)) {a : ℝ} (ha : 0<a) :
    regulatedSmearedPacket h V (f+g) a=regulatedSmearedPacket h V f a+regulatedSmearedPacket h V g a := by
  have ha' : 0<Real.toNNReal a := Real.toNNReal_pos.mpr ha
  unfold regulatedSmearedPacket
  simp only [SchwartzMap.add_apply,add_smul]
  exact integral_add (actual_physical_packet_smeared_integrable h V hTrace ha' f)
    (actual_physical_packet_smeared_integrable h V hTrace ha' g)

private theorem regulatedSmearedPacket_smul {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    {m : ℕ} (c : ℂ) (f : Test (m+1)) (a : ℝ) :
    regulatedSmearedPacket h V (c•f) a=c•regulatedSmearedPacket h V f a := by
  unfold regulatedSmearedPacket
  simp_rw [SchwartzMap.smul_apply,smul_eq_mul,mul_smul]
  exact integral_smul c _

private def strongPacketLinear {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m : ℕ} (q : Test (m+1)→Hilb h.reflectedTimeData)
    (hq : ∀ f,Tendsto (regulatedSmearedPacket h V f) (𝓝[>] (0:ℝ)) (𝓝 (q f))) :
    Test (m+1)→ₗ[ℂ]Hilb h.reflectedTimeData where
  toFun := q
  map_add' f g := by
    apply tendsto_nhds_unique (hq (f+g))
    apply ((hq f).add (hq g)).congr'
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with a ha
    exact (regulatedSmearedPacket_add h V hTrace f g ha).symm
  map_smul' c f := by
    change q (c•f)=c•q f
    apply tendsto_nhds_unique (hq (c•f))
    apply (tendsto_const_nhds.smul (hq f)).congr'
    exact Eventually.of_forall fun a => (regulatedSmearedPacket_smul h V c f a).symm

private def scalarVacuumMap {F : ScalarFamily} (d : ReflectedOSTimeData F) : Test 0→ₗ[ℂ]Hilb d where
  toFun f := f 0 • intrinsicVacuum d
  map_add' f g := by simp only [SchwartzMap.add_apply,add_smul]
  map_smul' c f := by simp only [SchwartzMap.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]

private def recastWickTest {m n : ℕ} (e : m=n) (f : Test n) : Test m :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => Euclidean4) (finCongr e)) f

private theorem recastWickTest_apply {m n : ℕ} (e : m=n) (f : Test n) (X : Tuples m) :
    recastWickTest e f X=f (fun j => X (Fin.cast e.symm j)) := rfl

private theorem recastWickTest_eval (W : ScalarFamily) {m n : ℕ} (e : m=n) (f : Test n) :
    W m (fun _ => PUnit.unit) (recastWickTest e f)=W n (fun _ => PUnit.unit) f := by
  subst n
  apply congrArg (W m (fun _ => PUnit.unit))
  ext X
  rw [recastWickTest_apply]
  rfl

private theorem adjoint_zero_scalar (f : Test 0) (X : Tuples 0) :
    reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f X=star (f 0) := by
  rw [reflectedAdjoint_apply]
  apply congrArg (fun Y : Tuples 0 => star (f Y))
  funext i
  exact i.elim0

private theorem zeroLeftAbsolutePair {n : ℕ} (f : Test 0) (g : Test n) :
    recastWickTest (Nat.zero_add n).symm
      (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f) g)=star (f 0)•g := by
  ext X
  rw [recastWickTest_apply,combineTests_apply,adjoint_zero_scalar,SchwartzMap.smul_apply,smul_eq_mul]
  congr 1
  apply congrArg (fun Y : Tuples n => g Y)
  funext i
  exact congrArg X (Fin.ext (by simp))

private theorem zeroRightAbsolutePair {n : ℕ} (f : Test n) (g : Test 0) :
    (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f) g : Test n)
      =g 0 • reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f := by
  ext X
  rw [combineTests_apply,SchwartzMap.smul_apply,smul_eq_mul]
  have e : (fun j : Fin 0 => X (Fin.natAdd n j))=0 := funext fun j => j.elim0
  rw [e,mul_comm]
  congr 1

#print axioms strongPacketLinear
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap OSWActualTemporalBoundary
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private def absoluteTemporalShift {n : ℕ} (s : ℝ) (X : Tuples n) : Tuples n :=
  fun i => X i+timeVector s

private theorem absoluteTemporalShift_timeGaps {m : ℕ} (s : ℝ) (X : Tuples (m+1)) :
    timeGaps (absoluteTemporalShift s X)=timeGaps X := by
  funext i
  simp only [absoluteTemporalShift,timeGaps,PiLp.add_apply,add_sub_add_right_eq_sub]

private theorem absoluteTemporalShift_spaceGaps {m : ℕ} (s : ℝ) (X : Tuples (m+1)) :
    spaceGaps (absoluteTemporalShift s X)=spaceGaps X := by
  funext i
  ext j
  simp only [absoluteTemporalShift,spaceGaps,PiLp.add_apply,WithLp.ofLp_toLp,add_sub_add_right_eq_sub]

private theorem packetPhysicalAnchor_temporalShift {m : ℕ} (s : ℝ) (X : Tuples (m+1)) :
    packetPhysicalAnchor (absoluteTemporalShift s X)=packetPhysicalAnchor X := by
  apply Prod.ext
  · ext i
    change X 0 i.succ+timeVector s i.succ=X 0 i.succ
    simp [timeVector,EuclideanSpace.single]
  · exact absoluteTemporalShift_spaceGaps s X

private theorem packetPhysicalTimes_temporalShift {m : ℕ} (a : ℝ≥0) (s : ℝ) (X : Tuples (m+1)) :
    packetPhysicalTimes a (absoluteTemporalShift s X)=packetPhysicalTimes a X := by
  unfold packetPhysicalTimes
  rw [absoluteTemporalShift_timeGaps]

theorem actual_physical_packet_time_intertwines {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K) {m : ℕ}
    (a : ℝ≥0) (s : ℝ) (X : Tuples (m+1)) :
    physicalSpacetimePacket h V a (absoluteTemporalShift s X)=
      intrinsicPhysicalTime h.reflectedTimeData s (physicalSpacetimePacket h V a X) := by
  unfold physicalSpacetimePacket
  have h0 : absoluteTemporalShift s X 0 0=s+X 0 0 := by
    change X 0 0+timeVector s 0=s+X 0 0
    simp [timeVector,EuclideanSpace.single,add_comm]
  rw [packetPhysicalAnchor_temporalShift,packetPhysicalTimes_temporalShift,h0,
    intrinsicPhysicalTime_add,mul_apply_eq_comp]

private theorem temporalShift_test {m : ℕ} (s : ℝ) (f : Test m) (X : Tuples m) :
    translationTest m (-timeVector s) f (absoluteTemporalShift s X)=f X := by
  rw [translationTest_apply]
  apply congrArg (fun Y : Tuples m => f Y)
  funext i
  simp [absoluteTemporalShift]

/-- The exact active time translation on absolute Schwartz arguments
is intertwined by the already constructed intrinsic physical phase.
The pullback uses f(x−t) because the source translation action is f(x+a). -/
theorem actual_regulated_smeared_packet_time_intertwines {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m : ℕ} (s : ℝ) (f : Test (m+1)) {a : ℝ} (ha : 0<a) :
    regulatedSmearedPacket h V (translationTest (m+1) (-timeVector s) f) a=
      intrinsicPhysicalTime h.reflectedTimeData s (regulatedSmearedPacket h V f a) := by
  letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
    rw [←(EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    infer_instance
  letI : (volume : Measure (Tuples (m+1))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let d := h.reflectedTimeData
  let L := intrinsicPhysicalTime d s
  let g := translationTest (m+1) (-timeVector s) f
  have ha' : 0<Real.toNNReal a := Real.toNNReal_pos.mpr ha
  have hf := actual_physical_packet_smeared_integrable h V hTrace ha' f
  change (∫ X,g X • physicalSpacetimePacket h V (Real.toNNReal a) X)=
    L (∫ X,f X • physicalSpacetimePacket h V (Real.toNNReal a) X)
  rw [← L.integral_comp_comm hf]
  let G (X : Tuples (m+1)) := g X • physicalSpacetimePacket h V (Real.toNNReal a) X
  have hShift : (∫ X,G (absoluteTemporalShift s X)) = ∫ X,G X :=
    integral_add_right_eq_self G (fun _ : Fin (m+1) => timeVector s)
  change (∫ X,G X)=_
  rw [←hShift]
  apply integral_congr_ae
  exact Eventually.of_forall fun X => by
    dsimp only [G,g,L,d]
    rw [temporalShift_test,actual_physical_packet_time_intertwines,map_smul]

/-- Boundary intertwining on the same Hilbert space as the exact
mixed Wightman Gram. Both boundary vectors are genuine strong limits. -/
theorem actual_boundary_packet_time_intertwines {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {m : ℕ} (s : ℝ) (f : Test (m+1)) {u v : Hilb h.reflectedTimeData}
    (hu : Tendsto (regulatedSmearedPacket h V f) (𝓝[>] (0:ℝ)) (𝓝 u))
    (hv : Tendsto (regulatedSmearedPacket h V (translationTest (m+1) (-timeVector s) f))
      (𝓝[>] (0:ℝ)) (𝓝 v)) :
    v=intrinsicPhysicalTime h.reflectedTimeData s u := by
  apply tendsto_nhds_unique hv
  apply (((intrinsicPhysicalTime h.reflectedTimeData s).continuous.continuousAt (x:=u)).tendsto.comp hu).congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with a ha
  exact (actual_regulated_smeared_packet_time_intertwines h V hTrace s f ha).symm

#print axioms actual_boundary_packet_time_intertwines
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap FourierTransform InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
namespace OSWPointJetsComplex

private abbrev OneTime := EuclideanSpace ℝ (Fin 1)

private theorem finOneZero (i : Fin 1) : i=0 := by
  apply Fin.ext
  simp

private def oneTimeEquiv : ℝ ≃ₗᵢ[ℝ] OneTime :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun t => EuclideanSpace.single 0 t
          map_add' := by
            intro s t
            ext i
            rw [finOneZero i]
            simp [EuclideanSpace.single]
          map_smul' := by
            intro c t
            ext i
            rw [finOneZero i]
            simp [EuclideanSpace.single] }
      norm_map' := by intro t; simp [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs] }
    (by
      intro z
      refine ⟨z 0,?_⟩
      ext i
      rw [finOneZero i]
      simp [EuclideanSpace.single])

private theorem oneTimeEquiv_coord (t : ℝ) : oneTimeEquiv t 0=t := by
  change (EuclideanSpace.single (0 : Fin 1) t) 0=t
  simp [EuclideanSpace.single]

private theorem oneTimeEquiv_symm (z : OneTime) : oneTimeEquiv.symm z=z 0 := by
  have e := congrArg (fun w : OneTime => w 0) (oneTimeEquiv.apply_symm_apply z)
  simpa only [oneTimeEquiv_coord] using e

private def oneTimeTest (g : 𝓢(ℝ,ℂ)) : 𝓢(OneTime,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ oneTimeEquiv.symm.toContinuousLinearEquiv g

private theorem oneTimeTest_apply (g : 𝓢(ℝ,ℂ)) (z : OneTime) :
    oneTimeTest g z=g (z 0) := by
  change g (oneTimeEquiv.symm z)=_
  rw [oneTimeEquiv_symm]

private theorem oneTimeTest_fourier (g : 𝓢(ℝ,ℂ)) (t : ℝ) :
    (𝓕 (oneTimeTest g)) (oneTimeEquiv t)=(𝓕 g) t := by
  change 𝓕 (oneTimeTest g : OneTime→ℂ) (oneTimeEquiv t)=𝓕 (g : ℝ→ℂ) t
  rw [Real.fourier_eq',Real.fourier_eq']
  let P (z : OneTime) := Complex.exp (↑(-2*Real.pi*inner ℝ z (oneTimeEquiv t))*I) • oneTimeTest g z
  change (∫ z,P z)=_
  rw [←oneTimeEquiv.measurePreserving.integral_comp oneTimeEquiv.toHomeomorph.measurableEmbedding P]
  simp only [P,oneTimeEquiv.inner_map_map,oneTimeTest_apply,oneTimeEquiv_coord]

private theorem oneTimeTest_inv_fourier_neg (g : 𝓢(ℝ,ℂ)) (t : ℝ) :
    (𝓕⁻ (oneTimeTest g)) (oneTimeEquiv (-t))=(𝓕 g) t := by
  rw [SchwartzMap.fourierInv_apply_eq]
  change (𝓕 (oneTimeTest g)) (-(oneTimeEquiv (-t)))=(𝓕 g) t
  have e : -(oneTimeEquiv (-t))=oneTimeEquiv t :=
    (congrArg (fun x : OneTime => -x) (oneTimeEquiv.toLinearEquiv.map_neg t)).trans (neg_neg _)
  rw [e,oneTimeTest_fourier]

/-- The actual OS Hilbert physical phase has nonnegative temporal
spectrum with the Minkowski Fourier sign. The Core proof uses the
opposite phase and the inverse Fourier transform; the one-dimensional
isometry and time reversal here account for both signs explicitly. -/
theorem intrinsicPhysicalTime_positive_energy {F : ScalarFamily} (d : ReflectedOSTimeData F)
    (u v : Hilb d) (g : 𝓢(ℝ,ℂ)) (hg : ∀ p ≥ 0,g p=0) :
    (∫ t : ℝ,(𝓕 g) t * inner ℂ u (intrinsicPhysicalTime d t v))=0 := by
  let T := intrinsicT d 1
  let hT := intrinsicT_isPositive d 1
  let hn := intrinsicT_norm d 1
  let A : Fin 1→ Hilb d →L[ℂ]Hilb d := fun _ => 1
  let C (z : OneTime) := coefficient T hT hn 0 u v 1 A z
  have hC (t : ℝ) : C (oneTimeEquiv (-t))=inner ℂ u (intrinsicPhysicalTime d t v) := by
    have e : (0:ℂ)+(((-t):ℝ):ℂ)*I=-I*(t:ℂ) := by push_cast; ring
    simp [C,coefficient,wordVector,A,oneTimeEquiv_coord,intrinsicPhysicalTime,intrinsicHol,T]
    rw [mul_comm (t:ℂ) I]
  have hv : ∀ p : Fin 1→ℝ,(∀ i,0≤p i) → oneTimeTest g (WithLp.toLp 2 p)=0 := by
    intro p hp
    rw [oneTimeTest_apply]
    exact hg _ (hp 0)
  have hzero := boundary_vanish T hT hn u v 1 A (oneTimeTest g) hv
  let E := (LinearIsometryEquiv.neg ℝ (E:=ℝ)).trans oneTimeEquiv
  let J (z : OneTime) := (𝓕⁻ (oneTimeTest g)) z*C z
  calc
    _ = ∫ t : ℝ,J (E t) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change (𝓕 g) t * inner ℂ u (intrinsicPhysicalTime d t v)=
          (𝓕⁻ (oneTimeTest g)) (oneTimeEquiv (-t))*C (oneTimeEquiv (-t))
        rw [oneTimeTest_inv_fourier_neg,hC]
    _ = ∫ z,J z := E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding J
    _ = 0 := hzero

#print axioms intrinsicPhysicalTime_positive_energy
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap OSWActualTemporalBoundary
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

def IsAbsoluteWickBoundary {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) (W : ScalarFamily) : Prop :=
  ∀ (k : ℕ) (f : Test (k+1)),
    Tendsto (fun e : Fin k→ℝ =>
      ∫ x,K.eval k (fun i => (e i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) (fun _ => PUnit.unit) f))

set_option genSizeOf false in
structure ActualWickBorchersGram (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : ScalarFamily) where
  vacuum_values : ∀ f : Test 0,W 0 (fun _ => PUnit.unit) f=f 0
  hermitian : ∀ n (f : Test n),
    W n (fun _ => PUnit.unit) (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)=
      star (W n (fun _ => PUnit.unit) f)
  q : ∀ n,Test n→ₗ[ℂ]H
  timeAction : ℝ→ (H→L[ℂ]H)
  time_covariance : ∀ s n (f : Test n),
    q n (translationTest n (-timeVector s) f)=timeAction s (q n f)
  positive_time_energy : ∀ (u v : H) (g : 𝓢(ℝ,ℂ)), (∀ p ≥ 0,g p=0) →
    (∫ t : ℝ,(𝓕 g) t * inner ℂ u (timeAction t v))=0
  gram : ∀ m n (f : Test m) (g : Test n),
    inner ℂ (q m f) (q n g)=W (m+n) (fun _ => PUnit.unit)
      (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f) g)


private theorem regulatedSmearedPacket_spatial_intertwines {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    (a : Euclidean4) (S : Hilb h.reflectedTimeData→L[ℂ]Hilb h.reflectedTimeData)
    (hS : ∀ (m : ℕ) (e : ℝ≥0), 0<e → ∀ (X : Tuples (m+1)),
      S (physicalSpacetimePacket h V e X)=physicalSpacetimePacket h V e (X-(fun _=>a)))
    {m : ℕ} (f : Test (m+1)) {e : ℝ} (he : 0<e) :
    S (regulatedSmearedPacket h V f e)=regulatedSmearedPacket h V (translationTest (m+1) a f) e := by
  letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
    rw [←(EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    infer_instance
  letI : (volume : Measure (Tuples (m+1))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let p (X : Tuples (m+1)) := physicalSpacetimePacket h V (Real.toNNReal e) X
  let A : Tuples (m+1) := fun _=>a
  let g := translationTest (m+1) a f
  have hη : 0<Real.toNNReal e := Real.toNNReal_pos.mpr he
  have hi : Integrable (fun X => f X • p X) := actual_physical_packet_smeared_integrable h V hTrace hη f
  change S (∫ X,f X • p X)=(∫ X,g X • p X)
  rw [←S.integral_comp_comm hi]
  have hG (X : Tuples (m+1)) : S (f X • p X)=g (X-A) • p (X-A) := by
    rw [map_smul,hS m _ hη]
    change f X • p (X-A)=g (X-A) • p (X-A)
    have hh : g (X-A)=f X := by
      rw [show g (X-A)=f (fun j=>(X-A) j+a) from translationTest_apply (m+1) a f (X-A)]
      congr 1
      funext j
      change X j-a+a=X j
      exact sub_add_cancel _ _
    rw [hh]
  simp_rw [hG,sub_eq_add_neg]
  exact integral_add_right_eq_self (μ:=(volume : Measure (Tuples (m+1)))) (fun X=>g X • p X) (-A)

set_option maxHeartbeats 1200000 in
/-- The actual jointly regulated absolute Wightman boundary has a
normalized and Hermitian Hilbert Gram on all Schwartz degrees and
every mixed pair, including the true vacuum degree. -/
theorem actual_Wick_borchers_gram_with_transport {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x) :
    ∃ W : ScalarFamily, IsAbsoluteWickBoundary K W ∧
      ∃ G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W,
        G.timeAction=intrinsicPhysicalTime h.reflectedTimeData ∧
        G.q 0 vacuumTest=intrinsicVacuum h.reflectedTimeData ∧
        ∀ (a : Euclidean4) (S : Hilb h.reflectedTimeData→L[ℂ]Hilb h.reflectedTimeData),
          S (intrinsicVacuum h.reflectedTimeData)=intrinsicVacuum h.reflectedTimeData →
          (∀ (m : ℕ) (e : ℝ≥0),0<e → ∀ (X : Tuples (m+1)),
            S (physicalSpacetimePacket h V e X)=physicalSpacetimePacket h V e (X-(fun _=>a))) →
          ∀ n (f : Test n), G.q n (translationTest n a f)=S (G.q n f) := by
  obtain ⟨W,h0,hW⟩ := actual_absolute_Wick_boundary K
  obtain ⟨Q,hLimit,hMixed⟩ := actual_positive_degree_boundary_vectors h V hTrace W hW
  let d := h.reflectedTimeData
  let Ω := intrinsicVacuum d
  let q : ∀ n,Test n→ₗ[ℂ]Hilb d := fun n =>
    match n with
    | 0 => scalarVacuumMap d
    | m+1 => strongPacketLinear h V hTrace (Q m) (hLimit m)
  have hUnit : inner ℂ Ω Ω=1 := by
    simp only [Ω,inner_self_eq_norm_sq_to_K,intrinsicVacuum_norm,RCLike.ofReal_one,one_pow]
  have hAd (n : ℕ) (f : Test n) :
      W n (fun _ => PUnit.unit) (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)=
        star (W n (fun _ => PUnit.unit) f) := by
    cases n with
    | zero => rw [h0,h0,adjoint_zero_scalar]
    | succ n => exact actual_absolute_Wick_hermitian h V hTrace W hW n f
  have hVac (n : ℕ) (f : Test n) : inner ℂ Ω (q n f)=W n (fun _ => PUnit.unit) f := by
    cases n with
    | zero =>
      change inner ℂ Ω (f 0 • Ω)=W 0 (fun _ => PUnit.unit) f
      rw [inner_smul_right,hUnit,mul_one,h0]
    | succ n => exact actual_boundary_packet_vacuum h V hTrace f (hLimit n f) (hW n f)
  have hTime (s : ℝ) (n : ℕ) (f : Test n) :
      q n (translationTest n (-timeVector s) f)=intrinsicPhysicalTime d s (q n f) := by
    cases n with
    | zero =>
      change (translationTest 0 (-timeVector s) f) 0 • Ω=
        intrinsicPhysicalTime d s (f 0 • Ω)
      rw [map_smul,intrinsicPhysicalTime_vacuum,translationTest_apply]
      have e : (fun j : Fin 0 => (0 : Tuples 0) j + -timeVector s)=(0:Tuples 0) :=
        funext fun j => j.elim0
      rw [e]
    | succ n =>
      exact actual_boundary_packet_time_intertwines h V hTrace s f (hLimit n f) (hLimit n _)

  have hVac0 : q 0 vacuumTest=Ω := by
    change vacuumTest (0:Tuples 0) • Ω=Ω
    rw [vacuumTest_apply,one_smul]
  have hSpatial (a : Euclidean4) (S : Hilb d→L[ℂ]Hilb d)
      (hv : S Ω=Ω)
      (hS : ∀ (m : ℕ) (e : ℝ≥0),0<e → ∀ (X : Tuples (m+1)),
        S (physicalSpacetimePacket h V e X)=physicalSpacetimePacket h V e (X-(fun _=>a)))
      (n : ℕ) (f : Test n) :
      q n (translationTest n a f) = S (q n f) := by
    cases n with
    | zero =>
      change (translationTest 0 a f) 0 • Ω=S (f 0 • Ω)
      rw [map_smul,hv,translationTest_apply]
      have e : (fun j : Fin 0 => (0 : Tuples 0) j + a)=(0:Tuples 0) :=
        funext fun j => j.elim0
      rw [e]
    | succ n =>
      change Q n (translationTest (n+1) a f)=S (Q n f)
      apply tendsto_nhds_unique (hLimit n (translationTest (n+1) a f))
      apply ((S.continuous.tendsto (Q n f)).comp (hLimit n f)).congr'
      filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with e he
      exact regulatedSmearedPacket_spatial_intertwines h V hTrace a S hS f he
  refine ⟨W,hW,⟨h0 (fun _ => PUnit.unit),hAd,q,intrinsicPhysicalTime d,hTime,
    intrinsicPhysicalTime_positive_energy d,?_⟩,rfl,hVac0,hSpatial⟩
  intro m n f g
  let f' := reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f
  change inner ℂ (q m f) (q n g)=W (m+n) (fun _ => PUnit.unit) (combineTests f' g)
  cases m with
  | zero =>
    rw [← recastWickTest_eval W (Nat.zero_add n).symm,zeroLeftAbsolutePair,map_smul]
    change inner ℂ (f 0 • Ω) (q n g)=star (f 0)*W n (fun _ => PUnit.unit) g
    rw [inner_smul_left,hVac]
    rfl
  | succ m =>
    cases n with
    | zero =>
      rw [zeroRightAbsolutePair,map_smul,hAd]
      change inner ℂ (q (m+1) f) (g 0 • Ω)=g 0 * star (W (m+1) (fun _ => PUnit.unit) f)
      rw [inner_smul_right,←hVac]
      exact congrArg (fun c : ℂ => g 0*c) (inner_conj_symm _ _).symm
    | succ n =>
      rw [← recastWickTest_eval W (show (m+(n+1))+1=(m+1)+(n+1) by omega)]
      exact hMixed f g

theorem actual_Wick_borchers_gram_with_intrinsic_time {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x) :
    ∃ W : ScalarFamily, IsAbsoluteWickBoundary K W ∧
      ∃ G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W,
        G.timeAction=intrinsicPhysicalTime h.reflectedTimeData := by
  obtain ⟨W,hW,G,hTime,_,_⟩ := actual_Wick_borchers_gram_with_transport h V hTrace
  exact ⟨W,hW,G,hTime⟩

#print axioms actual_Wick_borchers_gram_with_transport

theorem actual_Wick_borchers_gram {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x) :
    ∃ W : ScalarFamily, IsAbsoluteWickBoundary K W ∧ Nonempty (ActualWickBorchersGram (Hilb h.reflectedTimeData) W) := by
  obtain ⟨W,hW,G,_⟩ := actual_Wick_borchers_gram_with_intrinsic_time h V hTrace
  exact ⟨W,hW,⟨G⟩⟩

#print axioms actual_Wick_borchers_gram_with_intrinsic_time

theorem corrected_OSII_genuine_Wick_normalized_gram {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ K : TemperedSchwingerTimeTube F, ∃ W : ScalarFamily,
      IsAbsoluteWickBoundary K W ∧ Nonempty (ActualWickBorchersGram (Hilb h.reflectedTimeData) W) := by
  obtain ⟨K,hHol,hTrace⟩ := corrected_OSII_tempered_time_tube_with_real_trace h.analyticInput
  obtain ⟨V⟩ := actual_native_whole_time_states h.analyticInput K hHol hTrace
  exact ⟨K,actual_Wick_borchers_gram h V hTrace⟩

#print axioms corrected_OSII_genuine_Wick_normalized_gram


/-- Changing only the spatial anchor and interchanging the already
constructed physical time action gives covariance of the same native
regularized spacetime packet. -/
theorem physicalSpacetimePacket_spatial_shift {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (V : NativeWholeTimeStates h.analyticInput K)
    (a : Euclidean4) (ha : a 0=0) (S : Hilb h.reflectedTimeData→L[ℂ]Hilb h.reflectedTimeData)
    (hT : ∀ t x, S (intrinsicPhysicalTime h.reflectedTimeData t x)=
      intrinsicPhysicalTime h.reflectedTimeData t (S x))
    (hP : ∀ (m : ℕ) (e : ℝ≥0), 0<e → ∀ (p : PacketSpace m) (z : Fin m→ℂ),
        z∈positiveProductTube m →
        S (V.val m e p z)=V.val m e (p.1-WithLp.toLp 2 (fun j : Fin 3=>a j.succ),p.2) z)
    (m : ℕ) (e : ℝ≥0) (he : 0<e) (X : Tuples (m+1)) :
    S (physicalSpacetimePacket h V e X)=physicalSpacetimePacket h V e (X-(fun _=>a)) := by
  let Y : Tuples (m+1) := X-(fun _=>a)
  have hT0 : Y 0 0=X 0 0 := by change (X 0-a) 0=X 0 0; simp [PiLp.sub_apply,ha]
  have hTimes : packetPhysicalTimes e Y=packetPhysicalTimes e X := by
    funext j
    simp only [packetPhysicalTimes,timeGaps,Y,Pi.sub_apply,PiLp.sub_apply,sub_sub_sub_cancel_right]
  have hAnchor : packetPhysicalAnchor Y=
      ((packetPhysicalAnchor X).1-WithLp.toLp 2 (fun j : Fin 3=>a j.succ),(packetPhysicalAnchor X).2) := by
    apply Prod.ext
    · ext j
      rfl
    · funext i
      ext j
      simp [packetPhysicalAnchor,spaceGaps,Y,PiLp.sub_apply,sub_sub_sub_cancel_right]
  rw [physicalSpacetimePacket,physicalSpacetimePacket,hT]
  change _=intrinsicPhysicalTime h.reflectedTimeData (Y 0 0) (V.val m e (packetPhysicalAnchor Y) (packetPhysicalTimes e Y))
  rw [hP m e he _ _ (packetPhysicalTimes_mem he X),hT0,hTimes,hAnchor]

/-- Ordinary spacelike-axis clustering of the true scalar family, on
arbitrary nonseparated Schwartz tests in each block. -/
def ActualSpatialWightmanCluster (W : ScalarFamily) : Prop :=
  ∀ (m n : ℕ) (f : Test m) (g : Test n) (a : Euclidean4), a 0=0 → a≠0 →
    Tendsto (fun r : ℝ => W (m+n) (fun _=>PUnit.unit)
      (combineTests f (translationTest n (r • a) g))) atTop
      (𝓝 (W m (fun _=>PUnit.unit) f*W n (fun _=>PUnit.unit) g))

/-- Transfer the actual weak vacuum limit of spatial translations into
the distributions by the same degree-wise Hilbert vectors whose Gram
was computed from the genuine mixed joint boundary. -/
theorem actual_Wick_spatial_cluster_from_gram {F W : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W)
    (hVac : G.q 0 vacuumTest=intrinsicVacuum h.reflectedTimeData)
    (S : (a : Euclidean4)→a 0=0→(Hilb h.reflectedTimeData→L[ℂ]Hilb h.reflectedTimeData))
    (hS : ∀ a ha n (f : Test n), G.q n (translationTest n a f)=S a ha (G.q n f))
    (hWeak : ∀ (a : Euclidean4) (ha : a 0=0), a≠0 → ∀ x y : Hilb h.reflectedTimeData,
      Tendsto (fun r : ℝ => inner ℂ x (S (r • a) (by simp [PiLp.smul_apply,ha]) y)) atTop
        (𝓝 (inner ℂ x (intrinsicVacuum h.reflectedTimeData) *
          inner ℂ (intrinsicVacuum h.reflectedTimeData) y))) :
    ActualSpatialWightmanCluster W := by
  intro m n f g a ha hne
  let D {j : ℕ} (u : Test j) := reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) u
  have hD {j : ℕ} (u : Test j) : D (D u)=u := by
    ext X
    simp [D,reflectedAdjoint_apply]
  have hvLeft : inner ℂ (G.q m (D f)) (intrinsicVacuum h.reflectedTimeData)=W m (fun _=>PUnit.unit) f := by
    rw [←hVac,G.gram,zeroRightAbsolutePair]
    simp [vacuumTest_apply,D,hD]
  have hvRight : inner ℂ (intrinsicVacuum h.reflectedTimeData) (G.q n g)=W n (fun _=>PUnit.unit) g := by
    rw [←hVac,G.gram,← recastWickTest_eval W (Nat.zero_add n).symm,zeroLeftAbsolutePair]
    simp [vacuumTest_apply]
  have ht := hWeak a ha hne (G.q m (D f)) (G.q n g)
  have e (r : ℝ) : W (m+n) (fun _=>PUnit.unit)
      (combineTests f (translationTest n (r • a) g)) =
      inner ℂ (G.q m (D f)) (S (r • a) (by simp [PiLp.smul_apply,ha]) (G.q n g)) := by
    rw [←hS,G.gram]
    change _=W (m+n) (fun _=>PUnit.unit) (combineTests (D (D f)) (translationTest n (r • a) g))
    rw [hD]
  rw [hvLeft,hvRight] at ht
  exact ht.congr (fun r=>(e r).symm)

#print axioms physicalSpacetimePacket_spatial_shift
#print axioms actual_Wick_spatial_cluster_from_gram

end OSWPointJetsComplex
