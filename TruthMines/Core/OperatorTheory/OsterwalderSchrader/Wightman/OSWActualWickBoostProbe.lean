
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualRealWardProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWCompactWardProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWCompactHolProbe

noncomputable section
open Set Filter MeasureTheory Complex LineDeriv
open scoped Topology BigOperators SchwartzMap LineDeriv
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWRotatedCut OSWForwardAtlas OSWActualRealRotation OSWAbsoluteNormalization OSWPointJetsComplex OSWActualTemporalBoundary

namespace OSWWickBoost

def coordinate {n : ℕ} (i : Fin n) (j : Fin 4) : Tuples n →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.proj i)

def slotAxis {n : ℕ} (i : Fin n) (j : Fin 4) : Tuples n :=
  Pi.single i (EuclideanSpace.single j 1)

@[simp] theorem coordinate_apply {n : ℕ} (i : Fin n) (j : Fin 4) (X : Tuples n) :
    coordinate i j X = X i j := rfl

@[simp] theorem slotAxis_apply {n : ℕ} (i j : Fin n) (b c : Fin 4) :
    slotAxis i b j c = if i=j ∧ b=c then 1 else 0 := by
  unfold slotAxis
  by_cases hij : i=j
  · subst j
    by_cases hbc : b=c
    · subst c
      simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single,hbc,Ne.symm hbc]
  · simp [Pi.single_eq_of_ne (Ne.symm hij),hij]

private def timeDilation (r : ℝ) : Euclidean4 →L[ℝ] Euclidean4 :=
  ContinuousLinearMap.id ℝ _ + (r-1) • (EuclideanSpace.proj (0:Fin 4)).smulRight timeAxis

private def absoluteDilation (n : ℕ) (r : ℝ) : Tuples n→L[ℝ]Tuples n :=
  ContinuousLinearMap.pi fun i => (timeDilation r).comp (ContinuousLinearMap.proj i)

private def affineTime (n : ℕ) (e r : ℝ) (X : Tuples n) : Tuples n :=
  absoluteDilation n r X + fun i => (e*(i.val:ℝ)) • timeAxis

@[simp] private theorem absoluteDilation_apply_zero (n : ℕ) (r : ℝ) (X : Tuples n) (i : Fin n) :
    absoluteDilation n r X i 0 = r*X i 0 := by
  change timeDilation r (X i) 0 = _
  simp [timeDilation,timeAxis,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply]
  ring

@[simp] private theorem absoluteDilation_apply_succ (n : ℕ) (r : ℝ) (X : Tuples n) (i : Fin n) (j : Fin 3) :
    absoluteDilation n r X i j.succ = X i j.succ := by
  change timeDilation r (X i) j.succ = _
  simp [timeDilation,timeAxis,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply]

@[simp] private theorem affineTime_apply_zero (n : ℕ) (e r : ℝ) (X : Tuples n) (i : Fin n) :
    affineTime n e r X i 0 = e*(i.val:ℝ)+r*X i 0 := by
  simp [affineTime,timeAxis,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply,add_comm]

@[simp] private theorem affineTime_apply_succ (n : ℕ) (e r : ℝ) (X : Tuples n) (i : Fin n) (j : Fin 3) :
    affineTime n e r X i j.succ = X i j.succ := by
  simp [affineTime,timeAxis,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply]

private def complexGaps {k : ℕ} (e : ℝ) (z : ℂ) (X : Tuples (k+1)) : Fin k→ℂ :=
  fun i => (e:ℂ) + z * timeGaps X i

private theorem affineTime_gaps (k : ℕ) (e r : ℝ) (X : Tuples (k+1)) :
    timeGaps (affineTime (k+1) e r X) = complexGaps e r X ∧
      spaceGaps (affineTime (k+1) e r X) = spaceGaps X := by
  constructor
  · funext i
    simp only [timeGaps,complexGaps,affineTime_apply_zero,Fin.val_succ,Fin.val_castSucc,
      Nat.cast_add,Nat.cast_one]
    push_cast
    ring
  · funext i
    ext j
    simp [spaceGaps]

private def wardVector {n : ℕ} (b : Fin 3) : Fin n ⊕ Fin n → Tuples n
  | .inl i => slotAxis i 0
  | .inr i => slotAxis i b.succ

private def wardCoefficient {n : ℕ} (b : Fin 3) (e r : ℝ) :
    Fin n ⊕ Fin n → Tuples n → ℝ
  | .inl i => coordinate i b.succ
  | .inr i => fun X => -r*(e*(i.val:ℝ)+r*coordinate i 0 X)

private theorem wardCoefficient_diff {n : ℕ} (b : Fin 3) (e r : ℝ) (i : Fin n ⊕ Fin n) :
    ContDiff ℝ 1 (wardCoefficient b e r i) := by
  cases i with
  | inl i => exact (coordinate i b.succ).contDiff
  | inr i =>
    change ContDiff ℝ 1 (fun X : Tuples n => -r*(e*(i.val:ℝ)+r*coordinate i 0 X))
    fun_prop

private theorem wardCoefficient_directional_zero {n : ℕ} (b : Fin 3) (e r : ℝ) (i : Fin n ⊕ Fin n)
    (X : Tuples n) : fderiv ℝ (wardCoefficient b e r i) X (wardVector b i)=0 := by
  cases i with
  | inl i =>
    change fderiv ℝ (coordinate i b.succ) X (slotAxis i 0)=0
    simp [Ne.symm (Fin.succ_ne_zero b)]
  | inr i =>
    change fderiv ℝ (fun X : Tuples n => -r*(e*(i.val:ℝ)+r*coordinate i 0 X)) X (slotAxis i b.succ)=0
    have H := ((hasFDerivAt_const (e*(i.val:ℝ)) X).add
      (((coordinate i 0).hasFDerivAt (x:=X)).const_mul r)).const_mul (-r)
    have H' : HasFDerivAt (fun Y : Tuples n => -r*(e*(i.val:ℝ)+r*coordinate i 0 Y))
        (-r • (0 + r • coordinate i 0)) X := H
    rw [H'.fderiv]
    simp

private theorem wardTotalVector {n : ℕ} (b : Fin 3) (e r : ℝ) (X : Tuples n) (i : Fin n) :
    (∑ j,wardCoefficient b e r j X • wardVector b j) i =
      X i b.succ • timeAxis - (r*(e*(i.val:ℝ)+r*X i 0)) • spatialAxis b := by
  classical
  rw [Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  simp [wardCoefficient,wardVector,slotAxis,Pi.smul_apply,Pi.single_apply,
    Finset.sum_ite_eq',timeAxis,spatialAxis,neg_smul,sub_eq_add_neg]

private theorem wardAffine_pushforward {n : ℕ} (b : Fin 3) (e r : ℝ) (X : Tuples n) :
    absoluteDilation n r (∑ j,wardCoefficient b e r j X • wardVector b j) =
      (-r) • absoluteEuclideanWardDirection b (affineTime n e r X) := by
  ext i l
  refine Fin.cases ?_ (fun j=>?_) l
  · rw [absoluteDilation_apply_zero,wardTotalVector]
    simp [absoluteEuclideanWardDirection,timeAxis,spatialAxis,EuclideanSpace.single,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,Pi.smul_apply]
  · rw [absoluteDilation_apply_succ,wardTotalVector]
    simp [absoluteEuclideanWardDirection,timeAxis,spatialAxis,EuclideanSpace.single,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,Pi.smul_apply,smul_smul]

private def derivSlot {n : ℕ} (i : Fin n) (j : Fin 4) (f : Test n) : Test n :=
  lineDerivOpCLM ℂ (Test n) (slotAxis i j) f

private theorem derivSlot_apply {n : ℕ} (i : Fin n) (j : Fin 4) (f : Test n) (X : Tuples n) :
    derivSlot i j f X=fderiv ℝ (f : Tuples n→ℂ) X (slotAxis i j) := by
  simp [derivSlot,lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]

private theorem derivSlot_off {n : ℕ} (i : Fin n) (j : Fin 4) (f : Test n)
    (X : Tuples n) (hX : X∉tsupport (f : Tuples n→ℂ)) : derivSlot i j f X=0 := by
  exact image_eq_zero_of_notMem_tsupport
    (fun h => hX (SchwartzMap.tsupport_lineDerivOp_subset (slotAxis i j) f h))

private def mulCoordinate {n : ℕ} (i : Fin n) (j : Fin 4) (g : Test n) : Test n :=
  SchwartzMap.smulLeftCLM ℂ (Complex.ofRealCLM.comp (coordinate i j)) g

private theorem mulCoordinate_apply {n : ℕ} (i : Fin n) (j : Fin 4) (g : Test n) (X : Tuples n) :
    mulCoordinate i j g X=(X i j:ℂ)*g X := by
  rw [mulCoordinate,SchwartzMap.smulLeftCLM_apply_apply
    (Complex.ofRealCLM.comp (coordinate i j)).hasTemperateGrowth]
  rfl

private theorem finSum_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι→Test n) (X : Tuples n) : (∑ i,g i) X=∑ i,g i X := by
  classical
  have h (s : Finset ι) : (∑ i∈s,g i) X=∑ i∈s,g i X := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs => simp only [Finset.sum_insert hi,SchwartzMap.add_apply,hs]
  exact h _

private def spaceTimePart {n : ℕ} (b : Fin 3) (f : Test n) : Test n :=
  ∑ i, mulCoordinate i b.succ (derivSlot i 0 f)

private def timeSpacePart {n : ℕ} (b : Fin 3) (f : Test n) : Test n :=
  ∑ i, mulCoordinate i 0 (derivSlot i b.succ f)

private def offsetSpacePart {n : ℕ} (b : Fin 3) (f : Test n) : Test n :=
  ∑ i : Fin n, (i.val:ℂ) • derivSlot i b.succ f

private def kineticTest {n : ℕ} (b : Fin 3) (e : ℝ) (z : ℂ) (f : Test n) : Test n :=
  spaceTimePart b f - (z*(e:ℂ)) • offsetSpacePart b f - z^2 • timeSpacePart b f

def boostGeneratorTest {n : ℕ} (b : Fin 3) (f : Test n) : Test n :=
  spaceTimePart b f + timeSpacePart b f

private theorem kineticTest_real_apply {n : ℕ} (b : Fin 3) (e r : ℝ) (f : Test n) (X : Tuples n) :
    kineticTest b e r f X =
      ∑ i,(wardCoefficient b e r i X:ℂ)*fderiv ℝ (f : Tuples n→ℂ) X (wardVector b i) := by
  rw [Fintype.sum_sum_type]
  simp only [kineticTest,spaceTimePart,timeSpacePart,offsetSpacePart,SchwartzMap.sub_apply,
    SchwartzMap.smul_apply,finSum_apply,smul_eq_mul,mulCoordinate_apply,
    derivSlot_apply,wardCoefficient,wardVector,coordinate_apply]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  push_cast
  congr 1
  funext i
  ring

private theorem kineticTest_off {n : ℕ} (b : Fin 3) (e : ℝ) (z : ℂ) (f : Test n) (X : Tuples n)
    (hX : X∉tsupport (f : Tuples n→ℂ)) : kineticTest b e z f X=0 := by
  simp [kineticTest,spaceTimePart,timeSpacePart,offsetSpacePart,finSum_apply,
    mulCoordinate_apply,derivSlot_off _ _ _ _ hX]

private theorem kineticTest_continuous {n : ℕ} (b : Fin 3) (e : ℝ) (f : Test n) :
    Continuous (fun p : ℂ×Tuples n => kineticTest b e p.1 f p.2) := by
  have h (g : Test n) : Continuous (fun p : ℂ×Tuples n => g p.2) := g.continuous.comp continuous_snd
  simp only [kineticTest,SchwartzMap.sub_apply,SchwartzMap.smul_apply,smul_eq_mul]
  exact ((h _).sub ((continuous_fst.mul continuous_const).mul (h _))).sub
    ((continuous_fst.pow 2).mul (h _))

private theorem kineticTest_hol {n : ℕ} (b : Fin 3) (e : ℝ) (f : Test n) (X : Tuples n) :
    Differentiable ℂ (fun z => kineticTest b e z f X) := by
  simp only [kineticTest,SchwartzMap.sub_apply,SchwartzMap.smul_apply,smul_eq_mul]
  fun_prop

private theorem kineticTest_at_neg_i {n : ℕ} (b : Fin 3) (e : ℝ) (f : Test n) :
    kineticTest b e (-I) f=boostGeneratorTest b f + (I*(e:ℂ)) • offsetSpacePart b f := by
  unfold kineticTest boostGeneratorTest
  rw [neg_sq,Complex.I_sq,neg_mul,neg_smul,neg_one_smul]
  abel

private theorem real_compact_ward_integral
    {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {k : ℕ} (b : Fin 3) (e r : ℝ) (f : Test (k+1))
    (hf : HasCompactSupport (f : Tuples (k+1)→ℂ))
    (hGap : ∀ X∈tsupport (f : Tuples (k+1)→ℂ), complexGaps e r X ∈ positiveProductTube k) :
    (∫ X, K.eval k (complexGaps e r X) (spaceGaps X)*kineticTest b e r f X) = 0 := by
  letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
    rw [←(EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    infer_instance
  letI : (volume : Measure (Tuples (k+1))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let A := affineTime (k+1) e r
  let D := correctedPhysicalDensity h.analyticInput (Nat.succ_pos k)
  let U : Set (Tuples (k+1)) := {X | StrictMono (fun i=>A X i 0)}
  have hA : Continuous A := (absoluteDilation (k+1) r).continuous.add continuous_const
  have hQt : Continuous (fun X => canonicalAbsoluteCoords (k+1) (A X)) :=
    (canonicalAbsoluteCoords (k+1)).continuous.comp hA
  have hU : IsOpen U := by
    have eU : U=(fun X => canonicalAbsoluteCoords (k+1) (A X)) ⁻¹' canonicalChronological (k+1) := by
      ext X
      change (StrictMono (fun i=>A X i 0)) ↔
        strictChronological ((canonicalAbsoluteCoords (k+1)).symm (canonicalAbsoluteCoords (k+1) (A X)))
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [eU]
    exact (canonicalChronological_isOpen _).preimage hQt
  have hGapEq (X : Tuples (k+1)) : OSWPhysicalChartGlue.realPoint (relativeTimes (A X)) =
      complexGaps e r X := (affineTime_gaps k e r X).1
  have hS : tsupport (f : Tuples (k+1)→ℂ)⊆U := by
    intro X hX
    apply (chronological_iff_positive_relativeTimes (A X)).2
    intro j
    have hh := hGap X hX j
    rw [←hGapEq X] at hh
    exact hh
  have hAff (X : Tuples (k+1)) : HasFDerivAt A (absoluteDilation (k+1) r) X :=
    (absoluteDilation (k+1) r).hasFDerivAt.add_const _
  have hAn (X : Tuples (k+1)) : AnalyticAt ℝ A X :=
    ((absoluteDilation (k+1) r).analyticAt X).add analyticAt_const
  have hD : AnalyticOnNhd ℝ (D ∘ A) U := fun X hX =>
    (correctedPhysicalDensity_analytic h.analyticInput (Nat.succ_pos k) (A X) hX).comp (hAn X)
  have hW (X : Tuples (k+1)) (hX : X∈U) :
      fderiv ℝ (D ∘ A) X (∑ i,wardCoefficient b e r i X • wardVector b i)=0 := by
    have dh := (correctedPhysicalDensity_analytic h.analyticInput (Nat.succ_pos k) (A X) hX).differentiableAt
    have eD := (dh.hasFDerivAt.comp X (hAff X)).fderiv
    rw [eD,ContinuousLinearMap.comp_apply,wardAffine_pushforward,map_smul]
    simp [D,A,actual_original_scalar_Euclidean_Ward h (Nat.succ_pos k) b _ hX]
  have hi := OSWCompactWard.compact_test_ward (μ:=volume) hU (hD.contDiffOn hU.uniqueDiffOn) (f.smooth'.of_le (by simp))
    hS hf (wardVector b) (wardCoefficient b e r) (wardCoefficient_diff b e r)
    (wardCoefficient_directional_zero b e r) hW
  rw [←hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun X => by
    change K.eval k (complexGaps e r X) (spaceGaps X) * kineticTest b e r f X =
      (D ∘ A) X * ∑ i,(wardCoefficient b e r i X:ℂ)*fderiv ℝ (f : Tuples (k+1)→ℂ) X (wardVector b i)
    rw [←kineticTest_real_apply b e r f X]
    by_cases hX : X∈tsupport (f : Tuples (k+1)→ℂ)
    · have ht := (chronological_iff_positive_relativeTimes (A X)).1 (hS hX)
      rw [←hGapEq X,hTrace _ _ _ ht]
      have eS := (affineTime_gaps k e r X).2
      rw [show spaceGaps X=spaceGaps (A X) from eS.symm]
      rw [←physicalDensity_eq_real_schwinger h.analyticInput]
      rfl
    · rw [kineticTest_off b e r f X hX]
      simp

#print axioms real_compact_ward_integral


private theorem complexGaps_joint_continuous {k : ℕ} (e : ℝ) :
    Continuous (fun p : ℂ×Tuples (k+1) => complexGaps e p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold complexGaps timeGaps
  have h₀ (j : Fin (k+1)) : Continuous (fun p : ℂ×Tuples (k+1) => p.2 j 0) :=
    (coordinate j 0).continuous.comp continuous_snd
  exact continuous_const.add (continuous_fst.mul (continuous_ofReal.comp ((h₀ _).sub (h₀ _))))

private theorem actual_spaceGaps_cont {k : ℕ} :
    Continuous (spaceGaps : Tuples (k+1)→Fin k→SpatialGap) := by
  apply continuous_pi
  intro i
  unfold spaceGaps
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp
  exact continuous_pi (fun j => (coordinate i.succ j.succ).continuous.sub
    (coordinate i.castSucc j.succ).continuous)

private theorem complexGaps_hol {k : ℕ} (e : ℝ) (X : Tuples (k+1)) :
    Differentiable ℂ (fun z => complexGaps e z X) := by
  apply differentiable_pi.2
  intro i
  unfold complexGaps
  fun_prop

private theorem complexGaps_negI {k : ℕ} (e : ℝ) (X : Tuples (k+1)) :
    complexGaps e (-I) X = fun i => (e:ℂ)-I*timeGaps X i := by
  funext i
  change (e:ℂ)+(-I)*timeGaps X i=(e:ℂ)-I*timeGaps X i
  ring

private theorem kineticBound_hol_on_vertical_strip
    {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {k : ℕ} (b : Fin 3) (e : ℝ) (he : 0<e) (f : Test (k+1))
    (hf : HasCompactSupport (f : Tuples (k+1)→ℂ)) :
    (∫ X, K.eval k (fun i => (e:ℂ)-I*timeGaps X i) (spaceGaps X)*kineticTest b e (-I) f X)=0 := by
  let C := tsupport (f : Tuples (k+1)→ℂ)
  have hC : IsCompact C := hf
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn ((complexGaps_joint_continuous (k:=k) 0).comp
    (continuous_const.prodMk continuous_id : Continuous (fun X : Tuples (k+1) => ((1:ℂ),X)))).continuousOn
  let R := max M 0+1
  have hR : 0<R := by dsimp [R]; positivity
  let d := e/R
  have hd : 0<d := div_pos he hR
  let A := Complex.reCLM ⁻¹' Ioo (-d) d
  have hA : IsOpen A := isOpen_Ioo.preimage Complex.reCLM.continuous
  have hAc : Convex ℝ A := (convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap
  have hPos (z : ℂ) (hz : z∈A) (X : Tuples (k+1)) (hX : X∈C) :
      complexGaps e z X∈positiveProductTube k := by
    intro i
    have hab : |z.re|<d := abs_lt.2 hz
    have hNorm : ‖timeGaps X‖≤M := by
      have ee := hM X hX
      change ‖complexGaps 0 1 X‖ ≤ M at ee
      have eX : complexGaps 0 1 X=timeGaps X := by funext j; simp [complexGaps]
      rwa [eX] at ee
    have hb : ‖timeGaps X i‖≤R :=
      (norm_le_pi_norm (timeGaps X) i).trans (hNorm.trans (by dsimp [R]; linarith [le_max_left M 0]))
    have hm : (timeGaps X i).im=0 := by simp [timeGaps]
    have hx : |(timeGaps X i).re|≤R := (Complex.abs_re_le_norm _).trans hb
    have hh := mul_le_mul_of_nonneg_left hx (abs_nonneg z.re)
    have hLt := (lt_div_iff₀ hR).mp hab
    rw [←abs_mul] at hh
    change 0 < (complexGaps e z X i).re
    simp only [complexGaps,Complex.add_re,Complex.ofReal_re,Complex.mul_re,hm,mul_zero,sub_zero]
    linarith [neg_abs_le (z.re*(timeGaps X i).re)]
  let Ψ (z : ℂ) (X : Tuples (k+1)) :=
    K.eval k (complexGaps e z X) (spaceGaps X)*kineticTest b e z f X
  have hPair : Continuous (fun p : ℂ×Tuples (k+1) => (complexGaps e p.1 p.2,spaceGaps p.2)) :=
    (complexGaps_joint_continuous e).prodMk (actual_spaceGaps_cont.comp continuous_snd)
  have hJ : ContinuousOn (fun p : ℂ×Tuples (k+1) => Ψ p.1 p.2) (A×ˢ C) :=
    ((K.joint_cont k).comp hPair.continuousOn (fun p hp => ⟨hPos p.1 hp.1 p.2 hp.2,mem_univ _⟩)).mul
      (kineticTest_continuous b e f).continuousOn
  have hH (X : Tuples (k+1)) (hX : X∈C) :
      DifferentiableOn ℂ (fun z => Ψ z X) A :=
    ((K.time_hol k (spaceGaps X)).comp (complexGaps_hol e X).differentiableOn
      (fun z hz => hPos z hz X hX)).mul (kineticTest_hol b e f X).differentiableOn
  have hZ (z : ℂ) (X : Tuples (k+1)) (hX : X∉C) : Ψ z X=0 := by
    simp [Ψ,kineticTest_off b e z f X hX]
  have hHol := OSWCompactWard.compact_holomorphic_parameter_integral (μ:=volume) hA hC Ψ hJ hH hZ
  have hZero : (0:ℂ)∈A := by change (0:ℂ).re∈Ioo (-d) d; simp [hd]
  have hMinusI : (-I)∈A := by change (-I).re∈Ioo (-d) d; simp [hd]
  let J (z : ℂ) := ∫ X, Ψ z X
  have hReal (r : ℝ) (hr : (r:ℂ)∈A) : J r=0 :=
    real_compact_ward_integral h K hTrace b e r f hf (fun X hX => hPos r hr X hX)
  have htN : Tendsto (Complex.ofReal : ℝ→ℂ) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    have ee := (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    exact ee
  have ht : Tendsto (Complex.ofReal : ℝ→ℂ) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨htN,?_⟩
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with r hr
    have hp : 0<r := hr
    simpa using hp.ne'
  have hFaq : ∃ᶠ z in 𝓝[≠] (0:ℂ), J z=0 :=
    ht.frequently ((htN.eventually (hA.mem_nhds hZero)).mono (fun r hr=>hReal r hr)).frequently
  have hRes := (hHol.analyticOnNhd hA).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hAc.isPreconnected hZero hFaq hMinusI
  change (∫ X, K.eval k (complexGaps e (-I) X) (spaceGaps X)*kineticTest b e (-I) f X)=0 at hRes
  simpa only [complexGaps_negI] using hRes

private theorem compact_regulated_integrable
    {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (e : ℝ) (he : 0<e)
    (g : Test (k+1)) (hg : HasCompactSupport (g : Tuples (k+1)→ℂ)) :
    Integrable (fun X => K.eval k (complexGaps e (-I) X) (spaceGaps X)*g X) := by
  have hc : Continuous (fun X => K.eval k (complexGaps e (-I) X) (spaceGaps X)) := by
    apply continuousOn_univ.mp
    apply (K.joint_cont k).comp
      (((complexGaps_joint_continuous e).comp (continuous_const.prodMk continuous_id)).prodMk
        actual_spaceGaps_cont).continuousOn
    intro X _
    refine ⟨fun i => ?_,mem_univ _⟩
    simp [complexGaps,timeGaps,Complex.mul_re,he]
  apply (hc.mul g.continuous).integrable_of_hasCompactSupport
  apply hg.mono'
  intro X hX
  exact subset_closure (show X∈Function.support (g : Tuples (k+1)→ℂ) from
    fun h=>hX (by simp [h]))

private theorem compact_boost_generator_and_offset_hasCompactSupport
    {n : ℕ} (b : Fin 3) (f : Test n) (hf : HasCompactSupport (f : Tuples n→ℂ)) :
    HasCompactSupport (boostGeneratorTest b f : Tuples n→ℂ) ∧
      HasCompactSupport (offsetSpacePart b f : Tuples n→ℂ) := by
  constructor
  · apply hf.mono'
    intro X hX
    by_contra h
    have hh : boostGeneratorTest b f X=0 := by
      simp [boostGeneratorTest,spaceTimePart,timeSpacePart,mulCoordinate_apply,derivSlot_off _ _ _ _ h]
    exact hX hh
  · apply hf.mono'
    intro X hX
    by_contra h
    have hh : offsetSpacePart b f X=0 := by
      simp [offsetSpacePart,derivSlot_off _ _ _ _ h]
    exact hX hh

/-- The genuine joint-cutoff OS boundary satisfies the infinitesimal
Lorentz boost identity on every compact smooth nonseparated test. The
regulator error is a fixed tested derivative times the cutoff, rather
than a derivative of the regulator limit. -/
theorem actual_Wick_boundary_compact_boost_ward {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {W : ScalarFamily}
    (hW : ∀ (k : ℕ) (f : Test (k+1)),
      Tendsto (fun e : Fin k→ℝ =>
        ∫ x,K.eval k (fun i => (e i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) (fun _ => PUnit.unit) f)))
    {k : ℕ} (b : Fin 3) (f : Test (k+1))
    (hf : HasCompactSupport (f : Tuples (k+1)→ℂ)) :
    W (k+1) (fun _ => PUnit.unit) (boostGeneratorTest b f)=0 := by
  let L := 𝓝[>] (0:ℝ)
  have hD : Tendsto (fun e : ℝ => fun _ : Fin k => e) L (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_pi_nhds.2 (fun _=>nhdsWithin_le_nhds),?_⟩
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈L)] with e he
    exact fun _ => he
  let R (g : Test (k+1)) (e : ℝ) := ∫ X,K.eval k (complexGaps e (-I) X) (spaceGaps X)*g X
  have hRD (g : Test (k+1)) : Tendsto (R g) L (𝓝 (W (k+1) (fun _=>PUnit.unit) g)) := by
    apply ((hW k g).comp hD).congr'
    exact Eventually.of_forall fun e => by
      change (∫ X,K.eval k (fun i => (e:ℂ)-I*timeGaps X i) (spaceGaps X)*g X) = R g e
      unfold R
      simp only [complexGaps_negI]
  let B := boostGeneratorTest b f
  let A := offsetSpacePart b f
  obtain ⟨hBc,hAc⟩ := compact_boost_generator_and_offset_hasCompactSupport b f hf
  have hZero : (fun e : ℝ => R B e + (I*(e:ℂ))*R A e) =ᶠ[L] fun _=>0 := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈L)] with e he
    have hi : (∫ X,K.eval k (complexGaps e (-I) X) (spaceGaps X)*kineticTest b e (-I) f X)=0 := by
      simpa only [complexGaps_negI] using
        kineticBound_hol_on_vertical_strip h K hTrace b e he f hf
    rw [kineticTest_at_neg_i] at hi
    have hB := compact_regulated_integrable K e he B hBc
    have hA := compact_regulated_integrable K e he A hAc
    have hg (X : Tuples (k+1)) :
        K.eval k (complexGaps e (-I) X) (spaceGaps X) *
          (boostGeneratorTest b f + (I*(e:ℂ)) • offsetSpacePart b f) X =
        K.eval k (complexGaps e (-I) X) (spaceGaps X)*B X +
          (I*(e:ℂ))*(K.eval k (complexGaps e (-I) X) (spaceGaps X)*A X) := by
      simp only [B,A,SchwartzMap.add_apply,SchwartzMap.smul_apply,smul_eq_mul]
      ring
    have hi' : (∫ X,K.eval k (complexGaps e (-I) X) (spaceGaps X)*B X +
          (I*(e:ℂ))*(K.eval k (complexGaps e (-I) X) (spaceGaps X)*A X))=0 := by
      rw [←hi]
      exact integral_congr_ae (Eventually.of_forall fun X => (hg X).symm)
    rw [integral_add hB (hA.const_mul _),integral_const_mul] at hi'
    exact hi'
  have htE : Tendsto (fun e : ℝ => I*(e:ℂ)) L (𝓝 (0:ℂ)) := by
    have hc : Continuous (fun e : ℝ => I*(e:ℂ)) := continuous_const.mul continuous_ofReal
    have ee := (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds : L≤𝓝 0)
    convert ee using 1
    simp
  have hz : Tendsto (fun e:ℝ => R B e + (I*(e:ℂ))*R A e) L
      (𝓝 (W (k+1) (fun _=>PUnit.unit) B)) := by
    simpa only [zero_mul,add_zero] using (hRD B).add (htE.mul (hRD A))
  exact tendsto_nhds_unique hz (tendsto_const_nhds.congr' hZero.symm)

#print axioms actual_Wick_boundary_compact_boost_ward


def axisBoostDirection {n : ℕ} (b : Fin 3) (X : Tuples n) : Tuples n :=
  fun i => X i b.succ • timeAxis + X i 0 • spatialAxis b

theorem boostGeneratorTest_apply_fderiv {n : ℕ} (b : Fin 3) (f : Test n) (X : Tuples n) :
    boostGeneratorTest b f X = fderiv ℝ (f : Tuples n→ℂ) X (axisBoostDirection b X) := by
  have hv : axisBoostDirection b X =
      (∑ i, X i b.succ • slotAxis i 0) + ∑ i, X i 0 • slotAxis i b.succ := by
    funext i
    rw [Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
    simp [axisBoostDirection,slotAxis,Pi.smul_apply,Pi.single_apply,Finset.sum_ite_eq',
      timeAxis,spatialAxis]
  simp only [boostGeneratorTest,spaceTimePart,timeSpacePart,SchwartzMap.add_apply,finSum_apply,
    mulCoordinate_apply,derivSlot_apply,hv,map_add,map_sum,map_smul,Complex.real_smul]

end OSWWickBoost
