module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.RegulatedPointGrowth
public import Mathlib.MeasureTheory.Function.L2Space

/-! Genuine joint Schwartz smearing of the independently regulated
Minkowski packets. No separated-test density assumption is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology BigOperators NNReal InnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

attribute [local instance] absolute_volume_haar

private theorem regulated_schwartz_integrable {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W) {k : ℕ} {e : ℝ} (he : 0<e) (f : Test (k+1)) :
    Integrable (fun x=>f x • regulatedMinkowskiPoint h W e x) := by
  obtain ⟨C,hC,N,hB⟩ := regulated_point_norm_bound h hW k he
  refine ((weightedSchwartz_integrable N f).const_mul C).mono'
    ((f.continuous.smul (regulated_point_continuous h hW k he)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul]
  calc
    _ ≤ ‖f x‖*(C*(1+‖x‖)^N) := mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
    _ = _ := by ring

/-- A positive-cutoff full word is the genuine Bochner integral of its
point vectors, with the empty word valued in the original vacuum. -/
def regulatedSchwartzTest {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData) (e : ℝ) :
    (n : ℕ)→Test n→Hilb h.reflectedTimeData
  | 0,f => f 0 • intrinsicVacuum_reflected h.reflectedTimeData
  | _+1,f => ∫ x, f x • regulatedMinkowskiPoint h W e x

private theorem inner_integral_prod {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {u : X→H} {v : Y→H} (hu : Integrable u μ) (hv : Integrable v ν) :
    inner ℂ (∫ x,u x ∂μ) (∫ y,v y ∂ν)=∫ p : X×Y, inner ℂ (u p.1) (v p.2) ∂μ.prod ν := by
  have hI : Integrable (fun p : X×Y=>inner ℂ (u p.1) (v p.2)) (μ.prod ν) :=
    hu.op_fst_snd continuous_inner ⟨1,fun x y=>by simpa only [one_mul] using norm_inner_le_norm x y⟩ hv
  calc
    _ = star (inner ℂ (∫ y,v y ∂ν) (∫ x,u x ∂μ)) := (inner_conj_symm _ _).symm
    _ = star (∫ x,inner ℂ (∫ y,v y ∂ν) (u x) ∂μ) := by rw [integral_inner hu]
    _ = ∫ x,star (inner ℂ (∫ y,v y ∂ν) (u x)) ∂μ := by simp only [Complex.star_def,integral_conj]
    _ = ∫ x,inner ℂ (u x) (∫ y,v y ∂ν) ∂μ := integral_congr_ae (Eventually.of_forall fun _ => inner_conj_symm _ _)
    _ = ∫ x,∫ y,inner ℂ (u x) (v y) ∂ν ∂μ := by simp_rw [integral_inner hv]
    _ = _ := (integral_prod _ hI).symm

private def normalizedJoinedMeasurable (m n : ℕ) :
    (AbsoluteTuple (m+1) × AbsoluteTuple (n+1)) ≃ᵐ AbsoluteTuple ((m+(n+1))+1) :=
  (((MeasurableEquiv.piCongrLeft (fun _ : Fin (m+1)=>Euclidean4) Fin.revPerm).prodCongr
      (MeasurableEquiv.refl (AbsoluteTuple (n+1)))).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (m+1) ⊕ Fin (n+1)=>Euclidean4)).symm).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin ((m+1)+(n+1))=>Euclidean4) finSumFinEquiv).trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m+(n+1))+1)=>Euclidean4)
        (finCongr (normalizedCutSlots_arity m n).symm)))

private theorem normalizedJoinedMeasurable_preserving (m n : ℕ) :
    MeasurePreserving (normalizedJoinedMeasurable m n) volume volume := by
  exact ((volume_measurePreserving_piCongrLeft (fun _ : Fin ((m+(n+1))+1)=>Euclidean4)
    (finCongr (normalizedCutSlots_arity m n).symm)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin ((m+1)+(n+1))=>Euclidean4) finSumFinEquiv)).comp
    ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (m+1) ⊕ Fin (n+1)=>Euclidean4)).comp
      ((volume_measurePreserving_piCongrLeft (fun _ : Fin (m+1)=>Euclidean4) Fin.revPerm).prod
        (MeasurePreserving.id volume)))

private theorem normalizedJoinedMeasurable_apply {m n : ℕ} (x : AbsoluteTuple (m+1)) (y : AbsoluteTuple (n+1)) :
    normalizedJoinedMeasurable m n (x,y)=normalizedJoinedSlots x y := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+1)=>Euclidean4) Fin.revPerm
  have hE (a : Fin (m+1)) : E x a=x a.rev := by
    have he := MeasurableEquiv.piCongrLeft_apply_apply
      (β:=fun _ : Fin (m+1)=>Euclidean4) Fin.revPerm x a.rev
    simpa only [Fin.revPerm_apply,Fin.rev_rev,E] using he
  have hSplit (j : Fin ((m+1)+(n+1))) :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m+1)+(n+1))=>Euclidean4) finSumFinEquiv)
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (m+1) ⊕ Fin (n+1)=>Euclidean4)).symm (E x,y)) j =
      Fin.append (fun i=>x i.rev) y j := by
    refine Fin.addCases (fun a=>?_) (fun b=>?_) j
    · rw [←finSumFinEquiv_apply_left,MeasurableEquiv.piCongrLeft_apply_apply]
      simp [MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.sumPiEquivProdPi,hE]
    · rw [←finSumFinEquiv_apply_right,MeasurableEquiv.piCongrLeft_apply_apply]
      simp [MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.sumPiEquivProdPi]
  funext i
  let eq := normalizedCutSlots_arity m n
  have hI : (finCongr eq.symm) (Fin.cast eq i)=i := by
    simp [finCongr]
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin ((m+(n+1))+1)=>Euclidean4) (finCongr eq.symm))
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin ((m+1)+(n+1))=>Euclidean4) finSumFinEquiv)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (m+1) ⊕ Fin (n+1)=>Euclidean4)).symm (E x,y))) i =
    normalizedJoinedSlots x y i
  conv_lhs => rw [←hI,MeasurableEquiv.piCongrLeft_apply_apply,hSplit]
  rfl

private theorem cast_test_apply {m n : ℕ} (h : m=n) (f : Test n) (x : AbsoluteTuple m) :
    (Eq.mp (congrArg Test h.symm) f) x=f (fun i=>x (Fin.cast h.symm i)) := by
  subst n
  rfl

def normalizedReflectedTest {m n : ℕ} (f : Test (m+1)) (g : Test (n+1)) :
    Test ((m+(n+1))+1) :=
  Eq.mp (congrArg Test (normalizedCutSlots_arity m n).symm)
    (reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) f g)

private theorem normalizedReflectedTest_apply {m n : ℕ} (f : Test (m+1)) (g : Test (n+1))
    (x : AbsoluteTuple (m+1)) (y : AbsoluteTuple (n+1)) :
    normalizedReflectedTest f g (normalizedJoinedSlots x y)=star (f x)*g y := by
  rw [normalizedReflectedTest,cast_test_apply (normalizedCutSlots_arity m n),reflectedTestPair_apply]
  simp only [normalizedJoinedSlots,Fin.cast_cast,Fin.cast_eq_self,Fin.append_left,Fin.append_right,
    Fin.rev_rev]
  simp

theorem absolutePair_value (T : TimeTubeFamily) (k : ℕ) (s : Fin k→ℝ) (f : Test (k+1)) :
    absolutePair T k s f=∫ x,absoluteValue T k (realVectorCutoff s) x*f x := by
  rw [absolutePair_eq]
  rfl

/-- The actual mixed two-word Bochner Gram is the independently
regularized distribution on the full reflected tensor test. -/
theorem regulated_schwartz_gram {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W) {m n : ℕ} {e d : ℝ} (he : 0<e) (hd : 0<d)
    (f : Test (m+1)) (g : Test (n+1)) :
    inner ℂ (regulatedSchwartzTest h W e (m+1) f) (regulatedSchwartzTest h W d (n+1) g) =
      absolutePair T (m+(n+1)) (mixedRealCutoffs m n e d) (normalizedReflectedTest f g) := by
  rw [regulatedSchwartzTest,regulatedSchwartzTest,inner_integral_prod
    (regulated_schwartz_integrable h hW he f) (regulated_schwartz_integrable h hW hd g)]
  rw [absolutePair_value,←(normalizedJoinedMeasurable_preserving m n).integral_comp'
    (fun x=>absoluteValue T (m+(n+1)) (realVectorCutoff (mixedRealCutoffs m n e d)) x*normalizedReflectedTest f g x)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_smul_left,inner_smul_right,regulated_point_gram h hW he hd,
    normalizedJoinedMeasurable_apply,normalizedReflectedTest_apply]
  simp only [Complex.star_def]
  ring

/-- Exact left-vacuum coefficient for a full Schwartz test; the right
vacuum is addressed by the actual adjoint reversal of the scalar tube. -/
theorem regulated_schwartz_vacuum {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W) {k : ℕ} {e : ℝ} (he : 0<e) (f : Test (k+1)) :
    inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (regulatedSchwartzTest h W e (k+1) f) =
      absolutePair T k (fun _=>e) f := by
  rw [regulatedSchwartzTest,←integral_inner (regulated_schwartz_integrable h hW he f),absolutePair_value]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_smul_right,regulated_point_vacuum h hW he,mul_comm]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
