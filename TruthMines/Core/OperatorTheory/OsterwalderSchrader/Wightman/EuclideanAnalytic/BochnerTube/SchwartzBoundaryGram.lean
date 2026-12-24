module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.RegulatedSchwartzAdjoint

/-! Independent cutoff limits and Wightman positivity in the actual OS Hilbert space. -/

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

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

private theorem mixed_cutoff_tendsto (m n : ℕ) :
    Tendsto (fun p : ℝ×ℝ=>mixedRealCutoffs m n p.1 p.2)
      ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)))
      (𝓝[positiveRealCutoffs (m+(n+1))] 0) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_,?_⟩
  · have hF : Tendsto (Prod.fst : ℝ×ℝ→ℝ) ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hS : Tendsto (Prod.snd : ℝ×ℝ→ℝ) ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝 0) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [mixedRealCutoffs,Fin.append_left,Pi.zero_apply] using hF
    · refine Fin.cases ?_ (fun j=>?_) j
      · simpa only [mixedRealCutoffs,Fin.append_right,Fin.cons_zero,Pi.zero_apply,add_zero,zero_div]
          using (hF.add hS).div_const 2
      · simpa only [mixedRealCutoffs,Fin.append_right,Fin.cons_succ,Pi.zero_apply] using hS
  · filter_upwards [tendsto_fst.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ)),
      tendsto_snd.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with p hp hq
    exact mixedRealCutoffs_pos hp hq

/-- The actual word vector at a common internal regulator, with two
independent regulator heights used for every mixed inner product. -/
def regulatedWord {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData)
    (w : Wightman.Word) (e : ℝ) : Hilb h.reflectedTimeData :=
  regulatedSchwartzTest h W e w.degree w.test

private theorem distribution_reindex (U : DistributionFamily) {m n : ℕ} (h : m=n)
    (f : Test m) (g : Test n)
    (e : ∀ x : AbsoluteTuple n,f (fun i=>x (Fin.cast h i))=g x) :
    U m f=U n g := by
  subst n
  congr 1
  ext x
  exact e x

private theorem distribution_reindex_cast (U : DistributionFamily) {a b : ℕ} (e : a=b) (f : Test b) :
    U b f=U a (Eq.mp (congrArg Test e.symm) f) := by subst b; rfl

private theorem kernel_nonempty (U : DistributionFamily) {m n : ℕ}
    (f : Test (m+1)) (g : Test (n+1)) :
    kernel U ⟨m+1,f⟩ ⟨n+1,g⟩= U ((m+(n+1))+1) (normalizedReflectedTest f g) := by
  change U ((m+1)+(n+1)) (reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) f g)=_
  unfold normalizedReflectedTest
  exact distribution_reindex_cast U (normalizedCutSlots_arity m n) _

private theorem kernel_empty_left (U : DistributionFamily) {n : ℕ}
    (f : Test 0) (g : Test n) :
    kernel U ⟨0,f⟩ ⟨n,g⟩=star (f 0)*U n g := by
  change U (0+n) (reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) f g)=_
  rw [←smul_eq_mul,←map_smul]
  apply distribution_reindex U (Nat.zero_add n)
  intro x
  rw [reflectedTestPair_apply,smul_apply,smul_eq_mul]
  have h0 : (fun i : Fin 0=> (LinearIsometryEquiv.refl ℝ Euclidean4)
      (x (Fin.cast (Nat.zero_add n) (Fin.castAdd n i.rev))))=0 := Subsingleton.elim _ _
  have hn : (fun j : Fin n=>x (Fin.cast (Nat.zero_add n) (Fin.natAdd 0 j)))=x := by
    funext j
    congr 1
    apply Fin.ext
    simp
  rw [h0,hn]

private theorem kernel_empty_right (U : DistributionFamily) {n : ℕ}
    (f : Test n) (g : Test 0) :
    kernel U ⟨n,f⟩ ⟨0,g⟩=
      U n (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)*g 0 := by
  change U (n+0) (reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) f g)=_
  rw [mul_comm,←smul_eq_mul,←map_smul]
  apply distribution_reindex U (Nat.add_zero n)
  intro x
  rw [reflectedTestPair_apply,smul_apply,smul_eq_mul,reflectedAdjoint_apply]
  have h0 : (fun i : Fin 0=>x (Fin.cast (Nat.add_zero n) (Fin.natAdd n i)))=0 := Subsingleton.elim _ _
  have hn : (fun i : Fin n=>(LinearIsometryEquiv.refl ℝ Euclidean4)
      (x (Fin.cast (Nat.add_zero n) (Fin.castAdd 0 i.rev))))=
      (fun i : Fin n=>(LinearIsometryEquiv.refl ℝ Euclidean4) (x i.rev)) := by
    funext i
    congr 2
  rw [h0,hn,mul_comm]

/-- The actual double cutoff limit of every pair of full Schwartz words,
including either empty word. -/
theorem regulated_word_gram_tendsto {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hReal : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W)
    (hTr : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    {U : DistributionFamily} (hU : FourierLaplaceBoundary T U) (x y : Wightman.Word) :
    Tendsto (fun p : ℝ×ℝ=>inner ℂ (regulatedWord h W x p.1) (regulatedWord h W y p.2))
      ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝 (kernel U x y)) := by
  rcases x with ⟨m,f⟩
  rcases y with ⟨n,g⟩
  cases m with
  | zero =>
    rw [kernel_empty_left]
    cases n with
    | zero =>
      rw [hU.normalized]
      have hv : inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData)
          (intrinsicVacuum_reflected h.reflectedTimeData)=1 := by
        rw [inner_self_eq_norm_sq_to_K,intrinsicVacuum_norm_reflected]
        simp
      simp only [regulatedWord,regulatedSchwartzTest,inner_smul_left,inner_smul_right,hv, mul_one]
      simp only [Complex.star_def]
      rw [mul_comm (g 0) ((starRingEnd ℂ) (f 0))]
      exact (tendsto_const_nhds : Tendsto
        (fun _ : ℝ×ℝ=>(starRingEnd ℂ) (f 0)*g 0) ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝 ((starRingEnd ℂ) (f 0)*g 0)))
    | succ n =>
      have ht := ((hU.cutoff_limit n g).comp (cutoff_const_tendsto n)).comp
        (tendsto_snd : Tendsto (Prod.snd : ℝ×ℝ→ℝ) ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝[>] (0:ℝ)))
      refine (ht.const_mul (star (f 0))).congr' ?_
      filter_upwards [tendsto_snd.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with p hp
      rw [regulatedWord,regulatedWord,regulatedSchwartzTest,inner_smul_left,regulated_schwartz_vacuum h hW hp]
      rfl
  | succ m =>
    cases n with
    | zero =>
      rw [kernel_empty_right]
      have ht := ((hU.cutoff_limit m (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)).comp
        (cutoff_const_tendsto m)).comp
        (tendsto_fst : Tendsto (Prod.fst : ℝ×ℝ→ℝ) ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝[>] (0:ℝ)))
      refine (ht.mul_const (g 0)).congr' ?_
      filter_upwards [tendsto_fst.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with p hp
      rw [regulatedWord,regulatedWord,regulatedSchwartzTest,inner_smul_right,
        regulated_schwartz_right_vacuum h hReal hW hTr hp]
      exact mul_comm _ _
    | succ n =>
      rw [kernel_nonempty]
      refine ((hU.cutoff_limit (m+(n+1)) (normalizedReflectedTest f g)).comp
        (mixed_cutoff_tendsto m n)).congr' ?_
      filter_upwards [tendsto_fst.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ)),
        tendsto_snd.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with p hp hq
      exact (regulated_schwartz_gram h hW hp hq f g).symm

private theorem polynomial_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : DistributionFamily) (V : Wightman.Word→H)
    (hV : ∀ x y,inner ℂ (V x) (V y)=kernel U x y) (p q : Wightman.Polynomial) :
    inner ℂ (Wightman.realize V p) (Wightman.realize V q)=Wightman.pair U p q := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => rw [map_add,inner_add_left,hp,hr,pair_add_left]
  | single x a =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q r hq hr => rw [map_add,inner_add_right,hq,hr,pair_add_right]
    | single y b =>
      rw [realize_single,realize_single,inner_smul_left,inner_smul_right,hV,pair_single]
      simp only [Complex.star_def]
      ring

/-- Full Wightman positivity and strong real-time word vectors in the
original OS Hilbert space. The cutoff limit is a norm limit, not an
auxiliary positive form assumption. -/
theorem positive_boundary_from_native {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hReal : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W)
    (hTr : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    {U : DistributionFamily} (hU : FourierLaplaceBoundary T U) :
    ∃ V : Wightman.Word→Hilb h.reflectedTimeData,
      (∀ w,Tendsto (regulatedWord h W w) (𝓝[>] (0:ℝ)) (𝓝 (V w))) ∧
      (∀ p q : Wightman.Polynomial,
        inner ℂ (Wightman.realize V p) (Wightman.realize V q)=Wightman.pair U p q) ∧
      Wightman.PositiveData U := by
  have : (𝓝[>] (0:ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  obtain ⟨V,hV,hG⟩ := BoundaryGram.realize_boundary_gram (regulatedWord h W) (kernel U)
    (regulated_word_gram_tendsto h hReal hW hTr hU)
  have hP := polynomial_gram U V hG
  exact ⟨V,hV,hP,⟨hU.normalized vacuumTest,fun p q=>by
    rw [←hP,←hP]; exact inner_conj_symm _ _,fun p=>by
    rw [←hP]; exact inner_self_nonneg (𝕜:=ℂ)⟩⟩

/-- The positivity portion of the classical OS reconstruction from the
primitive Euclidean input: the original full joint time tube has a
unique tempered relativistic boundary, positive on all full Schwartz
polynomials. Its word vectors are strong limits in the original
Euclidean Hilbert space. Locality and clustering are separate steps. -/
theorem primitive_OS_wightman_positive {S : FlatScalarFamily} (hS : FlatScalarOSAnalyticInput S) :
    ∃ (F : ScalarFamily) (h : ScalarOSAnalyticInput F) (T : TimeTubeFamily),
      PrimitiveOSRealSliceData S h ∧
      (∀ k x,AnalyticOnNhd ℂ (fun z=>T.eval k z x) (positiveProductTube k)) ∧
      (∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x) ∧
      EuclideanTrace T F ∧
      ∃! U : DistributionFamily, FourierLaplaceBoundary T U ∧
        (∀ (g : Poincare) (n : ℕ) (f : Test n), U n (actTest g n f)=U n f) ∧
        DistributionSpectrum U ∧ Wightman.PositiveData U ∧
        ∃ (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData)
          (V : Wightman.Word→Hilb h.reflectedTimeData),
          FullNativePacketsData h T W ∧
          (∀ w,Tendsto (regulatedWord h W w) (𝓝[>] (0:ℝ)) (𝓝 (V w))) ∧
          (∀ p q : Wightman.Polynomial,
            inner ℂ (Wightman.realize V p) (Wightman.realize V q)=Wightman.pair U p q) := by
  obtain ⟨F,h,T,hReal,hTa,hTr,hTrace,U,hU,hUnique⟩ := primitive_OS_full_time_tube hS
  obtain ⟨P,hP⟩ := corrected_OS_native_real_packets h
  obtain ⟨W,hW⟩ := full_native_packets_from_time_tube h hP T hTa hTr
  obtain ⟨V,hV,hGram,hPositive⟩ := positive_boundary_from_native h hReal hW hTr hU.1
  refine ⟨F,h,T,hReal,hTa,hTr,hTrace,U,
    ⟨hU.1,hU.2.1,hU.2.2,hPositive,W,V,hW,hV,hGram⟩,?_⟩
  intro U' hU'
  exact hUnique U' ⟨hU'.1,hU'.2.1,hU'.2.2.1⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
