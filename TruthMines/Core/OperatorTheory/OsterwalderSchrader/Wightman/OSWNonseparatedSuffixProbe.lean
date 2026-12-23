import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWArbitrarySuffixHolProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWWickCutTensorProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology NNReal SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWPointJetsComplex OSWPositiveFrequencyUniqueness OSWActualLocalityMatrix OSWWickCutTensor

namespace OSWNonseparatedSuffix

def shiftTest {n : ℕ} (a : Tuples n) : Test n →L[ℂ] Test n :=
  SchwartzMap.compSubConstCLM ℂ a

@[simp] theorem shiftTest_apply {n : ℕ} (a : Tuples n) (f : Test n) (x : Tuples n) :
    shiftTest a f x=f (x-a) := by simp [shiftTest]

@[simp] theorem shiftTest_zero {n : ℕ} (f : Test n) : shiftTest 0 f=f := by
  ext x
  rw [shiftTest_apply,sub_zero]

theorem shiftTest_shift {n : ℕ} (a b : Tuples n) (f : Test n) :
    shiftTest a (shiftTest b f)=shiftTest (a+b) f := by
  ext x
  simp only [shiftTest_apply]
  congr 1
  abel

theorem shiftTest_tsupport {n : ℕ} (a : Tuples n) (f : Test n) :
    tsupport (shiftTest a f : Tuples n→ℂ)=(fun x : Tuples n=>x+a) '' tsupport (f : Tuples n→ℂ) := by
  let e := Homeomorph.addRight (-a)
  have eq : tsupport (shiftTest a f : Tuples n→ℂ)=e ⁻¹' tsupport (f : Tuples n→ℂ) := by
    rw [tsupport,tsupport,e.preimage_closure]
    congr 1
  rw [eq]
  ext x
  change x+-a∈tsupport (f : Tuples n→ℂ) ↔ x∈(fun y : Tuples n=>y+a) '' tsupport (f : Tuples n→ℂ)
  constructor
  · intro hx
    exact ⟨x+-a,hx,by abel⟩
  · rintro ⟨y,hy,rfl⟩
    simpa only [add_assoc,add_neg_cancel,add_zero] using hy

theorem shiftTest_compact {n : ℕ} (a : Tuples n) {f : Test n}
    (h : HasCompactSupport (f : Tuples n→ℂ)) :
    HasCompactSupport (shiftTest a f : Tuples n→ℂ) := by
  change IsCompact (tsupport (shiftTest a f : Tuples n→ℂ))
  rw [shiftTest_tsupport]
  exact h.image (continuous_id.add continuous_const)

def suffixAt (n m : ℕ) (a : Euclidean4) : Tuples n :=
  fun i=>if m ≤ i.val then a else 0

@[simp] theorem suffixAt_add {n m : ℕ} (a b : Euclidean4) :
    suffixAt n m (a+b)=suffixAt n m a+suffixAt n m b := by
  funext i
  by_cases h : m ≤ i.val <;> simp [suffixAt,h]

@[simp] theorem suffixAt_smul {n m : ℕ} (t : ℝ) (a : Euclidean4) :
    suffixAt n m (t • a)=t • suffixAt n m a := by
  funext i
  by_cases h : m ≤ i.val <;> simp [suffixAt,h]

theorem shiftTest_suffix_tensor {m n : ℕ} (f : Test m) (g : Test n) (a : Euclidean4) :
    shiftTest (suffixAt (m+n) m a) (combineTests f g) =
      combineTests f (translationTest n (-a) g) := by
  ext x
  simp only [shiftTest_apply,combineTests_apply,translationTest_apply]
  congr 2
  · funext i
    change x (Fin.castAdd n i)-(if m ≤ i.val then a else 0)=_
    rw [if_neg (not_le.mpr i.isLt),sub_zero]
  · funext j
    change x (Fin.natAdd m j)-(if m ≤ m+j.val then a else 0)=_
    rw [if_pos (Nat.le_add_right m j.val),sub_eq_add_neg]

/-- A genuinely joint compact test admits the same spectral holomorphic
suffix shift, without assuming it is a product across the cut. -/
theorem actual_Wick_joint_suffix_upper {F W : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W)
    (hSame : G.timeAction=intrinsicPhysicalTime h.reflectedTimeData)
    {n m : ℕ} (hm : m ≤ n) (f : Test n) (hf : HasCompactSupport (f : Tuples n→ℂ)) :
    ∃ J : ℂ→ℂ,ContinuousOn J {z|0 ≤ z.im} ∧ DifferentiableOn ℂ J {z|0<z.im} ∧
      ∀ t : ℝ,J t=W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (timeVector t)) f) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨c,u,v,hSum,hCost⟩ := exists_compact_projective_Wick_cut G f hf
  obtain ⟨J,hJC,hJH,hJ⟩ := intrinsic_matrixHol_summation h.reflectedTimeData c
    (fun j=>G.q m (u j)) (fun j=>G.q l (v j)) hCost
  refine ⟨J,hJC,hJH,fun t=>?_⟩
  rw [hJ]
  let L := (W (m+l) (fun _=>PUnit.unit)).comp (shiftTest (suffixAt (m+l) m (timeVector t)))
  have hh := L.hasSum hSum
  refine (hh.congr_fun (fun i=>?_)).tsum_eq
  symm
  change L (c i • reflectedTestPair (LinearIsometryEquiv.refl ℝ Euclidean4) (u i) (v i))=_
  rw [map_smul,smul_eq_mul]
  congr 1
  change W (m+l) (fun _=>PUnit.unit)
    (shiftTest (suffixAt (m+l) m (timeVector t)) (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) (u i)) (v i)))=_
  rw [shiftTest_suffix_tensor,← G.gram,G.time_covariance,hSame]

theorem actual_Wick_joint_suffix_line_unique {F W : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W)
    (hSame : G.timeAction=intrinsicPhysicalTime h.reflectedTimeData) {n m : ℕ} (hm : m ≤ n)
    (f g : Test n) (hf : HasCompactSupport (f : Tuples n→ℂ)) (hg : HasCompactSupport (g : Tuples n→ℂ))
    (hL : ∀ᶠ t : ℝ in 𝓝 0,
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (timeVector t)) f)=
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (timeVector t)) g)) :
    ∀ t : ℝ,W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (timeVector t)) f)=
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (timeVector t)) g) := by
  obtain ⟨F₀,hFc,hFh,hF⟩ := actual_Wick_joint_suffix_upper h G hSame hm f hf
  obtain ⟨G₀,hGc,hGh,hG⟩ := actual_Wick_joint_suffix_upper h G hSame hm g hg
  have hZ : ∀ᶠ t : ℝ in 𝓝 0, F₀ t-G₀ t=0 := by
    filter_upwards [hL] with t ht
    rw [hF,hG,ht,sub_self]
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.1 hZ
  have hLocal (t : ℝ) (ht : t∈Ioo (-δ) δ) : F₀ t-G₀ t=0 := by
    apply hB
    simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using ht
  have H := continuous_upper_boundary_zero_on_interval (by linarith : -δ<δ)
    (hFc.sub hGc) (hFh.sub hGh) hLocal
  intro t
  rw [←hF,←hG]
  exact sub_eq_zero.mp (H t)

#print axioms actual_Wick_joint_suffix_upper
#print axioms actual_Wick_joint_suffix_line_unique
end OSWNonseparatedSuffix
