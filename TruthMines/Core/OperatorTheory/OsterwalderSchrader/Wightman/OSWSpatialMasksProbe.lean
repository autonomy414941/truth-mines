
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualNativeVacuum
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWIntrinsicSpatialClusterProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWPointGramGeometry OSWRotatedCut OSWForwardAtlas OSWAbsoluteNormalization OSWIntrinsicSpatial

namespace OSWSpatialMasks
set_option maxHeartbeats 550000

private def pullShift {n : ℕ} (a : Euclidean4) (X : Tuples n) : Tuples n :=
  X-(fun _=>a)

private theorem pullShift_chamber {n : ℕ} {X : Tuples n} (hX : PositiveTimeChamber X)
    (a : Euclidean4) (ha : a 0=0) : PositiveTimeChamber (pullShift a X) := by
  have he (j : Fin n) : pullShift a X j 0=X j 0 := by
    change (X j-a) 0=X j 0
    simp [PiLp.sub_apply,ha]
  exact ⟨fun j=>by simpa only [he] using hX.1 j,
    fun i j hij=>by simpa only [he] using hX.2 hij⟩

def spatialPoint (w : PointWord) (a : Euclidean4) (ha : a 0=0) : PointWord :=
  ⟨w.1,⟨pullShift a w.config,pullShift_chamber w.2.property a ha⟩⟩

def spatialMask {n : ℕ} {X : Tuples n} (A : PointMasks X) (a : Euclidean4) (ha : a 0=0) :
    PointMasks (pullShift a X) := by
  let e : Tuples n := fun _=>a
  let b : Flat n := flat n e
  let test (k : ℕ) := translationTest n a (A.test k)
  have hval (k : ℕ) (y : Flat n) : test k ((flat n).symm y) = A.test k ((flat n).symm (y+b)) := by
    change translationTest n a (A.test k) ((flat n).symm y)=_
    rw [translationTest_apply,map_add,show (flat n).symm b=e from (flat n).symm_apply_apply e]
    rfl
  refine ⟨test,A.radius,A.radiusTendsto,fun k=>(spatialWord a ha (makeWord (A.test k) (A.forward k) : PositiveWord PUnit.{1})).future,
    fun k y=>hval k y ▸ A.pos k (y+b),fun k y=>hval k y ▸ A.real k (y+b),?_,?_⟩
  · intro k
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    have H : y+b∈Function.support (fun z : Flat n=>A.test k ((flat n).symm z)) := by
      simpa only [Function.mem_support,hval] using hy
    have hR := A.support k (subset_closure H)
    rw [Metric.mem_closedBall,dist_eq_norm] at hR ⊢
    convert hR using 2
    simp only [pullShift,map_sub]
    dsimp [e,b]
    abel
  · intro k
    change (∫ y : Flat n,(test k ((flat n).symm y)).re)=1
    simp_rw [hval]
    exact (integral_add_right_eq_self (fun z : Flat n=>(A.test k ((flat n).symm z)).re) b).trans (A.mass k)

theorem spatialMask_quantize {F : ScalarFamily} (h : ReflectedOSTimeData F) {n : ℕ}
    {X : Tuples n} (A : PointMasks X) (a : Euclidean4) (ha : a 0=0) (k : ℕ) :
    maskVector h (spatialMask A a ha) k=intrinsicSpatial h a ha (maskVector h A k) := by
  unfold maskVector
  rw [intrinsicSpatial_q]
  simp only [wordPolynomial,spatialPolynomial,realizePolynomial_single,one_smul]
  rfl

/-- Genuine spatial OS action sends the real point configuration to
its translated center. Translation acts on the arbitrary normalized
compact masks themselves, not just on pointwise coefficients. -/
theorem real_point_states_spatial_covariant {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (K : PointWord→PointWord→ℂ) (V : PointWord→Hilb h)
    (hVK : ∀ w v,inner ℂ (V w) (V v)=K w v)
    (hMask : ∀ w, Tendsto (maskVector h (PointMasks.const w.config w.2.property)) atTop (𝓝 (V w)))
    (hGerm : ∀ w v : PointWord, ∃ (U : Set (Flat ((w.1+1)+(v.1+1))))
      (g : Flat ((w.1+1)+(v.1+1))→ℂ), IsOpen U ∧ cutCenter w v∈U ∧
        Continuous g ∧ g (cutCenter w v)=K w v ∧
        ∀ f : 𝓢(Flat ((w.1+1)+(v.1+1)),ℂ), tsupport (f : Flat ((w.1+1)+(v.1+1))→ℂ)⊆U →
          flatSchwinger F _ f=∫ z,g z*f z)
    (w : PointWord) (a : Euclidean4) (ha : a 0=0) :
    intrinsicSpatial h a ha (V w)=V (spatialPoint w a ha) := by
  let w' := spatialPoint w a ha
  let A := PointMasks.const w.config w.2.property
  let B : PointMasks w'.config := spatialMask A a ha
  let C : PointMasks w'.config := PointMasks.const w'.config w'.2.property
  let v := intrinsicSpatial h a ha (V w)
  have hB : Tendsto (maskVector h B) atTop (𝓝 v) := by
    have ht := ((intrinsicSpatial h a ha).continuous.tendsto (V w)).comp (hMask w)
    refine ht.congr (fun k=>?_ )
    exact (spatialMask_quantize h A a ha k).symm
  have hC : Tendsto (maskVector h C) atTop (𝓝 (V w')) := hMask w'
  have hh {u z : Hilb h} (P Q : PointMasks w'.config)
      (hP : Tendsto (maskVector h P) atTop (𝓝 u))
      (hQ : Tendsto (maskVector h Q) atTop (𝓝 z)) :
      inner ℂ u z=K w' w' := by
    obtain ⟨U,g,hU,hX,hg,hgK,hRep⟩ := hGerm w' w'
    exact tendsto_nhds_unique ((hP.comp tendsto_fst).inner (hQ.comp tendsto_snd))
      (actual_mask_pair_tendsto h K w' w' U g hU hX hg hgK hRep P Q)
  have hz : inner ℂ (v-V w') (v-V w')=0 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hh B B hB hB,hh B C hB hC,
      hh C B hC hB,hVK,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

#print axioms real_point_states_spatial_covariant
end OSWSpatialMasks
