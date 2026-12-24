module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality.RegulatorGeometry

/-! Compactly supported Schwartz testing of the rotated boundary
values. The uniform compact majorant is taken after the imaginary
rotation; no uniform estimate of the singular unrotated kernel is
postulated at a vanishing adjacent regulator. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function MeasureTheory
open scoped Topology BigOperators SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality

attribute [local instance] absolute_volume_haar

theorem gapIncrement_continuous (k : ℕ) : Continuous (gapIncrement (k:=k)) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i.succ).sub (continuous_apply i.castSucc)

theorem swapRelative_continuous {k : ℕ} (j : Fin k) : Continuous (swapRelative (V:=Euclidean4) j) := by
  apply continuous_pi
  intro i
  by_cases hi : i=j
  · simp only [swapRelative,hi,if_true]
    exact (continuous_apply j : Continuous (fun x : Tuples k=>x j)).neg
  · by_cases h : i.val+1=j.val ∨ i.val=j.val+1
    · simp only [swapRelative,hi,if_false,h,if_true]
      exact (continuous_apply i : Continuous (fun x : Tuples k=>x i)).add (continuous_apply j)
    · simp only [swapRelative,hi,if_false,h]
      exact (continuous_apply i : Continuous (fun x : Tuples k=>x i))

theorem continuous_nativeSlice (k : ℕ) :
    Continuous (fun w : (Fin k→ℝ)×Tuples k=>nativeSliceGaps k w.1 w.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro μ
  refine Fin.cases ?_ (fun l=>?_) μ
  · change Continuous (fun w : (Fin k→ℝ)×Tuples k=>(w.2 i 0:ℂ)+I*(w.1 i:ℂ))
    exact (Complex.continuous_ofReal.comp ((EuclideanSpace.proj 0).continuous.comp
      ((continuous_apply i).comp continuous_snd))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)))
  · have he : (fun w : (Fin k→ℝ)×Tuples k=>nativeSliceGaps k w.1 w.2 i l.succ)=
        (fun w=> (w.2 i l.succ:ℂ)) := by
      funext w
      simp [nativeSliceGaps,realGaps,heightGaps]
    rw [he]
    exact Complex.continuous_ofReal.comp ((EuclideanSpace.proj l.succ).continuous.comp
      ((continuous_apply i).comp continuous_snd))

theorem continuous_localHeights {k : ℕ} (j : Fin k) (b : ℝ) :
    Continuous (localHeights j b) := by
  apply continuous_pi
  intro i
  by_cases hi : i=j
  · simp only [localHeights,hi,if_true]
    exact continuous_id
  · simp only [localHeights,hi,if_false]
    exact continuous_const

private theorem continuous_spatial : Continuous (spatialPart : Euclidean4→SpatialGap) := by
  let A : Euclidean4→ₗ[ℝ]SpatialGap :=
    {toFun := spatialPart,map_add' := spatialPart_add,map_smul' := spatialPart_smul}
  exact A.toContinuousLinearMap.continuous

/-- One uniform compact bound for all gap coordinates on both orderings. -/
theorem compact_gap_bound {k : ℕ} (u : SpatialGap) (j : Fin k) {K : Set (Tuples (k+1))}
    (hK : IsCompact K) :
    ∃ B : ℝ,0<B ∧ ∀ X∈K,∀ i,
      (abs (gapIncrement X i 0))+(abs (inner ℝ u (spatialPart (gapIncrement X i))))≤B ∧
      (abs (swapRelative j (gapIncrement X) i 0))+
        (abs (inner ℝ u (spatialPart (swapRelative j (gapIncrement X) i))))≤B := by
  let b (v : Euclidean4) : ℝ := (abs (v 0))+(abs (inner ℝ u (spatialPart v)))
  have hb : Continuous b :=
    (EuclideanSpace.proj 0).continuous.abs.add
      ((continuous_const.inner (𝕜:=ℝ) continuous_spatial).abs)
  have hb₀ (v : Euclidean4) : 0≤b v := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let A (X : Tuples (k+1)) := ∑ i : Fin k,(b (gapIncrement X i)+b (swapRelative j (gapIncrement X) i))
  have hA : Continuous A := by
    apply continuous_finset_sum
    intro i hi
    exact (hb.comp ((continuous_apply i).comp (gapIncrement_continuous k))).add
      (hb.comp ((continuous_apply i).comp ((swapRelative_continuous j).comp (gapIncrement_continuous k))))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  let B := max 1 M
  refine ⟨B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro X hX i
  have hs : b (gapIncrement X i)+b (swapRelative j (gapIncrement X) i)≤A X :=
    Finset.single_le_sum (f:=fun l : Fin k=>b (gapIncrement X l)+b (swapRelative j (gapIncrement X) l))
      (fun l _=>add_nonneg (hb₀ _) (hb₀ _)) (Finset.mem_univ i)
  have hB : A X≤B := (le_abs_self _).trans ((hM X hX).trans (le_max_right _ _))
  constructor <;> change b _≤B <;> linarith [hb₀ (gapIncrement X i),hb₀ (swapRelative j (gapIncrement X) i)]

/-- Compactly supported integration is continuous when the complete
regulated packet path remains inside an open holomorphy domain on the
entire compact parameter/support product. -/
theorem compact_rotated_integral_limit {k : ℕ}
    (f : Test (k+1)) (hc : HasCompactSupport (f : Tuples (k+1)→ℂ))
    {O : Set (ComplexGaps k)} (hO : IsOpen O)
    (H : ComplexGaps k→ℂ) (hH : ContinuousOn H O)
    (A : ℝ×Tuples (k+1)→ComplexGaps k) (hA : Continuous A)
    (hDom : ∀ e∈Icc (0:ℝ) 1,∀ X∈tsupport (f : Tuples (k+1)→ℂ),A (e,X)∈O) :
    Tendsto (fun e=>∫ X : Tuples (k+1),H (A (e,X))*f X) (𝓝[Ioc (0:ℝ) 1] 0)
      (𝓝 (∫ X : Tuples (k+1),H (A (0,X))*f X)) := by
  let K := tsupport (f : Tuples (k+1)→ℂ)
  let l := 𝓝[Ioc (0:ℝ) 1] 0
  have hHC : ContinuousOn (H ∘ A) (Icc (0:ℝ) 1 ×ˢ K) :=
    hH.comp hA.continuousOn (fun x hx=>hDom x.1 hx.1 x.2 hx.2)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hHC
  let B := max M 0
  let G (e : ℝ) (X : Tuples (k+1)) := H (A (e,X))*f X
  have hMeas : ∀ᶠ e in l, AEStronglyMeasurable (G e) volume := by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioc (0:ℝ) 1)] with e he
    let A' := fun X : Tuples (k+1)=>A (e,X)
    let V := A' ⁻¹' O
    have ha : Continuous A' := hA.comp (continuous_const.prodMk continuous_id)
    have hv : IsOpen V := hO.preimage ha
    have hK : K⊆V := fun X hX=>hDom _ ⟨he.1.le,he.2⟩ _ hX
    have hC : ContinuousOn (G e) V :=
      (hH.comp ha.continuousOn (fun _ hx=>hx)).mul f.continuous.continuousOn
    have hS : tsupport (G e)⊆V := tsupport_mul_subset_right.trans hK
    exact (hC.continuous_of_tsupport_subset hv hS).aestronglyMeasurable
  have hBd : ∀ᶠ e in l,∀ᵐ X : Tuples (k+1) ∂volume,‖G e X‖≤B*‖f X‖ := by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioc (0:ℝ) 1)] with e he
    apply Eventually.of_forall
    intro X
    by_cases hx : X∈K
    · change ‖H (A (e,X))*f X‖≤B*‖f X‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM (e,X) ⟨⟨he.1.le,he.2⟩,hx⟩).trans (le_max_left _ _)) (norm_nonneg _)
    · have h0 : f X=0 := image_eq_zero_of_notMem_tsupport hx
      simp [G,h0]
  have hI : Integrable (fun X=>B*‖f X‖) := f.integrable.norm.const_mul B
  have hP : ∀ᵐ X : Tuples (k+1) ∂volume,Tendsto (fun e=>G e X) l (𝓝 (G 0 X)) := by
    apply Eventually.of_forall
    intro X
    by_cases hx : X∈K
    · have h₀ := hDom 0 (by norm_num) X hx
      have hC : ContinuousAt H (A (0,X)) := (hH _ h₀).continuousAt (hO.mem_nhds h₀)
      have hA' : Continuous (fun e : ℝ=>A (e,X)) := hA.comp (continuous_id.prodMk continuous_const)
      exact ((hC.tendsto.comp ((hA'.tendsto 0).mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds)
    · have h0 : f X=0 := image_eq_zero_of_notMem_tsupport hx
      simp only [G,h0,mul_zero]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence _ hMeas hBd hI hP

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
