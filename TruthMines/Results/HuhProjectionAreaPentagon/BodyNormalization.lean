/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.Statement
public import TruthMines.Results.HuhProjectionAreaPentagon.ThreeCoordinateBound
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Coordinate normalization for genuine convex bodies

Each coordinate image is its actual compact interval. Strictly positive pair areas exclude
zero widths. Independent positive affine coordinate changes rescale the actual product
Lebesgue measures, not a numerical proxy of projection area.
-/

@[expose] public section

open Set MeasureTheory

namespace TruthMines.Results.HuhProjectionAreaPentagon

private theorem coordProj2_continuous (i j : Fin 5) : Continuous (coordProj2 i j) :=
  (continuous_apply i).prodMk (continuous_apply j)

private theorem coordProj2_convex {A : Set (Fin 5 → ℝ)} (hA : Convex ℝ A) (i j : Fin 5) :
    Convex ℝ (coordProj2 i j '' A) :=
  hA.linear_image ((LinearMap.proj i).prod (LinearMap.proj j))

noncomputable def coordinateLo (A : Set (Fin 5 → ℝ)) (i : Fin 5) : ℝ :=
  sInf ((fun x => x i) '' A)

noncomputable def coordinateHi (A : Set (Fin 5 → ℝ)) (i : Fin 5) : ℝ :=
  sSup ((fun x => x i) '' A)

noncomputable def coordinateWidth (A : Set (Fin 5 → ℝ)) (i : Fin 5) : ℝ :=
  coordinateHi A i - coordinateLo A i

theorem coordinate_image_eq_Icc {A : Set (Fin 5 → ℝ)} (hA : IsConvexBody5 A) (i : Fin 5) :
    (fun x => x i) '' A = Icc (coordinateLo A i) (coordinateHi A i) := by
  let S := (fun x : Fin 5 → ℝ => x i) '' A
  have hc : IsCompact S := hA.2.1.image (continuous_apply i)
  have hn : S.Nonempty := hA.1.image _
  have hcv : Convex ℝ S := hA.2.2.linear_image (LinearMap.proj i)
  change S = Icc (sInf S) (sSup S)
  apply Subset.antisymm
  · intro x hx
    exact ⟨csInf_le hc.bddBelow hx,le_csSup hc.bddAbove hx⟩
  · exact hcv.ordConnected.out (hc.sInf_mem hn) (hc.sSup_mem hn)

theorem coordinateWidth_nonneg {A : Set (Fin 5 → ℝ)} (hA : IsConvexBody5 A) (i : Fin 5) :
    0 ≤ coordinateWidth A i := by
  obtain ⟨x,hx⟩ := hA.1
  have hm : x i ∈ Icc (coordinateLo A i) (coordinateHi A i) := by
    rw [← coordinate_image_eq_Icc hA i]
    exact ⟨x,hx,rfl⟩
  exact sub_nonneg.mpr (hm.1.trans hm.2)

theorem coordinateWidth_pos {A : Set (Fin 5 → ℝ)} (hA : IsConvexBody5 A)
    (harea : ∀ i j : Fin 5, i ≠ j → 0 < projArea2 A i j) (i : Fin 5) :
    0 < coordinateWidth A i := by
  by_contra! h
  have hzero : coordinateWidth A i = 0 := le_antisymm h (coordinateWidth_nonneg hA i)
  have heq : coordinateHi A i = coordinateLo A i := sub_eq_zero.mp hzero
  let j : Fin 5 := i+1
  have hij : i ≠ j := by
    dsimp [j]
    fin_cases i <;> decide
  have hc : coordProj2 i j '' A ⊆
      Icc (coordinateLo A i) (coordinateHi A i) ×ˢ
        Icc (coordinateLo A j) (coordinateHi A j) := by
    rintro _ ⟨x,hx,rfl⟩
    constructor
    · rw [← coordinate_image_eq_Icc hA i]
      exact ⟨x,hx,rfl⟩
    · rw [← coordinate_image_eq_Icc hA j]
      exact ⟨x,hx,rfl⟩
  have hrect : (volume : Measure (ℝ × ℝ))
      (Icc (coordinateLo A i) (coordinateHi A i) ×ˢ
        Icc (coordinateLo A j) (coordinateHi A j)) = 0 := by
    change (volume : Measure ℝ).prod volume _ = _
    rw [Measure.prod_prod,Real.volume_Icc,heq,sub_self,ENNReal.ofReal_zero,zero_mul]
  have hz := measure_mono_null hc hrect
  have hp := harea i j hij
  unfold projArea2 at hp
  rw [hz,ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

noncomputable def normalizeCoordinates (A : Set (Fin 5 → ℝ)) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => (x i-coordinateLo A i)/coordinateWidth A i

noncomputable def normalizedBody (A : Set (Fin 5 → ℝ)) : Set (Fin 5 → ℝ) :=
  normalizeCoordinates A '' A

private theorem normalizeCoordinates_continuous (A : Set (Fin 5 → ℝ)) :
    Continuous (normalizeCoordinates A) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).sub continuous_const).div_const _

theorem normalizedBody_convexBody {A : Set (Fin 5 → ℝ)} (hA : IsConvexBody5 A)
    (hw : ∀ i, 0 < coordinateWidth A i) : IsConvexBody5 (normalizedBody A) := by
  refine ⟨hA.1.image _,hA.2.1.image (normalizeCoordinates_continuous A),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨a • x+b • y,hA.2.2 hx hy ha hb hab,?_⟩
  funext i
  change (a*x i+b*y i-coordinateLo A i)/coordinateWidth A i =
    a*((x i-coordinateLo A i)/coordinateWidth A i)+
      b*((y i-coordinateLo A i)/coordinateWidth A i)
  field_simp [ne_of_gt (hw i)]
  linear_combination (coordinateLo A i)*hab

theorem normalizedBody_coordinate_image {A : Set (Fin 5 → ℝ)} (hA : IsConvexBody5 A)
    (hw : ∀ i, 0 < coordinateWidth A i) (i : Fin 5) :
    (fun x => x i) '' normalizedBody A = Icc (0 : ℝ) 1 := by
  have hd := hw i
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hm : x i ∈ Icc (coordinateLo A i) (coordinateHi A i) := by
      rw [← coordinate_image_eq_Icc hA i]
      exact ⟨x,hx,rfl⟩
    change (x i-coordinateLo A i)/coordinateWidth A i ∈ Icc (0 : ℝ) 1
    refine ⟨div_nonneg (sub_nonneg.mpr hm.1) hd.le,(div_le_iff₀ hd).2 ?_⟩
    unfold coordinateWidth
    linarith [hm.2]
  · intro t ht
    have hm : coordinateLo A i+coordinateWidth A i*t ∈ Icc (coordinateLo A i) (coordinateHi A i) := by
      have h0 := mul_nonneg hd.le ht.1
      have h1 := mul_le_mul_of_nonneg_left ht.2 hd.le
      have hsum : coordinateLo A i+coordinateWidth A i = coordinateHi A i := by
        unfold coordinateWidth
        ring
      constructor <;> linarith
    rw [← coordinate_image_eq_Icc hA i] at hm
    obtain ⟨x,hx,hxi⟩ := hm
    refine ⟨normalizeCoordinates A x,⟨x,hx,rfl⟩,?_⟩
    change (x i-coordinateLo A i)/coordinateWidth A i = t
    change x i = coordinateLo A i+coordinateWidth A i*t at hxi
    rw [hxi]
    field_simp [ne_of_gt hd]
    ring

private theorem map_affine_normalization (a : ℝ) {d : ℝ} (hd : 0 < d) :
    Measure.map (fun x : ℝ => (x-a)/d) volume = ENNReal.ofReal d • volume := by
  have hf : (fun x : ℝ => (x-a)/d) = (fun x => d⁻¹*x) ∘ (fun x => x + -a) := by
    funext x
    simp only [Function.comp_apply,sub_eq_add_neg,div_eq_mul_inv,mul_comm]
  rw [hf,← Measure.map_map (measurable_const_mul _) (measurable_add_const _),
    map_add_right_eq_self,Real.map_volume_mul_left (inv_ne_zero (ne_of_gt hd))]
  rw [inv_inv,abs_of_pos hd]

private theorem affine_product_area {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (a b : ℝ) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (volume S).toReal = (d*e)*
      (volume (Prod.map (fun x => (x-a)/d) (fun y => (y-b)/e) '' S)).toReal := by
  let f : ℝ → ℝ := fun x => (x-a)/d
  let g : ℝ → ℝ := fun y => (y-b)/e
  have hf : Continuous f := (continuous_id.sub continuous_const).div_const _
  have hg : Continuous g := (continuous_id.sub continuous_const).div_const _
  have hmap : Measure.map (Prod.map f g) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (d*e) • volume := by
    change Measure.map (Prod.map f g) ((volume : Measure ℝ).prod volume) =
      ENNReal.ofReal (d*e) • ((volume : Measure ℝ).prod volume)
    rw [← Measure.map_prod_map volume volume hf.measurable hg.measurable,
      map_affine_normalization a hd,map_affine_normalization b he,
      Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
      ← ENNReal.ofReal_mul hd.le]
  have hfi : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    field_simp [ne_of_gt hd] at hxy
    linarith
  have hgi : Function.Injective g := by
    intro x y hxy
    dsimp [g] at hxy
    field_simp [ne_of_gt he] at hxy
    linarith
  have hinj : Function.Injective (Prod.map f g) := by
    intro x y hxy
    exact Prod.ext (hfi (congrArg Prod.fst hxy)) (hgi (congrArg Prod.snd hxy))
  have hc : Continuous (Prod.map f g) := (hf.comp continuous_fst).prodMk (hg.comp continuous_snd)
  have hmeasure := congrArg (fun μ : Measure (ℝ × ℝ) => μ (Prod.map f g '' S)) hmap
  rw [Measure.map_apply hc.measurable (hS.image hc).measurableSet,
    Set.preimage_image_eq S hinj,Measure.smul_apply,smul_eq_mul] at hmeasure
  have hreal := congrArg ENNReal.toReal hmeasure
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hd.le he.le)] at hreal
  exact hreal

theorem normalizedBody_area {A : Set (Fin 5 → ℝ)} (hA : IsConvexBody5 A)
    (hw : ∀ i, 0 < coordinateWidth A i) (i j : Fin 5) :
    projArea2 A i j = (coordinateWidth A i*coordinateWidth A j)*projArea2 (normalizedBody A) i j := by
  have h := affine_product_area (hA.2.1.image (coordProj2_continuous i j))
    (coordinateLo A i) (coordinateLo A j) (hw i) (hw j)
  have heq : Prod.map (fun x => (x-coordinateLo A i)/coordinateWidth A i)
      (fun y => (y-coordinateLo A j)/coordinateWidth A j) '' (coordProj2 i j '' A) =
      coordProj2 i j '' normalizedBody A := by
    rw [normalizedBody,Set.image_image,Set.image_image]
    rfl
  rw [heq] at h
  exact h

theorem projArea2_symm {A : Set (Fin 5 → ℝ)} (hc : IsCompact A) (i j : Fin 5) :
    projArea2 A i j = projArea2 A j i := by
  have hm : Measure.map Prod.swap (volume : Measure (ℝ × ℝ)) = volume :=
    Measure.prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hs := (hc.image (coordProj2_continuous j i)).measurableSet
  have heq : Prod.swap ⁻¹' (coordProj2 j i '' A) = coordProj2 i j '' A := by
    ext p
    constructor
    · rintro ⟨x,hx,hxp⟩
      exact ⟨x,hx,Prod.ext (congrArg Prod.snd hxp) (congrArg Prod.fst hxp)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ (coordProj2 j i '' A)) hm
  rw [Measure.map_apply measurable_swap hs,heq] at h
  exact congrArg ENNReal.toReal h

/-- The pair projection of a normalized convex body is a genuine full strip. -/
theorem normalized_strip {A : Set (Fin 5 → ℝ)} (hA : IsConvexBody5 A)
    (hw : ∀ i : Fin 5, (fun x => x i) '' A = Icc (0 : ℝ) 1) (i j : Fin 5) :
    FullStrip (coordProj2 i j '' A) := by
  refine ⟨hA.2.1.image (coordProj2_continuous i j),coordProj2_convex hA.2.2 i j,?_,?_⟩
  · rw [Set.image_image]
    exact hw i
  · rw [Set.image_image]
    exact hw j

/-- Actual three-coordinate projection of a body whose coordinate widths are one. -/
theorem normalized_triangle_areas {A : Set (Fin 5 → ℝ)} (hA : IsConvexBody5 A)
    (hw : ∀ i : Fin 5, (fun x => x i) '' A = Icc (0 : ℝ) 1) (i j k : Fin 5) :
    projArea2 A i k ≤ (13/10 : ℝ)*(projArea2 A j i+projArea2 A j k) := by
  let B : Set (ℝ × ℝ × ℝ) := (fun x : Fin 5 → ℝ => (x i,x j,x k)) '' A
  have hXY : projectionXY B = coordProj2 j i '' A := by
    unfold projectionXY B
    rw [Set.image_image]
    rfl
  have hYZ : projectionYZ B = coordProj2 j k '' A := by
    unfold projectionYZ B
    rw [Set.image_image]
    rfl
  have hXZ : projectionXZ B = coordProj2 i k '' A := by
    unfold projectionXZ B
    rw [Set.image_image]
    rfl
  have hP : FullStrip (projectionXY B) := hXY.symm ▸ normalized_strip hA hw j i
  have hQ : FullStrip (projectionYZ B) := hYZ.symm ▸ normalized_strip hA hw j k
  have h := normalized_three_coordinate_bound B hP hQ
  rw [hXY,hYZ,hXZ] at h
  exact h

end TruthMines.Results.HuhProjectionAreaPentagon
