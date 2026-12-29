module

public import TruthMines.Results.FewDistances.ThreeDistance64.MacroLocal

/-! # Projected chords of two distinct small colors cannot alternate -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Fin 3 → E} {U D : E} {T : Finset E} {S : Set E}
variable {α β t : ℝ} {lam : Fin 3 → ℝ}

private def segmentMark (a c : E) (s : ℝ) : E := a+s • (c-a)

private theorem projected_alternating_chords (π : E →ₗ[ℝ] (ℝ × ℝ)) (a b c d : E)
    (habc : 0<projectedArea (π (b-a)) (π (c-a)))
    (hacd : 0<projectedArea (π (c-a)) (π (d-a)))
    (habd : 0<projectedArea (π (b-a)) (π (d-a)))
    (hbcd : 0<projectedArea (π (c-b)) (π (d-b))) :
    ∃ s u : ℝ,0≤s ∧ s≤1 ∧ 0≤u ∧ u≤1 ∧ π (segmentMark a c s)=π (segmentMark b d u) := by
  let e := π (c-a)
  let f := π (d-b)
  let q := π (b-a)
  have hqf : q+f=π (d-a) := by change π (b-a)+π (d-b)=_; rw [← map_add]; congr 1; abel
  have hEq : e-q=π (c-b) := by change π (c-a)-π (b-a)=_; rw [← map_sub]; congr 1; abel
  have h₀ : projectedArea e q<0 := by rw [projectedArea_rev]; exact neg_lt_zero.mpr habc
  have h₁ : 0<projectedArea e (q+f) := by rwa [hqf]
  have h₂ : 0<projectedArea f (-q) := by
    rw [projectedArea_neg_right,← projectedArea_rev q f]
    have H : 0<projectedArea q (q+f) := by rw [hqf]; exact habd
    rw [projectedArea_add_right,show projectedArea q q=0 by unfold projectedArea; ring,zero_add] at H
    exact H
  have h₃ : projectedArea f (e-q)<0 := by
    rw [hEq,projectedArea_rev]
    exact neg_lt_zero.mpr hbcd
  obtain ⟨s,u,hs₀,hs₁,hu₀,hu₁,hE⟩ := exists_strict_chord_crossing h₀ h₁ h₂ h₃
  refine ⟨s,u,hs₀.le,hs₁.le,hu₀.le,hu₁.le,?_⟩
  simp only [segmentMark,map_add,map_smul]
  change π a+s • e=π b+u • f
  rw [hE]
  have hq' : q=π b-π a := by unfold q; rw [map_sub]
  rw [hq']
  abel

private theorem exists_near_segment_endpoint {a c : E} {s t : ℝ}
    (hs : 0≤s) (hs' : s≤1) (hac : ‖c-a‖≤t) :
    ∃ x : E,(x=a ∨ x=c) ∧ ‖x-segmentMark a c s‖≤t/2 := by
  have ht := (norm_nonneg _).trans hac
  by_cases h : s≤1/2
  · refine ⟨a,Or.inl rfl,?_⟩
    have he : a-segmentMark a c s=-(s • (c-a)) := by unfold segmentMark; abel
    rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hac hs).trans (by nlinarith only [mul_le_mul_of_nonneg_right h ht])
  · refine ⟨c,Or.inr rfl,?_⟩
    have he : c-segmentMark a c s=(1-s) • (c-a) := by unfold segmentMark; module
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs')]
    exact (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hs')).trans (by
      have hh : 1-s≤(1/2:ℝ) := by linarith only [le_of_not_ge h]
      nlinarith only [mul_le_mul_of_nonneg_right hh ht])

private theorem AxialChart.segment_height_near_base (C : AxialChart P U D)
    (M : EquilateralBipyramid P U D 1) (B : BipyramidBalance P U D lam α β)
    {color : E → Fin 3} (G : UnitBaseCloud P T color t) (F : ExteriorPatch P U D S T 1)
    (hdim : Module.finrank ℝ E=3) (ht : t<1/3)
    {a c : E} (ha : a∈T) (hc : c∈T) (he : color a=color c)
    {s : ℝ} (hs : 0≤s) (hs' : s≤1) :
    |C.height (segmentMark a c s-P (color a))|≤t := by
  let p := P (color a)
  have H (x : E) (hx : x∈T) (hh : color x=color a) : |C.height (x-p)|≤t := by
    have hL := G.local_chord_of_small_middle F M hdim ht (G.base_target (color a)) hx
      ((G.base_color (color a)).trans hh.symm)
    exact (C.height_le_norm_of_local M B F.upper_span F.lower_span hL).trans (by rw [← hh]; exact G.near x hx)
  have hE : segmentMark a c s-p=(1-s) • (a-p)+s • (c-p) := by unfold segmentMark; module
  change |C.height (segmentMark a c s-p)|≤_
  rw [hE,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ |(1-s)*C.height (a-p)|+|s*C.height (c-p)| := abs_add_le _ _
    _ = (1-s)*|C.height (a-p)|+s*|C.height (c-p)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs'),abs_of_nonneg hs]
    _ ≤ (1-s)*t+s*t := add_le_add (mul_le_mul_of_nonneg_left (H a ha rfl) (sub_nonneg.mpr hs'))
      (mul_le_mul_of_nonneg_left (H c hc he.symm) hs)
    _ = t := by ring

theorem UnitBaseCloud.no_two_color_alternation
    {color : E → Fin 3} (G : UnitBaseCloud P T color t)
    (F : ExteriorPatch P U D S T 1) (M : EquilateralBipyramid P U D 1)
    (B : BipyramidBalance P U D lam α β) (C : AxialChart P U D)
    (hdim : Module.finrank ℝ E=3) (ht : t<1/3)
    {a b c d : E} (ha : a∈T) (hb : b∈T) (hc : c∈T) (hd : d∈T)
    (hAC : color a=color c) (hBD : color b=color d) (hAB : color a≠color b)
    (habc : 0<projectedArea (C.hexProjected (fun _ => 0) (b-a)) (C.hexProjected (fun _ => 0) (c-a)))
    (hacd : 0<projectedArea (C.hexProjected (fun _ => 0) (c-a)) (C.hexProjected (fun _ => 0) (d-a)))
    (habd : 0<projectedArea (C.hexProjected (fun _ => 0) (b-a)) (C.hexProjected (fun _ => 0) (d-a)))
    (hbcd : 0<projectedArea (C.hexProjected (fun _ => 0) (c-b)) (C.hexProjected (fun _ => 0) (d-b))) :
    False := by
  let π := C.hexProjected (fun _ => 0)
  obtain ⟨s,u,hs,hs',hu,hu',hE⟩ := projected_alternating_chords π a b c d habc hacd habd hbcd
  let X := segmentMark a c s
  let Y := segmentMark b d u
  obtain ⟨x,hx,hNearX⟩ := exists_near_segment_endpoint hs hs' (G.short c hc a ha hAC.symm)
  obtain ⟨y,hy,hNearY⟩ := exists_near_segment_endpoint hu hu' (G.short d hd b hb hBD.symm)
  have hxm : x∈T ∧ color x=color a := by
    rcases hx with rfl|rfl
    · exact ⟨ha,rfl⟩
    · exact ⟨hc,hAC.symm⟩
  have hym : y∈T ∧ color y=color b := by
    rcases hy with rfl|rfl
    · exact ⟨hb,rfl⟩
    · exact ⟨hd,hBD.symm⟩
  have hxy := G.long x hxm.1 y hym.1 (by rw [hxm.2,hym.2]; exact hAB)
  have hX := C.segment_height_near_base M B G F hdim ht ha hc hAC hs hs'
  have hY := C.segment_height_near_base M B G F hdim ht hb hd hBD hu hu'
  have hA : π (X-Y)=0 := by rw [map_sub]; exact sub_eq_zero.mpr hE
  have hAxis : X-Y=C.height (X-Y) • (U-D) := by
    refine (C.eq_physicalHexLift (X-Y)).trans ?_
    change physicalHexLift P U D (π (X-Y)) (C.height (X-Y))=_
    rw [hA,physicalHexLift]
    simp
  have hC : C.height (X-Y)=C.height (X-P (color a))-C.height (Y-P (color b)) := by
    have h : X-Y=(X-P (color a))-(Y-P (color b))+(P (color a)-P (color b)) := by abel
    nth_rw 1 [h]
    rw [map_add,map_sub,C.height_base,add_zero]
  have hDist : ‖X-Y‖≤2*t := by
    rw [hAxis,norm_smul,Real.norm_eq_abs,M.apex_dist,mul_one,hC]
    exact (abs_sub _ _).trans (by linarith only [hX,hY])
  have hD₁ := norm_add_le (x-X) (X-Y)
  have hD₂ := norm_add_le ((x-X)+(X-Y)) (Y-y)
  rw [show (x-X)+(X-Y)+(Y-y)=x-y by abel,norm_sub_rev Y y] at hD₂
  change ‖x-X‖≤t/2 at hNearX
  change ‖y-Y‖≤t/2 at hNearY
  linarith only [hD₁,hD₂,hxy,hNearX,hNearY,hDist,ht]

end TruthMines.FewDistances.ThreeDistance64
