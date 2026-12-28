module

public import TruthMines.Results.FewDistances.ThreeDistance64.StrictLocalMargins
public import TruthMines.Results.FewDistances.ThreeDistance64.ExteriorWalk

/-! # The low-middle-scale base cloud has local height control -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {T : Finset E} {S : Set E}
variable {α β t : ℝ} {lam : Fin 3 → ℝ}

theorem LocalSilhouette.negate_chord {e : E} (L : LocalSilhouette P U D e) :
    LocalSilhouette P U D (-e) := by
  have H (p : E) (h : supportsAlong (bipyramidMarks P U D) p e) :
      supportsAlong (bipyramidMarks P U D) p (-e) := by
    obtain ⟨f,hf,he,hM⟩ := h
    exact ⟨f,hf,by rw [map_neg,he,neg_zero],hM⟩
  refine ⟨H U L.upper,H D L.lower,?_⟩
  intro i
  rcases L.base i with h|h
  · exact Or.inl (H _ h)
  · right
    intro y hy a he
    exact h y hy (-a) (he.trans (by rw [smul_neg,neg_smul]))

theorem AxialChart.height_le_norm_of_local (C : AxialChart P U D)
    (M : EquilateralBipyramid P U D 1) (B : BipyramidBalance P U D lam α β)
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤)
    {e : E} (L : LocalSilhouette P U D e) : |C.height e|≤‖e‖ := by
  have hp (x : E) (Lx : LocalSilhouette P U D x) (hx : 0<C.height x) : C.height x≤‖x‖ := by
    have he := C.reconstruct x
    have h' : LocalSilhouette P U D (C.height x • (U-D)+∑ i,C.horizontal i x • P i) := he ▸ Lx
    obtain ⟨k,hK,_⟩ := h'.positive_height_bounds M B (fun i => C.horizontal i x)
      (C.horizontal_sum x) hx hU hD
    rw [← he,div_one] at hK
    linarith only [hK,abs_nonneg (C.horizontal k x)]
  rcases lt_trichotomy (C.height e) 0 with h|h|h
  · have H := hp (-e) L.negate_chord (by rw [map_neg]; exact neg_pos.mpr h)
    rwa [map_neg,norm_neg,← abs_of_neg h] at H
  · rw [h,abs_zero]; exact norm_nonneg _
  · rw [abs_of_pos h]; exact hp _ L h

theorem EquilateralBipyramid.localSilhouette_zero (M : EquilateralBipyramid P U D 1) :
    LocalSilhouette P U D (0:E) := by
  let A := bipyramidMarks P U D
  have hu : U∈A := Or.inr (by simp)
  have hd : D∈A := Or.inr (by simp)
  have hp (i : Fin 3) : P i∈A := Or.inl (Set.mem_range_self _)
  have H (x y : E) (hy : y∈A) (he : ‖x-y‖=1) : supportsAlong A x (0:E) := by
    obtain ⟨f,hf,hN⟩ := exists_dual_vector'' ℝ (x-y)
    have hfN : f (x-y)=1 := hN.trans he
    refine ⟨f,⟨x-y,by rw [hfN]; norm_num⟩,map_zero _,?_⟩
    intro q hq
    have h := (dual_eval_le f hf (q-y)).trans (M.diameter q hq y hy)
    rw [map_sub] at hfN h
    linarith only [hfN,h]
  exact ⟨H U D hd M.apex_dist,H D U hu ((norm_sub_rev D U).trans M.apex_dist),
    fun i => Or.inl (H (P i) U hu (M.base_upper i))⟩

/-- The three base groups come with their actual colors at unit top
scale. The labels need only be valid on the finite cloud. -/
structure UnitBaseCloud (P : Fin 3 → E) (T : Finset E) (color : E → Fin 3) (t : ℝ) : Prop where
  base_target : ∀ i,P i∈T
  base_color : ∀ i,color (P i)=i
  near : ∀ x∈T,‖x-P (color x)‖≤t
  short : ∀ x∈T,∀ y∈T,color x=color y → ‖x-y‖≤t
  long : ∀ x∈T,∀ y∈T,color x≠color y → ‖x-y‖=1

private theorem ExteriorPatch.mark_subset (F : ExteriorPatch P U D S T 1) :
    bipyramidMarks P U D⊆S := by
  intro p hp
  simp only [bipyramidMarks,Set.mem_union,Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with ⟨i,rfl⟩|rfl|rfl
  · exact F.base_mem i
  · exact F.upper_mem
  · exact F.lower_mem

theorem UnitBaseCloud.local_chord_of_small_middle [FiniteDimensional ℝ E]
    {color : E → Fin 3} (G : UnitBaseCloud P T color t)
    (F : ExteriorPatch P U D S T 1) (M : EquilateralBipyramid P U D 1)
    (hdim : Module.finrank ℝ E=3) (ht : t<1/3)
    {x y : E} (hx : x∈T) (hy : y∈T) (hxy : color x=color y) :
    LocalSilhouette P U D (y-x) := by
  by_cases he : y=x
  · rw [he,sub_self]
    exact M.localSilhouette_zero
  let i := color x
  let p := P i
  let A := bipyramidMarks P U D
  have hpx : ‖y-p‖≤t := by unfold p i; rw [hxy]; exact G.near y hy
  have hpy : ‖x-p‖≤t := G.near x hx
  have hDist (a : E) (ha : a∈A\{p}) :
      ‖a-y‖=1 ∧ ‖a-x‖=1 := by
    have hi := ha.2
    have ha' : a∈A := ha.1
    simp only [A,bipyramidMarks,Set.mem_union,Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff] at ha'
    rcases ha' with ⟨j,rfl⟩|rfl|rfl
    · have hij : j≠i := fun hh => hi (Set.mem_singleton_iff.mpr (congrArg P hh))
      exact ⟨G.long _ (G.base_target j) _ hy (by rw [G.base_color,← hxy]; exact hij),
        G.long _ (G.base_target j) _ hx (by rw [G.base_color]; exact hij)⟩
    · exact ⟨(norm_sub_rev _ _).trans (F.upper_dist y hy),(norm_sub_rev _ _).trans (F.upper_dist x hx)⟩
    · exact ⟨(norm_sub_rev _ _).trans (F.lower_dist y hy),(norm_sub_rev _ _).trans (F.lower_dist x hx)⟩
  have hSupport (a : E) (ha : a∈A\{p}) :
      ∃ f : StrongDual ℝ E,‖f‖≤1 ∧ f (y-x)=0 ∧ (∀ z∈A,f z≤f a) ∧ 2/3<f (a-p) := by
    obtain ⟨f,hf,hE,hMax,hNear⟩ := exists_two_anchor_support_with_nearby_margin
      (F.target_mem y hy) (F.target_mem x hx) F.diameter (hDist a ha).1 (hDist a ha).2
    exact ⟨f,hf,hE,fun z hz => hMax z (F.mark_subset hz),
      by linarith only [hNear p,max_le hpx hpy,ht]⟩
  have hSupp (a : E) (ha : a∈A\{p}) : supportsAlong A a (y-x) := by
    obtain ⟨f,hf,hE,hMax,hNear⟩ := hSupport a ha
    refine ⟨f,⟨a-p,?_⟩,hE,hMax⟩
    linarith only [hNear]
  have hpU : U≠p := by
    intro e
    have H := M.base_upper i
    change ‖p-U‖=1 at H
    rw [e,sub_self,norm_zero] at H
    norm_num at H
  have hpD : D≠p := by
    intro e
    have H := M.base_lower i
    change ‖p-D‖=1 at H
    rw [e,sub_self,norm_zero] at H
    norm_num at H
  refine ⟨hSupp U ⟨Or.inr (by simp),by simpa only [Set.mem_singleton_iff] using hpU⟩,
    hSupp D ⟨Or.inr (by simp),by simpa only [Set.mem_singleton_iff] using hpD⟩,?_⟩
  intro j
  by_cases hji : j=i
  · subst j
    exact Or.inr (outsideHullAlong_of_dual_margins hdim (sub_ne_zero.mpr he) M.diameter
      (fun q hq => by obtain ⟨f,hf,hE,_,hNear⟩ := hSupport q hq; exact ⟨f,hf,hE,hNear⟩))
  · exact Or.inl (hSupp (P j) ⟨Or.inl (Set.mem_range_self _),by
      intro h
      have H := M.base_dist j i hji
      rw [Set.mem_singleton_iff.mp h,sub_self,norm_zero] at H
      norm_num at H⟩)

theorem UnitBaseCloud.chord_local_or_small_height [FiniteDimensional ℝ E]
    {color : E → Fin 3} (G : UnitBaseCloud P T color t)
    (F : ExteriorPatch P U D S T 1) (M : EquilateralBipyramid P U D 1)
    (B : BipyramidBalance P U D lam α β) (C : AxialChart P U D)
    (hdim : Module.finrank ℝ E=3) (ht : t<1/3)
    {x y : E} (hx : x∈T) (hy : y∈T) :
    LocalSilhouette P U D (y-x) ∨ |C.height (y-x)|≤(2/3)*(‖y-x‖/1) := by
  by_cases he : color x=color y
  · exact Or.inl (G.local_chord_of_small_middle F M hdim ht hx hy he)
  · right
    have hH (a : E) (ha : a∈T) : |C.height (a-P (color a))|≤t := by
      have L := G.local_chord_of_small_middle F M hdim ht (G.base_target (color a)) ha (G.base_color (color a))
      exact (C.height_le_norm_of_local M B F.upper_span F.lower_span L).trans (G.near a ha)
    have h₁ := hH x hx
    have h₂ := hH y hy
    have hh : C.height (y-x)=C.height (y-P (color y))-C.height (x-P (color x)) := by
      have he : y-x=(y-P (color y))-(x-P (color x))+(P (color y)-P (color x)) := by abel
      nth_rw 1 [he]
      rw [map_add,map_sub,C.height_base,add_zero]
    rw [hh,div_one,G.long y hy x hx (fun h => he h.symm),mul_one]
    exact (abs_sub _ _).trans (by linarith only [h₁,h₂,ht])

end TruthMines.FewDistances.ThreeDistance64
