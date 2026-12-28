module

public import TruthMines.Results.FewDistances.ThreeDistance64.AxialChart
public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionDet
public import Mathlib.Analysis.Convex.Between

/-! # Exterior targets remain in strict convex position throughout the tilt patch -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exterior target data shared by the fine-scale and top-scale
angular applications. -/
structure ExteriorPatch (P : Fin 3 → E) (U D : E) (S : Set E) (T : Finset E) (R : ℝ) :
    Prop where
  target_mem : ∀ x∈T,x∈S
  base_mem : ∀ i,P i∈S
  upper_mem : U∈S
  lower_mem : D∈S
  pos_radius : 0<R
  diameter : ∀ x∈S,∀ y∈S,‖x-y‖≤R
  ultra : UltrametricMarks T
  upper_dist : ∀ x∈T,‖x-U‖=R
  lower_dist : ∀ x∈T,‖x-D‖=R
  upper_span : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤
  lower_span : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤

variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E} {R α β : ℝ}
variable {lam : Fin 3 → ℝ}

/-- No projected target is in the convex hull of the other projected
targets. We pull a hypothetical combination back, remove its zero
coefficients, and apply the two opposed normers. -/
theorem ExteriorPatch.projected_not_mem_other_hull
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (γ : Fin 3 → ℝ) (hγ : ∑ i,γ i=0)
    (hGU : ∀ i,0<lam i-α*γ i) (hGD : ∀ i,0<lam i+β*γ i)
    {x : E} (hx : x∈T) [DecidableEq E] :
    C.projected γ x ∉ convexHull ℝ (C.projected γ '' ((T.erase x : Finset E) : Set E)) := by
  classical
  rw [← (C.projected γ).image_convexHull]
  rintro ⟨m,hm,hM⟩
  obtain ⟨w,hw,hsum,hcomb⟩ := Finset.mem_convexHull.mp hm
  let I := (T.erase x).filter (fun y => 0<w y)
  have hIs : I ⊆ T.erase x := Finset.filter_subset _ _
  have hIp (i : E) (hi : i∈I) : 0<w i := (Finset.mem_filter.mp hi).2
  have hwt (i : E) (hi : i∈T.erase x) (hnot : i∉I) : w i=0 :=
    le_antisymm (le_of_not_gt (fun hp => hnot (Finset.mem_filter.mpr ⟨hi,hp⟩))) (hw i hi)
  have hsI : ∑ i∈I,w i=1 := (Finset.sum_subset hIs hwt).trans hsum
  have hIn : I.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hsI
    norm_num at hsI
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at hcomb
  have hcI : (∑ i∈I,w i • i)=m := by
    calc
      _ = ∑ i∈T.erase x,w i • i := Finset.sum_subset hIs
        (fun i hi hnot => by rw [hwt i hi hnot,zero_smul])
      _ = m := hcomb
  obtain ⟨f,g,_,_,_,_,hf,hg,hfS,hgS⟩ := B.opposed_normers_of_strict_tilt γ hγ hGU hGD
    F.upper_span F.lower_span F.pos_radius (F.target_mem x hx) F.upper_mem F.lower_mem F.base_mem
    F.diameter (F.upper_dist x hx) (F.lower_dist x hx)
  have hker : C.projected γ (x-m)=0 := by rw [map_sub,hM,sub_self]
  have hAxis := C.difference_eq_axis_of_projected_zero γ hγ hker
  have hT (i : E) (hi : i∈I) : i∈T := Finset.mem_of_mem_erase (hIs hi)
  have hIneq (i : E) (hi : i∈I) : x≠i := (Finset.ne_of_mem_erase (hIs hi)).symm
  have hU (i : E) (hi : i∈I) (j : E) (hj : j∈I) :
      ‖i-j‖≤max ‖x-i‖ ‖x-j‖ := by
    have hh := F.ultra i (hT i hi) x hx j (hT j hj)
    rw [norm_sub_rev i x] at hh
    exact hh
  exact not_projected_weighted_average I id w x (tiltAxis P U D γ) f g hf hg
    (fun i hi => hfS i (F.target_mem i (hT i hi)))
    (fun i hi => hgS i (F.target_mem i (hT i hi))) hIn hIp hsI hIneq hU
    (C.height (x-m)) (by simpa only [id_eq,hcI] using hAxis)

/-- Every strict tilt gives an injective projection on the targets. -/
theorem ExteriorPatch.injectiveOn_projection
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (γ : Fin 3 → ℝ) (hγ : ∑ i,γ i=0)
    (hGU : ∀ i,0<lam i-α*γ i) (hGD : ∀ i,0<lam i+β*γ i) :
    Set.InjOn (C.projected γ) (T : Set E) := by
  classical
  intro x hx y hy hxy
  by_contra hn
  exact F.projected_not_mem_other_hull B C γ hγ hGU hGD hx
    (subset_convexHull ℝ _ ⟨y,Finset.mem_erase.mpr ⟨(fun he => hn he.symm),hy⟩,hxy.symm⟩)

/-- No three distinct targets project to a line at a strict tilt. -/
theorem ExteriorPatch.projection_not_collinear
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (γ : Fin 3 → ℝ) (hγ : ∑ i,γ i=0)
    (hGU : ∀ i,0<lam i-α*γ i) (hGD : ∀ i,0<lam i+β*γ i)
    {a b c : E} (ha : a∈T) (hb : b∈T) (hc : c∈T)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
    ¬Collinear ℝ ({C.projected γ a,C.projected γ b,C.projected γ c} : Set (ℝ × ℝ)) := by
  classical
  intro hcol
  let p := C.projected γ
  have hn (x : E) (hx : x∈T) (y : E) (hy : y∈T) (z : E) (hz : z∈T)
      (hyx : y≠x) (hzx : z≠x) (h : Wbtw ℝ (p y) (p x) (p z)) : False := by
    have hy' : p y∈p '' ((T.erase x : Finset E) : Set E) :=
      ⟨y,Finset.mem_erase.mpr ⟨hyx,hy⟩,rfl⟩
    have hz' : p z∈p '' ((T.erase x : Finset E) : Set E) :=
      ⟨z,Finset.mem_erase.mpr ⟨hzx,hz⟩,rfl⟩
    exact F.projected_not_mem_other_hull B C γ hγ hGU hGD hx
      (segment_subset_convexHull hy' hz' h.mem_segment)
  rcases hcol.wbtw_or_wbtw_or_wbtw with h|h|h
  · exact hn b hb a ha c hc hab hbc.symm h
  · exact hn c hc b hb a ha hbc hca.symm h
  · exact hn a ha c hc b hb hca hab.symm h

end TruthMines.FewDistances.ThreeDistance64
