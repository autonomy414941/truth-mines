module

public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectedExterior

/-! # An ordered projected triangle cannot flip under an admissible tilt -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

private theorem plane_collinear_of_zero_area {a b c : ℝ × ℝ} (hab : a≠b)
    (h : projectedArea (b-a) (c-a)=0) : Collinear ℝ ({a,b,c} : Set (ℝ × ℝ)) := by
  let u := b-a
  let v := c-a
  have hu : u≠0 := sub_ne_zero.mpr hab.symm
  have harea : u.1*v.2=u.2*v.1 := sub_eq_zero.mp h
  have hscalar : ∃ t : ℝ,v=t • u := by
    by_cases hx : u.1=0
    · have hy : u.2≠0 := fun hy => hu (Prod.ext hx hy)
      have hv : v.1=0 := by
        rw [hx,zero_mul] at harea
        exact (mul_eq_zero.mp harea.symm).resolve_left hy
      refine ⟨v.2/u.2,Prod.ext ?_ ?_⟩
      · change v.1=v.2/u.2*u.1
        rw [hx,hv,mul_zero]
      · exact (div_mul_cancel₀ _ hy).symm
    · refine ⟨v.1/u.1,Prod.ext ?_ ?_⟩
      · exact (div_mul_cancel₀ _ hx).symm
      · change v.2=v.1/u.1*u.2
        field_simp [hx]
        linarith only [harea]
  obtain ⟨t,ht⟩ := hscalar
  apply (collinear_iff_of_mem (Set.mem_insert a ({b,c} : Set (ℝ × ℝ)))).2
  refine ⟨u,?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with ha|hb|hc
  · subst x
    exact ⟨0,by simp⟩
  · subst x
    refine ⟨1,?_⟩
    change b=(1:ℝ) • u+a
    rw [one_smul]
    dsimp [u]
    abel
  · subst x
    refine ⟨t,?_⟩
    change c=t • u+a
    rw [← ht]
    dsimp [v]
    abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {R α β : ℝ} {lam : Fin 3 → ℝ}

theorem ExteriorPatch.projected_area_ne_zero
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (γ : Fin 3 → ℝ) (hγ : ∑ i,γ i=0)
    (hGU : ∀ i,0<lam i-α*γ i) (hGD : ∀ i,0<lam i+β*γ i)
    {a b c : E} (ha : a∈T) (hb : b∈T) (hc : c∈T)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
    projectedArea (C.projected γ (b-a)) (C.projected γ (c-a))≠0 := by
  intro hz
  rw [map_sub,map_sub] at hz
  have hp : C.projected γ a≠C.projected γ b := fun he =>
    hab (F.injectiveOn_projection B C γ hγ hGU hGD ha hb he)
  exact F.projection_not_collinear B C γ hγ hGU hGD ha hb hc hab hbc hca
    (plane_collinear_of_zero_area hp hz)

theorem AxialChart.projected_eq_tiltedVector (C : AxialChart P U D) (γ : Fin 3 → ℝ) (x : E) :
    C.projected γ x=tiltedVector (γ 0,γ 1) (C.horizontal 0 x,C.horizontal 1 x) (C.height x) := by
  ext
  · change C.horizontal 0 x-γ 0*C.height x=C.horizontal 0 x-C.height x*γ 0
    ring
  · change C.horizontal 1 x-γ 1*C.height x=C.horizontal 1 x-C.height x*γ 1
    ring

/-- An oriented projected triple keeps its weak sign all the way to
each admissible boundary, even though it may become degenerate there. -/
theorem ExteriorPatch.projected_area_nonneg_at_admissible
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (γ : Fin 3 → ℝ) (hγ : ∑ i,γ i=0)
    (hGU : ∀ i,0≤lam i-α*γ i) (hGD : ∀ i,0≤lam i+β*γ i)
    {a b c : E} (ha : a∈T) (hb : b∈T) (hc : c∈T)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (h0 : 0<projectedArea (C.projected (fun _ => 0) (b-a)) (C.projected (fun _ => 0) (c-a))) :
    0≤projectedArea (C.projected γ (b-a)) (C.projected γ (c-a)) := by
  simp only [C.projected_eq_tiltedVector,tiltedVector,mul_zero,sub_zero] at h0
  rw [C.projected_eq_tiltedVector,C.projected_eq_tiltedVector]
  apply tiltedTurn_nonneg_at_boundary _ _ _ _ _ h0
  intro θ hθ hθ'
  let δ (i : Fin 3) := θ*γ i
  have hδ : ∑ i,δ i=0 := by dsimp [δ]; rw [← Finset.mul_sum,hγ,mul_zero]
  obtain ⟨hU,hD⟩ := B.strictly_inside_tilt_segment γ hGU hGD hθ hθ'
  have hz := F.projected_area_ne_zero B C δ hδ hU hD ha hb hc hab hbc hca
  simpa only [C.projected_eq_tiltedVector,tiltedTurn,δ] using hz

end TruthMines.FewDistances.ThreeDistance64
