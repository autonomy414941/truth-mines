import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeTemporalMatchingProbe
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
open Set Filter Complex
open scoped Topology RealInnerProductSpace BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWForwardTubeEuclideanDirections

private def clockBasis (i : Fin 4) : Euclidean4 := EuclideanSpace.single i 1

private theorem norm_clockBasis (i : Fin 4) : ‖clockBasis i‖=1 := by
  simp [clockBasis,EuclideanSpace.single,PiLp.norm_single]

private theorem dense_ne_inner_zero (v : Euclidean4) (hv : v≠0) :
    Dense {x : Euclidean4 | inner ℝ x v≠0} := by
  let L : Euclidean4→L[ℝ]ℝ := (innerSL ℝ).flip v
  have hK : L.ker≠⊤ := by
    intro h
    have hm : v∈L.ker := by rw [h]; exact Submodule.mem_top
    apply hv
    have hn : ‖v‖^2=0 := (real_inner_self_eq_norm_sq v).symm.trans (LinearMap.mem_ker.mp hm)
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp hn)
  have he : {x : Euclidean4 | inner ℝ x v≠0}=(L.ker:Set Euclidean4)ᶜ := by
    ext x
    rfl
  rw [he,←interior_eq_empty_iff_dense_compl]
  by_contra h
  exact hK (L.ker.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h))

/-- One direction separates every nonzero difference in a finite
Euclidean configuration. A dense finite intersection avoids the
proper orthogonal hyperplanes. -/
theorem exists_unit_projection_separating {ι : Type*} [Finite ι] (u : ι→Euclidean4)
    (hu : ∀ i,u i≠0) : ∃ e : Euclidean4, ‖e‖=1 ∧ ∀ i, inner ℝ e (u i)≠0 := by
  have hd (i : ι) := dense_ne_inner_zero (u i) (hu i)
  have ho (i : ι) : IsOpen {x : Euclidean4 | inner ℝ x (u i)≠0} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).isOpen_compl
  have hD := dense_iInter_of_isOpen ho hd
  have hne : Dense ({0}:Set Euclidean4)ᶜ := dense_compl_singleton 0
  have hO : IsOpen ({0}:Set Euclidean4)ᶜ := isClosed_singleton.isOpen_compl
  obtain ⟨x,hx,hxz⟩ := (hD.inter_of_isOpen_right hne hO).nonempty
  have hx' : x≠0 := by simpa using hxz
  let e := ‖x‖⁻¹ • x
  have hn := norm_pos_iff.mpr hx'
  refine ⟨e,?_,?_⟩
  · simp [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),hn.ne']
  · intro i
    change inner ℝ (‖x‖⁻¹ • x) (u i)≠0
    rw [real_inner_smul_left]
    exact mul_ne_zero (inv_ne_zero hn.ne') ((mem_iInter.mp hx) i)

private theorem exists_pos_lt_finite {ι : Type*} [Fintype ι] (c : ι→ℝ) (hc : ∀ i,0<c i) :
    ∃ ε : ℝ, 0<ε ∧ ∀ i,ε<c i := by
  classical
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ c h
    refine ⟨c i/2,by linarith [hc i],fun j=>?_⟩
    apply (show c i/2<c i by linarith [hc i]).trans_le
    exact hi j (Finset.mem_univ j)
  · refine ⟨1,one_pos,fun i=>?_⟩
    exact (h ⟨i,Finset.mem_univ i⟩).elim

/-- A uniform quantitative separating margin for every finite
configuration of a fixed arity, obtained by finite subcover of the
normalized difference vectors. The margin depends only on arity. -/
theorem exists_uniform_projection_separation (m : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ u : Fin m→Euclidean4, (∀ i,u i≠0) →
      ∃ e : Euclidean4, ‖e‖=1 ∧ ∀ i, δ*‖u i‖≤|inner ℝ e (u i)| := by
  classical
  let S := Metric.sphere (0:Euclidean4) 1
  let K := Set.pi (univ : Set (Fin m)) (fun _=>S)
  have hK : IsCompact K := isCompact_univ_pi fun _=>isCompact_sphere _ _
  have hChoose (u : K) :
      ∃ (e : Euclidean4) (ε : ℝ), ‖e‖=1 ∧ 0<ε ∧ ∀ i, ε < |inner ℝ e (u.val i)| := by
    have hn (i : Fin m) : ‖u.val i‖=1 := by
      simpa only [S,Metric.mem_sphere,dist_zero_right] using u.property i (mem_univ i)
    have hne (i : Fin m) : u.val i≠0 := by intro h; simpa [h] using hn i
    obtain ⟨e,he,hsep⟩ := exists_unit_projection_separating u.val hne
    obtain ⟨ε,hε,hU⟩ := exists_pos_lt_finite (fun i=>|inner ℝ e (u.val i)|)
      (fun i=>abs_pos.mpr (hsep i))
    exact ⟨e,ε,he,hε,hU⟩
  choose v ε hv hε hsep using hChoose
  let U (i : K) : Set (Fin m→Euclidean4) := ⋂ j : Fin m,{u | ε i < |inner ℝ (v i) (u j)|}
  have ho (i : K) : IsOpen (U i) := isOpen_iInter_of_finite fun j=>
    isOpen_lt continuous_const ((continuous_const.inner (continuous_apply j)).abs)
  have hcover : K⊆⋃ i : K,U i := fun u hu=>
    mem_iUnion.mpr ⟨⟨u,hu⟩,mem_iInter.mpr (hsep ⟨u,hu⟩)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U ho hcover
  have hNE : s.Nonempty := by
    let u : Fin m→Euclidean4 := fun _=>clockBasis 0
    have hu : u∈K := fun i _=>by simp [S,u,Metric.mem_sphere,dist_zero_right,norm_clockBasis]
    obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp (hs hu)
    exact ⟨j,hj⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image s ε hNE
  refine ⟨ε i,hε i,fun u hu=>?_⟩
  let z (j : Fin m) := ‖u j‖⁻¹ • u j
  have hz : z∈K := fun j _=>by
    have h : 0<‖u j‖ := norm_pos_iff.mpr (hu j)
    simp [S,z,Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr h.le),h.ne']
  obtain ⟨j,hjs,hjz⟩ := mem_iUnion₂.mp (hs hz)
  refine ⟨v j,hv j,fun l=>?_⟩
  have h'z : ε i≤|inner ℝ (v j) (z l)| := (hi j hjs).trans (le_of_lt (mem_iInter.mp hjz l))
  have hn : 0<‖u l‖ := norm_pos_iff.mpr (hu l)
  simp only [z,real_inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr hn.le)] at h'z
  exact (mul_le_mul_of_nonneg_right h'z hn.le).trans_eq (by field_simp [hn.ne'])


private theorem det_normal_reflection {u : Euclidean4} (hu : u≠0) :
    LinearMap.det ((Submodule.span ℝ {u})ᗮ.reflection.toLinearMap)=-1 := by
  have hcl : IsClosed ((Submodule.span ℝ {u}):Set Euclidean4) :=
    (Submodule.span ℝ {u}).closed_of_finiteDimensional
  rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal_eq_closure,
    hcl.submodule_topologicalClosure_eq,finrank_span_singleton hu,pow_one]

theorem exists_rotation_to_clock (e : Euclidean4) (he : ‖e‖=1) :
    ∃ R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4,
      LinearMap.det R.toLinearEquiv.toLinearMap=1 ∧ R e=clockBasis 0 := by
  by_cases h : e=clockBasis 0
  · exact ⟨LinearIsometryEquiv.refl ℝ Euclidean4,by simp,h⟩
  · let a := clockBasis 0
    let b := clockBasis 1
    let R₁ := (Submodule.span ℝ {e-a})ᗮ.reflection
    let R₂ := (Submodule.span ℝ {b})ᗮ.reflection
    have hb : b≠0 := norm_ne_zero_iff.mp (by simp [b,norm_clockBasis])
    have hδ : e-a≠0 := sub_ne_zero.mpr h
    have hnorm : ‖e‖=‖a‖ := he.trans (norm_clockBasis 0).symm
    have h₁ : R₁ e=a := Submodule.reflection_sub hnorm
    have h₂ : R₂ a=a := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [a,b,clockBasis,EuclideanSpace.inner_single_left]
    refine ⟨R₁.trans R₂,?_,by rw [LinearIsometryEquiv.trans_apply,h₁,h₂]⟩
    change LinearMap.det (R₂.toLinearMap.comp R₁.toLinearMap)=1
    rw [LinearMap.det_comp,det_normal_reflection hb,det_normal_reflection hδ]
    norm_num

/-- One proper Euclidean rotation and the order permutation give
chronological coordinates whose adjacent gaps are uniformly
comparable to the corresponding physical pair distance. -/
theorem exists_uniform_ordered_rotation (n : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ X : Fin n→Euclidean4, Function.Injective X →
      ∃ (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (p : Equiv.Perm (Fin n)),
      LinearMap.det R.toLinearEquiv.toLinearMap=1 ∧ StrictMono (fun i=>(R (X (p i))) 0) ∧
      ∀ i j : Fin n, i<j → δ*‖X (p j)-X (p i)‖≤(R (X (p j))) 0-(R (X (p i))) 0 := by
  classical
  let ι := {ij : Fin n × Fin n // ij.1≠ij.2}
  let P := Fintype.equivFin ι
  obtain ⟨δ,hδ,hs⟩ := exists_uniform_projection_separation (Fintype.card ι)
  refine ⟨δ,hδ,fun X hX=>?_⟩
  let u : ι→Euclidean4 := fun ij => X ij.val.2-X ij.val.1
  have hu (ij : ι) : u ij≠0 := sub_ne_zero.mpr (fun h=>ij.property (hX h).symm)
  obtain ⟨e,he,he_sep⟩ := hs (u ∘ P.symm) (fun j=>hu (P.symm j))
  obtain ⟨R,hR,hRe⟩ := exists_rotation_to_clock e he
  have hclock (x : Euclidean4) : (R x) 0=inner ℝ e x := by
    rw [←R.inner_map_map e x,hRe]
    simp [clockBasis,EuclideanSpace.inner_single_left]
  let T (i : Fin n) := (R (X i)) 0
  have hsep (i j : Fin n) (hn : i≠j) : δ*‖X j-X i‖≤|T j-T i| := by
    let ij : ι := ⟨(i,j),hn⟩
    have h := he_sep (P ij)
    simp only [Function.comp_apply,P.symm_apply_apply] at h
    simpa only [T,hclock,u,ij,inner_sub_right] using h
  have hTint : Function.Injective T := by
    intro i j hij
    by_contra hn
    have hp := mul_pos hδ (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>hn (hX h).symm)))
    have h := hsep i j hn
    rw [hij,sub_self,abs_zero] at h
    exact (not_lt_of_ge h) hp
  let p := Tuple.sort T
  have hp : StrictMono (T∘p) :=
    (Tuple.monotone_sort T).strictMono_of_injective (hTint.comp p.injective)
  refine ⟨R,p,hR,hp,fun i j hlt=>?_⟩
  have hpos : 0<T (p j)-T (p i) := sub_pos.mpr (hp hlt)
  exact (abs_of_pos hpos) ▸ hsep (p i) (p j) (p.injective.ne hlt.ne)

#print axioms exists_rotation_to_clock
#print axioms exists_uniform_ordered_rotation
#print axioms exists_unit_projection_separating
#print axioms exists_uniform_projection_separation
end OSWForwardTubeEuclideanDirections
