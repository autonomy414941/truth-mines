module

public import TruthMines.Results.FewDistances.ThreeDistance64.UltrametricPlane
public import TruthMines.Results.FewDistances.ThreeDistance64.ParallelogramSupport
public import TruthMines.Results.FewDistances.ThreeDistance64.StrictClusters

/-! # Exterior ultrametric targets confined by four parallel anchors -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Translation into a two-dimensional submodule preserves all distances
and marks, so the planar ultrametric bound applies to an affine plane. -/
theorem ultrametric_affine_plane_card (L : Submodule ℝ E) (hdim : Module.finrank ℝ L ≤ 2)
    (T : Finset E) (D : Finset ℝ) (hL : ∀ x ∈ T, ∀ y ∈ T, x-y ∈ L)
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ‖x-y‖ ∈ D) (hU : UltrametricMarks T) :
    T.card ≤ D.card+3 := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨o,ho⟩ := hT
    let f (x : ↥T) : L := ⟨(x:E)-o,hL x x.property o ho⟩
    have hf : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      have he' := congrArg (fun z : L => (z:E)) he
      change (x:E)-o = (y:E)-o at he'
      calc
        (x:E) = (x:E)-o+o := by abel
        _ = (y:E)-o+o := congrArg (fun z : E => z+o) he'
        _ = _ := by abel
    have hd (x y : ↥T) : ‖f x-f y‖ = ‖(x:E)-(y:E)‖ := by
      change ‖((x:E)-o)-((y:E)-o)‖ = _
      rw [show ((x:E)-o)-((y:E)-o)=(x:E)-(y:E) by abel]
    let V := T.attach.image f
    have hP : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ‖x-y‖ ∈ D := by
      intro x hx y hy hxy
      obtain ⟨x',_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y',_,rfl⟩ := Finset.mem_image.mp hy
      rw [hd]
      exact hp x' x'.property y' y'.property (fun he => hxy (congrArg f (Subtype.ext he)))
    have hU' : UltrametricMarks V := by
      intro x hx y hy z hz
      obtain ⟨x',_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y',_,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z',_,rfl⟩ := Finset.mem_image.mp hz
      simpa only [hd] using hU x' x'.property y' y'.property z' z'.property
    simpa only [V,Finset.card_image_of_injective _ hf,Finset.card_attach] using
      planar_ultrametric_card_le_levels_add_three hdim D V hP hU'
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

/-- Four parallelogram anchors at a common diameter confine the exterior
targets to an affine plane when their diameter is below twice the
central support margin. -/
theorem parallelogram_exterior_card_le_levels_add_three
    (hdim : Module.finrank ℝ E ≤ 3) {S : Set E} (T : Finset E) (D : Finset ℝ)
    {a u v m : E} {R ρ : ℝ} (hgap : 0 < R-ρ)
    (hL : Module.finrank ℝ (Submodule.span ℝ ({u,v} : Set E)) = 2)
    (ha : a ∈ S) (hu : a+u ∈ S) (hv : a+v ∈ S) (huv : a+u+v ∈ S)
    (hTS : ∀ x ∈ T, x ∈ S)
    (hd : ∀ p ∈ S, ∀ q ∈ S, ‖p-q‖ ≤ R)
    (heq : ∀ x ∈ T, ‖x-a‖=R ∧ ‖x-(a+u)‖=R ∧ ‖x-(a+v)‖=R ∧ ‖x-(a+u+v)‖=R)
    (hTsmall : ∀ x ∈ T, ∀ y ∈ T, ‖x-y‖ < 2*(R-ρ))
    (hma : ‖a-m‖ ≤ ρ) (hmu : ‖a+u-m‖ ≤ ρ)
    (hmv : ‖a+v-m‖ ≤ ρ) (hmuv : ‖a+u+v-m‖ ≤ ρ)
    (hD : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ‖x-y‖ ∈ D) (hU : UltrametricMarks T) :
    T.card ≤ D.card+3 := by
  classical
  by_cases hT : T.Nonempty
  · let L : Submodule ℝ E := Submodule.span ℝ ({u,v} : Set E)
    have hL' : Module.finrank ℝ L = 2 := hL
    have hn : (T : Set E).Nonempty := hT
    obtain ⟨f,l,he,hf⟩ := exists_common_level_of_full_hyperplane (m := m) L
      (by rw [hL']; simpa using hdim) hn hgap hTsmall (by
        intro x hx
        obtain ⟨hxa,hxu,hxv,hxuv⟩ := heq x hx
        obtain ⟨F,hF,hFu,hFv,hFm,hfS⟩ :=
          exists_parallelogram_support (hTS x hx) ha hu hv huv hd hxa hxu hxv hxuv hma hmu hmv hmuv
        refine ⟨F,hF,?_,hFm,fun y hy => hfS y (hTS y hy)⟩
        apply Submodule.span_le.mpr
        intro z hz
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact LinearMap.mem_ker.mpr hFu
        · exact LinearMap.mem_ker.mpr hFv)
    apply ultrametric_affine_plane_card L (by rw [hL']) T D _ hD hU
    intro x hx y hy
    rw [he]
    apply LinearMap.mem_ker.mpr
    change f (x-y) = 0
    rw [map_sub,hf x hx,hf y hy,sub_self]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

end TruthMines.FewDistances.ThreeDistance64
