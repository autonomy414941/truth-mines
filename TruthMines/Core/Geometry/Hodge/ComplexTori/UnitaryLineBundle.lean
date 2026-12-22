module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Unitary character bundles on complex tori

The Mathlib vector bundle glued by constant deck transformations is the
associated holomorphic bundle of the given lattice character. The same
transition formula applies to the bundles of alternating covectors with
values in that line.
-/

namespace TruthMines.Core.Geometry.Hodge.TorusUnitaryBundle

open scoped Manifold Topology ContDiff
open Set Filter

@[expose] public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]
variable (L : Submodule ℤ E)

/-- Unitary characters of the deck lattice, with its additive group law. -/
abbrev Character := Multiplicative L →* Circle

/-- The complex scalar of the character at a deck translation. -/
def scalar (χ : Character L) (v : L) : ℂ :=
  (χ (Multiplicative.ofAdd v) : ℂ)

@[simp] theorem scalar_zero (χ : Character L) : scalar L χ 0 = 1 := by
  simp [scalar, show Multiplicative.ofAdd (0 : L) = 1 from rfl]

theorem scalar_add (χ : Character L) (v w : L) :
    scalar L χ (v+w) = scalar L χ v * scalar L χ w := by
  change (↑(χ (Multiplicative.ofAdd v * Multiplicative.ofAdd w)) : ℂ) = _
  simp [scalar]

@[simp] theorem scalar_norm (χ : Character L) (v : L) : ‖scalar L χ v‖ = 1 := by
  simp [scalar]

theorem scalar_ne_zero (χ : Character L) (v : L) : scalar L χ v ≠ 0 := by
  intro h
  have hn := scalar_norm L χ v
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem character_ne_one_iff (χ : Character L) : χ ≠ 1 ↔ ∃ v : L, scalar L χ v ≠ 1 := by
  classical
  constructor
  · intro h
    by_contra! h'
    apply h
    ext x
    change ((χ x : Circle) : ℂ) = 1
    exact h' (Multiplicative.toAdd x)
  · rintro ⟨v, hv⟩ h
    apply hv
    simp [h, scalar]

variable [DiscreteTopology L]

/-- The chosen covering chart, really a local lift to the vector space. -/
def chart (i : ComplexTorus L) : OpenPartialHomeomorph (ComplexTorus L) E :=
  let _ := torusChartedSpace L
  chartAt E i

/-- On its source, the local lift is a right inverse of the quotient map. -/
theorem proj_chart (i : ComplexTorus L) (x : ComplexTorus L) (hx : x ∈ (chart L i).source) :
    QuotientAddGroup.mk (s := L.toAddSubgroup) (chart L i x) = x := by
  let _ := torusChartedSpace L
  rw [← congrFun (torus_chartAt_symm L i) (chart L i x)]
  exact (chart L i).left_inv hx

theorem in_chart (i : ComplexTorus L) : i ∈ (chart L i).source := by
  let _ := torusChartedSpace L
  exact mem_chart_source E i

/-- The deck difference from the lift in chart `i` to the lift in chart `j`.
It is zero outside the overlap, where no change of coordinates is used. -/
def displacement (i j x : ComplexTorus L) : L := by
  classical
  exact if h : x ∈ (chart L i).source ∩ (chart L j).source then
    ⟨chart L j x - chart L i x, QuotientAddGroup.eq_iff_sub_mem.1
      ((proj_chart L j x h.2).trans (proj_chart L i x h.1).symm)⟩
  else 0

private theorem displacement_val (i j x : ComplexTorus L)
    (hx : x ∈ (chart L i).source ∩ (chart L j).source) :
    (displacement L i j x : E) = chart L j x - chart L i x := by
  simp only [displacement, dite_eq_left hx]

private theorem displacement_self (i x : ComplexTorus L) (hx : x ∈ (chart L i).source) :
    displacement L i i x = 0 := by
  apply Subtype.ext
  rw [displacement_val L i i x ⟨hx,hx⟩, sub_self]
  rfl

private theorem displacement_comp (i j k x : ComplexTorus L)
    (hx : x ∈ (chart L i).source ∩ (chart L j).source ∩ (chart L k).source) :
    displacement L j k x + displacement L i j x = displacement L i k x := by
  apply Subtype.ext
  change (displacement L j k x : E) + (displacement L i j x : E) =
    (displacement L i k x : E)
  rw [displacement_val L j k x ⟨hx.1.2,hx.2⟩, displacement_val L i j x hx.1,
    displacement_val L i k x ⟨hx.1.1,hx.2⟩]
  abel

private theorem displacement_eventually_const (i j x : ComplexTorus L)
    (hx : x ∈ (chart L i).source ∩ (chart L j).source) :
    displacement L i j =ᶠ[𝓝 x] fun _ => displacement L i j x := by
  let U := (chart L i).source ∩ (chart L j).source
  have ho : IsOpen U := (chart L i).open_source.inter (chart L j).open_source
  let Δ : U → L := fun y => ⟨chart L j y - chart L i y, QuotientAddGroup.eq_iff_sub_mem.1
    ((proj_chart L j y y.property.2).trans (proj_chart L i y y.property.1).symm)⟩
  have hc : Continuous Δ :=
    ((((chart L j).continuousOn.mono inter_subset_right).domRestrict).sub
      (((chart L i).continuousOn.mono inter_subset_left).domRestrict)).subtype_mk _
  let O : Set U := Δ ⁻¹' {Δ ⟨x,hx⟩}
  have ho' : IsOpen (Subtype.val '' O : Set (ComplexTorus L)) :=
    ho.isOpenMap_subtype_val _ ((isOpen_discrete _).preimage hc)
  have hx' : x ∈ Subtype.val '' O := ⟨⟨x,hx⟩,rfl,rfl⟩
  filter_upwards [ho'.mem_nhds hx'] with y hy
  obtain ⟨y, hy, rfl⟩ := hy
  change Δ y = Δ ⟨x,hx⟩ at hy
  apply Subtype.ext
  rw [displacement_val L i j y.val y.property, displacement_val L i j x hx]
  exact congrArg Subtype.val hy

section Coefficients

variable (χ : Character L) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Mathlib vector bundle core with constant unitary transitions. The case F = ℂ
is the character line bundle; a space of alternating maps gives its form bundle. -/
def bundleCore : VectorBundleCore ℂ (ComplexTorus L) F (ComplexTorus L) where
  baseSet i := (chart L i).source
  isOpen_baseSet i := (chart L i).open_source
  indexAt := id
  mem_baseSet_at := in_chart L
  coordChange i j x := scalar L χ (displacement L i j x) • ContinuousLinearMap.id ℂ F
  coordChange_self i x hx z := by
    simp [displacement_self L i x hx]
  continuousOn_coordChange i j x hx := by
    have he := (displacement_eventually_const L i j x hx).fun_comp
      (fun v : L => scalar L χ v • ContinuousLinearMap.id ℂ F)
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt
  coordChange_comp i j k x hx z := by
    change scalar L χ (displacement L j k x) •
      (scalar L χ (displacement L i j x) • z) =
      scalar L χ (displacement L i k x) • z
    rw [smul_smul, ← scalar_add, displacement_comp L i j k x hx]

variable [NormedSpace ℂ E] in
/-- The actual holomorphic transition functions are locally constant. -/
theorem bundleCore_isHolomorphic :
    let _ := torusChartedSpace L
    (bundleCore L χ F).IsContMDiff 𝓘(ℂ,E) ω := by
  let _ := torusChartedSpace L
  constructor
  intro i j x hx
  have he := (displacement_eventually_const L i j x hx).fun_comp
    (fun v : L => scalar L χ v • ContinuousLinearMap.id ℂ F)
  exact (contMDiffAt_const.congr_of_eventuallyEq he).contMDiffWithinAt

/-- In a local covering frame the transition is multiplication by the
character of the difference of lifts. -/
theorem coordChange_eq (i j x : ComplexTorus L)
    (hx : x ∈ (chart L i).source ∩ (chart L j).source) :
    (bundleCore L χ F).coordChange i j x =
      scalar L χ ⟨chart L j x - chart L i x, QuotientAddGroup.eq_iff_sub_mem.1
        ((proj_chart L j x hx.2).trans (proj_chart L i x hx.1).symm)⟩ •
        ContinuousLinearMap.id ℂ F := by
  simp only [bundleCore, displacement, dite_eq_left hx]

/-- The native fiber type of the associated line bundle. -/
abbrev LineFiber (x : ComplexTorus L) := (bundleCore L χ ℂ).Fiber x

variable [NormedSpace ℂ E] in
/-- The character line has the native Mathlib holomorphic vector-bundle structure. -/
theorem line_isHolomorphic :
    let _ := torusChartedSpace L
    ContMDiffVectorBundle ω ℂ (LineFiber L χ) 𝓘(ℂ,E) := by
  let _ := torusChartedSpace L
  let _ := bundleCore_isHolomorphic L χ ℂ
  exact (bundleCore L χ ℂ).instContMDiffVectorBundle

end Coefficients

section Sections

variable (χ : Character L) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Mathlib quotient homomorphism, as a map from the covering space. -/
abbrev projection := QuotientAddGroup.mk' L.toAddSubgroup

omit [DiscreteTopology L] in
private theorem projection_add_lattice (x : E) (v : L) :
    projection L (x+(v:E)) = projection L x := by
  have hv : projection L (v : E) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 v.property
  rw [map_add, hv, add_zero]

/-- A section of the genuine associated vector bundle, before smoothness. -/
abbrev Section := (q : ComplexTorus L) → (bundleCore L χ F).Fiber q

/-- The displacement from the centered covering lift to the given point. -/
def coverOffset (x : E) : L :=
  ⟨x - chart L (projection L x) (projection L x),
    QuotientAddGroup.eq_iff_sub_mem.1 (proj_chart L _ _ (in_chart L _)).symm⟩

private theorem coverOffset_add (x : E) (v : L) : coverOffset L (x+(v:E)) = coverOffset L x + v := by
  apply Subtype.ext
  change x + (v : E) - chart L (projection L (x+(v:E))) (projection L (x+(v:E))) =
    x - chart L (projection L x) (projection L x) + (v:E)
  rw [projection_add_lattice]
  abel

/-- A pullback section expressed in the universal covering frame. -/
def coverLift (s : Section L χ (F := F)) (x : E) : F :=
  scalar L χ (coverOffset L x) • s (projection L x)

/-- Equivariance is precisely that of the associated bundle with its deck action. -/
def IsEquivariant (f : E → F) : Prop :=
  ∀ (v : L) (x : E), f (x+(v:E)) = scalar L χ v • f x

/-- Every section pulls back to a function with the prescribed character. -/
theorem coverLift_equivariant (s : Section L χ (F := F)) :
    IsEquivariant L χ (coverLift L χ s) := by
  intro v x
  let C : ComplexTorus L → F := fun q => s q
  change scalar L χ (coverOffset L (x+(v:E))) • C (projection L (x+(v:E))) =
    scalar L χ v • (scalar L χ (coverOffset L x) • C (projection L x))
  rw [coverOffset_add, scalar_add, projection_add_lattice, mul_comm, mul_smul]

/-- A character-equivariant function descends by evaluation in the chosen covering frame. -/
def ofCover (f : E → F) : Section L χ (F := F) := fun q => f (chart L q q)

@[simp] theorem coverLift_ofCover (f : E → F) (hf : IsEquivariant L χ f) :
    coverLift L χ (ofCover L χ f) = f := by
  funext x
  have he := hf (coverOffset L x) (chart L (projection L x) (projection L x))
  have h : chart L (projection L x) (projection L x) + (coverOffset L x : E) = x := by
    change _ + (x - _) = x
    abel
  rw [h] at he
  exact he.symm

@[simp] theorem ofCover_coverLift (s : Section L χ (F := F)) :
    ofCover L χ (coverLift L χ s) = s := by
  funext q
  let C : ComplexTorus L → F := fun y => s y
  change scalar L χ (coverOffset L (chart L q q)) • C (projection L (chart L q q)) = C q
  have he : projection L (chart L q q) = q := proj_chart L q q (in_chart L q)
  have hzero : coverOffset L (chart L q q) = 0 := by
    apply Subtype.ext
    change chart L q q - chart L (projection L (chart L q q)) (projection L (chart L q q)) = 0
    rw [he, sub_self]
  rw [hzero, he, scalar_zero, one_smul]

/-- The ordinary vector-bundle coefficient in chart `i`, pulled back to its target. -/
def localCoefficient (s : Section L χ (F := F)) (i : ComplexTorus L) (x : E) : F :=
  ((bundleCore L χ F).localTriv i ⟨projection L x, s (projection L x)⟩).2

private theorem chart_proj (i : ComplexTorus L) (x : E) (hx : x ∈ (chart L i).target) :
    chart L i (projection L x) = x := by
  let _ := torusChartedSpace L
  change chart L i (QuotientAddGroup.mk (s := L.toAddSubgroup) x) = x
  rw [← congrFun (torus_chartAt_symm L i) x]
  exact (chart L i).right_inv hx

/-- On a chosen local lift, the universal covering and native bundle coefficients agree. -/
theorem localCoefficient_eq_coverLift (s : Section L χ (F := F)) (i : ComplexTorus L)
    (x : E) (hx : x ∈ (chart L i).target) :
    localCoefficient L χ s i x = coverLift L χ s x := by
  have hsrc : projection L x ∈ (chart L i).source := by
    let _ := torusChartedSpace L
    change QuotientAddGroup.mk (s := L.toAddSubgroup) x ∈ (chart L i).source
    rw [← congrFun (torus_chartAt_symm L i) x]
    exact (chart L i).map_target hx
  have he : displacement L (projection L x) i (projection L x) = coverOffset L x := by
    apply Subtype.ext
    rw [displacement_val L _ _ _ ⟨in_chart L _,hsrc⟩, chart_proj L i x hx]
    rfl
  rw [localCoefficient, VectorBundleCore.localTriv_apply]
  change scalar L χ (displacement L (projection L x) i (projection L x)) • s (projection L x) =
    scalar L χ (coverOffset L x) • s (projection L x)
  rw [he]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- Smoothness of the covering coefficient is exactly the ordinary local
trivialization criterion for the actual bundle. -/
theorem coverLift_smooth_iff (s : Section L χ (F := F)) :
    ContDiff ℝ ∞ (coverLift L χ s) ↔
      ∀ i, ContDiffOn ℝ ∞ (localCoefficient L χ s i) (chart L i).target := by
  constructor
  · intro h i
    exact h.contDiffOn.congr (localCoefficient_eq_coverLift L χ s i)
  · intro h
    apply contDiff_iff_contDiffAt.2
    intro x
    let q := projection L x
    let y := chart L q q
    let v := coverOffset L x
    have hy : y ∈ (chart L q).target := (chart L q).map_source (in_chart L q)
    have ht : ContDiffAt ℝ ∞ (coverLift L χ s) y :=
      ((h q).congr (fun z hz => (localCoefficient_eq_coverLift L χ s q z hz).symm)).contDiffAt
        ((chart L q).open_target.mem_nhds hy)
    have hv : x + (-(v:E)) = y := by
      change x + -(x - chart L (projection L x) (projection L x)) = y
      dsimp only [y,q]
      abel
    rw [← hv] at ht
    have hc := ht.comp x (contDiffAt_id.add
      (contDiffAt_const (c := -(v:E))))
    have hs := (contDiffAt_const (c := scalar L χ v)).smul hc
    convert hs using 1
    funext z
    change coverLift L χ s z = scalar L χ v • coverLift L χ s (z + -(v:E))
    rw [← (coverLift_equivariant L χ s) v (z + -(v:E))]
    congr 1
    abel

end Sections

end
end

end TruthMines.Core.Geometry.Hodge.TorusUnitaryBundle
