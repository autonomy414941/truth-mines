module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.BoundaryTopology
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.CornerCircularity
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Tactic.Ring

/-!
# Boundary Rod Graph, Axis-Corner Ordering, and Signed Horizon Orientation

Classifies the 1D open-axis boundary locus `OpenAxisB S` of the `U(1)²` orbit space `BAll S`
using pure point-set topology (`no_boundary_path_connecting_sides` + `isCompact_slice_le_radius`)
and a finite dihedral-involution decomposition:

1. **Disjoint boundary stratification (`OpenAxisB`, `HorB`, `CornerB`):**
   Every point of `OpenAxisB S` admits a 1D `OpenAxisSliceChart` interval neighborhood in
   `BAllBdySet S` with locally constant primitive vanishing direction `±v`.
2. **Two-sided cut-point decomposition (`cut_axisComp`):**
   Removing any `y ∈ OpenAxisB S` splits its path-component `AxisComp S y` into exactly two
   disjoint open path-components `SideL ⊔ SideR` (`no_boundary_path_connecting_sides`).
3. **Finite disjoint stub system (`StubSystem`) & compact core:**
   The horizon poles `{horLeft, horRight}`, asymptotic axes `{end01, end10}`, and finitely many
   axis-axis corners `F_cor × Bool` furnish pairwise disjoint open collar rays whose complement
   `K_core` in `OpenAxisB S` is compact (`isCompact_slice_le_radius`).
4. **Exact 2-stub matching & acyclicity:**
   Strong induction on a finite chart cover of `K_core` proves every side of every cut point hits
   a stub (`≥ 2` stubs per component), clopenness of `Between s₁ s₂` proves `≤ 2` stubs per
   component, and `no_boundary_path_connecting_sides` rules out every alternating `(partner, flip)`
   cycle.
5. **Dihedral involution theorem & signed rod chains (`rodChainData_exists`):**
   The finite involutions `(partner, flip)` linearize all stubs into a single chain from `end01`
   to `end10` passing once through `{horLeft, horRight}`. Reversing the horizon meridian if needed
   and propagating signs backward from `(0, 1)` and `(1, 0)` produces the complete horizon,
   corner, rod-chain, and open-axis data required by `OrbitManifoldData S`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Filter Matrix Set Topology
open scoped Classical ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

private theorem mem_of_eq_set {α : Type*} {s t : Set α} {x : α} (h : s = t) (hx : x ∈ s) :
    x ∈ t := h ▸ hx

/-! ## Section 1: Boundary Stratification, Local 1D Charts & Primitive Axis Direction -/

/-- Open axis points in `S.M`: points of `S.slice ∩ S.exterior` that are neither regular nor
axis-axis corners (`Φ₁ = Φ₂ = 0`). -/
def OpenAxisM (S : SmoothVacuumBlackHoleExterior) : Set S.M :=
  {p ∈ S.slice ∩ S.exterior | p ∉ regularExterior S ∧ p ∉ axisCorners S}

/-- Open axis locus inside the full orbit space `BAll S`. -/
def OpenAxisB (S : SmoothVacuumBlackHoleExterior) : Set (BAll S) :=
  {b : BAll S | ∃ p : S.slice, qAll S p = b ∧ p.1 ∈ OpenAxisM S}

/-- Horizon locus inside the full orbit space `BAll S`. -/
def HorB (S : SmoothVacuumBlackHoleExterior) : Set (BAll S) :=
  {b : BAll S | ∃ q : S.H, qAll S ⟨S.horizonEmb q,
    (S.horizonEmb_range ▸ Set.mem_range_self q).1⟩ = b}

/-- Axis-axis corner locus inside the full orbit space `BAll S`. -/
def CornerB (S : SmoothVacuumBlackHoleExterior) : Set (BAll S) :=
  {b : BAll S | ∃ p : S.slice, p.1 ∈ axisCorners S ∧ qAll S p = b}

theorem axialFlow_mem_axisCorners (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ axisCorners S) : S.axialFlow θ₁ θ₂ p ∈ axisCorners S := by
  rw [axialFlow_fix_of_Φ_zero S hp.2.1 hp.2.2 θ₁ θ₂]; exact hp

theorem axialFlow_mem_openAxisM (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ OpenAxisM S) : S.axialFlow θ₁ θ₂ p ∈ OpenAxisM S := by
  refine ⟨⟨S.slice_axial θ₁ θ₂ p hp.1.1, axialFlow_mem_exterior S θ₁ θ₂ hp.1.2⟩, ?_, ?_⟩
  · intro hreg
    have hback := axialFlow_mem_regularExterior S (-θ₁) (-θ₂) hreg
    rw [← S.axial_add, neg_add_cancel, neg_add_cancel, S.axial_zero] at hback
    exact hp.2.1 hback
  · intro hcor
    have hback := axialFlow_mem_axisCorners S (-θ₁) (-θ₂) hcor
    rw [← S.axial_add, neg_add_cancel, neg_add_cancel, S.axial_zero] at hback
    exact hp.2.2 hback

theorem qAll_mem_OpenAxisB_iff (S : SmoothVacuumBlackHoleExterior) (p : S.slice) :
    qAll S p ∈ OpenAxisB S ↔ p.1 ∈ OpenAxisM S := by
  constructor
  · rintro ⟨p', hp'q, hp'm⟩
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff p' p).mp hp'q
    have hval : S.axialFlow θ₁ θ₂ p'.1 = p.1 := congrArg Subtype.val hact
    rw [← hval]
    exact axialFlow_mem_openAxisM S θ₁ θ₂ hp'm
  · intro hp
    exact ⟨p, rfl, hp⟩

theorem OpenAxisB_subset_BAllBdySet (S : SmoothVacuumBlackHoleExterior) :
    OpenAxisB S ⊆ BAllBdySet S := by
  rintro b ⟨p, rfl, hp⟩ hreg
  exact hp.2.1 ((qAll_mem_BAllRegSet_iff S p).mp hreg)

theorem HorB_eq_compl_range_inclIntToAll (S : SmoothVacuumBlackHoleExterior) :
    HorB S = (Set.range (inclIntToAll S))ᶜ := by
  rw [range_inclIntToAll_compl]
  ext b; constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨S.horizonEmb q, (S.horizonEmb_range ▸ Set.mem_range_self q).1⟩, ⟨q, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨q, hq⟩, rfl⟩
    exact ⟨q, congrArg (qAll S) (Subtype.ext hq)⟩

theorem isClosed_HorB (S : SmoothVacuumBlackHoleExterior) : IsClosed (HorB S) := by
  rw [HorB_eq_compl_range_inclIntToAll]
  exact (inclIntToAll_isOpenEmbedding S).isOpen_range.isClosed_compl

private theorem axisCorners_closed (S : SmoothVacuumBlackHoleExterior) :
    IsClosed (axisCorners S) := by
  have heq : axisCorners S =
      S.slice ∩ ⋂ θ₁ : ℝ, ⋂ θ₂ : ℝ, {p | S.axialFlow θ₁ θ₂ p = p} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact ⟨hp.1, axialFlow_fix_of_Φ_zero S hp.2.1 hp.2.2⟩
    · rintro ⟨hp, hfix⟩
      refine ⟨hp, ?_, ?_⟩
      · have h : (fun θ => S.axialFlow θ 0 p) = fun _ => p := funext fun θ => hfix θ 0
        rw [S.Φ₁_gen, h, mfderiv_const]
        rfl
      · have h : (fun θ => S.axialFlow 0 θ p) = fun _ => p := funext fun θ => hfix 0 θ
        rw [S.Φ₂_gen, h, mfderiv_const]
        rfl
  rw [heq]
  exact S.slice_closed.inter (isClosed_iInter fun θ₁ =>
    isClosed_iInter fun θ₂ => isClosed_eq (axialFlow_contMDiff S θ₁ θ₂).continuous continuous_id)

private theorem axisCorners_subset_core (S : SmoothVacuumBlackHoleExterior) :
    axisCorners S ⊆ S.slice \ S.endRegion := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  rintro ⟨x, hx, rfl⟩
  have hr : axialRot5 Real.pi Real.pi x ∈ endDomain S.R_end := by
    simpa [endDomain, spatialRadius_axialRot5] using hx
  have hfix := axialFlow_fix_of_Φ_zero S hp.2.1 hp.2.2 Real.pi Real.pi
  have hchart : S.endChart (axialRot5 Real.pi Real.pi x) = S.endChart x :=
    (S.endChart_axial _ _ _ hx).trans hfix
  have hcoord : axialRot5 Real.pi Real.pi x = x := by
    simpa only [S.endChart_left_inv _ hr, S.endChart_left_inv _ hx] using
      congrArg S.endChartInv hchart
  have h1 : x 1 = 0 := by
    have := congrFun hcoord 1
    simp [axialRot5] at this
    linarith
  have h2 : x 2 = 0 := by
    have := congrFun hcoord 2
    simp [axialRot5] at this
    linarith
  have h3 : x 3 = 0 := by
    have := congrFun hcoord 3
    simp [axialRot5] at this
    linarith
  have h4 : x 4 = 0 := by
    have := congrFun hcoord 4
    simp [axialRot5] at this
    linarith
  have hxpos : S.R_end < spatialRadius x := hx
  simp [spatialRadius, h1, h2, h3, h4] at hxpos
  exact (not_lt_of_gt S.R_end_pos) hxpos

private theorem axisCorners_discrete (S : SmoothVacuumBlackHoleExterior) :
    IsDiscrete (axisCorners S) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  have hpRange : p ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]
    exact axisCorners_subset_exterior S hp
  obtain ⟨q, rfl⟩ := hpRange
  obtain ⟨vL, vR, ⟨C⟩⟩ := rawAxisCornerChart_exists S hp
  let ball : Set Coord4 := {w | ∑ i : Fin 4, w i ^ 2 < C.r_euc ^ 2}
  obtain ⟨U, hU, hUeq⟩ :=
    S.sliceMarking.embedded.isEmbedding.toIsInducing.isOpen_iff.mp C.sliceMap_open
  have h0 : (0 : Coord4) ∈ ball := by simp [ball, sq_pos_of_pos C.r_euc_pos]
  have hCenter : q ∈ C.sliceMap '' ball := ⟨0, h0, C.sliceMap_zero⟩
  refine ⟨U, hU, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxRange : x ∈ Set.range S.sliceMarking.map := by
      rw [S.sliceMarking_range]
      exact axisCorners_subset_exterior S hx.2
    obtain ⟨q', rfl⟩ := hxRange
    have hq' : q' ∈ C.sliceMap '' ball := by rw [← hUeq]; exact hx.1
    obtain ⟨w, hw, rfl⟩ := hq'
    have hrot : rotCoord4 Real.pi Real.pi w = w := by
      have hwrot : rotCoord4 Real.pi Real.pi w ∈ ball := by
        simpa only [ball, Set.mem_ofPred_eq, rotCoord4_sq_sum] using hw
      refine C.sliceMap_inj hwrot hw ?_
      rw [← C.sliceMap_equiv Real.pi Real.pi w hw]
      apply S.sliceMarking.embedded.isEmbedding.injective
      rw [sliceMarking_axialSlice]
      exact axialFlow_fix_of_Φ_zero S hx.2.2.1 hx.2.2.2 _ _
    have hw0 : w = 0 := by
      ext i
      have hi := congrFun hrot i
      fin_cases i <;> simp [rotCoord4] at hi ⊢ <;> linarith
    simp [hw0, C.sliceMap_zero]
  · intro x hx
    have hEq : x = S.sliceMarking.map q := hx
    subst x
    refine ⟨?_, hp⟩
    change q ∈ S.sliceMarking.map ⁻¹' U
    rw [hUeq]
    exact hCenter

/-- The torus fixed points form a closed, discrete subset of the compact slice core. -/
theorem axisCorners_finite (S : SmoothVacuumBlackHoleExterior) : (axisCorners S).Finite :=
  IsCompact.finite
    (S.slice_compact_core.of_isClosed_subset (axisCorners_closed S) (axisCorners_subset_core S))
    (axisCorners_discrete S)


theorem isCompact_CornerB (S : SmoothVacuumBlackHoleExterior) : IsCompact (CornerB S) := by
  let f : S.M → BAll S := fun p =>
    if hp : p ∈ S.slice then qAll S ⟨p, hp⟩ else Classical.arbitrary (BAll S)
  have heq : CornerB S = f '' axisCorners S := by
    ext b; constructor
    · rintro ⟨p, hp_cor, rfl⟩
      exact ⟨p.1, hp_cor, by simp [f, p.2]⟩
    · rintro ⟨p, hp_cor, rfl⟩
      exact ⟨⟨p, hp_cor.1⟩, hp_cor, by simp [f, hp_cor.1]⟩
  rw [heq]
  exact ((axisCorners_finite S).image f).isCompact

theorem isClosed_CornerB (S : SmoothVacuumBlackHoleExterior) : IsClosed (CornerB S) :=
  (isCompact_CornerB S).isClosed

theorem disjoint_HorB_CornerB (S : SmoothVacuumBlackHoleExterior) :
    Disjoint (HorB S) (CornerB S) := by
  rw [Set.disjoint_left]
  intro b hbH hbC
  rw [HorB_eq_compl_range_inclIntToAll] at hbH
  rcases hbC with ⟨p, hp_cor, rfl⟩
  have hp_ext : p.1 ∈ S.exterior := (axisCorners_subset_exterior S hp_cor).2
  have hmem : p.1 ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]; exact ⟨p.2, hp_ext⟩
  rcases hmem with ⟨q, hq⟩
  exact hbH ⟨qInt S q, by rw [inclIntToAll_qInt]; exact congrArg (qAll S) (Subtype.ext hq)⟩

theorem OpenAxisB_eq_sdiff (S : SmoothVacuumBlackHoleExterior) :
    OpenAxisB S = BAllBdySet S \ (HorB S ∪ CornerB S) := by
  ext b; constructor
  · intro hb
    refine ⟨OpenAxisB_subset_BAllBdySet S hb, ?_⟩
    rintro (hbH | hbC)
    · rw [HorB_eq_compl_range_inclIntToAll] at hbH
      rcases hb with ⟨p, rfl, hp⟩
      have hmem : p.1 ∈ Set.range S.sliceMarking.map := by
        rw [S.sliceMarking_range]; exact hp.1
      rcases hmem with ⟨q, hq⟩
      exact hbH ⟨qInt S q, by rw [inclIntToAll_qInt]; exact congrArg (qAll S) (Subtype.ext hq)⟩
    · rcases hb with ⟨p, rfl, hp⟩
      rcases hbC with ⟨p', hp'_cor, hp'_eq⟩
      obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff p' p).mp hp'_eq
      have hval : S.axialFlow θ₁ θ₂ p'.1 = p.1 := congrArg Subtype.val hact
      exact hp.2.2 (hval ▸ axialFlow_mem_axisCorners S θ₁ θ₂ hp'_cor)
  · rintro ⟨hb_bdy, hb_not⟩
    have hb_notH : b ∉ HorB S := fun h => hb_not (Or.inl h)
    have hb_notC : b ∉ CornerB S := fun h => hb_not (Or.inr h)
    rw [HorB_eq_compl_range_inclIntToAll, Set.mem_compl_iff, not_not] at hb_notH
    rcases hb_notH with ⟨x, rfl⟩
    obtain ⟨q, rfl⟩ := (sliceIntAction S).proj_surj x
    change inclIntToAll S (qInt S q) ∈ OpenAxisB S
    rw [inclIntToAll_qInt, qAll_mem_OpenAxisB_iff]
    refine ⟨⟨sliceMarking_mem_slice S q, sliceMarking_mem_exterior S q⟩, ?_, ?_⟩
    · intro hreg
      exact hb_bdy ((qAll_mem_BAllRegSet_iff S (sliceIntToSlice S q)).mpr hreg)
    · intro hcor
      exact hb_notC ⟨sliceIntToSlice S q, hcor, rfl⟩

/-- 1D open-axis chart embedding `z ↦ inclIntToAll (qInt (C.sliceMap (0, 0, z)))`. -/
def OpenAxisSliceChart.axisCurve {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) (z : ℝ) : BAll S :=
  inclIntToAll S (qInt S (C.sliceMap (0, 0, z)))

theorem OpenAxisSliceChart.axisCurve_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) :
    C.axisCurve 0 = inclIntToAll S (qInt S q₀) := by
  simp [OpenAxisSliceChart.axisCurve, C.sliceMap_zero]

theorem OpenAxisSliceChart.axisCurve_eq_quotHomeo {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {z : ℝ} (hz : |z| < C.δ) :
    C.axisCurve z = inclIntToAll S (C.quotHomeo.symm ⟨(0, z), ⟨le_rfl, C.δ_pos, hz⟩⟩).1 := rfl

theorem OpenAxisSliceChart.axisCurve_continuousOn {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) :
    ContinuousOn C.axisCurve (Set.Ioo (-C.δ) C.δ) := by
  have h1 : ContinuousOn (fun z : ℝ => C.sliceMap (0, 0, z)) (Set.Ioo (-C.δ) C.δ) :=
    C.sliceMap_smooth.continuousOn.comp
      ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
      fun z hz => ⟨by simp [sq_pos_of_pos C.δ_pos], abs_lt.mpr hz⟩
  exact ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).comp_continuousOn h1

theorem OpenAxisSliceChart.axisCurve_injOn {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v) :
    Set.InjOn C.axisCurve (Set.Ioo (-C.δ) C.δ) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 := abs_lt.mpr hz₁
  have h2 := abs_lt.mpr hz₂
  rw [C.axisCurve_eq_quotHomeo h1, C.axisCurve_eq_quotHomeo h2] at heq
  have hsub : C.quotHomeo.symm ⟨(0, z₁), _⟩ = C.quotHomeo.symm ⟨(0, z₂), _⟩ :=
    Subtype.ext ((inclIntToAll_isOpenEmbedding S).injective heq)
  exact congrArg (fun p : HalfDisk C.δ => p.1.2) (C.quotHomeo.symm.injective hsub)

theorem OpenAxisSliceChart.axisCurve_mem_OpenAxisB {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {z : ℝ} (hz : |z| < C.δ) :
    C.axisCurve z ∈ OpenAxisB S := by
  rw [OpenAxisSliceChart.axisCurve, inclIntToAll_qInt, qAll_mem_OpenAxisB_iff]
  refine ⟨⟨sliceMarking_mem_slice S _, sliceMarking_mem_exterior S _⟩, ?_, ?_⟩
  · change S.sliceMarking.map (C.sliceMap (0, 0, z)) ∉ regularExterior S
    rw [C.sliceMap_regular_iff (0, 0, z) (by simp [sq_pos_of_pos C.δ_pos]) hz]
    simp
  · intro hcor
    have hu := (C.sliceMap_axis_v z hz).2
    apply hu
    apply mfderiv_sliceMarking_inj S (C.sliceMap (0, 0, z))
    have h1 : S.Φ₁ (S.sliceMarking.map (C.sliceMap (0, 0, z))) = 0 := hcor.2.1
    have h2 : S.Φ₂ (S.sliceMarking.map (C.sliceMap (0, 0, z))) = 0 := hcor.2.2
    rw [map_add, map_smul, map_smul, map_zero, mfderiv_sliceMarking_ΦSlice₁,
      mfderiv_sliceMarking_ΦSlice₂, h1, h2, smul_zero, smul_zero, add_zero]

/-- For every open subinterval `Ioo a b ⊆ Ioo (-C.δ) C.δ`, `C.axisCurve '' Ioo a b` is the
intersection of `BAllBdySet S` (and of `OpenAxisB S`) with an open set of `BAll S`. -/
theorem OpenAxisSliceChart.exists_open_inter_axisCurve {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {a b : ℝ} (ha : -C.δ ≤ a) (hb : b ≤ C.δ) :
    ∃ U : Set (BAll S), IsOpen U ∧
      U ∩ BAllBdySet S = C.axisCurve '' Set.Ioo a b ∧
      U ∩ OpenAxisB S = C.axisCurve '' Set.Ioo a b := by
  let V_hd : Set (HalfDisk C.δ) := {p : HalfDisk C.δ | a < p.1.2 ∧ p.1.2 < b}
  have hV_open : IsOpen V_hd :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
  let W_sub : Set C.quotTube := C.quotHomeo ⁻¹' V_hd
  have hW_open : IsOpen (Subtype.val '' W_sub : Set (BInt S)) :=
    C.isOpen_quotTube.isOpenMap_subtype_val _ (hV_open.preimage C.quotHomeo.continuous)
  let U : Set (BAll S) := inclIntToAll S '' (Subtype.val '' W_sub)
  have hU_open : IsOpen U := (inclIntToAll_isOpenEmbedding S).isOpenMap _ hW_open
  have hU_bdy : U ∩ BAllBdySet S = C.axisCurve '' Set.Ioo a b := by
    ext y; constructor
    · rintro ⟨⟨_, ⟨⟨x, hx_t⟩, hx_W, rfl⟩, rfl⟩, hy_bdy⟩
      let p : HalfDisk C.δ := C.quotHomeo ⟨x, hx_t⟩
      have hp_ab : p.1.2 ∈ Set.Ioo a b := hx_W
      have hp_r0 : p.1.1 = 0 := by
        by_contra hne
        have hpos : 0 < p.1.1 := lt_of_le_of_ne p.2.1 (Ne.symm hne)
        have hreg : x ∈ BRegSet S := (C.quotHomeo_mem_BRegSet_iff ⟨x, hx_t⟩).mpr hpos
        exact hy_bdy ⟨x, hreg, rfl⟩
      refine ⟨p.1.2, hp_ab, ?_⟩
      have hz_abs : |p.1.2| < C.δ := abs_lt.mpr ⟨lt_of_le_of_lt ha hp_ab.1, lt_of_lt_of_le hp_ab.2 hb⟩
      rw [C.axisCurve_eq_quotHomeo hz_abs]
      have hp_eq : (⟨(0, p.1.2), ⟨le_rfl, C.δ_pos, hz_abs⟩⟩ : HalfDisk C.δ) = p :=
        Subtype.ext (Prod.ext hp_r0.symm rfl)
      rw [hp_eq, C.quotHomeo.symm_apply_apply]
    · rintro ⟨z, hz_ab, rfl⟩
      have hz_abs : |z| < C.δ := abs_lt.mpr ⟨lt_of_le_of_lt ha hz_ab.1, lt_of_lt_of_le hz_ab.2 hb⟩
      have hp_hd : ((0 : ℝ), z) ∈ HalfDisk C.δ := ⟨le_rfl, C.δ_pos, hz_abs⟩
      refine ⟨⟨(C.quotHomeo.symm ⟨(0, z), hp_hd⟩).1,
        ⟨C.quotHomeo.symm ⟨(0, z), hp_hd⟩, ?_, rfl⟩,
        (C.axisCurve_eq_quotHomeo hz_abs).symm⟩,
        OpenAxisB_subset_BAllBdySet S (C.axisCurve_mem_OpenAxisB hz_abs)⟩
      change (C.quotHomeo (C.quotHomeo.symm ⟨(0, z), hp_hd⟩)).1.2 ∈ Set.Ioo a b
      rw [C.quotHomeo.apply_symm_apply]; exact hz_ab
  refine ⟨U, hU_open, hU_bdy, ?_⟩
  ext y; constructor
  · intro ⟨hyU, hyO⟩
    rw [← hU_bdy]; exact ⟨hyU, OpenAxisB_subset_BAllBdySet S hyO⟩
  · intro hy
    have h1 : y ∈ U ∩ BAllBdySet S := hU_bdy.symm ▸ hy
    rcases hy with ⟨z, hz, rfl⟩
    exact ⟨h1.1, C.axisCurve_mem_OpenAxisB (abs_lt.mpr ⟨lt_of_le_of_lt ha hz.1, lt_of_lt_of_le hz.2 hb⟩)⟩

/-- Every open axis point `b ∈ OpenAxisB S` admits a centered `OpenAxisSliceChart`. -/
theorem exists_openAxisSliceChart_at (S : SmoothVacuumBlackHoleExterior) {b : BAll S}
    (hb : b ∈ OpenAxisB S) :
    ∃ (q₀ : S.SliceInt) (v : ℤ × ℤ) (C : OpenAxisSliceChart S q₀ v), C.axisCurve 0 = b := by
  rcases hb with ⟨p, rfl, hp⟩
  have hmem : p.1 ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]; exact hp.1
  rcases hmem with ⟨q₀, hq₀⟩
  have hnot_reg : q₀ ∉ sliceIntReg S := by
    intro hreg; exact hp.2.1 (hq₀ ▸ hreg)
  have hnot_cor : S.sliceMarking.map q₀ ∉ axisCorners S := by
    rw [hq₀]; exact hp.2.2
  obtain ⟨v, ⟨C⟩⟩ := openAxisSliceChart_exists S hnot_reg hnot_cor
  refine ⟨q₀, v, C, ?_⟩
  rw [C.axisCurve_zero, inclIntToAll_qInt]
  exact congrArg (qAll S) (Subtype.ext hq₀)

/-- `HasAxisDir S b v` asserts that `v` is a primitive lattice vector whose Killing combination
`v.1 • Φ₁ + v.2 • Φ₂` vanishes on the orbit `b : BAll S`. -/
def HasAxisDir (S : SmoothVacuumBlackHoleExterior) (b : BAll S) (v : ℤ × ℤ) : Prop :=
  PrimitiveLatticeVec v ∧
  ∀ p : S.slice, qAll S p = b →
    (v.1 : ℝ) • S.Φ₁ p.1 + (v.2 : ℝ) • S.Φ₂ p.1 = 0

theorem hasAxisDir_of_rep (S : SmoothVacuumBlackHoleExterior) {p : S.slice} {v : ℤ × ℤ}
    (hv : PrimitiveLatticeVec v)
    (hvan : (v.1 : ℝ) • S.Φ₁ p.1 + (v.2 : ℝ) • S.Φ₂ p.1 = 0) :
    HasAxisDir S (qAll S p) v := by
  refine ⟨hv, fun p' hp' => ?_⟩
  obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff p p').mp hp'.symm
  have hval : S.axialFlow θ₁ θ₂ p.1 = p'.1 := congrArg Subtype.val hact
  have hpush := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p.1) hvan
  rw [map_add, map_smul, map_smul, map_zero, mfderiv_axialFlow_Φ₁, mfderiv_axialFlow_Φ₂] at hpush
  have hcast : ∀ {y : S.M} (_ : y = p'.1),
      (v.1 : ℝ) • S.Φ₁ y + (v.2 : ℝ) • S.Φ₂ y = 0 →
      (v.1 : ℝ) • S.Φ₁ p'.1 + (v.2 : ℝ) • S.Φ₂ p'.1 = 0 := by rintro _ rfl h; exact h
  exact hcast hval hpush

theorem OpenAxisSliceChart.axisCurve_hasAxisDir {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {z : ℝ} (hz : |z| < C.δ) :
    HasAxisDir S (C.axisCurve z) v := by
  rw [OpenAxisSliceChart.axisCurve, inclIntToAll_qInt]
  refine hasAxisDir_of_rep S C.v_prim ?_
  have hv := (C.sliceMap_axis_v z hz).1
  have hpush := congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (C.sliceMap (0, 0, z))) hv
  rw [map_add, map_smul, map_smul, map_zero, mfderiv_sliceMarking_ΦSlice₁,
    mfderiv_sliceMarking_ΦSlice₂] at hpush
  exact hpush

theorem hasAxisDir_neg {S : SmoothVacuumBlackHoleExterior} {b : BAll S} {v : ℤ × ℤ}
    (h : HasAxisDir S b v) : HasAxisDir S b (-v.1, -v.2) := by
  refine ⟨?_, fun p hp => ?_⟩
  · show Int.gcd (-v.1) (-v.2) = 1
    rw [Int.gcd_neg, Int.gcd_comm, Int.gcd_neg, Int.gcd_comm]; exact h.1
  · have hv := h.2 p hp
    have hneg : ((-v.1 : ℤ) : ℝ) • S.Φ₁ p.1 + ((-v.2 : ℤ) : ℝ) • S.Φ₂ p.1 =
        -((v.1 : ℝ) • S.Φ₁ p.1 + (v.2 : ℝ) • S.Φ₂ p.1) := by
      push_cast; simp only [neg_smul]; abel
    rw [hneg, hv, neg_zero]

theorem hasAxisDir_eq_pm {S : SmoothVacuumBlackHoleExterior} {b : BAll S} {v₁ v₂ : ℤ × ℤ}
    (hb : b ∈ OpenAxisB S) (h1 : HasAxisDir S b v₁) (h2 : HasAxisDir S b v₂) :
    v₁ = v₂ ∨ v₁ = (-v₂.1, -v₂.2) := by
  rcases hb with ⟨p, rfl, hp⟩
  have hv1 := h1.2 p rfl
  have hv2 := h2.2 p rfl
  have hdet : v₁.1 * v₂.2 - v₁.2 * v₂.1 = 0 := by
    have hΦ1 : ((v₁.1 * v₂.2 - v₁.2 * v₂.1 : ℤ) : ℝ) • S.Φ₁ p.1 = 0 := by
      have ha := congrArg (fun z => (v₂.2 : ℝ) • z) hv1
      have hb' := congrArg (fun z => (v₁.2 : ℝ) • z) hv2
      simp only [smul_add, smul_smul, smul_zero] at ha hb'
      have hsub : (((v₂.2 : ℝ) * (v₁.1 : ℝ)) • S.Φ₁ p.1 + ((v₂.2 : ℝ) * (v₁.2 : ℝ)) • S.Φ₂ p.1) -
          (((v₁.2 : ℝ) * (v₂.1 : ℝ)) • S.Φ₁ p.1 + ((v₁.2 : ℝ) * (v₂.2 : ℝ)) • S.Φ₂ p.1) = 0 := by
        rw [ha, hb', sub_self]
      have hsimp : ((v₂.2 : ℝ) * (v₁.1 : ℝ) - (v₁.2 : ℝ) * (v₂.1 : ℝ)) • S.Φ₁ p.1 = 0 := by
        rw [sub_smul]
        have hcomm : (v₂.2 : ℝ) * (v₁.2 : ℝ) = (v₁.2 : ℝ) * (v₂.2 : ℝ) := mul_comm _ _
        rw [hcomm] at hsub
        abel_nf at hsub ⊢; exact hsub
      push_cast; convert hsimp using 2; ring
    have hΦ2 : ((v₁.1 * v₂.2 - v₁.2 * v₂.1 : ℤ) : ℝ) • S.Φ₂ p.1 = 0 := by
      have ha := congrArg (fun z => (v₁.1 : ℝ) • z) hv2
      have hb' := congrArg (fun z => (v₂.1 : ℝ) • z) hv1
      simp only [smul_add, smul_smul, smul_zero] at ha hb'
      have hsub : (((v₁.1 : ℝ) * (v₂.1 : ℝ)) • S.Φ₁ p.1 + ((v₁.1 : ℝ) * (v₂.2 : ℝ)) • S.Φ₂ p.1) -
          (((v₂.1 : ℝ) * (v₁.1 : ℝ)) • S.Φ₁ p.1 + ((v₂.1 : ℝ) * (v₁.2 : ℝ)) • S.Φ₂ p.1) = 0 := by
        rw [ha, hb', sub_self]
      have hsimp : ((v₁.1 : ℝ) * (v₂.2 : ℝ) - (v₂.1 : ℝ) * (v₁.2 : ℝ)) • S.Φ₂ p.1 = 0 := by
        rw [sub_smul]
        have hcomm : (v₁.1 : ℝ) * (v₂.1 : ℝ) = (v₂.1 : ℝ) * (v₁.1 : ℝ) := mul_comm _ _
        rw [hcomm] at hsub
        abel_nf at hsub ⊢; exact hsub
      push_cast; convert hsimp using 2; ring
    by_cases h01 : S.Φ₁ p.1 = 0
    · have h02 : S.Φ₂ p.1 ≠ 0 := fun h02 => hp.2.2 ⟨hp.1.1, h01, h02⟩
      exact_mod_cast (smul_eq_zero.mp hΦ2).resolve_right h02
    · exact_mod_cast (smul_eq_zero.mp hΦ1).resolve_right h01
  exact primitive_eq_pm_of_det_zero h1.1 h2.1 hdet

/-- Primitive axis direction is constant up to `±1` on any connected subset of `OpenAxisB S`. -/
theorem hasAxisDir_connected_eq_pm {S : SmoothVacuumBlackHoleExterior} {X : Set (BAll S)}
    (hX_sub : X ⊆ OpenAxisB S) (hX_conn : IsConnected X)
    {b₁ b₂ : BAll S} (hb₁ : b₁ ∈ X) (hb₂ : b₂ ∈ X) {v₁ v₂ : ℤ × ℤ}
    (hv₁ : HasAxisDir S b₁ v₁) (hv₂ : HasAxisDir S b₂ v₂) :
    v₁ = v₂ ∨ v₁ = (-v₂.1, -v₂.2) := by
  let A : Set (BAll S) := {b ∈ OpenAxisB S | HasAxisDir S b v₁}
  let B : Set (BAll S) := {b ∈ OpenAxisB S | ¬ HasAxisDir S b v₁}
  have hA_open : ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = A := by
    have hpt : ∀ b ∈ A, ∃ U : Set (BAll S), IsOpen U ∧ b ∈ U ∧ U ∩ OpenAxisB S ⊆ A := by
      intro b hb
      obtain ⟨q₀, v, C, hC0⟩ := exists_openAxisSliceChart_at S hb.1
      obtain ⟨U, hU_o, _, hU_ax⟩ := C.exists_open_inter_axisCurve (a := -C.δ) (b := C.δ) le_rfl le_rfl
      have hpm : v = v₁ ∨ v = (-v₁.1, -v₁.2) := by
        have hdir0 : HasAxisDir S b v := hC0 ▸ C.axisCurve_hasAxisDir (by simp [C.δ_pos])
        exact hasAxisDir_eq_pm hb.1 hdir0 hb.2
      refine ⟨U, hU_o, ?_, ?_⟩
      · have hmem : b ∈ U ∩ OpenAxisB S := by
          rw [hU_ax]; exact ⟨0, ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩, hC0⟩
        exact hmem.1
      · intro y hy
        rw [hU_ax] at hy
        rcases hy with ⟨z, hz, rfl⟩
        have hdir := C.axisCurve_hasAxisDir (abs_lt.mpr hz)
        refine ⟨C.axisCurve_mem_OpenAxisB (abs_lt.mpr hz), ?_⟩
        rcases hpm with rfl | hneg
        · exact hdir
        · have hdir' : HasAxisDir S (C.axisCurve z) (-v₁.1, -v₁.2) := hneg ▸ hdir
          simpa using hasAxisDir_neg hdir'
    choose U hUo hbU hUsub using hpt
    refine ⟨⋃ b, ⋃ hb : b ∈ A, U b hb, isOpen_iUnion fun b => isOpen_iUnion fun hb => hUo b hb, ?_⟩
    ext y; constructor
    · rintro ⟨hyU, hyO⟩
      rcases Set.mem_iUnion₂.mp hyU with ⟨b, hb, hyUb⟩
      exact hUsub b hb ⟨hyUb, hyO⟩
    · intro hyA
      exact ⟨Set.mem_iUnion₂.mpr ⟨y, hyA, hbU y hyA⟩, hyA.1⟩
  have hB_open : ∃ V : Set (BAll S), IsOpen V ∧ V ∩ OpenAxisB S = B := by
    have hpt : ∀ b ∈ B, ∃ V : Set (BAll S), IsOpen V ∧ b ∈ V ∧ V ∩ OpenAxisB S ⊆ B := by
      intro b hb
      obtain ⟨q₀, v, C, hC0⟩ := exists_openAxisSliceChart_at S hb.1
      obtain ⟨V, hV_o, _, hV_ax⟩ := C.exists_open_inter_axisCurve (a := -C.δ) (b := C.δ) le_rfl le_rfl
      refine ⟨V, hV_o, ?_, ?_⟩
      · have hmem : b ∈ V ∩ OpenAxisB S := by
          rw [hV_ax]; exact ⟨0, ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩, hC0⟩
        exact hmem.1
      · intro y hy
        rw [hV_ax] at hy
        rcases hy with ⟨z, hz, rfl⟩
        have hdir := C.axisCurve_hasAxisDir (abs_lt.mpr hz)
        refine ⟨C.axisCurve_mem_OpenAxisB (abs_lt.mpr hz), fun h1 => hb.2 ?_⟩
        have hpm := hasAxisDir_eq_pm (C.axisCurve_mem_OpenAxisB (abs_lt.mpr hz)) hdir h1
        have hdir0 : HasAxisDir S b v := hC0 ▸ C.axisCurve_hasAxisDir (by simp [C.δ_pos])
        rcases hpm with rfl | hneg
        · exact hdir0
        · have hdir0' : HasAxisDir S b (-v₁.1, -v₁.2) := hneg ▸ hdir0
          simpa using hasAxisDir_neg hdir0'
    choose V hVo hbV hVsub using hpt
    refine ⟨⋃ b, ⋃ hb : b ∈ B, V b hb, isOpen_iUnion fun b => isOpen_iUnion fun hb => hVo b hb, ?_⟩
    ext y; constructor
    · rintro ⟨hyV, hyO⟩
      rcases Set.mem_iUnion₂.mp hyV with ⟨b, hb, hyVb⟩
      exact hVsub b hb ⟨hyVb, hyO⟩
    · intro hyB
      exact ⟨Set.mem_iUnion₂.mpr ⟨y, hyB, hbV y hyB⟩, hyB.1⟩
  obtain ⟨U, hUo, hUA⟩ := hA_open
  obtain ⟨V, hVo, hVB⟩ := hB_open
  have hcov : X ⊆ U ∪ V := fun y hy => by
    by_cases h1 : HasAxisDir S y v₁
    · left; have : y ∈ U ∩ OpenAxisB S := hUA.symm ▸ ⟨hX_sub hy, h1⟩; exact this.1
    · right; have : y ∈ V ∩ OpenAxisB S := hVB.symm ▸ ⟨hX_sub hy, h1⟩; exact this.1
  have hdisj : Disjoint (X ∩ U) (X ∩ V) := by
    rw [Set.disjoint_left]; intro y ⟨hyX, hyU⟩ ⟨_, hyV⟩
    have h1 : y ∈ A := hUA ▸ ⟨hyU, hX_sub hyX⟩
    have h2 : y ∈ B := hVB ▸ ⟨hyV, hX_sub hyX⟩
    exact h2.2 h1.2
  have hb2_dir : HasAxisDir S b₂ v₁ := by
    by_contra hnot
    have hne1 : (X ∩ U).Nonempty := ⟨b₁, hb₁, (mem_of_eq_set hUA.symm ⟨hX_sub hb₁, hv₁⟩).1⟩
    have hne2 : (X ∩ V).Nonempty := ⟨b₂, hb₂, (mem_of_eq_set hVB.symm ⟨hX_sub hb₂, hnot⟩).1⟩
    obtain ⟨z, hzX, hzU, hzV⟩ := hX_conn.isPreconnected U V hUo hVo hcov hne1 hne2
    exact Set.disjoint_left.mp hdisj ⟨hzX, hzU⟩ ⟨hzX, hzV⟩
  exact hasAxisDir_eq_pm (hX_sub hb₂) hb2_dir hv₂

/-! ## Section 2: Path-Components and Two-Sided Cut-Point Decomposition of `OpenAxisB S` -/

/-- Path-component of `b₀` inside `OpenAxisB S`. -/
def AxisComp (S : SmoothVacuumBlackHoleExterior) (b₀ : BAll S) : Set (BAll S) :=
  {b ∈ OpenAxisB S | JoinedIn (OpenAxisB S) b₀ b}

theorem axisComp_subset_OpenAxisB (S : SmoothVacuumBlackHoleExterior) (b₀ : BAll S) :
    AxisComp S b₀ ⊆ OpenAxisB S := fun _ h => h.1

theorem mem_axisComp_self {S : SmoothVacuumBlackHoleExterior} {b₀ : BAll S}
    (hb₀ : b₀ ∈ OpenAxisB S) : b₀ ∈ AxisComp S b₀ :=
  ⟨hb₀, JoinedIn.refl hb₀⟩

theorem axisComp_eq_of_mem {S : SmoothVacuumBlackHoleExterior} {b₀ b₁ : BAll S}
    (hb₁ : b₁ ∈ AxisComp S b₀) : AxisComp S b₁ = AxisComp S b₀ := by
  ext x; constructor
  · intro hx; exact ⟨hx.1, hb₁.2.trans hx.2⟩
  · intro hx; exact ⟨hx.1, hb₁.2.symm.trans hx.2⟩

theorem isPathConnected_axisComp {S : SmoothVacuumBlackHoleExterior} {b₀ : BAll S}
    (hb₀ : b₀ ∈ OpenAxisB S) : IsPathConnected (AxisComp S b₀) := by
  refine ⟨b₀, mem_axisComp_self hb₀, fun x hx => ?_⟩
  rcases hx.2 with ⟨γ, hγ⟩
  refine ⟨γ, fun t => ⟨hγ t, ?_⟩⟩
  refine ⟨{
    toFun := fun s => γ ⟨(s : ℝ) * (t : ℝ), ⟨mul_nonneg s.2.1 t.2.1, by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩
    continuous_toFun := γ.continuous.comp
      ((continuous_subtype_val.mul continuous_const).subtype_mk _)
    source' := by simp [γ.source]
    target' := by simp }, fun s => hγ _⟩

theorem OpenAxisSliceChart.axisCurve_joinedIn {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} {v : ℤ × ℤ} (C : OpenAxisSliceChart S q₀ v)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Ioo (-C.δ) C.δ) (hz₂ : z₂ ∈ Set.Ioo (-C.δ) C.δ) :
    JoinedIn (C.axisCurve '' Set.Icc (min z₁ z₂) (max z₁ z₂)) (C.axisCurve z₁) (C.axisCurve z₂) := by
  let g : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * z₁ + (t : ℝ) * z₂
  have hg_mem : ∀ t : unitInterval, g t ∈ Set.Icc (min z₁ z₂) (max z₁ z₂) := fun t => by
    dsimp only [g]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    constructor
    · calc min z₁ z₂ = (1 - (t : ℝ)) * min z₁ z₂ + (t : ℝ) * min z₁ z₂ := by ring
        _ ≤ (1 - (t : ℝ)) * z₁ + (t : ℝ) * z₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht1)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)
    · calc (1 - (t : ℝ)) * z₁ + (t : ℝ) * z₂
          ≤ (1 - (t : ℝ)) * max z₁ z₂ + (t : ℝ) * max z₁ z₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = max z₁ z₂ := by ring
  have hg_oo : ∀ t : unitInterval, g t ∈ Set.Ioo (-C.δ) C.δ := fun t => by
    have h := hg_mem t
    exact ⟨lt_of_lt_of_le (lt_min hz₁.1 hz₂.1) h.1, lt_of_le_of_lt h.2 (max_lt hz₁.2 hz₂.2)⟩
  refine ⟨{
    toFun := fun t => C.axisCurve (g t)
    continuous_toFun := C.axisCurve_continuousOn.comp_continuous
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) hg_oo
    source' := by simp [g]
    target' := by simp [g] }, fun t => ⟨g t, hg_mem t, rfl⟩⟩

theorem isOpen_in_OpenAxisB_of_pathComp {S : SmoothVacuumBlackHoleExterior} {W : Set (BAll S)}
    (hW_sub : W ⊆ OpenAxisB S) (hW_open : ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = W)
    (x₀ : BAll S) :
    ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = {x ∈ W | JoinedIn W x₀ x} := by
  obtain ⟨UW, hUWo, hUW⟩ := hW_open
  let P : Set (BAll S) := {x ∈ W | JoinedIn W x₀ x}
  have hpt : ∀ x ∈ P, ∃ U : Set (BAll S), IsOpen U ∧ x ∈ U ∧ U ∩ OpenAxisB S ⊆ P := by
    intro x hx
    obtain ⟨q₀, v, C, hC0⟩ := exists_openAxisSliceChart_at S (hW_sub hx.1)
    have hpre : C.axisCurve ⁻¹' UW ∈ 𝓝 (0 : ℝ) := by
      have hc0 : ContinuousAt C.axisCurve 0 :=
        C.axisCurve_continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩)
      exact hc0.preimage_mem_nhds (hUWo.mem_nhds (by rw [hC0]; exact (hUW.symm ▸ hx.1).1))
    obtain ⟨r', hr'_pos, hr'⟩ := Metric.mem_nhds_iff.mp hpre
    let r : ℝ := min (r' / 2) (C.δ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr'_pos) (half_pos C.δ_pos)
    have hr_lt : r < C.δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self C.δ_pos)
    obtain ⟨U, hUo, _, hUax⟩ := C.exists_open_inter_axisCurve (a := -r) (b := r) (by linarith) hr_lt.le
    refine ⟨U, hUo, (mem_of_eq_set hUax.symm ⟨0, ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩, hC0⟩).1, fun y hy => ?_⟩
    rw [hUax] at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hsub_W : C.axisCurve '' Set.Icc (min 0 z) (max 0 z) ⊆ W := by
      rintro _ ⟨w, hw, rfl⟩
      have hw_r : w ∈ Set.Ioo (-r) r :=
        ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr hr_pos) hz.1) hw.1,
         lt_of_le_of_lt hw.2 (max_lt hr_pos hz.2)⟩
      have hw_r' : w ∈ Metric.ball (0 : ℝ) r' := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le (abs_lt.mpr hw_r) (le_trans (min_le_left _ _) (half_le_self hr'_pos.le))
      have hw_δ : |w| < C.δ := lt_trans (abs_lt.mpr hw_r) hr_lt
      rw [← hUW]
      exact ⟨hr' hw_r', C.axisCurve_mem_OpenAxisB hw_δ⟩
    have hj : JoinedIn W x (C.axisCurve z) := by
      rw [← hC0]
      exact (C.axisCurve_joinedIn ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩
        ⟨by linarith [hz.1], by linarith [hz.2]⟩).mono hsub_W
    exact ⟨hsub_W ⟨z, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩, hx.2.trans hj⟩
  choose U hUo hxU hUsub using hpt
  refine ⟨⋃ x, ⋃ hx : x ∈ P, U x hx, isOpen_iUnion fun x => isOpen_iUnion fun hx => hUo x hx, ?_⟩
  ext y; constructor
  · rintro ⟨hyU, hyO⟩
    rcases Set.mem_iUnion₂.mp hyU with ⟨x, hx, hyUx⟩
    exact hUsub x hx ⟨hyUx, hyO⟩
  · intro hyP
    exact ⟨Set.mem_iUnion₂.mpr ⟨y, hyP, hxU y hyP⟩, hW_sub hyP.1⟩

theorem isOpen_in_OpenAxisB_axisComp {S : SmoothVacuumBlackHoleExterior} (b₀ : BAll S) :
    ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = AxisComp S b₀ :=
  isOpen_in_OpenAxisB_of_pathComp (Set.Subset.refl _) ⟨Set.univ, isOpen_univ, Set.univ_inter _⟩ b₀

/-- **Two-Sided Cut-Point Decomposition (`cut_axisComp_chart`):**
Removing `y = C.axisCurve 0` splits `X = AxisComp S y` into exactly two disjoint open
path-components `SideL` and `SideR` containing `C.axisCurve (-C.δ/2)` and `C.axisCurve (C.δ/2)`. -/
theorem cut_axisComp_chart {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {v : ℤ × ℤ}
    (C : OpenAxisSliceChart S q₀ v) :
    let y := C.axisCurve 0
    let X := AxisComp S y
    let yL := C.axisCurve (-C.δ / 2)
    let yR := C.axisCurve (C.δ / 2)
    let SideL := {x ∈ X \ {y} | JoinedIn (X \ {y}) yL x}
    let SideR := {x ∈ X \ {y} | JoinedIn (X \ {y}) yR x}
    yL ∈ SideL ∧ yR ∈ SideR ∧
    IsPathConnected SideL ∧ IsPathConnected SideR ∧
    IsPathConnected (SideL ∪ {y}) ∧ IsPathConnected (SideR ∪ {y}) ∧
    Disjoint SideL SideR ∧
    SideL ∪ SideR = X \ {y} ∧
    (∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = SideL) ∧
    (∃ V : Set (BAll S), IsOpen V ∧ V ∩ OpenAxisB S = SideR) := by
  intro y X yL yR SideL SideR
  have hy_ax : y ∈ OpenAxisB S := C.axisCurve_mem_OpenAxisB (by simp [C.δ_pos])
  have hL_oo : -C.δ / 2 ∈ Set.Ioo (-C.δ) C.δ := ⟨by linarith [C.δ_pos], by linarith [C.δ_pos]⟩
  have hR_oo : C.δ / 2 ∈ Set.Ioo (-C.δ) C.δ := ⟨by linarith [C.δ_pos], by linarith [C.δ_pos]⟩
  have h0_oo : (0 : ℝ) ∈ Set.Ioo (-C.δ) C.δ := ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩
  have hseg_sub_X : ∀ z ∈ Set.Ioo (-C.δ) C.δ,
      C.axisCurve '' Set.Icc (min 0 z) (max 0 z) ⊆ X := by
    rintro z hz _ ⟨w, hw, rfl⟩
    have hw_oo : w ∈ Set.Ioo (-C.δ) C.δ :=
      ⟨lt_of_lt_of_le (lt_min h0_oo.1 hz.1) hw.1, lt_of_le_of_lt hw.2 (max_lt h0_oo.2 hz.2)⟩
    refine ⟨C.axisCurve_mem_OpenAxisB (abs_lt.mpr hw_oo), ?_⟩
    exact (C.axisCurve_joinedIn h0_oo hw_oo).mono fun _ ⟨u, hu, hu_eq⟩ =>
      hu_eq ▸ C.axisCurve_mem_OpenAxisB (abs_lt.mpr
        ⟨lt_of_lt_of_le (lt_min h0_oo.1 hw_oo.1) hu.1, lt_of_le_of_lt hu.2 (max_lt h0_oo.2 hw_oo.2)⟩)
  have hyL_X : yL ∈ X \ {y} := ⟨hseg_sub_X (-C.δ / 2) hL_oo ⟨-C.δ / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩,
    fun heq => by linarith [C.axisCurve_injOn hL_oo h0_oo heq, C.δ_pos]⟩
  have hyR_X : yR ∈ X \ {y} := ⟨hseg_sub_X (C.δ / 2) hR_oo ⟨C.δ / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩,
    fun heq => by linarith [C.axisCurve_injOn hR_oo h0_oo heq, C.δ_pos]⟩
  have hyL_in : yL ∈ SideL := ⟨hyL_X, JoinedIn.refl hyL_X⟩
  have hyR_in : yR ∈ SideR := ⟨hyR_X, JoinedIn.refl hyR_X⟩
  -- Openness of `X \ {y}`, `SideL`, `SideR` in `OpenAxisB S`
  have hXy_open : ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = X \ {y} := by
    obtain ⟨UX, hUXo, hUX⟩ := isOpen_in_OpenAxisB_axisComp y
    refine ⟨UX \ {y}, hUXo.sdiff isClosed_singleton, ?_⟩
    rw [← Set.inter_sdiff_right_comm, hUX]
  have hSL_open : ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = SideL :=
    isOpen_in_OpenAxisB_of_pathComp (fun _ h => h.1.1) hXy_open yL
  have hSR_open : ∃ V : Set (BAll S), IsOpen V ∧ V ∩ OpenAxisB S = SideR :=
    isOpen_in_OpenAxisB_of_pathComp (fun _ h => h.1.1) hXy_open yR
  -- Path-connectedness of `SideL` and `SideR`
  have hSL_pc : IsPathConnected SideL := by
    refine ⟨yL, hyL_in, fun x hx => ?_⟩
    rcases hx.2 with ⟨γ, hγ⟩
    refine ⟨γ, fun t => ⟨hγ t, ?_⟩⟩
    exact ⟨{
      toFun := fun s => γ ⟨(s : ℝ) * (t : ℝ), ⟨mul_nonneg s.2.1 t.2.1, by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩
      continuous_toFun := γ.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
      source' := by simp [γ.source]
      target' := by simp }, fun s => hγ _⟩
  have hSR_pc : IsPathConnected SideR := by
    refine ⟨yR, hyR_in, fun x hx => ?_⟩
    rcases hx.2 with ⟨γ, hγ⟩
    refine ⟨γ, fun t => ⟨hγ t, ?_⟩⟩
    exact ⟨{
      toFun := fun s => γ ⟨(s : ℝ) * (t : ℝ), ⟨mul_nonneg s.2.1 t.2.1, by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩
      continuous_toFun := γ.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
      source' := by simp [γ.source]
      target' := by simp }, fun s => hγ _⟩
  -- Left and right open half-intervals lie inside `SideL` and `SideR`
  have hleft_sub : ∀ z ∈ Set.Ioo (-C.δ) 0, C.axisCurve z ∈ SideL := fun z hz => by
    have hz_oo : z ∈ Set.Ioo (-C.δ) C.δ := ⟨hz.1, lt_trans hz.2 C.δ_pos⟩
    have hj : JoinedIn (X \ {y}) yL (C.axisCurve z) :=
      (C.axisCurve_joinedIn hL_oo hz_oo).mono fun _ ⟨w, hw, hw_eq⟩ => by
        have hw_neg : w < 0 := lt_of_le_of_lt hw.2 (max_lt (by linarith [C.δ_pos]) hz.2)
        have hw_oo : w ∈ Set.Ioo (-C.δ) C.δ :=
          ⟨lt_of_lt_of_le (lt_min hL_oo.1 hz_oo.1) hw.1, lt_trans hw_neg C.δ_pos⟩
        rw [← hw_eq]
        refine ⟨hseg_sub_X w hw_oo ⟨w, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩, fun heq => ?_⟩
        linarith [C.axisCurve_injOn hw_oo h0_oo heq]
    exact ⟨hj.target_mem, hj⟩
  have hright_sub : ∀ z ∈ Set.Ioo 0 C.δ, C.axisCurve z ∈ SideR := fun z hz => by
    have hz_oo : z ∈ Set.Ioo (-C.δ) C.δ := ⟨lt_trans (neg_lt_zero.mpr C.δ_pos) hz.1, hz.2⟩
    have hj : JoinedIn (X \ {y}) yR (C.axisCurve z) :=
      (C.axisCurve_joinedIn hR_oo hz_oo).mono fun _ ⟨w, hw, hw_eq⟩ => by
        have hw_pos : 0 < w := lt_of_lt_of_le (lt_min (by linarith [C.δ_pos]) hz.1) hw.1
        have hw_oo : w ∈ Set.Ioo (-C.δ) C.δ :=
          ⟨lt_trans (neg_lt_zero.mpr C.δ_pos) hw_pos, lt_of_le_of_lt hw.2 (max_lt hR_oo.2 hz_oo.2)⟩
        rw [← hw_eq]
        refine ⟨hseg_sub_X w hw_oo ⟨w, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩, fun heq => ?_⟩
        linarith [C.axisCurve_injOn hw_oo h0_oo heq]
    exact ⟨hj.target_mem, hj⟩
  -- `SideL ∪ {y}` and `SideR ∪ {y}` are path-connected
  have hSLy_pc : IsPathConnected (SideL ∪ {y}) := by
    have hjL0 : JoinedIn (SideL ∪ {y}) yL y :=
      (C.axisCurve_joinedIn hL_oo h0_oo).mono fun _ ⟨w, hw, hw_eq⟩ => by
        rw [← hw_eq]
        have hw_le : w ≤ 0 := by simpa [max_eq_right (by linarith [C.δ_pos] : -C.δ / 2 ≤ 0)] using hw.2
        have hw_ge : -C.δ / 2 ≤ w := by simpa [min_eq_left (by linarith [C.δ_pos] : -C.δ / 2 ≤ 0)] using hw.1
        rcases eq_or_lt_of_le hw_le with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl (hleft_sub w ⟨by linarith [C.δ_pos], hlt⟩)
    refine ⟨y, Or.inr rfl, fun x hx => ?_⟩
    rcases hx with hxL | rfl
    · exact hjL0.symm.trans ((hSL_pc.joinedIn yL hyL_in x hxL).mono Set.subset_union_left)
    · exact JoinedIn.refl (Or.inr rfl)
  have hSRy_pc : IsPathConnected (SideR ∪ {y}) := by
    have hjR0 : JoinedIn (SideR ∪ {y}) yR y :=
      (C.axisCurve_joinedIn hR_oo h0_oo).mono fun _ ⟨w, hw, hw_eq⟩ => by
        rw [← hw_eq]
        have hw_ge : 0 ≤ w := by simpa [min_eq_right (by linarith [C.δ_pos] : (0 : ℝ) ≤ C.δ / 2)] using hw.1
        have hw_le : w ≤ C.δ / 2 := by simpa [max_eq_left (by linarith [C.δ_pos] : (0 : ℝ) ≤ C.δ / 2)] using hw.2
        rcases eq_or_lt_of_le hw_ge with rfl | hgt
        · exact Or.inr rfl
        · exact Or.inl (hright_sub w ⟨hgt, by linarith [C.δ_pos]⟩)
    refine ⟨y, Or.inr rfl, fun x hx => ?_⟩
    rcases hx with hxR | rfl
    · exact hjR0.symm.trans ((hSR_pc.joinedIn yR hyR_in x hxR).mono Set.subset_union_left)
    · exact JoinedIn.refl (Or.inr rfl)
  -- Disjointness via `no_boundary_path_connecting_sides`
  have hdisj : Disjoint SideL SideR := by
    rw [Set.disjoint_left]; intro x hxL hxR
    obtain ⟨γ, hγ⟩ := hxL.2.trans hxR.2.symm
    exact no_boundary_path_connecting_sides C (z₁ := -C.δ / 2) (z₂ := C.δ / 2)
      (by linarith [C.δ_pos]) (by linarith [C.δ_pos]) (by linarith [C.δ_pos]) (by linarith [C.δ_pos])
      γ γ.continuous
      (fun t => OpenAxisB_subset_BAllBdySet S (hγ t).1.1)
      (fun t => by rw [← C.axisCurve_zero]; exact (hγ t).2)
      γ.source γ.target
  -- Exhaustion `SideL ∪ SideR = X \ {y}` via first hitting time of `y`
  have hunion : SideL ∪ SideR = X \ {y} := by
    apply Set.Subset.antisymm (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))
    intro x ⟨hxX, hxy⟩
    obtain ⟨γ, hγ⟩ := (isPathConnected_axisComp hy_ax).joinedIn x hxX y (mem_axisComp_self hy_ax)
    let T_hit : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, γ ⟨t, ht⟩ = y}
    have hT_ne : T_hit.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, γ.target⟩
    have hT_bdd : BddBelow T_hit := ⟨0, fun _ h => h.1.1⟩
    let t₀ : ℝ := sInf T_hit
    have ht0_ge : 0 ≤ t₀ := le_csInf hT_ne fun _ h => h.1.1
    have ht0_le : t₀ ≤ 1 := csInf_le hT_bdd ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, γ.target⟩
    have ht0_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0_ge, ht0_le⟩
    have hT_cl : IsClosed T_hit := by
      have heq : T_hit = Subtype.val '' {t : unitInterval | γ t = y} := by
        ext t; constructor
        · rintro ⟨ht, _, hγt⟩; exact ⟨⟨t, ht⟩, hγt, rfl⟩
        · rintro ⟨⟨t, ht⟩, hγt, rfl⟩; exact ⟨ht, ht, hγt⟩
      rw [heq]
      exact (isCompact_univ.of_isClosed_subset (isClosed_eq γ.continuous continuous_const)
        (Set.subset_univ _)).image continuous_subtype_val |>.isClosed
    have hγ_t0 : γ ⟨t₀, ht0_mem⟩ = y := by
      have hmem : t₀ ∈ T_hit := hT_cl.csInf_mem hT_ne hT_bdd
      rcases hmem with ⟨_, _, h⟩; exact h
    have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht0_ge fun h0 => by
      have h0' : (⟨t₀, ht0_mem⟩ : unitInterval) = 0 := Subtype.ext h0.symm
      rw [h0', γ.source] at hγ_t0; exact hxy hγ_t0
    have hmiss_lt : ∀ t : unitInterval, (t : ℝ) < t₀ → γ t ≠ y := fun t ht hty => by
      have hle : t₀ ≤ (t : ℝ) := csInf_le hT_bdd ⟨t.2, t.2, hty⟩
      linarith
    obtain ⟨U_C, hUCo, _, hUC_ax⟩ := C.exists_open_inter_axisCurve (a := -C.δ) (b := C.δ) le_rfl le_rfl
    have hpre : γ ⁻¹' U_C ∈ 𝓝 (⟨t₀, ht0_mem⟩ : unitInterval) :=
      γ.continuous.continuousAt.preimage_mem_nhds
        (hUCo.mem_nhds (by rw [hγ_t0]; exact (mem_of_eq_set hUC_ax.symm ⟨0, h0_oo, rfl⟩).1))
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hpre
    let t₁ : ℝ := max (t₀ / 2) (t₀ - η / 2)
    have ht1_lt : t₁ < t₀ := max_lt (half_lt_self ht0_pos) (by linarith)
    have ht1_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht0_pos) (le_max_left _ _)
    have ht1_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht1_pos.le, le_trans ht1_lt.le ht0_le⟩
    have ht1_ball : (⟨t₁, ht1_mem⟩ : unitInterval) ∈ Metric.ball (⟨t₀, ht0_mem⟩ : unitInterval) η := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht1_lt)]
      linarith [le_max_right (t₀ / 2) (t₀ - η / 2)]
    have hγt1_UC : γ ⟨t₁, ht1_mem⟩ ∈ U_C ∩ OpenAxisB S :=
      ⟨hη ht1_ball, (hγ ⟨t₁, ht1_mem⟩).1⟩
    rw [hUC_ax] at hγt1_UC
    rcases hγt1_UC with ⟨z, hz, hγt1_eq⟩
    have hz_ne : z ≠ 0 := fun h0 => by
      subst h0; exact hmiss_lt ⟨t₁, ht1_mem⟩ ht1_lt hγt1_eq.symm
    have hj_x_t1 : JoinedIn (X \ {y}) x (γ ⟨t₁, ht1_mem⟩) := by
      refine ⟨{
        toFun := fun s => γ ⟨(s : ℝ) * t₁, ⟨mul_nonneg s.2.1 ht1_pos.le,
          by nlinarith [s.2.1, s.2.2, ht1_pos, ht1_mem.2]⟩⟩
        continuous_toFun := γ.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
        source' := by simp [γ.source]
        target' := by simp }, fun s => ?_⟩
      refine ⟨hγ _, hmiss_lt _ ?_⟩
      calc (s : ℝ) * t₁ ≤ 1 * t₁ := mul_le_mul_of_nonneg_right s.2.2 ht1_pos.le
        _ = t₁ := one_mul t₁
        _ < t₀ := ht1_lt
    rw [← hγt1_eq] at hj_x_t1
    rcases lt_or_gt_of_ne hz_ne with hneg | hpos
    · exact Or.inl ⟨⟨hxX, hxy⟩, (hleft_sub z ⟨hz.1, hneg⟩).2.trans hj_x_t1.symm⟩
    · exact Or.inr ⟨⟨hxX, hxy⟩, (hright_sub z ⟨hpos, hz.2⟩).2.trans hj_x_t1.symm⟩
  exact ⟨hyL_in, hyR_in, hSL_pc, hSR_pc, hSLy_pc, hSRy_pc, hdisj, hunion, hSL_open, hSR_open⟩

/-- Abstract two-sided cut-point decomposition at any `y ∈ OpenAxisB S`. -/
theorem exists_cut_axisComp {S : SmoothVacuumBlackHoleExterior} {y : BAll S}
    (hy : y ∈ OpenAxisB S) :
    ∃ SideL SideR : Set (BAll S),
      SideL.Nonempty ∧ SideR.Nonempty ∧
      IsPathConnected SideL ∧ IsPathConnected SideR ∧
      IsPathConnected (SideL ∪ {y}) ∧ IsPathConnected (SideR ∪ {y}) ∧
      Disjoint SideL SideR ∧
      SideL ∪ SideR = AxisComp S y \ {y} ∧
      (∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = SideL) ∧
      (∃ V : Set (BAll S), IsOpen V ∧ V ∩ OpenAxisB S = SideR) := by
  obtain ⟨q₀, v, C, hC0⟩ := exists_openAxisSliceChart_at S hy
  obtain ⟨hL, hR, hLpc, hRpc, hLypc, hRypc, hdisj, hunion, hLo, hRo⟩ := cut_axisComp_chart C
  rw [hC0] at hL hR hLpc hRpc hLypc hRypc hdisj hunion hLo hRo
  exact ⟨_, _, ⟨_, hL⟩, ⟨_, hR⟩, hLpc, hRpc, hLypc, hRypc, hdisj, hunion, hLo, hRo⟩

/-- A connected subset of `AxisComp S y \ {y}` meeting `SideL` lies entirely in `SideL`. -/
theorem connected_subset_side_of_inter {S : SmoothVacuumBlackHoleExterior} {y : BAll S}
    {SideL SideR K : Set (BAll S)}
    (hdisj : Disjoint SideL SideR) (hunion : SideL ∪ SideR = AxisComp S y \ {y})
    (hLo : ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = SideL)
    (hRo : ∃ V : Set (BAll S), IsOpen V ∧ V ∩ OpenAxisB S = SideR)
    (hK_sub : K ⊆ AxisComp S y \ {y}) (hK_conn : IsConnected K)
    (hinter : (K ∩ SideL).Nonempty) : K ⊆ SideL := by
  obtain ⟨U, hUo, hU⟩ := hLo
  obtain ⟨V, hVo, hV⟩ := hRo
  intro x hx
  have hmem : x ∈ SideL ∪ SideR := hunion.symm ▸ hK_sub hx
  rcases hmem with hxL | hxR
  · exact hxL
  · exfalso
    have hcov : K ⊆ U ∪ V := fun z hz => by
      rcases (hunion.symm ▸ hK_sub hz : z ∈ SideL ∪ SideR) with hzL | hzR
      · exact Or.inl (hU.symm ▸ hzL).1
      · exact Or.inr (hV.symm ▸ hzR).1
    obtain ⟨w, hwK, hwL⟩ := hinter
    have hne1 : (K ∩ U).Nonempty := ⟨w, hwK, (hU.symm ▸ hwL).1⟩
    have hne2 : (K ∩ V).Nonempty := ⟨x, hx, (hV.symm ▸ hxR).1⟩
    obtain ⟨z, hzK, hzU, hzV⟩ := hK_conn.isPreconnected U V hUo hVo hcov hne1 hne2
    exact Set.disjoint_left.mp hdisj (mem_of_eq_set hU ⟨hzU, (hK_sub hzK).1.1⟩)
      (mem_of_eq_set hV ⟨hzV, (hK_sub hzK).1.1⟩)

/-! ## Section 3: Abstract Stub System, Exact 2-Stub Matching & Acyclicity -/

/-- Finite index type for the boundary stubs of `OpenAxisB S`: the two horizon poles,
the two asymptotic axes `(0, 1)` and `(1, 0)`, and the two sides `(false = left, true = right)`
of each axis-axis corner in `F_cor`. -/
inductive StubIdx {S : SmoothVacuumBlackHoleExterior} (F_cor : Finset S.M) : Type
  | horLeft
  | horRight
  | end01
  | end10
  | corner (c : {p : S.M // p ∈ F_cor}) (isRight : Bool)
  deriving DecidableEq

instance instFintypeStubIdx {S : SmoothVacuumBlackHoleExterior} (F_cor : Finset S.M) :
    Fintype (StubIdx F_cor) :=
  Fintype.ofEquiv
    (Fin 4 ⊕ ({p : S.M // p ∈ F_cor} × Bool))
    { toFun := fun x => match x with
        | .inl 0 => .horLeft
        | .inl 1 => .horRight
        | .inl 2 => .end01
        | .inl 3 => .end10
        | .inr (c, b) => .corner c b
      invFun := fun s => match s with
        | .horLeft => .inl 0
        | .horRight => .inl 1
        | .end01 => .inl 2
        | .end10 => .inl 3
        | .corner c b => .inr (c, b)
      left_inv := fun x => by
        rcases x with i | ⟨c, b⟩
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Junction involution on stubs: swaps `horLeft ↔ horRight` and `corner c false ↔ corner c true`,
fixing ONLY `end01` and `end10`. -/
def stubFlip {S : SmoothVacuumBlackHoleExterior} {F_cor : Finset S.M} :
    StubIdx F_cor → StubIdx F_cor
  | .horLeft => .horRight
  | .horRight => .horLeft
  | .end01 => .end01
  | .end10 => .end10
  | .corner c b => .corner c (!b)

theorem stubFlip_invol {S : SmoothVacuumBlackHoleExterior} {F_cor : Finset S.M}
    (s : StubIdx F_cor) : stubFlip (stubFlip s) = s := by
  cases s with
  | horLeft | horRight | end01 | end10 => rfl
  | corner c b => simp [stubFlip]

theorem stubFlip_eq_self_iff {S : SmoothVacuumBlackHoleExterior} {F_cor : Finset S.M}
    (s : StubIdx F_cor) : stubFlip s = s ↔ s = .end01 ∨ s = .end10 := by
  cases s with
  | horLeft => simp [stubFlip]
  | horRight => simp [stubFlip]
  | end01 => simp [stubFlip]
  | end10 => simp [stubFlip]
  | corner c b => cases b <;> simp [stubFlip]

/-- Abstract package of pairwise disjoint open collar rays for all stubs in `StubIdx F_cor`
leaving a compact core `K_core ⊆ OpenAxisB S`. -/
structure StubSystem (S : SmoothVacuumBlackHoleExterior) (F_cor : Finset S.M) where
  dir : StubIdx F_cor → ℤ × ℤ
  dir_prim : ∀ s, PrimitiveLatticeVec (dir s)
  φ : StubIdx F_cor → ℝ → BAll S
  φ_cont : ∀ s, ContinuousOn (φ s) (Set.Ioo 0 1)
  φ_inj : ∀ s, Set.InjOn (φ s) (Set.Ioo 0 1)
  φ_mem : ∀ s, ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ s t ∈ OpenAxisB S
  φ_dir : ∀ s, ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasAxisDir S (φ s t) (dir s)
  rays_disjoint : Pairwise fun s₁ s₂ =>
    Disjoint (φ s₁ '' Set.Ioo 0 1) (φ s₂ '' Set.Ioo 0 1)
  openInner_open : ∀ s, ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = φ s '' Set.Ioo 0 (1 / 2)
  inner_closed : ∀ s, ∃ F : Set (BAll S), IsClosed F ∧ F ∩ OpenAxisB S = φ s '' Set.Ioc 0 (1 / 2)
  core_compact : IsCompact (OpenAxisB S \ ⋃ s, φ s '' Set.Ioo 0 (1 / 2))
  flip_join : ∀ s, s ≠ .end01 → s ≠ .end10 →
    JoinedIn (BAllBdySet S \ Set.range fun s' : StubIdx F_cor => φ s' (1 / 2))
      (φ s (1 / 4)) (φ (stubFlip s) (1 / 4))

namespace StubSystem

variable {S : SmoothVacuumBlackHoleExterior} {F_cor : Finset S.M} (st : StubSystem S F_cor)

def openInner (s : StubIdx F_cor) : Set (BAll S) := st.φ s '' Set.Ioo 0 (1 / 2)
def inner (s : StubIdx F_cor) : Set (BAll S) := st.φ s '' Set.Ioc 0 (1 / 2)
def mid (s : StubIdx F_cor) : BAll S := st.φ s (1 / 4)
def tip (s : StubIdx F_cor) : BAll S := st.φ s (1 / 2)
def core : Set (BAll S) := OpenAxisB S \ ⋃ s, st.openInner s

theorem mid_mem_openInner (s : StubIdx F_cor) : st.mid s ∈ st.openInner s :=
  ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩

theorem openInner_subset_OpenAxisB (s : StubIdx F_cor) : st.openInner s ⊆ OpenAxisB S := by
  rintro _ ⟨t, ht, rfl⟩; exact st.φ_mem s t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩

theorem tip_mem_OpenAxisB (s : StubIdx F_cor) : st.tip s ∈ OpenAxisB S :=
  st.φ_mem s (1 / 2) ⟨by norm_num, by norm_num⟩

theorem tip_not_mem_openInner (s₁ s₂ : StubIdx F_cor) : st.tip s₁ ∉ st.openInner s₂ := by
  rintro ⟨t, ht, heq⟩
  by_cases h : s₁ = s₂
  · subst h
    have h1 := st.φ_inj s₁ ⟨ht.1, lt_trans ht.2 (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ heq
    linarith [ht.2]
  · exact Set.disjoint_left.mp (st.rays_disjoint h)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      ⟨t, ⟨ht.1, lt_trans ht.2 (by norm_num)⟩, heq⟩

theorem isConnected_openInner (s : StubIdx F_cor) : IsConnected (st.openInner s) :=
  (isConnected_Ioo (by norm_num : (0 : ℝ) < 1 / 2)).image (st.φ s)
    ((st.φ_cont s).mono fun _ ht => ⟨ht.1, lt_trans ht.2 (by norm_num)⟩)

theorem isConnected_inner (s : StubIdx F_cor) : IsConnected (st.inner s) :=
  (isConnected_Ioc (by norm_num : (0 : ℝ) < 1 / 2)).image (st.φ s)
    ((st.φ_cont s).mono fun _ ht => ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩)

theorem openInner_subset_axisComp_tip (s : StubIdx F_cor) :
    st.openInner s ⊆ AxisComp S (st.tip s) := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨st.φ_mem s t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩, ?_⟩
  let g : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * (1 / 2) + (u : ℝ) * t
  have hg : ∀ u : unitInterval, g u ∈ Set.Ioo (0 : ℝ) 1 := fun u => by
    dsimp only [g]
    have hu0 : 0 ≤ (u : ℝ) := u.2.1; have hu1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.2.2
    have ht1 : 0 < t := ht.1; have ht2 : t < 1 / 2 := ht.2
    constructor
    · nlinarith
    · nlinarith
  refine ⟨{
    toFun := fun u => st.φ s (g u)
    continuous_toFun := (st.φ_cont s).comp_continuous
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) hg
    source' := by simp [g, tip]
    target' := by simp [g] }, fun u => st.φ_mem s (g u) (hg u)⟩

theorem mid_mem_axisComp_tip (s : StubIdx F_cor) : st.mid s ∈ AxisComp S (st.tip s) :=
  st.openInner_subset_axisComp_tip s (st.mid_mem_openInner s)

/-- `openInner s` IS one of the two sides of `AxisComp S (tip s) \ {tip s}`. -/
theorem openInner_eq_side_of_tip (s : StubIdx F_cor)
    {SideL SideR : Set (BAll S)}
    (_hLne : SideL.Nonempty) (_hRne : SideR.Nonempty)
    (hLpc : IsPathConnected SideL) (hRpc : IsPathConnected SideR)
    (hdisj : Disjoint SideL SideR)
    (hunion : SideL ∪ SideR = AxisComp S (st.tip s) \ {st.tip s})
    (hLo : ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = SideL)
    (hRo : ∃ V : Set (BAll S), IsOpen V ∧ V ∩ OpenAxisB S = SideR) :
    st.openInner s = SideL ∨ st.openInner s = SideR := by
  have hsub : st.openInner s ⊆ AxisComp S (st.tip s) \ {st.tip s} := fun x hx =>
    ⟨st.openInner_subset_axisComp_tip s hx, fun h => st.tip_not_mem_openInner s s (h ▸ hx)⟩
  obtain ⟨U_in, hUin_o, hUin⟩ := st.openInner_open s
  obtain ⟨F_in, hFin_c, hFin⟩ := st.inner_closed s
  have hclopen : ∀ A : Set (BAll S), IsConnected A → A ⊆ AxisComp S (st.tip s) \ {st.tip s} →
      (A ∩ st.openInner s).Nonempty → A ⊆ st.openInner s := by
    intro A hA_conn hA_sub hinter
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨x, hxA, hx_not⟩
    have hx_notF : x ∉ F_in := fun hxF => by
      have hmem : x ∈ st.inner s := mem_of_eq_set hFin ⟨hxF, (hA_sub hxA).1.1⟩
      rcases hmem with ⟨t, ht, htx⟩
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact (hA_sub hxA).2 htx.symm
      · exact hx_not ⟨t, ⟨ht.1, hlt⟩, htx⟩
    have hcov : A ⊆ U_in ∪ F_inᶜ := fun z hz => by
      by_cases hzF : z ∈ F_in
      · left
        have hmem : z ∈ st.inner s := mem_of_eq_set hFin ⟨hzF, (hA_sub hz).1.1⟩
        rcases hmem with ⟨t, ht, htz⟩
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact absurd htz.symm (hA_sub hz).2
        · exact (mem_of_eq_set hUin.symm ⟨t, ⟨ht.1, hlt⟩, htz⟩).1
      · exact Or.inr hzF
    obtain ⟨w, hwA, hwin⟩ := hinter
    obtain ⟨z, hzA, hzU, hzFc⟩ := hA_conn.isPreconnected U_in F_inᶜ hUin_o hFin_c.isOpen_compl hcov
      ⟨w, hwA, (mem_of_eq_set hUin.symm hwin).1⟩ ⟨x, hxA, hx_notF⟩
    have hzin : z ∈ st.openInner s := mem_of_eq_set hUin ⟨hzU, (hA_sub hzA).1.1⟩
    rcases hzin with ⟨t, ht, rfl⟩
    have hzF : st.φ s t ∈ F_in := (mem_of_eq_set hFin.symm ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩).1
    exact hzFc hzF
  have hmid_mem : st.mid s ∈ SideL ∪ SideR := mem_of_eq_set hunion.symm (hsub (st.mid_mem_openInner s))
  rcases hmid_mem with hL | hR
  · left
    apply Set.Subset.antisymm
    · exact connected_subset_side_of_inter hdisj hunion hLo hRo hsub (st.isConnected_openInner s)
        ⟨st.mid s, st.mid_mem_openInner s, hL⟩
    · exact hclopen SideL hLpc.isConnected (fun x hx => mem_of_eq_set hunion (Or.inl hx))
        ⟨st.mid s, hL, st.mid_mem_openInner s⟩
  · right
    apply Set.Subset.antisymm
    · exact connected_subset_side_of_inter hdisj.symm (by rw [Set.union_comm]; exact hunion)
        hRo hLo hsub (st.isConnected_openInner s) ⟨st.mid s, st.mid_mem_openInner s, hR⟩
    · exact hclopen SideR hRpc.isConnected (fun x hx => mem_of_eq_set hunion (Or.inr hx))
        ⟨st.mid s, hR, st.mid_mem_openInner s⟩

/-- **Both-Sides-Hit-Stub Theorem:**
No cut-point side `A` of any `y ∈ OpenAxisB S` can stay completely inside the compact core
`st.core`; hence every side of every cut point meets `st.openInner s` for some stub `s`. -/
theorem side_hits_stub {y : BAll S} (hy : y ∈ OpenAxisB S)
    {SideL SideR : Set (BAll S)}
    (hLne : SideL.Nonempty) (_hRne : SideR.Nonempty)
    (hLpc : IsPathConnected SideL) (_hRpc : IsPathConnected SideR)
    (hLypc : IsPathConnected (SideL ∪ {y})) (_hRypc : IsPathConnected (SideR ∪ {y}))
    (hdisj : Disjoint SideL SideR)
    (hunion : SideL ∪ SideR = AxisComp S y \ {y})
    (hLo : ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = SideL)
    (hRo : ∃ V : Set (BAll S), IsOpen V ∧ V ∩ OpenAxisB S = SideR) :
    ∃ s : StubIdx F_cor, (SideL ∩ st.openInner s).Nonempty := by
  classical
  -- Cover compact `st.core` by finitely many shrunk `OpenAxisSliceChart` intervals `I_k`
  have hcov_pt : ∀ b ∈ st.core, ∃ (q₀ : S.SliceInt) (v : ℤ × ℤ) (C : OpenAxisSliceChart S q₀ v)
      (U : Set (BAll S)), IsOpen U ∧ b ∈ U ∧
      U ∩ OpenAxisB S = C.axisCurve '' Set.Ioo (-C.δ / 2) (C.δ / 2) := by
    intro b hb
    obtain ⟨q₀, v, C, hC0⟩ := exists_openAxisSliceChart_at S hb.1
    obtain ⟨U, hUo, _, hUax⟩ := C.exists_open_inter_axisCurve (a := -C.δ / 2) (b := C.δ / 2)
      (by linarith [C.δ_pos]) (by linarith [C.δ_pos])
    refine ⟨q₀, v, C, U, hUo, ?_, hUax⟩
    exact (mem_of_eq_set hUax.symm ⟨0, ⟨by linarith [C.δ_pos], by linarith [C.δ_pos]⟩, hC0⟩).1
  choose qF vF CF UF hUFo hbUF hUFax using fun (b : st.core) => hcov_pt b.1 b.2
  obtain ⟨F, hF⟩ := st.core_compact.elim_finite_subcover (fun b : st.core => UF b)
    (fun b => hUFo b) fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hbUF ⟨x, hx⟩⟩
  let I_set : st.core → Set (BAll S) := fun b => (CF b).axisCurve '' Set.Ioo (-(CF b).δ / 2) ((CF b).δ / 2)
  have hcore_cov : st.core ⊆ ⋃ b ∈ F, I_set b := fun x hx => by
    rcases Set.mem_iUnion₂.mp (hF hx) with ⟨b, hbF, hxU⟩
    exact Set.mem_iUnion₂.mpr ⟨b, hbF, mem_of_eq_set (hUFax b) ⟨hxU, hx.1⟩⟩
  -- Strong induction on the number of cover intervals meeting `A`
  suffices hmain : ∀ n : ℕ, ∀ (y : BAll S) (hy : y ∈ OpenAxisB S) (A B : Set (BAll S)),
      A.Nonempty → IsPathConnected A → IsPathConnected (A ∪ {y}) →
      Disjoint A B → A ∪ B = AxisComp S y \ {y} →
      (∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = A) →
      (∃ V : Set (BAll S), IsOpen V ∧ V ∩ OpenAxisB S = B) →
      A ⊆ st.core → (F.filter fun b => (I_set b ∩ A).Nonempty).card ≤ n → False by
    by_contra hnone
    have hsub_core : SideL ⊆ st.core := fun x hx =>
      ⟨(mem_of_eq_set hunion (Or.inl hx)).1.1, fun hu => by
        rcases Set.mem_iUnion.mp hu with ⟨s, hxs⟩
        exact hnone ⟨s, x, hx, hxs⟩⟩
    exact hmain (F.filter fun b => (I_set b ∩ SideL).Nonempty).card y hy SideL SideR
      hLne hLpc hLypc hdisj hunion hLo hRo hsub_core le_rfl
  intro n
  induction n with
  | zero =>
    intro y _ A _ hAne _ _ _ _ _ _ hA_core hcard
    rcases hAne with ⟨a, haA⟩
    rcases Set.mem_iUnion₂.mp (hcore_cov (hA_core haA)) with ⟨b, hbF, hab⟩
    have hmem : b ∈ F.filter fun c => (I_set c ∩ A).Nonempty :=
      Finset.mem_filter.mpr ⟨hbF, a, hab, haA⟩
    have hpos : 0 < (F.filter fun c => (I_set c ∩ A).Nonempty).card :=
      Finset.card_pos.mpr ⟨b, hmem⟩
    omega
  | succ m ih =>
    intro y hy A B hAne hApc _ hdisj hunion hAo hBo hA_core hcard
    rcases hAne with ⟨a, haA⟩
    rcases Set.mem_iUnion₂.mp (hcore_cov (hA_core haA)) with ⟨b, hbF, hab⟩
    let C := CF b
    let r : ℝ := C.δ / 2
    have hr_pos : 0 < r := half_pos C.δ_pos
    have hr_lt : r < C.δ := half_lt_self C.δ_pos
    have hIb_eq : I_set b = C.axisCurve '' Set.Ioo (-r) r := by
      change (CF b).axisCurve '' Set.Ioo (-(CF b).δ / 2) ((CF b).δ / 2) =
        (CF b).axisCurve '' Set.Ioo (-((CF b).δ / 2)) ((CF b).δ / 2)
      rw [neg_div]
    rw [hIb_eq] at hab
    rcases hab with ⟨z₀, hz0_oo, ha_eq⟩
    have hIcc_oo : Set.Icc (-r) r ⊆ Set.Ioo (-C.δ) C.δ := fun z hz =>
      ⟨by linarith [hz.1, C.δ_pos], by linarith [hz.2, C.δ_pos]⟩
    have hIcc_sub_X : C.axisCurve '' Set.Icc (-r) r ⊆ AxisComp S y := by
      rintro _ ⟨z, hz, rfl⟩
      have ha_X : a ∈ AxisComp S y := (mem_of_eq_set hunion (Or.inl haA)).1
      rw [← axisComp_eq_of_mem ha_X]
      refine ⟨C.axisCurve_mem_OpenAxisB (abs_lt.mpr (hIcc_oo hz)), ?_⟩
      rw [← ha_eq]
      exact (C.axisCurve_joinedIn (hIcc_oo ⟨hz0_oo.1.le, hz0_oo.2.le⟩) (hIcc_oo hz)).mono
        fun _ ⟨w, hw, hw_eq⟩ => hw_eq ▸ C.axisCurve_mem_OpenAxisB (abs_lt.mpr
          ⟨lt_of_lt_of_le (lt_min (hIcc_oo ⟨hz0_oo.1.le, hz0_oo.2.le⟩).1 (hIcc_oo hz).1) hw.1,
           lt_of_le_of_lt hw.2 (max_lt (hIcc_oo ⟨hz0_oo.1.le, hz0_oo.2.le⟩).2 (hIcc_oo hz).2)⟩)
    -- Helper: given an endpoint `e ∈ {-r, r}` with `y_e := C.axisCurve e ∈ A` such that `y` is in
    -- the SAME side of `y_e` as `a`, the OTHER side `A'` of `y_e` satisfies `A' ⊆ A` and `I_set b ∩ A' = ∅`!
    have hstep_from_end : ∀ (e : ℝ) (he : e = -r ∨ e = r),
        let y_e := C.axisCurve e
        y_e ∈ A →
        (∃ Side1 Side2 : Set (BAll S),
          Side1.Nonempty ∧ Side2.Nonempty ∧
          IsPathConnected Side1 ∧ IsPathConnected Side2 ∧
          IsPathConnected (Side1 ∪ {y_e}) ∧ IsPathConnected (Side2 ∪ {y_e}) ∧
          Disjoint Side1 Side2 ∧
          Side1 ∪ Side2 = AxisComp S y_e \ {y_e} ∧
          (∃ U, IsOpen U ∧ U ∩ OpenAxisB S = Side1) ∧
          (∃ V, IsOpen V ∧ V ∩ OpenAxisB S = Side2) ∧
          a ∈ Side2 ∧ y ∉ Side1) → False := by
      intro e he y_e hye_A ⟨S1, S2, h1ne, _, h1pc, _, h1ypc, _, h12disj, h12u, h1o, h2o, haS2, hy_notS1⟩
      have hye_ax : y_e ∈ OpenAxisB S := (mem_of_eq_set hunion (Or.inl hye_A)).1.1
      have hX_eq : AxisComp S y_e = AxisComp S y := axisComp_eq_of_mem (mem_of_eq_set hunion (Or.inl hye_A)).1
      -- `S1 ∪ {y_e} ⊆ AxisComp S y \ {y}` is connected and meets `A` at `y_e`, hence `S1 ⊆ A`!
      have hS1_sub_A : S1 ⊆ A := by
        have hsub : S1 ∪ {y_e} ⊆ AxisComp S y \ {y} := by
          intro x hx
          rcases hx with hx1 | rfl
          · exact ⟨hX_eq ▸ (mem_of_eq_set h12u (Or.inl hx1)).1, fun h => hy_notS1 (h ▸ hx1)⟩
          · exact mem_of_eq_set hunion (Or.inl hye_A)
        have hsubA := connected_subset_side_of_inter hdisj hunion hAo hBo hsub
          h1ypc.isConnected ⟨y_e, Or.inr rfl, hye_A⟩
        exact Set.subset_union_left.trans hsubA
      -- `I_set b` misses `y_e` and is connected and contains `a ∈ S2`, hence `I_set b ⊆ S2`, so `Disjoint (I_set b) S1`!
      have hIb_miss : y_e ∉ I_set b := by
        rw [hIb_eq]
        rintro ⟨z, hz, hze⟩
        have hzq : z = e := C.axisCurve_injOn (hIcc_oo ⟨hz.1.le, hz.2.le⟩)
          (hIcc_oo (by rcases he with rfl | rfl <;> constructor <;> linarith)) hze
        rcases he with rfl | rfl
        · linarith [hz.1]
        · linarith [hz.2]
      have hIb_sub_S2 : I_set b ⊆ S2 := by
        rw [hIb_eq]
        have hconn : IsConnected (C.axisCurve '' Set.Ioo (-r) r) :=
          (isConnected_Ioo (by linarith : -r < r)).image C.axisCurve
            (C.axisCurve_continuousOn.mono fun z hz => hIcc_oo ⟨hz.1.le, hz.2.le⟩)
        have hsub : C.axisCurve '' Set.Ioo (-r) r ⊆ AxisComp S y_e \ {y_e} := fun x hx =>
          ⟨hX_eq.symm ▸ hIcc_sub_X (by rcases hx with ⟨z, hz, rfl⟩; exact ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩),
           fun h => hIb_miss (hIb_eq.symm ▸ h ▸ hx)⟩
        exact connected_subset_side_of_inter h12disj.symm (by rw [Set.union_comm]; exact h12u)
          h2o h1o hsub hconn ⟨a, ⟨z₀, hz0_oo, ha_eq⟩, haS2⟩
      have hIb_disj : ¬ (I_set b ∩ S1).Nonempty := by
        rintro ⟨x, hxI, hx1⟩
        exact Set.disjoint_left.mp h12disj hx1 (hIb_sub_S2 hxI)
      have hfilt_sub : (F.filter fun c => (I_set c ∩ S1).Nonempty) ⊂
          (F.filter fun c => (I_set c ∩ A).Nonempty) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun c hc => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hc ⊢
          exact ⟨hc.1, hc.2.mono (Set.inter_subset_inter_right _ hS1_sub_A)⟩
        · have hb_in : b ∈ F.filter fun c => (I_set c ∩ A).Nonempty :=
            Finset.mem_filter.mpr ⟨hbF, a, hIb_eq.symm ▸ ⟨z₀, hz0_oo, ha_eq⟩, haA⟩
          rw [← heq, Finset.mem_filter] at hb_in
          exact hIb_disj hb_in.2
      have hlt : (F.filter fun c => (I_set c ∩ S1).Nonempty).card <
          (F.filter fun c => (I_set c ∩ A).Nonempty).card := Finset.card_lt_card hfilt_sub
      exact ih y_e hye_ax S1 S2 h1ne h1pc h1ypc h12disj h12u h1o h2o
        (hS1_sub_A.trans hA_core) (by omega)
    -- Split into Subcase 1 (`y ∉ C.axisCurve '' Icc (-r) r`) and Subcase 2 (`y ∈ C.axisCurve '' Icc (-r) r`)
    by_cases hy_in : y ∈ C.axisCurve '' Set.Icc (-r) r
    · rcases hy_in with ⟨zy, hzy, hy_eq⟩
      have hzy_ne : zy ≠ z₀ := fun h => by
        subst h; exact (mem_of_eq_set hunion (Or.inl haA)).2 (ha_eq.symm.trans hy_eq)
      rcases lt_or_gt_of_ne hzy_ne with hlt | hgt
      · -- `zy < z₀ < r`: `y_R := C.axisCurve r ∈ A` and `y` is in the `a`-side of `y_R`!
        let y_R := C.axisCurve r
        have hseg_R : C.axisCurve '' Set.Icc z₀ r ⊆ A := by
          have hconn : IsConnected (C.axisCurve '' Set.Icc z₀ r) :=
            (isConnected_Icc hz0_oo.2.le).image C.axisCurve
              (C.axisCurve_continuousOn.mono fun z hz => hIcc_oo ⟨by linarith [hz0_oo.1, hz.1], hz.2⟩)
          have hsub : C.axisCurve '' Set.Icc z₀ r ⊆ AxisComp S y \ {y} := by
            rintro _ ⟨z, hz, rfl⟩
            refine ⟨hIcc_sub_X ⟨z, ⟨by linarith [hz0_oo.1, hz.1], hz.2⟩, rfl⟩, fun h => ?_⟩
            have hzq := C.axisCurve_injOn (hIcc_oo ⟨by linarith [hz0_oo.1, hz.1], hz.2⟩) (hIcc_oo hzy)
              (h.trans hy_eq.symm)
            linarith [hz.1]
          exact connected_subset_side_of_inter hdisj hunion hAo hBo hsub hconn
            ⟨a, ⟨z₀, ⟨le_rfl, hz0_oo.2.le⟩, ha_eq⟩, haA⟩
        have hyR_A : y_R ∈ A := hseg_R ⟨r, ⟨hz0_oo.2.le, le_rfl⟩, rfl⟩
        have hyR_ax : y_R ∈ OpenAxisB S := (mem_of_eq_set hunion (Or.inl hyR_A)).1.1
        have hXR_eq : AxisComp S y_R = AxisComp S y := axisComp_eq_of_mem (mem_of_eq_set hunion (Or.inl hyR_A)).1
        obtain ⟨SL, SR, hLne, hRne, hLpc, hRpc, hLypc, hRypc, hLRd, hLRu, hLo, hRo⟩ :=
          exists_cut_axisComp hyR_ax
        have hco_sub : C.axisCurve '' Set.Ico (-r) r ⊆ AxisComp S y_R \ {y_R} := by
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨hXR_eq.symm ▸ hIcc_sub_X ⟨z, ⟨hz.1, hz.2.le⟩, rfl⟩, fun h => ?_⟩
          have hzq := C.axisCurve_injOn (hIcc_oo ⟨hz.1, hz.2.le⟩) (hIcc_oo ⟨by linarith, le_rfl⟩) h
          linarith [hz.2]
        have hco_conn : IsConnected (C.axisCurve '' Set.Ico (-r) r) :=
          (isConnected_Ico (by linarith : -r < r)).image C.axisCurve
            (C.axisCurve_continuousOn.mono fun z hz => hIcc_oo ⟨hz.1, hz.2.le⟩)
        have ha_co : a ∈ C.axisCurve '' Set.Ico (-r) r := ⟨z₀, ⟨hz0_oo.1.le, hz0_oo.2⟩, ha_eq⟩
        have hy_co : y ∈ C.axisCurve '' Set.Ico (-r) r := ⟨zy, ⟨hzy.1, lt_trans hlt hz0_oo.2⟩, hy_eq⟩
        rcases mem_of_eq_set hLRu.symm (hco_sub ha_co) with haL | haR
        · have hsubL := connected_subset_side_of_inter hLRd hLRu hLo hRo hco_sub hco_conn ⟨a, ha_co, haL⟩
          exact hstep_from_end r (Or.inr rfl) hyR_A
            ⟨SR, SL, hRne, hLne, hRpc, hLpc, hRypc, hLypc, hLRd.symm, by rw [Set.union_comm]; exact hLRu,
             hRo, hLo, haL, fun hyR => Set.disjoint_left.mp hLRd (hsubL hy_co) hyR⟩
        · have hsubR := connected_subset_side_of_inter hLRd.symm (by rw [Set.union_comm]; exact hLRu)
            hRo hLo hco_sub hco_conn ⟨a, ha_co, haR⟩
          exact hstep_from_end r (Or.inr rfl) hyR_A
            ⟨SL, SR, hLne, hRne, hLpc, hRpc, hLypc, hRypc, hLRd, hLRu,
             hLo, hRo, haR, fun hyL => Set.disjoint_left.mp hLRd hyL (hsubR hy_co)⟩
      · -- `-r < z₀ < zy`: `y_L := C.axisCurve (-r) ∈ A` and `y` is in the `a`-side of `y_L`!
        let y_L := C.axisCurve (-r)
        have hseg_L : C.axisCurve '' Set.Icc (-r) z₀ ⊆ A := by
          have hconn : IsConnected (C.axisCurve '' Set.Icc (-r) z₀) :=
            (isConnected_Icc hz0_oo.1.le).image C.axisCurve
              (C.axisCurve_continuousOn.mono fun z hz => hIcc_oo ⟨hz.1, by linarith [hz0_oo.2, hz.2]⟩)
          have hsub : C.axisCurve '' Set.Icc (-r) z₀ ⊆ AxisComp S y \ {y} := by
            rintro _ ⟨z, hz, rfl⟩
            refine ⟨hIcc_sub_X ⟨z, ⟨hz.1, by linarith [hz0_oo.2, hz.2]⟩, rfl⟩, fun h => ?_⟩
            have hzq := C.axisCurve_injOn (hIcc_oo ⟨hz.1, by linarith [hz0_oo.2, hz.2]⟩) (hIcc_oo hzy)
              (h.trans hy_eq.symm)
            linarith [hz.2]
          exact connected_subset_side_of_inter hdisj hunion hAo hBo hsub hconn
            ⟨a, ⟨z₀, ⟨hz0_oo.1.le, le_rfl⟩, ha_eq⟩, haA⟩
        have hyL_A : y_L ∈ A := hseg_L ⟨-r, ⟨le_rfl, hz0_oo.1.le⟩, rfl⟩
        have hyL_ax : y_L ∈ OpenAxisB S := (mem_of_eq_set hunion (Or.inl hyL_A)).1.1
        have hXL_eq : AxisComp S y_L = AxisComp S y := axisComp_eq_of_mem (mem_of_eq_set hunion (Or.inl hyL_A)).1
        obtain ⟨SL, SR, hLne, hRne, hLpc, hRpc, hLypc, hRypc, hLRd, hLRu, hLo, hRo⟩ :=
          exists_cut_axisComp hyL_ax
        have hoc_sub : C.axisCurve '' Set.Ioc (-r) r ⊆ AxisComp S y_L \ {y_L} := by
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨hXL_eq.symm ▸ hIcc_sub_X ⟨z, ⟨hz.1.le, hz.2⟩, rfl⟩, fun h => ?_⟩
          have hzq := C.axisCurve_injOn (hIcc_oo ⟨hz.1.le, hz.2⟩) (hIcc_oo ⟨le_rfl, by linarith⟩) h
          linarith [hz.1]
        have hoc_conn : IsConnected (C.axisCurve '' Set.Ioc (-r) r) :=
          (isConnected_Ioc (by linarith : -r < r)).image C.axisCurve
            (C.axisCurve_continuousOn.mono fun z hz => hIcc_oo ⟨hz.1.le, hz.2⟩)
        have ha_oc : a ∈ C.axisCurve '' Set.Ioc (-r) r := ⟨z₀, ⟨hz0_oo.1, hz0_oo.2.le⟩, ha_eq⟩
        have hy_oc : y ∈ C.axisCurve '' Set.Ioc (-r) r := ⟨zy, ⟨lt_trans hz0_oo.1 hgt, hzy.2⟩, hy_eq⟩
        rcases mem_of_eq_set hLRu.symm (hoc_sub ha_oc) with haL | haR
        · have hsubL := connected_subset_side_of_inter hLRd hLRu hLo hRo hoc_sub hoc_conn ⟨a, ha_oc, haL⟩
          exact hstep_from_end (-r) (Or.inl rfl) hyL_A
            ⟨SR, SL, hRne, hLne, hRpc, hLpc, hRypc, hLypc, hLRd.symm, by rw [Set.union_comm]; exact hLRu,
             hRo, hLo, haL, fun hyR => Set.disjoint_left.mp hLRd (hsubL hy_oc) hyR⟩
        · have hsubR := connected_subset_side_of_inter hLRd.symm (by rw [Set.union_comm]; exact hLRu)
            hRo hLo hoc_sub hoc_conn ⟨a, ha_oc, haR⟩
          exact hstep_from_end (-r) (Or.inl rfl) hyL_A
            ⟨SL, SR, hLne, hRne, hLpc, hRpc, hLypc, hRypc, hLRd, hLRu,
             hLo, hRo, haR, fun hyL => Set.disjoint_left.mp hLRd hyL (hsubR hy_oc)⟩
    · -- Subcase 1: `y ∉ C.axisCurve '' Icc (-r) r` → BOTH `y_L, y_R ∈ A`, outer sides `A_L, A_R` disjoint!
      have hIcc_sub_A : C.axisCurve '' Set.Icc (-r) r ⊆ A := by
        have hconn : IsConnected (C.axisCurve '' Set.Icc (-r) r) :=
          (isConnected_Icc (by linarith : -r ≤ r)).image C.axisCurve
            (C.axisCurve_continuousOn.mono hIcc_oo)
        have hsub : C.axisCurve '' Set.Icc (-r) r ⊆ AxisComp S y \ {y} := fun x hx =>
          ⟨hIcc_sub_X hx, fun h => hy_in (h ▸ hx)⟩
        exact connected_subset_side_of_inter hdisj hunion hAo hBo hsub hconn
          ⟨a, ⟨z₀, ⟨hz0_oo.1.le, hz0_oo.2.le⟩, ha_eq⟩, haA⟩
      let y_L := C.axisCurve (-r)
      let y_R := C.axisCurve r
      have hyL_A : y_L ∈ A := hIcc_sub_A ⟨-r, ⟨le_rfl, by linarith⟩, rfl⟩
      have hyR_A : y_R ∈ A := hIcc_sub_A ⟨r, ⟨by linarith, le_rfl⟩, rfl⟩
      have hyL_ax : y_L ∈ OpenAxisB S := (mem_of_eq_set hunion (Or.inl hyL_A)).1.1
      have hyR_ax : y_R ∈ OpenAxisB S := (mem_of_eq_set hunion (Or.inl hyR_A)).1.1
      have hXL_eq : AxisComp S y_L = AxisComp S y := axisComp_eq_of_mem (mem_of_eq_set hunion (Or.inl hyL_A)).1
      have hXR_eq : AxisComp S y_R = AxisComp S y := axisComp_eq_of_mem (mem_of_eq_set hunion (Or.inl hyR_A)).1
      -- Pick oriented cuts `(A_L, B_L)` at `y_L` with `a ∈ B_L`, and `(A_R, B_R)` at `y_R` with `a ∈ B_R`
      have horient : ∀ (e : ℝ) (he : e = -r ∨ e = r),
          let y_e := C.axisCurve e
          y_e ∈ OpenAxisB S → AxisComp S y_e = AxisComp S y →
          ∃ A_e B_e : Set (BAll S),
            A_e.Nonempty ∧ B_e.Nonempty ∧
            IsPathConnected A_e ∧ IsPathConnected B_e ∧
            IsPathConnected (A_e ∪ {y_e}) ∧ IsPathConnected (B_e ∪ {y_e}) ∧
            Disjoint A_e B_e ∧ A_e ∪ B_e = AxisComp S y_e \ {y_e} ∧
            (∃ U, IsOpen U ∧ U ∩ OpenAxisB S = A_e) ∧
            (∃ V, IsOpen V ∧ V ∩ OpenAxisB S = B_e) ∧ a ∈ B_e := by
        intro e he y_e hye_ax hXe_eq
        obtain ⟨S1, S2, h1ne, h2ne, h1pc, h2pc, h1ypc, h2ypc, h12d, h12u, h1o, h2o⟩ :=
          exists_cut_axisComp hye_ax
        have ha_mem : a ∈ AxisComp S y_e \ {y_e} := by
          refine ⟨hXe_eq.symm ▸ (mem_of_eq_set hunion (Or.inl haA)).1, fun h => ?_⟩
          have hzq := C.axisCurve_injOn (hIcc_oo ⟨hz0_oo.1.le, hz0_oo.2.le⟩)
            (hIcc_oo (by rcases he with rfl | rfl <;> constructor <;> linarith)) (ha_eq.trans h)
          rcases he with rfl | rfl <;> linarith [hz0_oo.1, hz0_oo.2]
        rcases mem_of_eq_set h12u.symm ha_mem with ha1 | ha2
        · exact ⟨S2, S1, h2ne, h1ne, h2pc, h1pc, h2ypc, h1ypc, h12d.symm,
            by rw [Set.union_comm]; exact h12u, h2o, h1o, ha1⟩
        · exact ⟨S1, S2, h1ne, h2ne, h1pc, h2pc, h1ypc, h2ypc, h12d, h12u, h1o, h2o, ha2⟩
      obtain ⟨A_L, B_L, hALne, hBLne, hALpc, hBLpc, hALypc, hBLypc, hLBd, hLBu, hALo, hBLo, haBL⟩ :=
        horient (-r) (Or.inl rfl) hyL_ax hXL_eq
      obtain ⟨A_R, B_R, hARne, hBRne, hARpc, hBRpc, hARypc, hBRypc, hRBd, hRBu, hARo, hBRo, haBR⟩ :=
        horient r (Or.inr rfl) hyR_ax hXR_eq
      -- Show `Disjoint A_L A_R`: first `y_L ∈ B_R` (via `Ico (-r) r`), so `y_L ∉ A_R`; then
      -- `(A_R ∪ {y_R}) ∪ C.axisCurve '' Ioc (-r) r ⊆ B_L`!
      have hyL_notAR : y_L ∉ A_R := by
        have hco_sub : C.axisCurve '' Set.Ico (-r) r ⊆ AxisComp S y_R \ {y_R} := by
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨hXR_eq.symm ▸ hIcc_sub_X ⟨z, ⟨hz.1, hz.2.le⟩, rfl⟩, fun h => ?_⟩
          linarith [C.axisCurve_injOn (hIcc_oo ⟨hz.1, hz.2.le⟩) (hIcc_oo ⟨by linarith, le_rfl⟩) h, hz.2]
        have hco_conn : IsConnected (C.axisCurve '' Set.Ico (-r) r) :=
          (isConnected_Ico (by linarith : -r < r)).image C.axisCurve
            (C.axisCurve_continuousOn.mono fun z hz => hIcc_oo ⟨hz.1, hz.2.le⟩)
        have hsubBR := connected_subset_side_of_inter hRBd.symm (by rw [Set.union_comm]; exact hRBu)
          hBRo hARo hco_sub hco_conn ⟨a, ⟨z₀, ⟨hz0_oo.1.le, hz0_oo.2⟩, ha_eq⟩, haBR⟩
        exact fun h => Set.disjoint_left.mp hRBd h (hsubBR ⟨-r, ⟨le_rfl, by linarith⟩, rfl⟩)
      have hAR_sub_BL : A_R ⊆ B_L := by
        let K : Set (BAll S) := (A_R ∪ {y_R}) ∪ C.axisCurve '' Set.Ioc (-r) r
        have hoc_conn : IsConnected (C.axisCurve '' Set.Ioc (-r) r) :=
          (isConnected_Ioc (by linarith : -r < r)).image C.axisCurve
            (C.axisCurve_continuousOn.mono fun z hz => hIcc_oo ⟨hz.1.le, hz.2⟩)
        have hK_conn : IsConnected K :=
          ⟨⟨y_R, Or.inl (Or.inr rfl)⟩,
           hARypc.isConnected.isPreconnected.union'
             ⟨y_R, Or.inr rfl, ⟨r, ⟨by linarith, le_rfl⟩, rfl⟩⟩ hoc_conn.isPreconnected⟩
        have hK_sub : K ⊆ AxisComp S y_L \ {y_L} := by
          intro x hx
          rcases hx with (hxAR | rfl) | ⟨z, hz, rfl⟩
          · exact ⟨hXL_eq.symm ▸ hXR_eq ▸ (mem_of_eq_set hRBu (Or.inl hxAR)).1, fun h => hyL_notAR (h ▸ hxAR)⟩
          · refine ⟨hXL_eq.symm ▸ (mem_of_eq_set hunion (Or.inl hyR_A)).1, fun h => ?_⟩
            linarith [C.axisCurve_injOn (hIcc_oo ⟨by linarith, le_rfl⟩) (hIcc_oo ⟨le_rfl, by linarith⟩) h]
          · refine ⟨hXL_eq.symm ▸ hIcc_sub_X ⟨z, ⟨hz.1.le, hz.2⟩, rfl⟩, fun h => ?_⟩
            linarith [C.axisCurve_injOn (hIcc_oo ⟨hz.1.le, hz.2⟩) (hIcc_oo ⟨le_rfl, by linarith⟩) h, hz.1]
        have hK_BL := connected_subset_side_of_inter hLBd.symm (by rw [Set.union_comm]; exact hLBu)
          hBLo hALo hK_sub hK_conn ⟨a, Or.inr ⟨z₀, ⟨hz0_oo.1, hz0_oo.2.le⟩, ha_eq⟩, haBL⟩
        exact (Set.subset_union_left.trans Set.subset_union_left).trans hK_BL
      by_cases hy_AL : y ∈ A_L
      · have hy_notAR : y ∉ A_R := fun hyR => Set.disjoint_left.mp hLBd hy_AL (hAR_sub_BL hyR)
        exact hstep_from_end r (Or.inr rfl) hyR_A
          ⟨A_R, B_R, hARne, hBRne, hARpc, hBRpc, hARypc, hBRypc, hRBd, hRBu, hARo, hBRo, haBR, hy_notAR⟩
      · exact hstep_from_end (-r) (Or.inl rfl) hyL_A
          ⟨A_L, B_L, hALne, hBLne, hALpc, hBLpc, hALypc, hBLypc, hLBd, hLBu, hALo, hBLo, haBL, hy_AL⟩

/-- Every stub `s` shares its `OpenAxisB S` path-component with at least one other stub `s' ≠ s`. -/
theorem exists_other_stub_in_comp (s : StubIdx F_cor) :
    ∃ s' : StubIdx F_cor, s' ≠ s ∧ JoinedIn (OpenAxisB S) (st.mid s) (st.mid s') := by
  obtain ⟨SL, SR, hLne, hRne, hLpc, hRpc, hLypc, hRypc, hdisj, hunion, hLo, hRo⟩ :=
    exists_cut_axisComp (st.tip_mem_OpenAxisB s)
  have hor := st.openInner_eq_side_of_tip s hLne hRne hLpc hRpc hdisj hunion hLo hRo
  -- Look at the side NOT equal to `openInner s`: by `side_hits_stub`, it hits some `openInner s'`!
  have hpick : ∀ (A B : Set (BAll S)), A.Nonempty → B.Nonempty →
      IsPathConnected A → IsPathConnected B →
      IsPathConnected (A ∪ {st.tip s}) → IsPathConnected (B ∪ {st.tip s}) →
      Disjoint A B → A ∪ B = AxisComp S (st.tip s) \ {st.tip s} →
      (∃ U, IsOpen U ∧ U ∩ OpenAxisB S = A) → (∃ V, IsOpen V ∧ V ∩ OpenAxisB S = B) →
      st.openInner s = B →
      ∃ s' : StubIdx F_cor, s' ≠ s ∧ JoinedIn (OpenAxisB S) (st.mid s) (st.mid s') := by
    intro A B hAne _ hApc _ hAypc hBypc hABd hABu hAo hBo hBeq
    obtain ⟨s', x, hxA, hxs'⟩ :=
      st.side_hits_stub (st.tip_mem_OpenAxisB s) hAne (by rw [← hBeq]; exact ⟨st.mid s, st.mid_mem_openInner s⟩)
        hApc (by assumption) hAypc hBypc hABd hABu hAo hBo
    have hne : s' ≠ s := by
      rintro rfl
      rw [hBeq] at hxs'
      exact Set.disjoint_left.mp hABd hxA hxs'
    have hx_comp : x ∈ AxisComp S (st.tip s) := (mem_of_eq_set hABu (Or.inl hxA)).1
    have hms_comp : st.mid s ∈ AxisComp S (st.tip s) := st.mid_mem_axisComp_tip s
    have hxs'_comp : x ∈ AxisComp S (st.tip s') := st.openInner_subset_axisComp_tip s' hxs'
    have hms'_comp : st.mid s' ∈ AxisComp S (st.tip s') := st.mid_mem_axisComp_tip s'
    exact ⟨s', hne, (hms_comp.2.symm.trans hx_comp.2).trans (hxs'_comp.2.symm.trans hms'_comp.2)⟩
  rcases hor with hLeq | hReq
  · exact hpick SR SL hRne hLne hRpc hLpc hRypc hLypc hdisj.symm
      (by rw [Set.union_comm]; exact hunion) hRo hLo hLeq
  · exact hpick SL SR hLne hRne hLpc hRpc hLypc hRypc hdisj hunion hLo hRo hReq

/-- **Unique Partner Theorem (Clopenness of `Between s₁ s₂`):**
No path-component of `OpenAxisB S` can contain three distinct stubs. -/
theorem at_most_two_stubs_in_comp {s₁ s₂ s₃ : StubIdx F_cor}
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (hj12 : JoinedIn (OpenAxisB S) (st.mid s₁) (st.mid s₂))
    (hj13 : JoinedIn (OpenAxisB S) (st.mid s₁) (st.mid s₃)) : False := by
  let X : Set (BAll S) := AxisComp S (st.mid s₁)
  have hm1_ax : st.mid s₁ ∈ OpenAxisB S := st.openInner_subset_OpenAxisB s₁ (st.mid_mem_openInner s₁)
  have hX_conn : IsConnected X := (isPathConnected_axisComp hm1_ax).isConnected
  have hX_eq1 : AxisComp S (st.tip s₁) = X :=
    (axisComp_eq_of_mem (st.mid_mem_axisComp_tip s₁)).symm
  have hX_eq2 : AxisComp S (st.tip s₂) = X := by
    have hm2_X : st.mid s₂ ∈ X := ⟨st.openInner_subset_OpenAxisB s₂ (st.mid_mem_openInner s₂), hj12⟩
    exact (axisComp_eq_of_mem (st.mid_mem_axisComp_tip s₂)).symm.trans (axisComp_eq_of_mem hm2_X)
  have hX_eq3 : AxisComp S (st.tip s₃) = X := by
    have hm3_X : st.mid s₃ ∈ X := ⟨st.openInner_subset_OpenAxisB s₃ (st.mid_mem_openInner s₃), hj13⟩
    exact (axisComp_eq_of_mem (st.mid_mem_axisComp_tip s₃)).symm.trans (axisComp_eq_of_mem hm3_X)
  -- `Between := {y ∈ X | ¬ JoinedIn (X \ {y}) (mid s₁) (mid s₂)}`
  let Between : Set (BAll S) := {y ∈ X | ¬ JoinedIn (X \ {y}) (st.mid s₁) (st.mid s₂)}
  let W : Set (BAll S) := st.openInner s₁ ∪ Between ∪ st.openInner s₂
  have hsub_openInner_X : ∀ s, AxisComp S (st.tip s) = X → st.openInner s ⊆ X := fun s hEq =>
    hEq ▸ st.openInner_subset_axisComp_tip s
  have hW_sub_X : W ⊆ X :=
    Set.union_subset (Set.union_subset (hsub_openInner_X s₁ hX_eq1) fun _ h => h.1)
      (hsub_openInner_X s₂ hX_eq2)
  -- Helper: `tip s₁ ∈ Between` and `tip s₂ ∈ Between`
  have htip_between : ∀ (s sa sb : StubIdx F_cor), s = sa → sa ≠ sb →
      AxisComp S (st.tip s) = X →
      st.mid sa ∈ X → st.mid sb ∈ X →
      ¬ JoinedIn (X \ {st.tip s}) (st.mid sa) (st.mid sb) := by
    intro s sa sb rfl hne hXeq _ hmsb_X hj
    obtain ⟨SL, SR, hLne, hRne, hLpc, hRpc, _, _, hdisj, hunion, hLo, hRo⟩ :=
      exists_cut_axisComp (st.tip_mem_OpenAxisB s)
    rw [hXeq] at hunion
    have hms_in : st.mid s ∈ st.openInner s := st.mid_mem_openInner s
    have hmsb_not : st.mid sb ∉ st.openInner s := fun h =>
      Set.disjoint_left.mp (st.rays_disjoint hne)
        (by rcases h with ⟨t, ht, heq⟩; exact ⟨t, ⟨ht.1, lt_trans ht.2 (by norm_num)⟩, heq⟩)
        ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hmsb_sub : st.mid sb ∈ X \ {st.tip s} :=
      ⟨hmsb_X, fun h => st.tip_not_mem_openInner s sb (h ▸ st.mid_mem_openInner sb)⟩
    rcases st.openInner_eq_side_of_tip s hLne hRne hLpc hRpc hdisj (by rwa [hXeq]) hLo hRo with hLeq | hReq
    · have hsbR : st.mid sb ∈ SR := by
        rcases mem_of_eq_set hunion.symm hmsb_sub with hL | hR
        · exact absurd (mem_of_eq_set hLeq.symm hL) hmsb_not
        · exact hR
      obtain ⟨γ, hγ⟩ := hj
      have hsub := connected_subset_side_of_inter hdisj (by rwa [hXeq]) hLo hRo
        (fun x hx => by rcases hx with ⟨t, _, rfl⟩; exact hXeq ▸ hγ t)
        (isConnected_univ.image γ γ.continuous.continuousOn)
        ⟨st.mid s, ⟨0, Set.mem_univ _, γ.source⟩, mem_of_eq_set hLeq hms_in⟩
      exact Set.disjoint_left.mp hdisj (hsub ⟨1, Set.mem_univ _, γ.target⟩) hsbR
    · have hsbL : st.mid sb ∈ SL := by
        rcases mem_of_eq_set hunion.symm hmsb_sub with hL | hR
        · exact hL
        · exact absurd (mem_of_eq_set hReq.symm hR) hmsb_not
      obtain ⟨γ, hγ⟩ := hj
      have hsub := connected_subset_side_of_inter hdisj.symm (by rw [Set.union_comm]; rwa [hXeq])
        hRo hLo
        (fun x hx => by rcases hx with ⟨t, _, rfl⟩; exact hXeq ▸ hγ t)
        (isConnected_univ.image γ γ.continuous.continuousOn)
        ⟨st.mid s, ⟨0, Set.mem_univ _, γ.source⟩, mem_of_eq_set hReq hms_in⟩
      exact Set.disjoint_left.mp hdisj hsbL (hsub ⟨1, Set.mem_univ _, γ.target⟩)
  have htip1_W : st.tip s₁ ∈ W := Or.inl (Or.inr
    ⟨hX_eq1 ▸ mem_axisComp_self (st.tip_mem_OpenAxisB s₁),
     htip_between s₁ s₁ s₂ rfl h12 hX_eq1 (mem_axisComp_self hm1_ax) ⟨st.openInner_subset_OpenAxisB s₂ (st.mid_mem_openInner s₂), hj12⟩⟩)
  have htip2_W : st.tip s₂ ∈ W := Or.inl (Or.inr
    ⟨hX_eq2 ▸ mem_axisComp_self (st.tip_mem_OpenAxisB s₂),
     fun hj => htip_between s₂ s₂ s₁ rfl h12.symm hX_eq2
       ⟨st.openInner_subset_OpenAxisB s₂ (st.mid_mem_openInner s₂), hj12⟩
       (mem_axisComp_self hm1_ax) hj.symm⟩)
  -- Step 1: `X \ W` is open in `X` (`W` is closed in `X`)
  have hW_closed : ∃ V : Set (BAll S), IsOpen V ∧ V ∩ X = X \ W := by
    obtain ⟨F1, hF1c, hF1⟩ := st.inner_closed s₁
    obtain ⟨F2, hF2c, hF2⟩ := st.inner_closed s₂
    have hpt : ∀ y ∈ X \ W, ∃ V : Set (BAll S), IsOpen V ∧ y ∈ V ∧ V ∩ X ⊆ X \ W := by
      intro y ⟨hyX, hy_notW⟩
      have hy_not_in1 : y ∉ F1 := fun hF => by
        rcases mem_of_eq_set hF1 ⟨hF, hyX.1⟩ with ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hy_notW htip1_W
        · exact hy_notW (Or.inl (Or.inl ⟨t, ⟨ht.1, hlt⟩, rfl⟩))
      have hy_not_in2 : y ∉ F2 := fun hF => by
        rcases mem_of_eq_set hF2 ⟨hF, hyX.1⟩ with ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hy_notW htip2_W
        · exact hy_notW (Or.inr ⟨t, ⟨ht.1, hlt⟩, rfl⟩)
      have hj : JoinedIn (X \ {y}) (st.mid s₁) (st.mid s₂) := by
        by_contra hnot; exact hy_notW (Or.inl (Or.inr ⟨hyX, hnot⟩))
      obtain ⟨γ, hγ⟩ := hj
      have himg_cl : IsClosed (Set.range γ) :=
        (isCompact_range γ.continuous).isClosed
      have hy_not_img : y ∉ Set.range γ := by
        rintro ⟨t, rfl⟩; exact (hγ t).2 rfl
      refine ⟨(Set.range γ)ᶜ ∩ F1ᶜ ∩ F2ᶜ,
        (himg_cl.isOpen_compl.inter hF1c.isOpen_compl).inter hF2c.isOpen_compl,
        ⟨⟨hy_not_img, hy_not_in1⟩, hy_not_in2⟩, fun z ⟨⟨⟨hz_notg, hz_not1⟩, hz_not2⟩, hzX⟩ => ⟨hzX, ?_⟩⟩
      rintro ((hz1 | ⟨_, hzB⟩) | hz2)
      · rcases hz1 with ⟨t, ht, rfl⟩
        exact hz_not1 (mem_of_eq_set hF1.symm ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩).1
      · exact hzB ⟨γ, fun t => ⟨(hγ t).1, fun h => hz_notg ⟨t, h⟩⟩⟩
      · rcases hz2 with ⟨t, ht, rfl⟩
        exact hz_not2 (mem_of_eq_set hF2.symm ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩).1
    choose V hVo hyV hVsub using hpt
    refine ⟨⋃ y, ⋃ hy : y ∈ X \ W, V y hy, isOpen_iUnion fun y => isOpen_iUnion fun hy => hVo y hy, ?_⟩
    ext z; constructor
    · rintro ⟨hzV, hzX⟩
      rcases Set.mem_iUnion₂.mp hzV with ⟨y, hy, hzVy⟩
      exact hVsub y hy ⟨hzVy, hzX⟩
    · intro hz
      exact ⟨Set.mem_iUnion₂.mpr ⟨z, hz, hyV z hz⟩, hz.1⟩
  -- Step 2: `W` is open in `X`
  have hW_open : ∃ U : Set (BAll S), IsOpen U ∧ U ∩ X = W := by
    obtain ⟨U1, hU1o, hU1⟩ := st.openInner_open s₁
    obtain ⟨U2, hU2o, hU2⟩ := st.openInner_open s₂
    have hpt : ∀ y ∈ W, ∃ U : Set (BAll S), IsOpen U ∧ y ∈ U ∧ U ∩ X ⊆ W := by
      intro y hyW
      rcases hyW with (hy1 | ⟨hyX, hyB⟩) | hy2
      · exact ⟨U1, hU1o, (mem_of_eq_set hU1.symm hy1).1, fun z ⟨hzU, hzX⟩ =>
          Or.inl (Or.inl (mem_of_eq_set hU1 ⟨hzU, hzX.1⟩))⟩
      · by_cases hy1 : y ∈ st.openInner s₁
        · exact ⟨U1, hU1o, (mem_of_eq_set hU1.symm hy1).1, fun z ⟨hzU, hzX⟩ =>
            Or.inl (Or.inl (mem_of_eq_set hU1 ⟨hzU, hzX.1⟩))⟩
        by_cases hy2 : y ∈ st.openInner s₂
        · exact ⟨U2, hU2o, (mem_of_eq_set hU2.symm hy2).1, fun z ⟨hzU, hzX⟩ =>
            Or.inr (mem_of_eq_set hU2 ⟨hzU, hzX.1⟩)⟩
        have hy_ne1 : y ≠ st.mid s₁ := fun h => hy1 (h ▸ st.mid_mem_openInner s₁)
        have hy_ne2 : y ≠ st.mid s₂ := fun h => hy2 (h ▸ st.mid_mem_openInner s₂)
        obtain ⟨q₀, v, C, hC0⟩ := exists_openAxisSliceChart_at S hyX.1
        obtain ⟨hL, hR, hLpc, hRpc, _, _, hLRd, hLRu, hLo, hRo⟩ := cut_axisComp_chart C
        rw [hC0] at hL hR hLpc hRpc hLRd hLRu hLo hRo
        have hXy_eq : AxisComp S y = X := axisComp_eq_of_mem hyX
        rw [hXy_eq] at hL hR hLpc hRpc hLRd hLRu hLo hRo
        let SL := {x ∈ X \ {y} | JoinedIn (X \ {y}) (C.axisCurve (-C.δ / 2)) x}
        let SR := {x ∈ X \ {y} | JoinedIn (X \ {y}) (C.axisCurve (C.δ / 2)) x}
        -- Choose `r ∈ (0, C.δ)` so `C.axisCurve '' Ioo (-r) r` misses `mid s₁` and `mid s₂`
        have hmiss_nhds : C.axisCurve ⁻¹' ({st.mid s₁, st.mid s₂} : Set (BAll S))ᶜ ∈ 𝓝 (0 : ℝ) := by
          have hc0 : ContinuousAt C.axisCurve 0 :=
            C.axisCurve_continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩)
          refine hc0.preimage_mem_nhds ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds ?_)
          rw [hC0]; rintro (h | h); exact hy_ne1 h; exact hy_ne2 h
        obtain ⟨r', hr'_pos, hr'⟩ := Metric.mem_nhds_iff.mp hmiss_nhds
        let r : ℝ := min (r' / 2) (C.δ / 2)
        have hr_pos : 0 < r := lt_min (half_pos hr'_pos) (half_pos C.δ_pos)
        have hr_lt : r < C.δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self C.δ_pos)
        obtain ⟨U_r, hUro, _, hUrax⟩ := C.exists_open_inter_axisCurve (a := -r) (b := r)
          (by linarith) hr_lt.le
        have hm1_not_Ur : st.mid s₁ ∉ C.axisCurve '' Set.Ioo (-r) r := by
          rintro ⟨z, hz, heq⟩
          have hz' : z ∈ Metric.ball (0 : ℝ) r' := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero]
            exact lt_of_lt_of_le (abs_lt.mpr hz) (le_trans (min_le_left _ _) (half_le_self hr'_pos.le))
          exact (hr' hz') (Or.inl heq)
        have hm2_not_Ur : st.mid s₂ ∉ C.axisCurve '' Set.Ioo (-r) r := by
          rintro ⟨z, hz, heq⟩
          have hz' : z ∈ Metric.ball (0 : ℝ) r' := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero]
            exact lt_of_lt_of_le (abs_lt.mpr hz) (le_trans (min_le_left _ _) (half_le_self hr'_pos.le))
          exact (hr' hz') (Or.inr heq)
        -- Key check: EVERY `y' = C.axisCurve z` (`z ∈ Ioo (-r) r`) also lies in `Between`!
        have hstep_pos : ∀ (sa sb : StubIdx F_cor) (z : ℝ) (hz_pos : 0 < z) (hz_lt : z < r),
            let y' := C.axisCurve z
            JoinedIn (X \ {y}) (C.axisCurve (-C.δ / 2)) (st.mid sa) →
            JoinedIn (X \ {y}) (C.axisCurve (C.δ / 2)) (st.mid sb) →
            st.mid sb ∉ C.axisCurve '' Set.Ioo (-r) r →
            ¬ JoinedIn (X \ {y'}) (st.mid sa) (st.mid sb) := by
          intro sa sb z hz_pos hz_lt y' hsa_L hsb_R hsb_notI ⟨γ, hγ⟩
          -- `γ` goes from `mid sa ∈ SL` to `mid sb ∈ SR` in `X \ {y'}`, so it must hit `y`!
          have hhit_ne : {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, γ ⟨t, ht⟩ = y}.Nonempty := by
            by_contra hempty
            have hmiss : ∀ t : unitInterval, γ t ≠ y := fun t ht => hempty ⟨t.1, t.2, ht⟩
            have hj_ab : JoinedIn (X \ {y}) (st.mid sa) (st.mid sb) :=
              ⟨γ, fun t => ⟨(hγ t).1, hmiss t⟩⟩
            have hLR_join : JoinedIn (X \ {y}) (C.axisCurve (-C.δ / 2)) (C.axisCurve (C.δ / 2)) :=
              (hsa_L.trans hj_ab).trans hsb_R.symm
            have hR_in_L : C.axisCurve (C.δ / 2) ∈ SL :=
              ⟨mem_of_eq_set hLRu (Or.inr hR), hLR_join⟩
            exact Set.disjoint_left.mp hLRd hR_in_L hR
          let T_hit : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, γ ⟨t, ht⟩ = y}
          have hT_bdd : BddAbove T_hit := ⟨1, fun _ ⟨ht, _⟩ => ht.2⟩
          let t₀ : ℝ := sSup T_hit
          have ht0_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
            have ⟨t, ht, hty⟩ := hhit_ne
            exact ⟨le_trans ht.1 (le_csSup hT_bdd ⟨ht, hty⟩), csSup_le hhit_ne fun _ ⟨hu, _⟩ => hu.2⟩
          have hT_cl : IsClosed T_hit := by
            have heq : T_hit = Subtype.val '' {t : unitInterval | γ t = y} := by
              ext t; constructor
              · rintro ⟨ht, h⟩; exact ⟨⟨t, ht⟩, h, rfl⟩
              · rintro ⟨⟨t, ht⟩, h, rfl⟩; exact ⟨ht, h⟩
            rw [heq]
            exact ((isCompact_univ.of_isClosed_subset (isClosed_eq γ.continuous continuous_const)
              (Set.subset_univ _)).image continuous_subtype_val).isClosed
          have hγ_t0 : γ ⟨t₀, ht0_mem⟩ = y := by
            rcases hT_cl.csSup_mem hhit_ne hT_bdd with ⟨_, h⟩; exact h
          have ht0_lt1 : t₀ < 1 := lt_of_le_of_ne ht0_mem.2 fun h1 => by
            have h1' : (⟨t₀, ht0_mem⟩ : unitInterval) = 1 := Subtype.ext h1
            rw [h1', γ.target] at hγ_t0
            exact hsb_R.target_mem.2 hγ_t0
          have hmiss_gt : ∀ t : unitInterval, t₀ < (t : ℝ) → γ t ≠ y := fun t ht hty => by
            have hle : (t : ℝ) ≤ t₀ := le_csSup hT_bdd ⟨t.2, hty⟩
            linarith
          -- Open interval `J := C.axisCurve '' Ioo 0 z` is clopen in `X \ {y, y'}`!
          obtain ⟨U_J, hUJo, _, hUJax⟩ := C.exists_open_inter_axisCurve (a := 0) (b := z)
            (by linarith [C.δ_pos]) (lt_trans hz_lt hr_lt).le
          have hJ_cl_K : IsCompact (C.axisCurve '' Set.Icc 0 z) :=
            (isCompact_Icc.image_of_continuousOn (C.axisCurve_continuousOn.mono fun w hw =>
              ⟨by linarith [hw.1, C.δ_pos], lt_of_le_of_lt hw.2 (lt_trans hz_lt hr_lt)⟩))
          have hJ_cl : IsClosed (C.axisCurve '' Set.Icc 0 z) := hJ_cl_K.isClosed
          -- For `t > t₀` close to `t₀`, `γ t` lies in `C.axisCurve '' Ioo (-z) z` AND in `SR`, hence in `J`!
          obtain ⟨U_z, hUzo, _, hUzax⟩ := C.exists_open_inter_axisCurve (a := -z) (b := z)
            (by linarith [hz_lt, hr_lt]) (lt_trans hz_lt hr_lt).le
          have hpre : γ ⁻¹' U_z ∈ 𝓝 (⟨t₀, ht0_mem⟩ : unitInterval) :=
            γ.continuous.continuousAt.preimage_mem_nhds
              (hUzo.mem_nhds (by rw [hγ_t0]; exact (mem_of_eq_set hUzax.symm ⟨0, ⟨neg_lt_zero.mpr hz_pos, hz_pos⟩, hC0⟩).1))
          obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hpre
          let t₁ : ℝ := min ((t₀ + 1) / 2) (t₀ + η / 2)
          have ht1_gt : t₀ < t₁ := lt_min (by linarith) (by linarith)
          have ht1_le1 : t₁ ≤ 1 := le_trans (min_le_left _ _) (by linarith)
          have ht1_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht0_mem.1 ht1_gt.le, ht1_le1⟩
          have ht1_ball : (⟨t₁, ht1_mem⟩ : unitInterval) ∈ Metric.ball (⟨t₀, ht0_mem⟩ : unitInterval) η := by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr ht1_gt)]
            linarith [min_le_right ((t₀ + 1) / 2) (t₀ + η / 2)]
          have hγt1_Uz : γ ⟨t₁, ht1_mem⟩ ∈ C.axisCurve '' Set.Ioo (-z) z :=
            mem_of_eq_set hUzax ⟨hη ht1_ball, (hγ ⟨t₁, ht1_mem⟩).1.1⟩
          rcases hγt1_Uz with ⟨w₁, hw1, hγt1_eq⟩
          have hw1_ne0 : w₁ ≠ 0 := fun h0 => by
            subst h0; exact hmiss_gt ⟨t₁, ht1_mem⟩ ht1_gt (hγt1_eq.symm.trans hC0)
          -- On `Ioc t₀ 1`, `γ` misses `y` and reaches `mid sb ∈ SR`, so `γ ⟨t₁, _⟩ ∈ SR`, forcing `w₁ > 0`!
          have hγt1_in_J : γ ⟨t₁, ht1_mem⟩ ∈ C.axisCurve '' Set.Ioo 0 z := by
            rcases lt_or_gt_of_ne hw1_ne0 with hneg | hpos
            · exfalso
              have hw1_SL : C.axisCurve w₁ ∈ SL := by
                have hleft : JoinedIn (X \ {y}) (C.axisCurve (-C.δ / 2)) (C.axisCurve w₁) :=
                  (C.axisCurve_joinedIn ⟨by linarith [C.δ_pos], by linarith [C.δ_pos]⟩
                    ⟨by linarith [hw1.1, hz_lt, hr_lt], by linarith [hw1.2, hz_lt, hr_lt]⟩).mono
                    fun _ ⟨u, hu, hu_eq⟩ => by
                      have hu_neg : u < 0 := lt_of_le_of_lt hu.2 (max_lt (by linarith [C.δ_pos]) hneg)
                      have hu_oo : u ∈ Set.Ioo (-C.δ) C.δ :=
                        ⟨lt_of_lt_of_le (lt_min (by linarith [C.δ_pos]) (by linarith [hw1.1, hz_lt, hr_lt])) hu.1,
                         lt_trans hu_neg C.δ_pos⟩
                      rw [← hu_eq]
                      refine ⟨?_, fun h => by linarith [C.axisCurve_injOn hu_oo ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩ (h.trans hC0.symm)]⟩
                      rw [← hXy_eq]
                      refine ⟨C.axisCurve_mem_OpenAxisB (abs_lt.mpr hu_oo), ?_⟩
                      rw [← hC0]
                      exact (C.axisCurve_joinedIn ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩ hu_oo).mono
                        (fun _ ⟨s, hs, hs_eq⟩ => hs_eq ▸ C.axisCurve_mem_OpenAxisB (abs_lt.mpr
                          ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr C.δ_pos) hu_oo.1) hs.1,
                           lt_of_le_of_lt hs.2 (max_lt C.δ_pos hu_oo.2)⟩))
                exact ⟨hleft.target_mem, hleft⟩
              have htail_sub : γ '' {t : unitInterval | t₀ < (t : ℝ)} ⊆ X \ {y} := by
                rintro _ ⟨t, ht, rfl⟩; exact ⟨(hγ t).1, hmiss_gt t ht⟩
              have htail_conn : IsConnected (γ '' {t : unitInterval | t₀ < (t : ℝ)}) := by
                have hIoc_conn : IsConnected {t : unitInterval | t₀ < (t : ℝ)} := by
                  let f : ℝ → unitInterval := fun s =>
                    ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
                  have hf_cont : Continuous f :=
                    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
                  have hbij : {t : unitInterval | t₀ < (t : ℝ)} = f '' Set.Ioc t₀ 1 := by
                    ext ⟨t, ht⟩
                    constructor
                    · intro h
                      refine ⟨t, ⟨h, ht.2⟩, Subtype.ext ?_⟩
                      dsimp only [f]
                      rw [min_eq_right ht.2, max_eq_right ht.1]
                    · rintro ⟨s, hs, heq⟩
                      have hs0 : 0 ≤ s := le_trans ht0_mem.1 hs.1.le
                      have hval : s = t := by
                        have hv := congrArg Subtype.val heq
                        dsimp only [f] at hv
                        rwa [min_eq_right hs.2, max_eq_right hs0] at hv
                      exact hval ▸ hs.1
                  rw [hbij]
                  exact (isConnected_Ioc ht0_lt1).image f hf_cont.continuousOn
                exact hIoc_conn.image γ γ.continuous.continuousOn
              have hsubL := connected_subset_side_of_inter hLRd (by rwa [hXy_eq]) hLo hRo
                (by rwa [hXy_eq]) htail_conn
                ⟨C.axisCurve w₁, ⟨⟨t₁, ht1_mem⟩, ht1_gt, hγt1_eq.symm⟩, hw1_SL⟩
              have hsb_in_L := hsubL ⟨1, ht0_lt1, γ.target⟩
              have hsb_in_R : st.mid sb ∈ SR := ⟨hsb_R.target_mem, hsb_R⟩
              exact Set.disjoint_left.mp hLRd hsb_in_L hsb_in_R
            · exact ⟨w₁, ⟨hpos, hw1.2⟩, hγt1_eq⟩
          -- Now `γ '' {t | t₀ < t}` is connected, misses `y` and `y'`, meets `U_J` (at `t₁`) and `(Icc 0 z)ᶜ` (at `1`)!
          have htail_conn : IsConnected (γ '' {t : unitInterval | t₀ < (t : ℝ)}) := by
            have hIoc_conn : IsConnected {t : unitInterval | t₀ < (t : ℝ)} := by
              let f : ℝ → unitInterval := fun s =>
                ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
              have hf_cont : Continuous f :=
                (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
              have hbij : {t : unitInterval | t₀ < (t : ℝ)} = f '' Set.Ioc t₀ 1 := by
                ext ⟨t, ht⟩
                constructor
                · intro h
                  refine ⟨t, ⟨h, ht.2⟩, Subtype.ext ?_⟩
                  dsimp only [f]
                  rw [min_eq_right ht.2, max_eq_right ht.1]
                · rintro ⟨s, hs, heq⟩
                  have hs0 : 0 ≤ s := le_trans ht0_mem.1 hs.1.le
                  have hval : s = t := by
                    have hv := congrArg Subtype.val heq
                    dsimp only [f] at hv
                    rwa [min_eq_right hs.2, max_eq_right hs0] at hv
                  exact hval ▸ hs.1
              rw [hbij]
              exact (isConnected_Ioc ht0_lt1).image f hf_cont.continuousOn
            exact hIoc_conn.image γ γ.continuous.continuousOn
          have hcov : γ '' {t : unitInterval | t₀ < (t : ℝ)} ⊆ U_J ∪ (C.axisCurve '' Set.Icc 0 z)ᶜ := by
            rintro _ ⟨t, ht, rfl⟩
            by_cases hcl : γ t ∈ C.axisCurve '' Set.Icc 0 z
            · left
              rcases hcl with ⟨w, hw, hw_eq⟩
              have hw_gt0 : 0 < w := lt_of_le_of_ne hw.1 fun h0 =>
                hmiss_gt t ht (hw_eq.symm.trans (by rw [← h0, hC0]))
              have hw_ltz : w < z := lt_of_le_of_ne hw.2 fun hz' =>
                (hγ t).2 (hw_eq.symm.trans (by rw [hz']))
              exact (mem_of_eq_set hUJax.symm ⟨w, ⟨hw_gt0, hw_ltz⟩, hw_eq⟩).1
            · exact Or.inr hcl
          have hne1 : (γ '' {t : unitInterval | t₀ < (t : ℝ)} ∩ U_J).Nonempty :=
            ⟨γ ⟨t₁, ht1_mem⟩, ⟨⟨t₁, ht1_mem⟩, ht1_gt, rfl⟩, (mem_of_eq_set hUJax.symm hγt1_in_J).1⟩
          have hsb_not_Icc : st.mid sb ∉ C.axisCurve '' Set.Icc 0 z := by
            rintro ⟨w, hw, hweq⟩
            exact hsb_notI ⟨w, ⟨by linarith [hw.1, hr_pos], lt_of_le_of_lt hw.2 hz_lt⟩, hweq⟩
          have hne2 : (γ '' {t : unitInterval | t₀ < (t : ℝ)} ∩ (C.axisCurve '' Set.Icc 0 z)ᶜ).Nonempty :=
            ⟨st.mid sb, ⟨1, ht0_lt1, γ.target⟩, hsb_not_Icc⟩
          obtain ⟨q, ⟨t, _, rfl⟩, hqU, hqC⟩ :=
            htail_conn.isPreconnected U_J (C.axisCurve '' Set.Icc 0 z)ᶜ hUJo hJ_cl.isOpen_compl hcov hne1 hne2
          have hqJ : γ t ∈ C.axisCurve '' Set.Ioo 0 z := mem_of_eq_set hUJax ⟨hqU, (hγ t).1.1⟩
          rcases hqJ with ⟨w, hw, hweq⟩
          exact hqC ⟨w, ⟨hw.1.le, hw.2.le⟩, hweq⟩
        -- Symmetric check for `z ∈ Ioo (-r) 0` (same proof reflected!)
        have hstep_neg : ∀ (sa sb : StubIdx F_cor) (z : ℝ) (hz_gt : -r < z) (hz_neg : z < 0),
            let y' := C.axisCurve z
            JoinedIn (X \ {y}) (C.axisCurve (C.δ / 2)) (st.mid sa) →
            JoinedIn (X \ {y}) (C.axisCurve (-C.δ / 2)) (st.mid sb) →
            st.mid sb ∉ C.axisCurve '' Set.Ioo (-r) r →
            ¬ JoinedIn (X \ {y'}) (st.mid sa) (st.mid sb) := by
          intro sa sb z hz_gt hz_neg y' hsa_R hsb_L hsb_notI ⟨γ, hγ⟩
          have hhit_ne : {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, γ ⟨t, ht⟩ = y}.Nonempty := by
            by_contra hempty
            have hmiss : ∀ t : unitInterval, γ t ≠ y := fun t ht => hempty ⟨t.1, t.2, ht⟩
            have hj_ab : JoinedIn (X \ {y}) (st.mid sa) (st.mid sb) := ⟨γ, fun t => ⟨(hγ t).1, hmiss t⟩⟩
            have hLR_join : JoinedIn (X \ {y}) (C.axisCurve (-C.δ / 2)) (C.axisCurve (C.δ / 2)) :=
              (hsb_L.trans hj_ab.symm).trans hsa_R.symm
            have hR_in_L : C.axisCurve (C.δ / 2) ∈ SL :=
              ⟨mem_of_eq_set hLRu (Or.inr hR), hLR_join⟩
            exact Set.disjoint_left.mp hLRd hR_in_L hR
          let T_hit : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, γ ⟨t, ht⟩ = y}
          have hT_bdd : BddAbove T_hit := ⟨1, fun _ ⟨ht, _⟩ => ht.2⟩
          let t₀ : ℝ := sSup T_hit
          have ht0_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
            have ⟨t, ht, hty⟩ := hhit_ne
            exact ⟨le_trans ht.1 (le_csSup hT_bdd ⟨ht, hty⟩), csSup_le hhit_ne fun _ ⟨hu, _⟩ => hu.2⟩
          have hT_cl : IsClosed T_hit := by
            have heq : T_hit = Subtype.val '' {t : unitInterval | γ t = y} := by
              ext t; constructor
              · rintro ⟨ht, h⟩; exact ⟨⟨t, ht⟩, h, rfl⟩
              · rintro ⟨⟨t, ht⟩, h, rfl⟩; exact ⟨ht, h⟩
            rw [heq]
            exact ((isCompact_univ.of_isClosed_subset (isClosed_eq γ.continuous continuous_const)
              (Set.subset_univ _)).image continuous_subtype_val).isClosed
          have hγ_t0 : γ ⟨t₀, ht0_mem⟩ = y := by
            rcases hT_cl.csSup_mem hhit_ne hT_bdd with ⟨_, h⟩; exact h
          have ht0_lt1 : t₀ < 1 := lt_of_le_of_ne ht0_mem.2 fun h1 => by
            have h1' : (⟨t₀, ht0_mem⟩ : unitInterval) = 1 := Subtype.ext h1
            rw [h1', γ.target] at hγ_t0
            exact hsb_L.target_mem.2 hγ_t0
          have hmiss_gt : ∀ t : unitInterval, t₀ < (t : ℝ) → γ t ≠ y := fun t ht hty => by
            have hle : (t : ℝ) ≤ t₀ := le_csSup hT_bdd ⟨t.2, hty⟩; linarith
          obtain ⟨U_J, hUJo, _, hUJax⟩ := C.exists_open_inter_axisCurve (a := z) (b := 0)
            (by linarith [hz_gt, hr_lt]) (by linarith [C.δ_pos])
          have hJ_cl : IsClosed (C.axisCurve '' Set.Icc z 0) :=
            (isCompact_Icc.image_of_continuousOn (C.axisCurve_continuousOn.mono fun w hw =>
              ⟨by linarith [hw.1, hz_gt, hr_lt], by linarith [hw.2, C.δ_pos]⟩)).isClosed
          obtain ⟨U_z, hUzo, _, hUzax⟩ := C.exists_open_inter_axisCurve (a := z) (b := -z)
            (by linarith [hz_gt, hr_lt]) (by linarith [hz_gt, hr_lt])
          have hpre : γ ⁻¹' U_z ∈ 𝓝 (⟨t₀, ht0_mem⟩ : unitInterval) :=
            γ.continuous.continuousAt.preimage_mem_nhds
              (hUzo.mem_nhds (by rw [hγ_t0]; exact (mem_of_eq_set hUzax.symm ⟨0, ⟨hz_neg, neg_pos.mpr hz_neg⟩, hC0⟩).1))
          obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hpre
          let t₁ : ℝ := min ((t₀ + 1) / 2) (t₀ + η / 2)
          have ht1_gt : t₀ < t₁ := lt_min (by linarith) (by linarith)
          have ht1_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht0_mem.1 ht1_gt.le, le_trans (min_le_left _ _) (by linarith)⟩
          have ht1_ball : (⟨t₁, ht1_mem⟩ : unitInterval) ∈ Metric.ball (⟨t₀, ht0_mem⟩ : unitInterval) η := by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr ht1_gt)]
            linarith [min_le_right ((t₀ + 1) / 2) (t₀ + η / 2)]
          have hγt1_Uz : γ ⟨t₁, ht1_mem⟩ ∈ C.axisCurve '' Set.Ioo z (-z) :=
            mem_of_eq_set hUzax ⟨hη ht1_ball, (hγ ⟨t₁, ht1_mem⟩).1.1⟩
          rcases hγt1_Uz with ⟨w₁, hw1, hγt1_eq⟩
          have hw1_ne0 : w₁ ≠ 0 := fun h0 => by
            subst h0; exact hmiss_gt ⟨t₁, ht1_mem⟩ ht1_gt (hγt1_eq.symm.trans hC0)
          have htail_conn : IsConnected (γ '' {t : unitInterval | t₀ < (t : ℝ)}) := by
            have hIoc_conn : IsConnected {t : unitInterval | t₀ < (t : ℝ)} := by
              let f : ℝ → unitInterval := fun s =>
                ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
              have hf_cont : Continuous f :=
                (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
              have hbij : {t : unitInterval | t₀ < (t : ℝ)} = f '' Set.Ioc t₀ 1 := by
                ext ⟨t, ht⟩
                constructor
                · intro h
                  refine ⟨t, ⟨h, ht.2⟩, Subtype.ext ?_⟩
                  dsimp only [f]
                  rw [min_eq_right ht.2, max_eq_right ht.1]
                · rintro ⟨s, hs, heq⟩
                  have hs0 : 0 ≤ s := le_trans ht0_mem.1 hs.1.le
                  have hval : s = t := by
                    have hv := congrArg Subtype.val heq
                    dsimp only [f] at hv
                    rwa [min_eq_right hs.2, max_eq_right hs0] at hv
                  exact hval ▸ hs.1
              rw [hbij]
              exact (isConnected_Ioc ht0_lt1).image f hf_cont.continuousOn
            exact hIoc_conn.image γ γ.continuous.continuousOn
          have hγt1_in_J : γ ⟨t₁, ht1_mem⟩ ∈ C.axisCurve '' Set.Ioo z 0 := by
            rcases lt_or_gt_of_ne hw1_ne0 with hneg | hpos
            · exact ⟨w₁, ⟨hw1.1, hneg⟩, hγt1_eq⟩
            · exfalso
              have hw1_SR : C.axisCurve w₁ ∈ SR := by
                have hright : JoinedIn (X \ {y}) (C.axisCurve (C.δ / 2)) (C.axisCurve w₁) :=
                  (C.axisCurve_joinedIn ⟨by linarith [C.δ_pos], by linarith [C.δ_pos]⟩
                    ⟨by linarith [hw1.1, hz_gt, hr_lt], by linarith [hw1.2, hz_gt, hr_lt]⟩).mono
                    fun _ ⟨u, hu, hu_eq⟩ => by
                      have hu_pos : 0 < u := lt_of_lt_of_le (lt_min (by linarith [C.δ_pos]) hpos) hu.1
                      have hu_oo : u ∈ Set.Ioo (-C.δ) C.δ :=
                        ⟨lt_trans (neg_lt_zero.mpr C.δ_pos) hu_pos,
                         lt_of_le_of_lt hu.2 (max_lt (by linarith [C.δ_pos]) (by linarith [hw1.2, hz_gt, hr_lt]))⟩
                      rw [← hu_eq]
                      refine ⟨?_, fun h => by linarith [C.axisCurve_injOn hu_oo ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩ (h.trans hC0.symm)]⟩
                      rw [← hXy_eq]
                      refine ⟨C.axisCurve_mem_OpenAxisB (abs_lt.mpr hu_oo), ?_⟩
                      rw [← hC0]
                      exact (C.axisCurve_joinedIn ⟨neg_lt_zero.mpr C.δ_pos, C.δ_pos⟩ hu_oo).mono
                        (fun _ ⟨s, hs, hs_eq⟩ => hs_eq ▸ C.axisCurve_mem_OpenAxisB (abs_lt.mpr
                          ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr C.δ_pos) hu_oo.1) hs.1,
                           lt_of_le_of_lt hs.2 (max_lt C.δ_pos hu_oo.2)⟩))
                exact ⟨hright.target_mem, hright⟩
              have htail_sub : γ '' {t : unitInterval | t₀ < (t : ℝ)} ⊆ X \ {y} := by
                rintro _ ⟨t, ht, rfl⟩; exact ⟨(hγ t).1, hmiss_gt t ht⟩
              have hsubR := connected_subset_side_of_inter hLRd.symm
                (by rw [Set.union_comm, hXy_eq]; exact hLRu) hRo hLo (by rwa [hXy_eq]) htail_conn
                ⟨C.axisCurve w₁, ⟨⟨t₁, ht1_mem⟩, ht1_gt, hγt1_eq.symm⟩, hw1_SR⟩
              have hsb_in_R := hsubR ⟨1, ht0_lt1, γ.target⟩
              have hsb_in_L : st.mid sb ∈ SL := ⟨hsb_L.target_mem, hsb_L⟩
              exact Set.disjoint_left.mp hLRd hsb_in_L hsb_in_R
          have hcov : γ '' {t : unitInterval | t₀ < (t : ℝ)} ⊆ U_J ∪ (C.axisCurve '' Set.Icc z 0)ᶜ := by
            rintro _ ⟨t, ht, rfl⟩
            by_cases hcl : γ t ∈ C.axisCurve '' Set.Icc z 0
            · left
              rcases hcl with ⟨w, hw, hw_eq⟩
              have hw_gtz : z < w := lt_of_le_of_ne hw.1 fun hz' =>
                (hγ t).2 (hw_eq.symm.trans (by rw [← hz']))
              have hw_lt0 : w < 0 := lt_of_le_of_ne hw.2 fun h0 =>
                hmiss_gt t ht (hw_eq.symm.trans (by rw [h0, hC0]))
              exact (mem_of_eq_set hUJax.symm ⟨w, ⟨hw_gtz, hw_lt0⟩, hw_eq⟩).1
            · exact Or.inr hcl
          have hsb_not_Icc : st.mid sb ∉ C.axisCurve '' Set.Icc z 0 := by
            rintro ⟨w, hw, hweq⟩
            exact hsb_notI ⟨w, ⟨lt_of_lt_of_le hz_gt hw.1, by linarith [hw.2, hr_pos]⟩, hweq⟩
          obtain ⟨q, ⟨t, _, rfl⟩, hqU, hqC⟩ :=
            htail_conn.isPreconnected U_J (C.axisCurve '' Set.Icc z 0)ᶜ hUJo hJ_cl.isOpen_compl hcov
              ⟨γ ⟨t₁, ht1_mem⟩, ⟨⟨t₁, ht1_mem⟩, ht1_gt, rfl⟩, (mem_of_eq_set hUJax.symm hγt1_in_J).1⟩
              ⟨st.mid sb, ⟨1, ht0_lt1, γ.target⟩, hsb_not_Icc⟩
          rcases mem_of_eq_set hUJax ⟨hqU, (hγ t).1.1⟩ with ⟨w, hw, hweq⟩
          exact hqC ⟨w, ⟨hw.1.le, hw.2.le⟩, hweq⟩
        -- Since `mid s₁, mid s₂ ∈ X \ {y}` are NOT joined in `X \ {y}`, they lie on opposite sides of `y`!
        have hm1_Xy : st.mid s₁ ∈ X \ {y} := ⟨mem_axisComp_self hm1_ax, hy_ne1.symm⟩
        have hm2_Xy : st.mid s₂ ∈ X \ {y} := ⟨⟨st.openInner_subset_OpenAxisB s₂ (st.mid_mem_openInner s₂), hj12⟩, hy_ne2.symm⟩
        refine ⟨U_r, hUro, (mem_of_eq_set hUrax.symm ⟨0, ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩, hC0⟩).1, fun x ⟨hxU, hxX⟩ => ?_⟩
        rcases mem_of_eq_set hUrax ⟨hxU, hxX.1⟩ with ⟨z, hz, rfl⟩
        refine Or.inl (Or.inr ⟨hxX, ?_⟩)
        rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
        · rcases mem_of_eq_set hLRu.symm hm1_Xy with hm1L | hm1R
          · rcases mem_of_eq_set hLRu.symm hm2_Xy with hm2L | hm2R
            · exact absurd (hm1L.2.symm.trans hm2L.2) hyB
            · exact fun hj => hstep_neg s₂ s₁ z hz.1 hz_neg hm2R.2 hm1L.2 hm1_not_Ur hj.symm
          · rcases mem_of_eq_set hLRu.symm hm2_Xy with hm2L | hm2R
            · exact hstep_neg s₁ s₂ z hz.1 hz_neg hm1R.2 hm2L.2 hm2_not_Ur
            · exact absurd (hm1R.2.symm.trans hm2R.2) hyB
        · rwa [hC0]
        · rcases mem_of_eq_set hLRu.symm hm1_Xy with hm1L | hm1R
          · rcases mem_of_eq_set hLRu.symm hm2_Xy with hm2L | hm2R
            · exact absurd (hm1L.2.symm.trans hm2L.2) hyB
            · exact hstep_pos s₁ s₂ z hz_pos hz.2 hm1L.2 hm2R.2 hm2_not_Ur
          · rcases mem_of_eq_set hLRu.symm hm2_Xy with hm2L | hm2R
            · exact fun hj => hstep_pos s₂ s₁ z hz_pos hz.2 hm2L.2 hm1R.2 hm1_not_Ur hj.symm
            · exact absurd (hm1R.2.symm.trans hm2R.2) hyB
      · exact ⟨U2, hU2o, (mem_of_eq_set hU2.symm hy2).1, fun z ⟨hzU, hzX⟩ =>
          Or.inr (mem_of_eq_set hU2 ⟨hzU, hzX.1⟩)⟩
    choose U hUo hyU hUsub using hpt
    refine ⟨⋃ y, ⋃ hy : y ∈ W, U y hy, isOpen_iUnion fun y => isOpen_iUnion fun hy => hUo y hy, ?_⟩
    ext z; constructor
    · rintro ⟨hzU, hzX⟩
      rcases Set.mem_iUnion₂.mp hzU with ⟨y, hy, hzUy⟩
      exact hUsub y hy ⟨hzUy, hzX⟩
    · intro hzW
      exact ⟨Set.mem_iUnion₂.mpr ⟨z, hzW, hyU z hzW⟩, hW_sub_X hzW⟩
  -- Step 3: `W` is nonempty clopen in connected `X`, so `X = W`!
  have hX_eq_W : X = W := by
    obtain ⟨U, hUo, hUW⟩ := hW_open
    obtain ⟨V, hVo, hVW⟩ := hW_closed
    apply Set.Subset.antisymm _ hW_sub_X
    intro x hxX
    by_contra hx_notW
    have hcov : X ⊆ U ∪ V := fun z hzX => by
      by_cases hzW : z ∈ W
      · exact Or.inl (mem_of_eq_set hUW.symm hzW).1
      · exact Or.inr (mem_of_eq_set hVW.symm ⟨hzX, hzW⟩).1
    have hne1 : (X ∩ U).Nonempty :=
      ⟨st.mid s₁, mem_axisComp_self hm1_ax, (mem_of_eq_set hUW.symm (Or.inl (Or.inl (st.mid_mem_openInner s₁)))).1⟩
    have hne2 : (X ∩ V).Nonempty := ⟨x, hxX, (mem_of_eq_set hVW.symm ⟨hxX, hx_notW⟩).1⟩
    obtain ⟨z, hzX, hzU, hzV⟩ := hX_conn.isPreconnected U V hUo hVo hcov hne1 hne2
    exact (mem_of_eq_set hVW ⟨hzV, hzX⟩).2 (mem_of_eq_set hUW ⟨hzU, hzX⟩)
  -- Step 4: `mid s₃ ∈ X = W`, yet `mid s₃ ∉ openInner s₁ ∪ openInner s₂` AND `mid s₃ ∉ Between`!
  have hm3_W : st.mid s₃ ∈ W := mem_of_eq_set hX_eq_W ⟨st.openInner_subset_OpenAxisB s₃ (st.mid_mem_openInner s₃), hj13⟩
  have hm3_not1 : st.mid s₃ ∉ st.openInner s₁ := fun h =>
    Set.disjoint_left.mp (st.rays_disjoint h13)
      (by rcases h with ⟨t, ht, heq⟩; exact ⟨t, ⟨ht.1, lt_trans ht.2 (by norm_num)⟩, heq⟩)
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hm3_not2 : st.mid s₃ ∉ st.openInner s₂ := fun h =>
    Set.disjoint_left.mp (st.rays_disjoint h23)
      (by rcases h with ⟨t, ht, heq⟩; exact ⟨t, ⟨ht.1, lt_trans ht.2 (by norm_num)⟩, heq⟩)
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hm3_B : ¬ JoinedIn (X \ {st.mid s₃}) (st.mid s₁) (st.mid s₂) := by
    rcases hm3_W with (h1 | hB) | h2
    · exact absurd h1 hm3_not1
    · exact hB.2
    · exact absurd h2 hm3_not2
  -- Yet at `tip s₃`, `openInner s₃` is one side and BOTH `mid s₁, mid s₂` lie in the OTHER side!
  obtain ⟨SL, SR, hLne, hRne, hLpc, hRpc, _, _, hdisj, hunion, hLo, hRo⟩ :=
    exists_cut_axisComp (st.tip_mem_OpenAxisB s₃)
  rw [hX_eq3] at hunion
  have hm1_not3 : st.mid s₁ ∉ st.openInner s₃ := fun h =>
    Set.disjoint_left.mp (st.rays_disjoint h13) ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
      (by rcases h with ⟨t, ht, heq⟩; exact ⟨t, ⟨ht.1, lt_trans ht.2 (by norm_num)⟩, heq⟩)
  have hm2_not3 : st.mid s₂ ∉ st.openInner s₃ := fun h =>
    Set.disjoint_left.mp (st.rays_disjoint h23) ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
      (by rcases h with ⟨t, ht, heq⟩; exact ⟨t, ⟨ht.1, lt_trans ht.2 (by norm_num)⟩, heq⟩)
  have hm1_sub : st.mid s₁ ∈ X \ {st.tip s₃} :=
    ⟨mem_axisComp_self hm1_ax, fun h => st.tip_not_mem_openInner s₃ s₁ (Set.mem_singleton_iff.mp h ▸ st.mid_mem_openInner s₁)⟩
  have hm2_sub : st.mid s₂ ∈ X \ {st.tip s₃} :=
    ⟨⟨st.openInner_subset_OpenAxisB s₂ (st.mid_mem_openInner s₂), hj12⟩,
     fun h => st.tip_not_mem_openInner s₃ s₂ (Set.mem_singleton_iff.mp h ▸ st.mid_mem_openInner s₂)⟩
  rcases st.openInner_eq_side_of_tip s₃ hLne hRne hLpc hRpc hdisj (by rwa [hX_eq3]) hLo hRo with hLeq | hReq
  · have h1R : st.mid s₁ ∈ SR := (mem_of_eq_set hunion.symm hm1_sub).resolve_left (by rwa [← hLeq])
    have h2R : st.mid s₂ ∈ SR := (mem_of_eq_set hunion.symm hm2_sub).resolve_left (by rwa [← hLeq])
    exact hm3_B ((hRpc.joinedIn _ h1R _ h2R).mono fun x hx =>
      ⟨(mem_of_eq_set hunion (Or.inr hx)).1, fun h => Set.disjoint_left.mp hdisj
        (mem_of_eq_set hLeq (Set.mem_singleton_iff.mp h ▸ st.mid_mem_openInner s₃)) hx⟩)
  · have h1L : st.mid s₁ ∈ SL := (mem_of_eq_set hunion.symm hm1_sub).resolve_right (by rwa [← hReq])
    have h2L : st.mid s₂ ∈ SL := (mem_of_eq_set hunion.symm hm2_sub).resolve_right (by rwa [← hReq])
    exact hm3_B ((hLpc.joinedIn _ h1L _ h2L).mono fun x hx =>
      ⟨(mem_of_eq_set hunion (Or.inl hx)).1, fun h => Set.disjoint_left.mp hdisj hx
        (mem_of_eq_set hReq (Set.mem_singleton_iff.mp h ▸ st.mid_mem_openInner s₃))⟩)

/-- Unique partner stub sharing the same `OpenAxisB S` path-component as `s`. -/
def partner (s : StubIdx F_cor) : StubIdx F_cor :=
  (st.exists_other_stub_in_comp s).choose

theorem partner_ne (s : StubIdx F_cor) : st.partner s ≠ s :=
  (st.exists_other_stub_in_comp s).choose_spec.1

theorem partner_joined (s : StubIdx F_cor) :
    JoinedIn (OpenAxisB S) (st.mid s) (st.mid (st.partner s)) :=
  (st.exists_other_stub_in_comp s).choose_spec.2

theorem partner_unique {s s' : StubIdx F_cor} (hne : s' ≠ s)
    (hj : JoinedIn (OpenAxisB S) (st.mid s) (st.mid s')) : s' = st.partner s := by
  by_contra hne'
  exact st.at_most_two_stubs_in_comp (st.partner_ne s).symm hne.symm (Ne.symm hne')
    (st.partner_joined s) hj

theorem partner_invol (s : StubIdx F_cor) : st.partner (st.partner s) = s :=
  (st.partner_unique (st.partner_ne s).symm (st.partner_joined s).symm).symm

theorem partner_dir_eq_pm (s : StubIdx F_cor) :
    st.dir s = st.dir (st.partner s) ∨ st.dir s = (-(st.dir (st.partner s)).1, -(st.dir (st.partner s)).2) := by
  have hconn := (isPathConnected_axisComp (st.openInner_subset_OpenAxisB s (st.mid_mem_openInner s))).isConnected
  exact hasAxisDir_connected_eq_pm (axisComp_subset_OpenAxisB S _) hconn
    (mem_axisComp_self (st.openInner_subset_OpenAxisB s (st.mid_mem_openInner s)))
    ⟨st.openInner_subset_OpenAxisB _ (st.mid_mem_openInner _), st.partner_joined s⟩
    (st.φ_dir s (1 / 4) ⟨by norm_num, by norm_num⟩)
    (st.φ_dir (st.partner s) (1 / 4) ⟨by norm_num, by norm_num⟩)

/-- **No Alternating `(partner, stubFlip)` Cycle Theorem:**
There is no cycle of distinct stubs `seq : Fin (2 * k) → StubIdx F_cor` (`k ≥ 1`) avoiding
`{end01, end10}` that alternates `partner` and `stubFlip`. -/
theorem no_alternating_cycle {k : ℕ} (hk : 1 ≤ k) (seq : Fin (2 * k) → StubIdx F_cor)
    (hinj : Function.Injective seq)
    (hno_end : ∀ i, seq i ≠ .end01 ∧ seq i ≠ .end10)
    (hp : ∀ i : Fin k, seq ⟨2 * i.1 + 1, by omega⟩ = st.partner (seq ⟨2 * i.1, by omega⟩))
    (hf : ∀ i : Fin k, seq ⟨(2 * i.1 + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
      stubFlip (seq ⟨2 * i.1 + 1, by omega⟩)) : False := by
  let s₀ : StubIdx F_cor := seq ⟨0, by omega⟩
  let s₁ : StubIdx F_cor := seq ⟨1, by omega⟩
  have hs1_eq : s₁ = st.partner s₀ := hp ⟨0, by omega⟩
  let y : BAll S := st.tip s₀
  obtain ⟨q₀, v, C, hC0⟩ := exists_openAxisSliceChart_at S (st.tip_mem_OpenAxisB s₀)
  obtain ⟨hL, hR, hLpc, hRpc, _, _, hdisj, hunion, hLo, hRo⟩ := cut_axisComp_chart C
  rw [hC0] at hL hR hLpc hRpc hdisj hunion hLo hRo
  -- Walk from `mid s₁` to `mid s₀` inside `BAllBdySet S \ {y}` using the rest of the cycle!
  have hwalk : ∀ m : ℕ, (hm : m < k) →
      JoinedIn (BAllBdySet S \ {y}) (st.mid s₁) (st.mid (seq ⟨(2 * m + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : seq ⟨(2 * 0 + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ = stubFlip s₁ := hf ⟨0, by omega⟩
      rw [h0]
      exact (st.flip_join s₁ (hno_end ⟨1, by omega⟩).1 (hno_end ⟨1, by omega⟩).2).mono
        fun x hx => ⟨hx.1, fun hy_eq => hx.2 ⟨s₀, hy_eq.symm⟩⟩
    | succ r ihr =>
      intro hr
      have hprev := ihr (by omega)
      have hmod_r : (2 * r + 2) % (2 * k) = 2 * (r + 1) := Nat.mod_eq_of_lt (by omega)
      have hidx : (⟨(2 * r + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨2 * (r + 1), by omega⟩ := Fin.ext hmod_r
      rw [hidx] at hprev
      let sa := seq ⟨2 * (r + 1), by omega⟩
      let sb := seq ⟨2 * (r + 1) + 1, by omega⟩
      have hsb_eq : sb = st.partner sa := hp ⟨r + 1, hr⟩
      -- `sa ∉ {s₀, s₁}` so `AxisComp S (mid sa)` misses `y = tip s₀`!
      have hsa_ne0 : sa ≠ s₀ := fun h => by
        have := hinj h; simp only [Fin.mk.injEq] at this; omega
      have hsa_ne1 : sa ≠ s₁ := fun h => by
        have := hinj h; simp only [Fin.mk.injEq] at this; omega
      have hcomp_miss : y ∉ AxisComp S (st.mid sa) := fun hy_in => by
        have hj0a : JoinedIn (OpenAxisB S) (st.mid s₀) (st.mid sa) :=
          (st.mid_mem_axisComp_tip s₀).2.symm.trans hy_in.2.symm
        have heq := st.partner_unique hsa_ne0 hj0a
        exact hsa_ne1 (heq.trans hs1_eq.symm)
      have hj_ab : JoinedIn (BAllBdySet S \ {y}) (st.mid sa) (st.mid sb) := by
        have hj_open : JoinedIn (AxisComp S (st.mid sa)) (st.mid sa) (st.mid sb) :=
          (isPathConnected_axisComp (st.openInner_subset_OpenAxisB sa (st.mid_mem_openInner sa))).joinedIn
            (st.mid sa) (mem_axisComp_self (st.openInner_subset_OpenAxisB sa (st.mid_mem_openInner sa)))
            (st.mid sb) ⟨st.openInner_subset_OpenAxisB sb (st.mid_mem_openInner sb), hsb_eq ▸ st.partner_joined sa⟩
        exact hj_open.mono fun x hx => ⟨OpenAxisB_subset_BAllBdySet S hx.1, fun h => hcomp_miss (h ▸ hx)⟩
      have hj_flip : JoinedIn (BAllBdySet S \ {y}) (st.mid sb)
          (st.mid (seq ⟨(2 * (r + 1) + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩)) := by
        rw [hf ⟨r + 1, hr⟩]
        exact (st.flip_join sb (hno_end ⟨2 * (r + 1) + 1, by omega⟩).1
          (hno_end ⟨2 * (r + 1) + 1, by omega⟩).2).mono
          fun x hx => ⟨hx.1, fun hy_eq => hx.2 ⟨s₀, hy_eq.symm⟩⟩
      exact (hprev.trans hj_ab).trans hj_flip
  have hback_s0 : JoinedIn (BAllBdySet S \ {y}) (st.mid s₁) (st.mid s₀) := by
    have h := hwalk (k - 1) (by omega)
    have hmod : (2 * (k - 1) + 2) % (2 * k) = 0 := by
      have heq : 2 * (k - 1) + 2 = 2 * k := by omega
      rw [heq, Nat.mod_self]
    have hidx : (⟨(2 * (k - 1) + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
        ⟨0, by omega⟩ := Fin.ext hmod
    rw [hidx] at h
    exact h
  -- Yet `mid s₀` and `mid s₁` lie in OPPOSITE sides `SideL, SideR` of `y = C.axisCurve 0`!
  have hms0_in : st.mid s₀ ∈ st.openInner s₀ := st.mid_mem_openInner s₀
  have hms1_not : st.mid s₁ ∉ st.openInner s₀ := fun h =>
    Set.disjoint_left.mp (st.rays_disjoint (hs1_eq ▸ st.partner_ne s₀).symm)
      (by rcases h with ⟨t, ht, heq⟩; exact ⟨t, ⟨ht.1, lt_trans ht.2 (by norm_num)⟩, heq⟩)
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hms1_sub : st.mid s₁ ∈ AxisComp S y \ {y} :=
    ⟨⟨st.openInner_subset_OpenAxisB s₁ (st.mid_mem_openInner s₁),
      (st.mid_mem_axisComp_tip s₀).2.trans (hs1_eq ▸ st.partner_joined s₀)⟩,
     fun h => by
       have heq : st.mid s₁ = st.tip s₀ := Set.mem_singleton_iff.mp h
       exact st.tip_not_mem_openInner s₀ s₁ (heq ▸ st.mid_mem_openInner s₁)⟩
  have hcontra_sides : ∀ {a b : BAll S},
      JoinedIn (AxisComp S y \ {y}) (C.axisCurve (-C.δ / 2)) a →
      JoinedIn (AxisComp S y \ {y}) (C.axisCurve (C.δ / 2)) b →
      JoinedIn (BAllBdySet S \ {y}) a b → False := fun ha hb hab => by
    have hsub : AxisComp S y \ {y} ⊆ BAllBdySet S \ {y} :=
      fun x hx => ⟨OpenAxisB_subset_BAllBdySet S hx.1.1, hx.2⟩
    have hfull : JoinedIn (BAllBdySet S \ {y}) (C.axisCurve (-C.δ / 2)) (C.axisCurve (C.δ / 2)) :=
      ((ha.mono hsub).trans hab).trans (hb.symm.mono hsub)
    obtain ⟨γ, hγ⟩ := hfull
    exact no_boundary_path_connecting_sides C (z₁ := -C.δ / 2) (z₂ := C.δ / 2)
      (by linarith [C.δ_pos]) (by linarith [C.δ_pos]) (by linarith [C.δ_pos]) (by linarith [C.δ_pos])
      γ γ.continuous (fun t => (hγ t).1)
      (fun t => by rw [← C.axisCurve_zero, hC0]; exact (hγ t).2)
      γ.source γ.target
  rcases st.openInner_eq_side_of_tip s₀ ⟨_, hL⟩ ⟨_, hR⟩ hLpc hRpc hdisj hunion hLo hRo with hLeq | hReq
  · have h0L : st.mid s₀ ∈ {x ∈ AxisComp S y \ {y} |
        JoinedIn (AxisComp S y \ {y}) (C.axisCurve (-C.δ / 2)) x} := mem_of_eq_set hLeq hms0_in
    have h1R : st.mid s₁ ∈ {x ∈ AxisComp S y \ {y} |
        JoinedIn (AxisComp S y \ {y}) (C.axisCurve (C.δ / 2)) x} :=
      (mem_of_eq_set hunion.symm hms1_sub).resolve_left (by rwa [← hLeq])
    exact hcontra_sides h0L.2 h1R.2 hback_s0.symm
  · have h0R : st.mid s₀ ∈ {x ∈ AxisComp S y \ {y} |
        JoinedIn (AxisComp S y \ {y}) (C.axisCurve (C.δ / 2)) x} := mem_of_eq_set hReq hms0_in
    have h1L : st.mid s₁ ∈ {x ∈ AxisComp S y \ {y} |
        JoinedIn (AxisComp S y \ {y}) (C.axisCurve (-C.δ / 2)) x} :=
      (mem_of_eq_set hunion.symm hms1_sub).resolve_right (by rwa [← hReq])
    exact hcontra_sides h1L.2 h0R.2 hback_s0

end StubSystem

/-! ## Section 4: Pure Finite Dihedral-Involution Linearization -/

/-- **Finite Dihedral-Involution Chain Theorem:**
Let `p, f` be involutions on a finite type `α` such that `p` is fixed-point-free, `f` fixes
exactly `{e₁, e₂}` (`e₁ ≠ e₂`), and no alternating `(p, f)`-cycle avoids `{e₁, e₂}`.
Then `α` is linearized by a single bijection `e : Fin (2 * L) ≃ α` (`L ≥ 1`) with
`e 0 = e₁`, `e L = e₂`, `p (e k) = e (2L - 1 - k)`, and `f (e (2L - 1 - k)) = e (k + 1)`. -/
theorem dihedral_single_chain {α : Type*} [Fintype α] [DecidableEq α]
    (p f : α → α) (e₁ e₂ : α) (_he12 : e₁ ≠ e₂)
    (hp_inv : ∀ x, p (p x) = x) (hp_ne : ∀ x, p x ≠ x)
    (hf_inv : ∀ x, f (f x) = x) (hf_fix : ∀ x, f x = x ↔ x = e₁ ∨ x = e₂)
    (hno_cyc : ∀ (k : ℕ), (_hk : 1 ≤ k) → ∀ seq : Fin (2 * k) → α,
      Function.Injective seq →
      (∀ i, seq i ≠ e₁ ∧ seq i ≠ e₂) →
      (∀ i : Fin k, seq ⟨2 * i.1 + 1, by omega⟩ = p (seq ⟨2 * i.1, by omega⟩)) →
      (∀ i : Fin k, seq ⟨(2 * i.1 + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
        f (seq ⟨2 * i.1 + 1, by omega⟩)) → False) :
    ∃ (L : ℕ) (hL : 1 ≤ L) (e : Fin (2 * L) ≃ α),
      e ⟨0, by omega⟩ = e₁ ∧
      e ⟨L, by omega⟩ = e₂ ∧
      (∀ k : Fin (2 * L), p (e k) = e ⟨2 * L - 1 - k.1, by omega⟩) ∧
      (∀ k : Fin (L - 1), f (e ⟨2 * L - 1 - k.1, by omega⟩) = e ⟨k.1 + 1, by have := k.isLt; omega⟩) := by
  classical
  -- Permutation `g := f ∘ p`, inverse `g⁻¹ = p ∘ f`, dihedral relation `p (g^[k] x) = g⁻¹^[k] (p x)`
  let g : Equiv.Perm α :=
    { toFun := fun x => f (p x)
      invFun := fun x => p (f x)
      left_inv := fun x => by simp [hf_inv, hp_inv]
      right_inv := fun x => by simp [hf_inv, hp_inv] }
  have hpg : ∀ (k : ℕ) (x : α), p (g^[k] x) = (g.symm)^[k] (p x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 : p (g (g^[m] x)) = g.symm (p (g^[m] x)) := by
        change p (f (p (g^[m] x))) = p (f (p (g^[m] x))); rfl
      rw [h1, ih]
  have hgg_symm : ∀ (a b : ℕ) (x : α), b ≤ a → (g.symm)^[b] (g^[a] x) = g^[a - b] x := by
    intro a b x hba
    induction b generalizing a with
    | zero => simp
    | succ m ih =>
      have ha_pos : 1 ≤ a := by omega
      have hsplit : a = (a - 1) + 1 := by omega
      rw [Function.iterate_succ_apply, hsplit, Function.iterate_succ_apply', g.symm_apply_apply]
      rw [ih (a - 1) (by omega)]
      congr 1; omega
  -- Minimal period of any `x : α` under `g`
  have hex_period : ∀ x : α, ∃ M : ℕ, 1 ≤ M ∧ g^[M] x = x ∧
      ∀ a b : ℕ, a < M → b < M → g^[a] x = g^[b] x → a = b := by
    intro x
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n] x)
    have hex_pos : ∃ m : ℕ, 0 < m ∧ g^[m] x = x := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · refine ⟨j - i, by omega, ?_⟩
        have h := congrArg (fun y => (g.symm)^[i] y) hij_eq
        rw [hgg_symm i i x le_rfl, Nat.sub_self, Function.iterate_zero_apply,
            hgg_symm j i x hlt.le] at h
        exact h.symm
      · refine ⟨i - j, by omega, ?_⟩
        have h := congrArg (fun y => (g.symm)^[j] y) hij_eq
        rw [hgg_symm i j x hgt.le, hgg_symm j j x le_rfl, Nat.sub_self,
            Function.iterate_zero_apply] at h
        exact h
    let M := Nat.find hex_pos
    have hM := Nat.find_spec hex_pos
    refine ⟨M, hM.1, hM.2, fun a b ha hb hab => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := congrArg (fun y => (g.symm)^[a] y) hab
      rw [hgg_symm a a x le_rfl, Nat.sub_self, Function.iterate_zero_apply,
          hgg_symm b a x hlt.le] at h
      exact Nat.find_min hex_pos (by omega : b - a < M) ⟨by omega, h.symm⟩
    · have h := congrArg (fun y => (g.symm)^[b] y) hab
      rw [hgg_symm a b x hgt.le, hgg_symm b b x le_rfl, Nat.sub_self,
          Function.iterate_zero_apply] at h
      exact Nat.find_min hex_pos (by omega : a - b < M) ⟨by omega, h⟩
  -- Step 1: Analyze the `g`-orbit of `e₁`
  obtain ⟨M, hM1, hMg, hMinj⟩ := hex_period e₁
  have hpe1 : p e₁ = g^[M - 1] e₁ := by
    have hfe1 : f e₁ = e₁ := (hf_fix e₁).mpr (Or.inl rfl)
    have h1 : g.symm e₁ = p e₁ := by change p (f e₁) = p e₁; rw [hfe1]
    rw [← h1]
    have h2 := congrArg g.symm hMg
    have hsplit : M = (M - 1) + 1 := by omega
    rw [hsplit, Function.iterate_succ_apply', g.symm_apply_apply] at h2
    exact h2.symm
  have hp_orbit : ∀ k : ℕ, k < M → p (g^[k] e₁) = g^[M - 1 - k] e₁ := fun k hk => by
    rw [hpg k e₁, hpe1, hgg_symm (M - 1) k e₁ (by omega)]
  have hM_even : M % 2 = 0 := by
    by_contra hodd
    have hm_lt : M / 2 < M := by omega
    have hfix := hp_orbit (M / 2) hm_lt
    have heq : M - 1 - M / 2 = M / 2 := by omega
    rw [heq] at hfix
    exact hp_ne _ hfix
  let L : ℕ := M / 2
  have hML : M = 2 * L := by omega
  have hL1 : 1 ≤ L := by omega
  have hgL_e2 : g^[L] e₁ = e₂ := by
    have hpL : p (g^[L - 1] e₁) = g^[L] e₁ := by
      have h := hp_orbit (L - 1) (by omega)
      have heq : M - 1 - (L - 1) = L := by omega
      rwa [heq] at h
    have hfL : f (g^[L] e₁) = g^[L] e₁ := by
      conv_lhs => rw [← hpL]
      change g (g^[L - 1] e₁) = g^[L] e₁
      rw [← Function.iterate_succ_apply' g]; congr 1; omega
    rcases (hf_fix _).mp hfL with h1 | h2
    · exfalso
      have h0 : g^[0] e₁ = e₁ := rfl
      have := hMinj L 0 (by omega) (by omega) (h1.trans h0.symm)
      omega
    · exact h2
  -- Step 2: Every `z : α` lies in the `g`-orbit of `e₁` (otherwise `z` generates a forbidden cycle!)
  have horb_symm : ∀ (k r : ℕ), k < M → ∃ m < M, g^[m] e₁ = (g.symm)^[r] (g^[k] e₁) := by
    intro k r hk
    induction r with
    | zero => exact ⟨k, hk, rfl⟩
    | succ s ih =>
      rcases ih with ⟨m, hm, hmeq⟩
      rw [Function.iterate_succ_apply', ← hmeq]
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨M - 1, by omega, ?_⟩
        have h := congrArg g.symm hMg
        have hsp : M = (M - 1) + 1 := by omega
        rw [hsp, Function.iterate_succ_apply' g, g.symm_apply_apply] at h
        exact h
      · refine ⟨m - 1, by omega, ?_⟩
        have hsp : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hsp, Function.iterate_succ_apply' g, g.symm_apply_apply]
  have hsurj : ∀ z : α, ∃ k : ℕ, k < 2 * L ∧ g^[k] e₁ = z := by
    intro z
    by_contra hnot
    -- Then the `g`-orbit of `z` misses BOTH `e₁` and `e₂`!
    have hmiss : ∀ n : ℕ, g^[n] z ≠ e₁ ∧ g^[n] z ≠ e₂ := by
      intro n
      constructor
      · intro h1
        have h2 := congrArg (fun y => (g.symm)^[n] y) h1
        rw [hgg_symm n n z le_rfl, Nat.sub_self, Function.iterate_zero_apply] at h2
        obtain ⟨k, hk, hkeq⟩ := horb_symm 0 n (by omega)
        exact hnot ⟨k, by omega, hkeq.trans h2.symm⟩
      · intro h2
        rw [← hgL_e2] at h2
        have h3 := congrArg (fun y => (g.symm)^[n] y) h2
        rw [hgg_symm n n z le_rfl, Nat.sub_self, Function.iterate_zero_apply] at h3
        obtain ⟨k, hk, hkeq⟩ := horb_symm L n (by omega)
        exact hnot ⟨k, by omega, hkeq.trans h3.symm⟩
    obtain ⟨K, hK1, hKg, hKinj⟩ := hex_period z
    -- Show `p (g^[a] z) ≠ g^[b] z` for all `a, b < K`!
    have hp_disj : ∀ a b : ℕ, a < K → b < K → p (g^[a] z) ≠ g^[b] z := by
      intro a b ha hb hpab
      let w : α := g^[a] z
      let d : ℕ := if a ≤ b then b - a else K + b - a
      have hd_lt : d < K := by dsimp only [d]; split_ifs <;> omega
      have hpw : p w = g^[d] w := by
        dsimp only [w, d]
        split_ifs with hab
        · rw [hpab, ← Function.iterate_add_apply]; congr 1; omega
        · rw [hpab, ← Function.iterate_add_apply]
          have hsp : K + b - a + a = b + K := by omega
          rw [hsp, Function.iterate_add_apply, hKg]
      have hpw_k : ∀ k : ℕ, k ≤ d → p (g^[k] w) = g^[d - k] w := fun k hkd => by
        rw [hpg k w, hpw, hgg_symm d k w hkd]
      by_cases hd_even : d % 2 = 0
      · have hfix := hpw_k (d / 2) (by omega)
        have heq : d - d / 2 = d / 2 := by omega
        rw [heq] at hfix
        exact hp_ne _ hfix
      · have hm_lt : d / 2 + 1 ≤ d := by omega
        have hp_step := hpw_k (d / 2) (by omega)
        have heq : d - d / 2 = d / 2 + 1 := by omega
        rw [heq] at hp_step
        have hf_fix_w : f (g^[d / 2 + 1] w) = g^[d / 2 + 1] w := by
          conv_lhs => rw [← hp_step]
          change g (g^[d / 2] w) = g^[d / 2 + 1] w
          rw [← Function.iterate_succ_apply' g]
        have hgw_eq : g^[d / 2 + 1] w = g^[d / 2 + 1 + a] z := by
          dsimp only [w]; rw [← Function.iterate_add_apply]
        rw [hgw_eq] at hf_fix_w
        rcases (hf_fix _).mp hf_fix_w with h1 | h2
        · exact (hmiss _).1 h1
        · exact (hmiss _).2 h2
    -- Also `p (g^[a] z)` misses `{e₁, e₂}` (since `p e₁ = g^[M-1] e₁` and `p e₂ = g^[L-1] e₁`!)
    have hp_miss : ∀ a : ℕ, a < K → p (g^[a] z) ≠ e₁ ∧ p (g^[a] z) ≠ e₂ := by
      intro a _
      constructor
      · intro h1
        have h2 := congrArg p h1; rw [hp_inv, hpe1] at h2
        have h3 := congrArg (fun y => (g.symm)^[a] y) h2
        rw [hgg_symm a a z le_rfl, Nat.sub_self, Function.iterate_zero_apply] at h3
        obtain ⟨k, hk, hkeq⟩ := horb_symm (M - 1) a (by omega)
        exact hnot ⟨k, by omega, hkeq.trans h3.symm⟩
      · intro h2
        have h3 := congrArg p h2; rw [hp_inv, ← hgL_e2] at h3
        have hpL := hp_orbit L (by omega)
        rw [hpL] at h3
        have h4 := congrArg (fun y => (g.symm)^[a] y) h3
        rw [hgg_symm a a z le_rfl, Nat.sub_self, Function.iterate_zero_apply] at h4
        obtain ⟨k, hk, hkeq⟩ := horb_symm (M - 1 - L) a (by omega)
        exact hnot ⟨k, by omega, hkeq.trans h4.symm⟩
    -- Build the forbidden `2K`-cycle `seq (2i) = g^[i] z`, `seq (2i+1) = p (g^[i] z)`!
    let seq : Fin (2 * K) → α := fun idx =>
      if idx.1 % 2 = 0 then g^[idx.1 / 2] z else p (g^[idx.1 / 2] z)
    refine hno_cyc K hK1 seq ?_ ?_ ?_ ?_
    · intro i j hij
      dsimp only [seq] at hij
      split_ifs at hij with hi hj hj
      · have hdiv := hKinj (i.1 / 2) (j.1 / 2) (by omega) (by omega) hij
        exact Fin.ext (by omega)
      · exact absurd hij.symm (hp_disj (j.1 / 2) (i.1 / 2) (by omega) (by omega))
      · exact absurd hij (hp_disj (i.1 / 2) (j.1 / 2) (by omega) (by omega))
      · have h2 := congrArg p hij; simp only [hp_inv] at h2
        have hdiv := hKinj (i.1 / 2) (j.1 / 2) (by omega) (by omega) h2
        exact Fin.ext (by omega)
    · intro i; dsimp only [seq]; split_ifs
      · exact hmiss (i.1 / 2)
      · exact hp_miss (i.1 / 2) (by omega)
    · intro i
      have h1 : (2 * i.1 + 1) % 2 = 1 := by omega
      have h2 : (2 * i.1) % 2 = 0 := by omega
      have h3 : (2 * i.1 + 1) / 2 = i.1 := by omega
      have h4 : (2 * i.1) / 2 = i.1 := by omega
      simp [seq, h1, h2, h3, h4]
    · intro i
      have h1 : (2 * i.1 + 1) % 2 = 1 := by omega
      have h3 : (2 * i.1 + 1) / 2 = i.1 := by omega
      have h2 : ((2 * i.1 + 2) % (2 * K)) % 2 = 0 := by
        by_cases hlt : i.1 + 1 < K
        · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 2 < 2 * K)]; omega
        · have heq : 2 * i.1 + 2 = 2 * K := by omega
          rw [heq, Nat.mod_self]
      dsimp only [seq]
      simp only [h1, h2, h3, ↓reduceIte, one_ne_zero]
      change g^[((2 * i.1 + 2) % (2 * K)) / 2] z = g (g^[i.1] z)
      rw [← Function.iterate_succ_apply' g]
      by_cases hlt : i.1 + 1 < K
      · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 2 < 2 * K)]
        congr 1; omega
      · have heq : 2 * i.1 + 2 = 2 * K := by omega
        have heqK : i.1.succ = K := by omega
        rw [heq, Nat.mod_self, Nat.zero_div, heqK, hKg]; rfl
  -- Step 3: Package bijection `e : Fin (2 * L) ≃ α`
  have hbij : Function.Bijective (fun k : Fin (2 * L) => g^[k.1] e₁) := by
    refine ⟨fun i j hij => Fin.ext (hMinj i.1 j.1 (by omega) (by omega) hij), fun z => ?_⟩
    obtain ⟨k, hk, hkeq⟩ := hsurj z
    exact ⟨⟨k, hk⟩, hkeq⟩
  let e : Fin (2 * L) ≃ α := Equiv.ofBijective (fun k : Fin (2 * L) => g^[k.1] e₁) hbij
  refine ⟨L, hL1, e, rfl, hgL_e2, ?_, ?_⟩
  · intro k
    change p (g^[k.1] e₁) = g^[2 * L - 1 - k.1] e₁
    simpa [hML] using hp_orbit k.1 (by omega)
  · intro k
    change f (g^[2 * L - 1 - k.1] e₁) = g^[k.1 + 1] e₁
    have hp_k : p (g^[k.1] e₁) = g^[2 * L - 1 - k.1] e₁ := by
      simpa [hML] using hp_orbit k.1 (by omega)
    rw [← hp_k]
    change g (g^[k.1] e₁) = g^[k.1 + 1] e₁
    rw [← Function.iterate_succ_apply' g]

/-! ## Section 5: Concrete `StubSystem` Construction for `SmoothVacuumBlackHoleExterior` -/

/-- Closedness of the unbounded-radius end axis `{x 0 = 0, x 3 = 0, x 4 = 0, R₁ ≤ r(x)}` in `S.M`. -/
private theorem isClosed_endAxis01 (S : SmoothVacuumBlackHoleExterior) {R₁ : ℝ} (hR₁ : S.R_end < R₁) :
    IsClosed (S.endChart '' {x : Coord5 | x 0 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ R₁ ≤ spatialRadius x}) := by
  let A : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ R₁ ≤ spatialRadius x}
  let FA : Set S.M := S.endChart '' A
  have hA_dom : A ⊆ endDomain S.R_end := fun _ hx => lt_of_lt_of_le hR₁ hx.2.2.2
  -- Lower bound `g(Φ₁, Φ₁) ≥ r² / 2` along `A` for large `r`
  obtain ⟨C₂, hC₂⟩ := S.endChart_decay 2 2 0
  let C_pos : ℝ := max |C₂| 1
  have hCpos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R_g : ℝ := max (max R₁ 1) (Real.sqrt (2 * C_pos) + 1)
  have hRg_R1 : R₁ ≤ R_g := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRg_one : 1 ≤ R_g := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRg_sq : 2 * C_pos ≤ R_g ^ 2 := by
    have h1 : Real.sqrt (2 * C_pos) ≤ R_g := le_trans (by linarith) (le_max_right _ _)
    have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h2
  have hlow : ∀ x ∈ A, R_g ≤ spatialRadius x →
      spatialRadius x ^ 2 / 2 ≤ S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₁ (S.endChart x)) := by
    intro x hx hxr
    obtain ⟨θ₁, hθ₁⟩ := exists_rotPlane_eq_pos (x 1, x 2)
    let r : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
    have hr_eq : r = spatialRadius x := by
      dsimp only [r, spatialRadius]; rw [hx.2.1, hx.2.2.1]; simp
    let x' : Coord5 := ![0, r, 0, 0, 0]
    have hrot : axialRot5 θ₁ 0 x = x' := by
      ext i; fin_cases i
      · simp [axialRot5, x', hx.1]
      · exact congrArg Prod.fst hθ₁
      · exact congrArg Prod.snd hθ₁
      · simp [axialRot5, x', hx.2.1, hx.2.2.1]
      · simp [axialRot5, x', hx.2.1, hx.2.2.1]
    have hx_dom : x ∈ endDomain S.R_end := hA_dom hx
    have hr_gt : S.R_end < r := hr_eq.symm ▸ hx_dom
    have hr_rad : S.R_end < Real.sqrt (r ^ 2 + 0 ^ 2) := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (lt_trans S.R_end_pos hr_gt).le]; exact hr_gt
    have hx'_rad : spatialRadius x' = r := by
      rw [← hrot, spatialRadius_axialRot5, hr_eq]
    have hinv : S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₁ (S.endChart x)) =
        S.g.form (S.endChart x') (S.Φ₁ (S.endChart x')) (S.Φ₁ (S.endChart x')) := by
      rw [← hrot, S.endChart_axial θ₁ 0 x hx_dom, gΦ₁Φ₁_axial]
    rw [hinv, endChart_Φ₁_eq S hr_rad]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    set g22 := S.g.form (S.endChart x')
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 2 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 2 1))
    have hr_ge1 : 1 ≤ spatialRadius x' := by rw [hx'_rad, hr_eq]; linarith
    have hr_pos : 0 < spatialRadius x' := by linarith
    have hdec : |g22 - 1| ≤ 1 / 2 := by
      have h := hC₂ x' (by rw [hx'_rad]; exact hr_gt)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, show minkowski5 2 2 = 1 by simp [minkowski5],
        Nat.cast_zero, sub_zero] at h
      have hrpow : (spatialRadius x') ^ (-S.α_decay) ≤ (spatialRadius x' ^ 2)⁻¹ := by
        calc (spatialRadius x') ^ (-S.α_decay)
            ≤ (spatialRadius x') ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith [S.α_decay_ge])
          _ = (spatialRadius x' ^ 2)⁻¹ := by rw [Real.rpow_neg hr_pos.le]; norm_cast
      have hsq : 2 * C_pos ≤ spatialRadius x' ^ 2 := by
        rw [hx'_rad, hr_eq]; exact le_trans hRg_sq (by nlinarith [hRg_one])
      calc |g22 - 1| ≤ C₂ * (spatialRadius x') ^ (-S.α_decay) := h
        _ ≤ |C₂| * (spatialRadius x') ^ (-S.α_decay) :=
            mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.rpow_nonneg hr_pos.le _)
        _ ≤ |C₂| * (spatialRadius x' ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hrpow (abs_nonneg C₂)
        _ ≤ C_pos * (2 * C_pos)⁻¹ :=
            mul_le_mul (le_max_left _ _) (inv_anti₀ (by positivity) hsq) (by positivity) hCpos.le
        _ = 1 / 2 := by field_simp [hCpos.ne']
    have hg22 : (1 : ℝ) / 2 ≤ g22 := by linarith [(abs_le.mp hdec).1]
    rw [← hr_eq]; nlinarith [sq_nonneg r]
  -- Show `FAᶜ` is open using a compact closed chart ball around any `p ∉ FA`
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  let e := chartAt Coord5 p
  obtain ⟨ε, hε, hcb⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source (mem_chart_source Coord5 p)))
  let U_p : Set S.M := e.source ∩ e ⁻¹' Metric.ball (e p) (ε / 2)
  let N_p : Set S.M := e.symm '' Metric.closedBall (e p) (ε / 2)
  have hUp_o : IsOpen U_p := e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hp_Up : p ∈ U_p := ⟨mem_chart_source Coord5 p, Metric.mem_ball_self (half_pos hε)⟩
  have hcb_sub : Metric.closedBall (e p) (ε / 2) ⊆ e.target := fun x hx =>
    hcb (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hε)))
  have hNp_c : IsCompact N_p :=
    (isCompact_closedBall (e p) (ε / 2)).image_of_continuousOn (e.continuousOn_invFun.mono hcb_sub)
  have hUp_Np : U_p ⊆ N_p := fun q hq => ⟨e q, Metric.ball_subset_closedBall hq.2, e.left_inv hq.1⟩
  obtain ⟨q_max, _, hq_max⟩ := hNp_c.exists_isMaxOn ⟨p, hUp_Np hp_Up⟩ (continuous_gΦ₁Φ₁ S).continuousOn
  let M_N : ℝ := max (S.g.form q_max (S.Φ₁ q_max) (S.Φ₁ q_max)) 0
  let R_big : ℝ := max R_g (Real.sqrt (2 * M_N + 1) + 1)
  have hRbig_pos : 0 < R_big := lt_of_lt_of_le (by linarith [hRg_one]) (le_max_left _ _)
  let K_box : Set Coord5 := {x ∈ A | spatialRadius x ≤ R_big}
  have hrad_cont : Continuous spatialRadius := by
    unfold spatialRadius; exact Real.continuous_sqrt.comp (by fun_prop)
  have hKbox_c : IsCompact K_box := by
    have hpi : IsCompact (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-R_big) R_big) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hpi.of_isClosed_subset
      (((isClosed_eq (continuous_apply (0 : Fin 5)) continuous_const).inter
        ((isClosed_eq (continuous_apply (3 : Fin 5)) continuous_const).inter
          ((isClosed_eq (continuous_apply (4 : Fin 5)) continuous_const).inter
            (isClosed_le continuous_const hrad_cont)))).inter
        (isClosed_le hrad_cont continuous_const)) fun x hx i _ => ?_
    have hsq_le : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ R_big ^ 2 := by
      have h := Real.sq_sqrt (by positivity : 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)
      have hle : spatialRadius x ^ 2 ≤ R_big ^ 2 := by
        nlinarith [spatialRadius_nonneg x, hx.2]
      unfold spatialRadius at hle; rw [h] at hle; exact hle
    fin_cases i
    · simp [hx.1.1, hRbig_pos.le]
    · show x 1 ∈ Set.Icc (-R_big) R_big
      exact abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), hsq_le]) hRbig_pos.le)
    · show x 2 ∈ Set.Icc (-R_big) R_big
      exact abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4), hsq_le]) hRbig_pos.le)
    · simp [hx.1.2.1, hRbig_pos.le]
    · simp [hx.1.2.2.1, hRbig_pos.le]
  have hKimg_cl : IsClosed (S.endChart '' K_box) :=
    (hKbox_c.image_of_continuousOn (S.endChart_smooth.continuousOn.mono
      (fun x hx => hA_dom hx.1))).isClosed
  refine ⟨U_p \ (S.endChart '' K_box), ?_, hUp_o.sdiff hKimg_cl,
    ⟨hp_Up, fun h => hp (by rcases h with ⟨x, hx, rfl⟩; exact ⟨x, hx.1, rfl⟩)⟩⟩
  rintro q ⟨hqU, hq_notK⟩ ⟨x, hxA, rfl⟩
  apply hq_notK
  refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
  by_contra hgt
  have hxr : R_big < spatialRadius x := lt_of_not_ge hgt
  have h1 := hlow x hxA (le_trans (le_max_left _ _) hxr.le)
  have h2 : S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₁ (S.endChart x)) ≤ M_N :=
    le_trans (hq_max (hUp_Np hqU)) (le_max_left _ _)
  have h3 : Real.sqrt (2 * M_N + 1) < spatialRadius x :=
    lt_of_le_of_lt (le_trans (by linarith) (le_max_right R_g _)) hxr
  have h4 : 2 * M_N + 1 < spatialRadius x ^ 2 := by
    have h := mul_self_lt_mul_self (Real.sqrt_nonneg _) h3
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity : 0 ≤ 2 * M_N + 1)] at h
  linarith

/-- Symmetric closedness of the second unbounded end axis `{x 0 = 0, x 1 = 0, x 2 = 0, R₁ ≤ r(x)}`. -/
private theorem isClosed_endAxis10 (S : SmoothVacuumBlackHoleExterior) {R₁ : ℝ} (hR₁ : S.R_end < R₁) :
    IsClosed (S.endChart '' {x : Coord5 | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ R₁ ≤ spatialRadius x}) := by
  let A : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ R₁ ≤ spatialRadius x}
  let FA : Set S.M := S.endChart '' A
  have hA_dom : A ⊆ endDomain S.R_end := fun _ hx => lt_of_lt_of_le hR₁ hx.2.2.2
  have hcont2 : Continuous (fun p : S.M => S.g.form p (S.Φ₂ p) (S.Φ₂ p)) := by
    rw [continuous_iff_continuousAt]; intro p
    exact continuousAt_metric_pair S continuousAt_id
      (Φ₂_smooth S).continuous.continuousAt (Φ₂_smooth S).continuous.continuousAt
  have hax2 : ∀ (θ₁ θ₂ : ℝ) (p : S.M),
      S.g.form (S.axialFlow θ₁ θ₂ p) (S.Φ₂ (S.axialFlow θ₁ θ₂ p)) (S.Φ₂ (S.axialFlow θ₁ θ₂ p)) =
      S.g.form p (S.Φ₂ p) (S.Φ₂ p) := fun θ₁ θ₂ p => by
    rw [← mfderiv_axialFlow_Φ₂ S θ₁ θ₂ p]; exact S.axial_isom θ₁ θ₂ p (S.Φ₂ p) (S.Φ₂ p)
  obtain ⟨C₄, hC₄⟩ := S.endChart_decay 4 4 0
  let C_pos : ℝ := max |C₄| 1
  have hCpos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R_g : ℝ := max (max R₁ 1) (Real.sqrt (2 * C_pos) + 1)
  have hRg_one : 1 ≤ R_g := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRg_sq : 2 * C_pos ≤ R_g ^ 2 := by
    have h1 : Real.sqrt (2 * C_pos) ≤ R_g := le_trans (by linarith) (le_max_right _ _)
    have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h2
  have hlow : ∀ x ∈ A, R_g ≤ spatialRadius x →
      spatialRadius x ^ 2 / 2 ≤ S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₂ (S.endChart x)) := by
    intro x hx hxr
    obtain ⟨θ₂, hθ₂⟩ := exists_rotPlane_eq_pos (x 3, x 4)
    let r : ℝ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
    have hr_eq : r = spatialRadius x := by
      dsimp only [r, spatialRadius]; rw [hx.2.1, hx.2.2.1]; simp
    let x' : Coord5 := ![0, 0, 0, r, 0]
    have hrot : axialRot5 0 θ₂ x = x' := by
      ext i; fin_cases i
      · simp [axialRot5, x', hx.1]
      · simp [axialRot5, x', hx.2.1, hx.2.2.1]
      · simp [axialRot5, x', hx.2.1, hx.2.2.1]
      · exact congrArg Prod.fst hθ₂
      · exact congrArg Prod.snd hθ₂
    have hx_dom : x ∈ endDomain S.R_end := hA_dom hx
    have hr_gt : S.R_end < r := hr_eq.symm ▸ hx_dom
    have hr_rad : S.R_end < Real.sqrt (0 ^ 2 + r ^ 2) := by
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (lt_trans S.R_end_pos hr_gt).le]; exact hr_gt
    have hx'_rad : spatialRadius x' = r := by
      rw [← hrot, spatialRadius_axialRot5, hr_eq]
    have hinv : S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₂ (S.endChart x)) =
        S.g.form (S.endChart x') (S.Φ₂ (S.endChart x')) (S.Φ₂ (S.endChart x')) := by
      rw [← hrot, S.endChart_axial 0 θ₂ x hx_dom, hax2]
    rw [hinv, endChart_Φ₂_eq S hr_rad]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    set g44 := S.g.form (S.endChart x')
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 4 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 4 1))
    have hr_ge1 : 1 ≤ spatialRadius x' := by rw [hx'_rad, hr_eq]; linarith
    have hr_pos : 0 < spatialRadius x' := by linarith
    have hdec : |g44 - 1| ≤ 1 / 2 := by
      have h := hC₄ x' (by rw [hx'_rad]; exact hr_gt)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, show minkowski5 4 4 = 1 by simp [minkowski5],
        Nat.cast_zero, sub_zero] at h
      have hrpow : (spatialRadius x') ^ (-S.α_decay) ≤ (spatialRadius x' ^ 2)⁻¹ := by
        calc (spatialRadius x') ^ (-S.α_decay)
            ≤ (spatialRadius x') ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith [S.α_decay_ge])
          _ = (spatialRadius x' ^ 2)⁻¹ := by rw [Real.rpow_neg hr_pos.le]; norm_cast
      have hsq : 2 * C_pos ≤ spatialRadius x' ^ 2 := by
        rw [hx'_rad, hr_eq]; exact le_trans hRg_sq (by nlinarith [hRg_one])
      calc |g44 - 1| ≤ C₄ * (spatialRadius x') ^ (-S.α_decay) := h
        _ ≤ |C₄| * (spatialRadius x') ^ (-S.α_decay) :=
            mul_le_mul_of_nonneg_right (le_abs_self C₄) (Real.rpow_nonneg hr_pos.le _)
        _ ≤ |C₄| * (spatialRadius x' ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hrpow (abs_nonneg C₄)
        _ ≤ C_pos * (2 * C_pos)⁻¹ :=
            mul_le_mul (le_max_left _ _) (inv_anti₀ (by positivity) hsq) (by positivity) hCpos.le
        _ = 1 / 2 := by field_simp [hCpos.ne']
    have hg44 : (1 : ℝ) / 2 ≤ g44 := by linarith [(abs_le.mp hdec).1]
    rw [← hr_eq]; nlinarith [sq_nonneg r]
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  let e := chartAt Coord5 p
  obtain ⟨ε, hε, hcb⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source (mem_chart_source Coord5 p)))
  let U_p : Set S.M := e.source ∩ e ⁻¹' Metric.ball (e p) (ε / 2)
  let N_p : Set S.M := e.symm '' Metric.closedBall (e p) (ε / 2)
  have hUp_o : IsOpen U_p := e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hp_Up : p ∈ U_p := ⟨mem_chart_source Coord5 p, Metric.mem_ball_self (half_pos hε)⟩
  have hcb_sub : Metric.closedBall (e p) (ε / 2) ⊆ e.target := fun x hx =>
    hcb (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hε)))
  have hNp_c : IsCompact N_p :=
    (isCompact_closedBall (e p) (ε / 2)).image_of_continuousOn (e.continuousOn_invFun.mono hcb_sub)
  have hUp_Np : U_p ⊆ N_p := fun q hq => ⟨e q, Metric.ball_subset_closedBall hq.2, e.left_inv hq.1⟩
  obtain ⟨q_max, _, hq_max⟩ := hNp_c.exists_isMaxOn ⟨p, hUp_Np hp_Up⟩ hcont2.continuousOn
  let M_N : ℝ := max (S.g.form q_max (S.Φ₂ q_max) (S.Φ₂ q_max)) 0
  let R_big : ℝ := max R_g (Real.sqrt (2 * M_N + 1) + 1)
  have hRbig_pos : 0 < R_big := lt_of_lt_of_le (by linarith [hRg_one]) (le_max_left _ _)
  let K_box : Set Coord5 := {x ∈ A | spatialRadius x ≤ R_big}
  have hrad_cont : Continuous spatialRadius := by
    unfold spatialRadius; exact Real.continuous_sqrt.comp (by fun_prop)
  have hKbox_c : IsCompact K_box := by
    have hpi : IsCompact (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-R_big) R_big) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hpi.of_isClosed_subset
      (((isClosed_eq (continuous_apply (0 : Fin 5)) continuous_const).inter
        ((isClosed_eq (continuous_apply (1 : Fin 5)) continuous_const).inter
          ((isClosed_eq (continuous_apply (2 : Fin 5)) continuous_const).inter
            (isClosed_le continuous_const hrad_cont)))).inter
        (isClosed_le hrad_cont continuous_const)) fun x hx i _ => ?_
    have hsq_le : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ R_big ^ 2 := by
      have h := Real.sq_sqrt (by positivity : 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)
      have hle : spatialRadius x ^ 2 ≤ R_big ^ 2 := by
        nlinarith [spatialRadius_nonneg x, hx.2]
      unfold spatialRadius at hle; rw [h] at hle; exact hle
    fin_cases i
    · simp [hx.1.1, hRbig_pos.le]
    · simp [hx.1.2.1, hRbig_pos.le]
    · simp [hx.1.2.2.1, hRbig_pos.le]
    · show x 3 ∈ Set.Icc (-R_big) R_big
      exact abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4), hsq_le]) hRbig_pos.le)
    · show x 4 ∈ Set.Icc (-R_big) R_big
      exact abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), hsq_le]) hRbig_pos.le)
  have hKimg_cl : IsClosed (S.endChart '' K_box) :=
    (hKbox_c.image_of_continuousOn (S.endChart_smooth.continuousOn.mono
      (fun x hx => hA_dom hx.1))).isClosed
  refine ⟨U_p \ (S.endChart '' K_box), ?_, hUp_o.sdiff hKimg_cl,
    ⟨hp_Up, fun h => hp (by rcases h with ⟨x, hx, rfl⟩; exact ⟨x, hx.1, rfl⟩)⟩⟩
  rintro q ⟨hqU, hq_notK⟩ ⟨x, hxA, rfl⟩
  apply hq_notK
  refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
  by_contra hgt
  have hxr : R_big < spatialRadius x := lt_of_not_ge hgt
  have h1 := hlow x hxA (le_trans (le_max_left _ _) hxr.le)
  have h2 : S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₂ (S.endChart x)) ≤ M_N :=
    le_trans (hq_max (hUp_Np hqU)) (le_max_left _ _)
  have h3 : Real.sqrt (2 * M_N + 1) < spatialRadius x :=
    lt_of_le_of_lt (le_trans (by linarith) (le_max_right R_g _)) hxr
  have h4 : 2 * M_N + 1 < spatialRadius x ^ 2 := by
    have h := mul_self_lt_mul_self (Real.sqrt_nonneg _) h3
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity : 0 ≤ 2 * M_N + 1)] at h
  linarith

/-- Helper: an end-chart slice point with both `(x₁, x₂)` and `(x₃, x₄)` planes nonzero lies in
`regularExterior S`. -/
private theorem endChart_mem_regularExterior_of_both_pos (S : SmoothVacuumBlackHoleExterior)
    {x : Coord5} (hx_dom : x ∈ endDomain S.R_end) (hx0 : x 0 = 0)
    (h12 : 0 < x 1 ^ 2 + x 2 ^ 2) (h34 : 0 < x 3 ^ 2 + x 4 ^ 2) :
    S.endChart x ∈ regularExterior S := by
  obtain ⟨θ₁, hθ₁⟩ := exists_rotPlane_eq_pos (x 1, x 2)
  obtain ⟨θ₂, hθ₂⟩ := exists_rotPlane_eq_pos (x 3, x 4)
  let r₁ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  let r₂ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
  have hrot : axialRot5 θ₁ θ₂ x = ![0, r₁, 0, r₂, 0] := by
    ext i; fin_cases i
    · simp [axialRot5, hx0]
    · exact congrArg Prod.fst hθ₁
    · exact congrArg Prod.snd hθ₁
    · exact congrArg Prod.fst hθ₂
    · exact congrArg Prod.snd hθ₂
  have hr_gt : S.R_end < Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
    have hnn1 : 0 ≤ x 1 ^ 2 + x 2 ^ 2 := by positivity
    have hnn2 : 0 ≤ x 3 ^ 2 + x 4 ^ 2 := by positivity
    have hnn_all : 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by positivity
    have hsq : r₁ ^ 2 + r₂ ^ 2 = spatialRadius x ^ 2 := by
      dsimp only [r₁, r₂, spatialRadius]
      rw [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2, Real.sq_sqrt hnn_all]; ring
    rw [hsq, Real.sqrt_sq (lt_trans S.R_end_pos hx_dom).le]; exact hx_dom
  have hreg := (endChart_quadrant_regular_and_free S (Real.sqrt_pos.mpr h12)
    (Real.sqrt_pos.mpr h34) hr_gt).2.1
  rw [← hrot, S.endChart_axial θ₁ θ₂ x hx_dom] at hreg
  have hback := axialFlow_mem_regularExterior S (-θ₁) (-θ₂) hreg
  rwa [axialFlow_neg_cancel] at hback

private theorem isOpen_endRegionOf (S : SmoothVacuumBlackHoleExterior) {R : ℝ} (hR : S.R_end < R) :
    IsOpen (endRegionOf S.endChart R) := by
  have hrad_cont : Continuous spatialRadius := by
    unfold spatialRadius; exact Real.continuous_sqrt.comp (by fun_prop)
  have heq : endRegionOf S.endChart R = S.endRegion ∩ S.endChartInv ⁻¹' endDomain R := by
    ext p; constructor
    · rintro ⟨x, hxR, rfl⟩
      exact ⟨⟨x, lt_trans hR hxR, rfl⟩,
        by rw [Set.mem_preimage, S.endChart_left_inv x (lt_trans hR hxR)]; exact hxR⟩
    · rintro ⟨hp_e, hp_R⟩; exact ⟨S.endChartInv p, hp_R, S.endChart_right_inv p hp_e⟩
  rw [heq]
  exact S.endChartInv_smooth.continuousOn.isOpen_inter_preimage S.endChart_open
    (isOpen_lt continuous_const hrad_cont)

private theorem end01_mem_slice (S : SmoothVacuumBlackHoleExterior) {r : ℝ} (hr : S.R_end < r) :
    S.endChart ![0, r, 0, 0, 0] ∈ S.slice := by
  have hrad : S.R_end < spatialRadius ![0, r, 0, 0, 0] := by
    unfold spatialRadius
    have hsq : (![0, r, 0, 0, 0] : Coord5) 1 ^ 2 + (![0, r, 0, 0, 0] : Coord5) 2 ^ 2 +
        (![0, r, 0, 0, 0] : Coord5) 3 ^ 2 + (![0, r, 0, 0, 0] : Coord5) 4 ^ 2 = r ^ 2 := by simp
    rw [hsq, Real.sqrt_sq (lt_trans S.R_end_pos hr).le]; exact hr
  exact (mem_of_eq_set S.slice_end_compat.symm ⟨![0, r, 0, 0, 0], ⟨hrad, rfl⟩, rfl⟩).1

private theorem end10_mem_slice (S : SmoothVacuumBlackHoleExterior) {r : ℝ} (hr : S.R_end < r) :
    S.endChart ![0, 0, 0, r, 0] ∈ S.slice := by
  have hrad : S.R_end < spatialRadius ![0, 0, 0, r, 0] := by
    unfold spatialRadius
    have hsq : (![0, 0, 0, r, 0] : Coord5) 1 ^ 2 + (![0, 0, 0, r, 0] : Coord5) 2 ^ 2 +
        (![0, 0, 0, r, 0] : Coord5) 3 ^ 2 + (![0, 0, 0, r, 0] : Coord5) 4 ^ 2 = r ^ 2 := by simp
    rw [hsq, Real.sqrt_sq (lt_trans S.R_end_pos hr).le]; exact hr
  exact (mem_of_eq_set S.slice_end_compat.symm ⟨![0, 0, 0, r, 0], ⟨hrad, rfl⟩, rfl⟩).1

private def stubRadEnd (R_cut t : ℝ) : ℝ := R_cut + (1 - t) / t

private structure StubBase (S : SmoothVacuumBlackHoleExterior)
    (F_cor : Finset S.M) {vL_raw vR_raw : ℤ × ℤ} (hm : HorizonMeridianData S vL_raw vR_raw)
    (q_c : {p : S.M // p ∈ F_cor} → S.SliceInt)
    (vL_c vR_c : {p : S.M // p ∈ F_cor} → ℤ × ℤ)
    (C_c : ∀ c : {p : S.M // p ∈ F_cor}, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c)) where
  R_cut : ℝ
  hRcut_end : S.R_end < R_cut
  hRcut_pos : 0 < R_cut
  ρ_H : ℝ
  hρH_pos : 0 < ρ_H
  hcol_push_open : ∀ (A : Set (HorizonCylinder S.H)), IsOpen A →
    (∀ x ∈ A, |x.1| < ρ_H) →
    IsOpen (qAll S '' {p : S.slice | ∃ x ∈ A, 0 ≤ x.1 ∧ S.sliceCollar.map x = p.1})
  δ_c : {p : S.M // p ∈ F_cor} → ℝ
  hδc_pos : ∀ c, 0 < δ_c c
  hδc_lt : ∀ c, δ_c c < (C_c c).δ
  dir : StubIdx F_cor → ℤ × ℤ
  hdir_prim : ∀ s, PrimitiveLatticeVec (dir s)
  hdirHL : dir .horLeft = vL_raw
  hdirHR : dir .horRight = vR_raw
  hdirE01 : dir .end01 = (0, 1)
  hdirE10 : dir .end10 = (1, 0)
  hdirCL : ∀ c, dir (.corner c false) = vL_c c
  hdirCR : ∀ c, dir (.corner c true) = vR_c c
  φ : StubIdx F_cor → ℝ → BAll S
  hφ_horL : φ .horLeft = fun t =>
    qAll S ⟨S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ 0)),
      (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _)⟩
  hφ_horR : φ .horRight = fun t =>
    qAll S ⟨S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ hm.L_H)),
      (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _)⟩
  hφ_e01 : φ .end01 = fun t =>
    qAll S ⟨S.endChart ![0, max R_cut (stubRadEnd R_cut t), 0, 0, 0],
      end01_mem_slice S (lt_of_lt_of_le hRcut_end (le_max_left _ _))⟩
  hφ_e10 : φ .end10 = fun t =>
    qAll S ⟨S.endChart ![0, 0, 0, max R_cut (stubRadEnd R_cut t), 0],
      end10_mem_slice S (lt_of_lt_of_le hRcut_end (le_max_left _ _))⟩
  hφ_corL : ∀ c, φ (.corner c false) = fun t =>
    inclIntToAll S (qInt S ((C_c c).sliceMap ![0, 0, t * δ_c c, 0]))
  hφ_corR : ∀ c, φ (.corner c true) = fun t =>
    inclIntToAll S (qInt S ((C_c c).sliceMap ![t * δ_c c, 0, 0, 0]))
  hφ_cont : ∀ s, ContinuousOn (φ s) (Set.Ioo 0 1)
  hφ_inj : ∀ s, Set.InjOn (φ s) (Set.Ioo 0 1)
  hφ_mem_dir : ∀ s, ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ s t ∈ OpenAxisB S ∧ HasAxisDir S (φ s t) (dir s)
  hrays_disj : Pairwise fun s₁ s₂ => Disjoint (φ s₁ '' Set.Ioo 0 1) (φ s₂ '' Set.Ioo 0 1)

/-- Construct the radii, directions, and disjoint stub ray parameterizations (Steps 1–6). -/
private theorem exists_stubBase (S : SmoothVacuumBlackHoleExterior)
    (F_cor : Finset S.M) (hF_eq : (F_cor : Set S.M) = axisCorners S)
    {vL_raw vR_raw : ℤ × ℤ} (hvL : PrimitiveLatticeVec vL_raw) (hvR : PrimitiveLatticeVec vR_raw)
    (hm : HorizonMeridianData S vL_raw vR_raw)
    (q_c : {p : S.M // p ∈ F_cor} → S.SliceInt)
    (hq_c : ∀ c : {p : S.M // p ∈ F_cor}, S.sliceMarking.map (q_c c) = c.1)
    (vL_c vR_c : {p : S.M // p ∈ F_cor} → ℤ × ℤ)
    (C_c : ∀ c : {p : S.M // p ∈ F_cor}, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c)) :
    Nonempty (StubBase S F_cor hm q_c vL_c vR_c C_c) := by
  classical
  -- Step 1: Choose asymptotic cutoff `R_cut` past all corners
  let R_cut : ℝ := max (S.R_end + 1)
    (∑ c ∈ F_cor.attach, (if c.1 ∈ S.endRegion then spatialRadius (S.endChartInv c.1) else 0) + 2)
  have hRcut_end : S.R_end < R_cut := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRcut_pos : 0 < R_cut := lt_trans S.R_end_pos hRcut_end
  have hcor_out_end : ∀ c : {p : S.M // p ∈ F_cor}, c.1 ∉ endRegionOf S.endChart R_cut := by
    intro c ⟨x, hxR, hxe⟩
    have hc_end : c.1 ∈ S.endRegion := ⟨x, lt_trans hRcut_end hxR, hxe⟩
    have hinv : S.endChartInv c.1 = x := by rw [← hxe]; exact S.endChart_left_inv x (lt_trans hRcut_end hxR)
    have hterm_le : spatialRadius (S.endChartInv c.1) ≤
        ∑ d ∈ F_cor.attach, (if d.1 ∈ S.endRegion then spatialRadius (S.endChartInv d.1) else 0) := by
      have hnn : ∀ d ∈ F_cor.attach, 0 ≤ (if d.1 ∈ S.endRegion then spatialRadius (S.endChartInv d.1) else 0) :=
        fun d _ => by split_ifs; exact spatialRadius_nonneg _; exact le_rfl
      have hle := Finset.single_le_sum hnn (Finset.mem_attach F_cor c)
      simpa [hc_end] using hle
    have hle_Rcut : spatialRadius x + 2 ≤ R_cut := by
      rw [← hinv]
      exact le_trans (by linarith) (le_max_right _ _)
    have hlt : R_cut < spatialRadius x := hxR
    linarith
  -- Closedness of `endRegionOf S.endChart R_cut` complement on slice, and open `U_end`
  have hendR_open : ∀ R : ℝ, S.R_end < R → IsOpen (endRegionOf S.endChart R) := fun R hR => by
    have hrad_cont : Continuous spatialRadius := by
      unfold spatialRadius; exact Real.continuous_sqrt.comp (by fun_prop)
    have heq : endRegionOf S.endChart R = S.endRegion ∩ S.endChartInv ⁻¹' endDomain R := by
      ext p; constructor
      · rintro ⟨x, hxR, rfl⟩
        exact ⟨⟨x, lt_trans hR hxR, rfl⟩, by rw [Set.mem_preimage, S.endChart_left_inv x (lt_trans hR hxR)]; exact hxR⟩
      · rintro ⟨hp_e, hp_R⟩; exact ⟨S.endChartInv p, hp_R, S.endChart_right_inv p hp_e⟩
    rw [heq]
    exact S.endChartInv_smooth.continuousOn.isOpen_inter_preimage S.endChart_open
      (isOpen_lt continuous_const hrad_cont)
  let U_end : Set (BAll S) := qAll S '' (Subtype.val ⁻¹' (S.slice ∩ endRegionOf S.endChart R_cut))
  have hUend_o : IsOpen U_end :=
    (sliceAllAction S).isOpenMap_proj _
      ((hendR_open R_cut hRcut_end).preimage continuous_subtype_val |> fun h => by
        convert h using 1; ext ⟨p, hp⟩; simp)
  have hHor_disj_end : Disjoint (HorB S) U_end := by
    rw [Set.disjoint_left]; intro b hbH hbE
    rw [HorB_eq_compl_range_inclIntToAll] at hbH
    rcases hbE with ⟨p, hp_e, rfl⟩
    have hp_ext : p.1 ∈ S.exterior := endRegion_subset_exterior S (by
      rcases hp_e.2 with ⟨x, hx, hxe⟩; exact ⟨x, lt_trans hRcut_end hx, hxe⟩)
    have hmem : p.1 ∈ Set.range S.sliceMarking.map := by rw [S.sliceMarking_range]; exact ⟨p.2, hp_ext⟩
    rcases hmem with ⟨q, hq⟩
    exact hbH ⟨qInt S q, by rw [inclIntToAll_qInt]; exact congrArg (qAll S) (Subtype.ext hq)⟩
  -- Step 2: Separate `HorB S` and each corner `corB c` from each other AND from `closure` of ends!
  let corB : {p : S.M // p ∈ F_cor} → BAll S := fun c => inclIntToAll S (qInt S (q_c c))
  have hcorB_inj : Function.Injective corB := by
    intro c₁ c₂ heq
    have hq := (inclIntToAll_isOpenEmbedding S).injective heq
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff (q_c c₁) (q_c c₂)).mp hq
    have hM : S.sliceMarking.map (axialSlice S θ₁ θ₂ (q_c c₁)) = S.sliceMarking.map (q_c c₂) :=
      congrArg S.sliceMarking.map hact
    rw [sliceMarking_axialSlice, hq_c c₁, hq_c c₂] at hM
    have hc1_cor : c₁.1 ∈ axisCorners S := hF_eq ▸ c₁.2
    rw [axialFlow_fix_of_Φ_zero S hc1_cor.2.1 hc1_cor.2.2 θ₁ θ₂] at hM
    exact Subtype.ext hM
  have hcorB_not_end : ∀ c, corB c ∉ U_end := by
    intro c ⟨p, hp_e, hp_eq⟩
    have hp_eq' : qAll S p = qAll S (sliceIntToSlice S (q_c c)) := by
      rw [← inclIntToAll_qInt]; exact hp_eq
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff p (sliceIntToSlice S (q_c c))).mp hp_eq'
    have hval : S.axialFlow θ₁ θ₂ p.1 = c.1 := (congrArg Subtype.val hact).trans (hq_c c)
    rcases hp_e.2 with ⟨x, hxR, hxe⟩
    have hx_dom : x ∈ endDomain S.R_end := lt_trans hRcut_end hxR
    have hc_in : c.1 ∈ endRegionOf S.endChart R_cut := by
      rw [← hval, ← hxe, ← S.endChart_axial θ₁ θ₂ x hx_dom]
      exact ⟨axialRot5 θ₁ θ₂ x, by show R_cut < spatialRadius _; rw [spatialRadius_axialRot5]; exact hxR, rfl⟩
    exact hcor_out_end c hc_in
  let End01M : ℝ → Set S.M := fun R =>
    S.endChart '' {x : Coord5 | x 0 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ R ≤ spatialRadius x}
  let End10M : ℝ → Set S.M := fun R =>
    S.endChart '' {x : Coord5 | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ R ≤ spatialRadius x}
  have hEnd01M_sub_sl : ∀ R, S.R_end < R → End01M R ⊆ S.slice := by
    rintro R hR _ ⟨x, hx, rfl⟩
    exact (mem_of_eq_set S.slice_end_compat.symm ⟨x, ⟨lt_of_lt_of_le hR hx.2.2.2, hx.1⟩, rfl⟩).1
  have hEnd10M_sub_sl : ∀ R, S.R_end < R → End10M R ⊆ S.slice := by
    rintro R hR _ ⟨x, hx, rfl⟩
    exact (mem_of_eq_set S.slice_end_compat.symm ⟨x, ⟨lt_of_lt_of_le hR hx.2.2.2, hx.1⟩, rfl⟩).1
  let F_end01 : ℝ → Set (BAll S) := fun R => qAll S '' (Subtype.val ⁻¹' End01M R)
  let F_end10 : ℝ → Set (BAll S) := fun R => qAll S '' (Subtype.val ⁻¹' End10M R)
  have hF01_cl : ∀ R, S.R_end < R → IsClosed (F_end01 R) := fun R hR =>
    (sliceAllAction S).isClosedMap_proj _ ((isClosed_endAxis01 S hR).preimage continuous_subtype_val)
  have hF10_cl : ∀ R, S.R_end < R → IsClosed (F_end10 R) := fun R hR =>
    (sliceAllAction S).isClosedMap_proj _ ((isClosed_endAxis10 S hR).preimage continuous_subtype_val)
  -- `HorB S` and every `corB c` lie outside `F_end01 R_cut ∪ F_end10 R_cut`!
  have hFend_sub_Uend : F_end01 R_cut ∪ F_end10 R_cut ⊆ qAll S '' (Subtype.val ⁻¹' (S.slice ∩ endRegionOf S.endChart (R_cut - 1 / 2))) := by
    rintro b (⟨p, ⟨x, hx, hxe⟩, rfl⟩ | ⟨p, ⟨x, hx, hxe⟩, rfl⟩)
    · exact ⟨p, ⟨p.2, x, by show R_cut - 1 / 2 < spatialRadius x; linarith [hx.2.2.2], hxe⟩, rfl⟩
    · exact ⟨p, ⟨p.2, x, by show R_cut - 1 / 2 < spatialRadius x; linarith [hx.2.2.2], hxe⟩, rfl⟩
  have hcor_out_Fend : ∀ c, corB c ∉ F_end01 R_cut ∪ F_end10 R_cut := by
    intro c hc
    have hU : corB c ∈ qAll S '' (Subtype.val ⁻¹' (S.slice ∩ endRegionOf S.endChart (R_cut - 1 / 2))) :=
      hFend_sub_Uend hc
    rcases hU with ⟨p, hp_e, hp_eq⟩
    have hp_eq' : qAll S p = qAll S (sliceIntToSlice S (q_c c)) := by
      rw [← inclIntToAll_qInt]; exact hp_eq
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff p (sliceIntToSlice S (q_c c))).mp hp_eq'
    have hval : S.axialFlow θ₁ θ₂ p.1 = c.1 := (congrArg Subtype.val hact).trans (hq_c c)
    rcases hp_e.2 with ⟨x, hxR, hxe⟩
    have hx_dom : x ∈ endDomain S.R_end := by
      have h1 : S.R_end + 1 ≤ R_cut := le_max_left _ _
      have h2 : R_cut - 1 / 2 < spatialRadius x := hxR
      show S.R_end < spatialRadius x; linarith
    have hc_end : c.1 ∈ S.endRegion := by
      rw [← hval, ← hxe, ← S.endChart_axial θ₁ θ₂ x hx_dom]
      exact ⟨axialRot5 θ₁ θ₂ x, by show S.R_end < spatialRadius _; rw [spatialRadius_axialRot5]; exact hx_dom, rfl⟩
    have hinv_rad : spatialRadius (S.endChartInv c.1) = spatialRadius x := by
      have h1 : S.endChart (axialRot5 θ₁ θ₂ x) = c.1 := by rw [S.endChart_axial θ₁ θ₂ x hx_dom, hxe, hval]
      rw [← h1, S.endChart_left_inv _ (by show S.R_end < spatialRadius _; rw [spatialRadius_axialRot5]; exact hx_dom),
        spatialRadius_axialRot5]
    have hterm_le : spatialRadius (S.endChartInv c.1) ≤
        ∑ d ∈ F_cor.attach, (if d.1 ∈ S.endRegion then spatialRadius (S.endChartInv d.1) else 0) := by
      have hnn : ∀ d ∈ F_cor.attach, 0 ≤ (if d.1 ∈ S.endRegion then spatialRadius (S.endChartInv d.1) else 0) :=
        fun d _ => by split_ifs; exact spatialRadius_nonneg _; exact le_rfl
      simpa [hc_end] using Finset.single_le_sum hnn (Finset.mem_attach F_cor c)
    have hle_Rcut : spatialRadius x + 2 ≤ R_cut := by
      rw [← hinv_rad]; exact le_trans (by linarith) (le_max_right _ _)
    have hlt : R_cut - 1 / 2 < spatialRadius x := hxR
    linarith
  have hHor_out_Fend : Disjoint (HorB S) (F_end01 R_cut ∪ F_end10 R_cut) := by
    rw [Set.disjoint_left]; intro b hbH hbE
    rw [HorB_eq_compl_range_inclIntToAll] at hbH
    rcases hFend_sub_Uend hbE with ⟨p, hp_e, rfl⟩
    have h1 : S.R_end + 1 ≤ R_cut := le_max_left _ _
    have hp_ext : p.1 ∈ S.exterior := endRegion_subset_exterior S (by
      rcases hp_e.2 with ⟨x, hx, hxe⟩; exact ⟨x, by show S.R_end < spatialRadius x; linarith [show R_cut - 1 / 2 < spatialRadius x from hx], hxe⟩)
    have hmem : p.1 ∈ Set.range S.sliceMarking.map := by rw [S.sliceMarking_range]; exact ⟨p.2, hp_ext⟩
    rcases hmem with ⟨q, hq⟩
    exact hbH ⟨qInt S q, by rw [inclIntToAll_qInt]; exact congrArg (qAll S) (Subtype.ext hq)⟩
  -- Step 3: Pairwise disjoint open neighborhoods `W_hor` (of `HorB S`) and `W_cor c` (of `corB c`),
  -- ALL disjoint from `F_end01 R_cut ∪ F_end10 R_cut`!
  let F_end_all : Set (BAll S) := F_end01 R_cut ∪ F_end10 R_cut
  have hFend_cl : IsClosed F_end_all := (hF01_cl R_cut hRcut_end).union (hF10_cl R_cut hRcut_end)
  have hHor_comp : IsCompact (HorB S) := by
    have heq : HorB S = (fun q : S.H => qAll S ⟨S.horizonEmb q,
        (S.horizonEmb_range ▸ Set.mem_range_self q).1⟩) '' Set.univ := by
      ext b; simp [HorB]
    rw [heq]
    exact isCompact_univ.image ((sliceAllAction S).continuous_proj.comp
      ((horizonEmb_contMDiff S).continuous.subtype_mk _))
  -- Separate compact `HorB S` from compact `CornerB S` in `T2Space BAll S`
  have hex_sep : ∃ U V : Set (BAll S), IsOpen U ∧ IsOpen V ∧ HorB S ⊆ U ∧ CornerB S ⊆ V ∧ Disjoint U V := by
    have hpt : ∀ b ∈ CornerB S, ∃ U V : Set (BAll S), IsOpen U ∧ IsOpen V ∧ HorB S ⊆ U ∧ b ∈ V ∧ Disjoint U V := by
      intro b hb
      have h1 : ∀ a ∈ HorB S, ∃ Ua Va : Set (BAll S), IsOpen Ua ∧ IsOpen Va ∧ a ∈ Ua ∧ b ∈ Va ∧ Disjoint Ua Va :=
        fun a ha => t2_separation (fun h => Set.disjoint_left.mp (disjoint_HorB_CornerB S) (h ▸ ha) hb)
      choose Ua Va hUao hVao haU hbV hUVd using h1
      obtain ⟨Fa, hFa⟩ := hHor_comp.elim_finite_subcover (fun a : HorB S => Ua a.1 a.2) (fun a => hUao a.1 a.2)
        (fun a ha => Set.mem_iUnion.mpr ⟨⟨a, ha⟩, haU a ha⟩)
      refine ⟨⋃ a ∈ Fa, Ua a.1 a.2, ⋂ a ∈ Fa, Va a.1 a.2, isOpen_biUnion fun a _ => hUao a.1 a.2,
        isOpen_biInter_finset fun a _ => hVao a.1 a.2, hFa, Set.mem_iInter₂.mpr fun a _ => hbV a.1 a.2,
        Set.disjoint_left.mpr fun x hxU hxV => by
          rcases Set.mem_iUnion₂.mp hxU with ⟨a, haF, hxa⟩
          exact Set.disjoint_left.mp (hUVd a.1 a.2) hxa (Set.mem_iInter₂.mp hxV a haF)⟩
    choose Ub Vb hUbo hVbo hHU hbV hUVd using hpt
    obtain ⟨Fb, hFb⟩ := (isCompact_CornerB S).elim_finite_subcover (fun b : CornerB S => Vb b.1 b.2)
      (fun b => hVbo b.1 b.2) (fun b hb => Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hbV b hb⟩)
    refine ⟨⋂ b ∈ Fb, Ub b.1 b.2, ⋃ b ∈ Fb, Vb b.1 b.2, isOpen_biInter_finset fun b _ => hUbo b.1 b.2,
      isOpen_biUnion fun b _ => hVbo b.1 b.2, Set.subset_iInter₂ fun b _ => hHU b.1 b.2, hFb,
      Set.disjoint_left.mpr fun x hxU hxV => by
        rcases Set.mem_iUnion₂.mp hxV with ⟨b, hbF, hxb⟩
        exact Set.disjoint_left.mp (hUVd b.1 b.2) (Set.mem_iInter₂.mp hxU b hbF) hxb⟩
  obtain ⟨W_hor0, W_corAll, hWhor0_o, hWcorAll_o, hHor_sub, hCor_sub, hdisj_HC⟩ := hex_sep
  let W_hor : Set (BAll S) := W_hor0 \ F_end_all
  have hWhor_o : IsOpen W_hor := hWhor0_o.sdiff hFend_cl
  have hHor_Whor : HorB S ⊆ W_hor := fun b hb => ⟨hHor_sub hb, Set.disjoint_left.mp hHor_out_Fend hb⟩
  -- Separate distinct corners `corB c₁ ≠ corB c₂` pairwise
  have hpair_cor : ∀ c₁ c₂ : {p : S.M // p ∈ F_cor}, c₁ ≠ c₂ →
      ∃ U V : Set (BAll S), IsOpen U ∧ IsOpen V ∧ corB c₁ ∈ U ∧ corB c₂ ∈ V ∧ Disjoint U V :=
    fun c₁ c₂ hne => t2_separation (fun h => hne (hcorB_inj h))
  choose Uc₁ Uc₂ hUc1_o hUc2_o hc1U hc2U hU12d using fun (p : {p : {x : S.M // x ∈ F_cor} × {x : S.M // x ∈ F_cor} // p.1 ≠ p.2}) =>
    hpair_cor p.1.1 p.1.2 p.2
  let W_cor : {p : S.M // p ∈ F_cor} → Set (BAll S) := fun c =>
    (W_corAll \ F_end_all) ∩
    (⋂ d, ⋂ h : c ≠ d, Uc₁ ⟨(c, d), h⟩) ∩
    (⋂ d, ⋂ h : d ≠ c, Uc₂ ⟨(d, c), h⟩)
  have hWcor_o : ∀ c, IsOpen (W_cor c) := fun c =>
    ((hWcorAll_o.sdiff hFend_cl).inter
      (isOpen_iInter_of_finite fun d => isOpen_iInter_of_finite fun h => hUc1_o ⟨(c, d), h⟩)).inter
      (isOpen_iInter_of_finite fun d => isOpen_iInter_of_finite fun h => hUc2_o ⟨(d, c), h⟩)
  have hcor_Wcor : ∀ c, corB c ∈ W_cor c := fun c =>
    ⟨⟨⟨hCor_sub ⟨sliceIntToSlice S (q_c c), by change S.sliceMarking.map (q_c c) ∈ axisCorners S; rw [hq_c c]; exact hF_eq ▸ c.2, inclIntToAll_qInt S (q_c c)⟩,
       hcor_out_Fend c⟩,
      Set.mem_iInter.mpr fun d => Set.mem_iInter.mpr fun h => hc1U ⟨(c, d), h⟩⟩,
     Set.mem_iInter.mpr fun d => Set.mem_iInter.mpr fun h => hc2U ⟨(d, c), h⟩⟩
  have hdisj_Whor_Wcor : ∀ c, Disjoint W_hor (W_cor c) := fun c =>
    hdisj_HC.mono Set.sdiff_subset (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.sdiff_subset))
  have hdisj_Wcor_Wcor : Pairwise fun c₁ c₂ => Disjoint (W_cor c₁) (W_cor c₂) := fun c₁ c₂ hne => by
    dsimp only; rw [Set.disjoint_left]; intro b hb1 hb2
    have h1 : b ∈ Uc₁ ⟨(c₁, c₂), hne⟩ := Set.mem_iInter.mp (Set.mem_iInter.mp hb1.1.2 c₂) hne
    have h2 : b ∈ Uc₂ ⟨(c₁, c₂), hne⟩ := Set.mem_iInter.mp (Set.mem_iInter.mp hb2.2 c₁) hne
    exact Set.disjoint_left.mp (hU12d ⟨(c₁, c₂), hne⟩) h1 h2
  -- Step 4: Choose collar radius `ρ_H > 0` fitting inside `W_hor` and `U_col`!
  obtain ⟨U_col, hUcol_o, hUcol_H, hUcol_rng⟩ := S.sliceCollar_nhds
  let U_col_W : Set S.M := U_col ∩ (S.sliceᶜ ∪ Subtype.val '' ((qAll S) ⁻¹' W_hor))
  have hUcolW_o : IsOpen U_col_W := by
    have hpre : IsOpen ((qAll S) ⁻¹' W_hor) := hWhor_o.preimage (sliceAllAction S).continuous_proj
    rw [isOpen_induced_iff] at hpre
    rcases hpre with ⟨V_M, hVM_o, hVM_eq⟩
    have heq : U_col_W = U_col ∩ (S.sliceᶜ ∪ V_M) := by
      ext p; simp only [U_col_W, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_image,
        Set.mem_preimage, Subtype.exists]
      refine and_congr_right fun _ => ?_
      by_cases hp : p ∈ S.slice
      · simp only [hp, not_true_eq_false, false_or]
        constructor
        · rintro ⟨q, hq, hqW, rfl⟩
          change (⟨q, hq⟩ : S.slice) ∈ Subtype.val ⁻¹' V_M
          rw [hVM_eq]; exact hqW
        · intro hpV
          refine ⟨p, hp, ?_, rfl⟩
          change (⟨p, hp⟩ : S.slice) ∈ (qAll S) ⁻¹' W_hor
          rw [← hVM_eq]; exact hpV
      · simp [hp]
    rw [heq]
    exact hUcol_o.inter (S.slice_closed.isOpen_compl.union hVM_o)
  have hH_in_UcolW : ∀ q : S.H, S.sliceCollar.map (horizonMk S 0 q) ∈ U_col_W := fun q => by
    have h0 : S.sliceCollar.map (horizonMk S 0 q) = S.horizonEmb q := S.sliceCollar_zero q
    rw [h0]
    refine ⟨hUcol_H ⟨q, rfl⟩, Or.inr ?_⟩
    have hsl : S.horizonEmb q ∈ S.slice := (S.horizonEmb_range ▸ Set.mem_range_self q).1
    exact ⟨⟨S.horizonEmb q, hsl⟩, hHor_Whor ⟨q, rfl⟩, rfl⟩
  have hex_ρH : ∃ ρ_H : ℝ, 0 < ρ_H ∧
      ∀ ρ, |ρ| < ρ_H → ∀ q : S.H, S.sliceCollar.map (horizonMk S ρ q) ∈ U_col_W := by
    have hpre_o : IsOpen (S.sliceCollar.map ⁻¹' U_col_W) :=
      hUcolW_o.preimage S.sliceCollar.embedded.contMDiff.continuous
    have hpt : ∀ q : S.H, ∃ (ε : ℝ) (V : Set S.H), 0 < ε ∧ IsOpen V ∧ q ∈ V ∧
        (Set.Ioo (-ε) ε ×ˢ V : Set (HorizonCylinder S.H)) ⊆ S.sliceCollar.map ⁻¹' U_col_W := fun q => by
      have hmem : (horizonMk S 0 q) ∈ S.sliceCollar.map ⁻¹' U_col_W := hH_in_UcolW q
      have hnhds : S.sliceCollar.map ⁻¹' U_col_W ∈ 𝓝 ((0 : ℝ), q) := hpre_o.mem_nhds hmem
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      rcases hnhds with ⟨A, hA, B, hB, hAB⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hA
      obtain ⟨V, hVB, hVo, hqV⟩ := mem_nhds_iff.mp hB
      refine ⟨ε, V, hε, hVo, hqV, fun x hx => hAB ⟨hball ?_, hVB hx.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hx.1
    choose ε V hε hVo hqV hsub using hpt
    obtain ⟨G, hG⟩ := isCompact_univ.elim_finite_subcover V hVo fun q _ => Set.mem_iUnion.mpr ⟨q, hqV q⟩
    have hGne : G.Nonempty := by
      obtain ⟨q₀⟩ := S.connH.toNonempty
      rcases Set.mem_iUnion₂.mp (hG (Set.mem_univ q₀)) with ⟨q, hqG, _⟩
      exact ⟨q, hqG⟩
    refine ⟨G.inf' hGne ε, (Finset.lt_inf'_iff hGne).mpr fun q _ => hε q, fun ρ hρ q => ?_⟩
    rcases Set.mem_iUnion₂.mp (hG (Set.mem_univ q)) with ⟨q', hq'G, hqV'⟩
    exact hsub q' ⟨abs_lt.mp (lt_of_lt_of_le hρ (Finset.inf'_le ε hq'G)), hqV'⟩
  obtain ⟨ρ_H, hρH_pos, hρH_in⟩ := hex_ρH
  -- Helper: open sets in `HorizonCylinder S.H` inside `(-ρ_H, ρ_H) × S.H` push to open sets in `BAll S`!
  have hcol_push_open : ∀ (A : Set (HorizonCylinder S.H)), IsOpen A →
      (∀ x ∈ A, |x.1| < ρ_H) →
      IsOpen (qAll S '' {p : S.slice | ∃ x ∈ A, 0 ≤ x.1 ∧ S.sliceCollar.map x = p.1}) := by
    intro A hAo hA_sub
    obtain ⟨W_M, hWMo, hWM_eq⟩ :=
      S.sliceCollar.embedded.isEmbedding.isInducing.isOpen_iff.mp hAo
    have hset : {p : S.slice | ∃ x ∈ A, 0 ≤ x.1 ∧ S.sliceCollar.map x = p.1} =
        Subtype.val ⁻¹' (W_M ∩ U_col) := by
      ext ⟨p, hp⟩; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨x, hxA, _, rfl⟩
        exact ⟨by change x ∈ S.sliceCollar.map ⁻¹' W_M; rw [hWM_eq]; exact hxA,
          (hρH_in x.1 (hA_sub x hxA) x.2).1⟩
      · rintro ⟨hpW, hpU⟩
        rcases hUcol_rng ⟨hpU, hp⟩ with ⟨x, hx_eq⟩
        have hxA : x ∈ A := by rw [← hWM_eq]; change S.sliceCollar.map x ∈ W_M; rwa [hx_eq]
        have hx0 : 0 ≤ x.1 := (S.sliceCollar_mem_slice_iff x.1 x.2).mp (hx_eq.symm ▸ hp)
        exact ⟨x, hxA, hx0, hx_eq⟩
    rw [hset]
    exact (sliceAllAction S).isOpenMap_proj _ ((hWMo.inter hUcol_o).preimage continuous_subtype_val)
  -- Step 5: Choose shrunk corner radii `δ_c ∈ (0, (C_c c).δ)` fitting inside `W_cor c`!
  have hex_δc : ∀ c : {p : S.M // p ∈ F_cor}, ∃ δ : ℝ, 0 < δ ∧ δ < (C_c c).δ ∧
      ∀ p : QuadDisk (C_c c).r_euc, p.1.1 ^ 2 + p.1.2 ^ 2 < δ ^ 2 →
        inclIntToAll S ((C_c c).quotHomeo.symm p).1 ∈ W_cor c := by
    intro c
    let g : QuadDisk (C_c c).r_euc → BAll S := fun p => inclIntToAll S ((C_c c).quotHomeo.symm p).1
    have hg_cont : Continuous g :=
      (inclIntToAll_isOpenEmbedding S).continuous.comp (continuous_subtype_val.comp (C_c c).quotHomeo.symm.continuous)
    let p0 : QuadDisk (C_c c).r_euc := ⟨(0, 0), le_rfl, le_rfl, by simp [sq_pos_of_pos (C_c c).r_euc_pos]⟩
    have hg0 : g p0 = corB c := by
      dsimp only [g, p0, corB]
      rw [RawAxisCornerChart.quotHomeo_symm_val]
      have h0 : (![(0 : ℝ), 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
      rw [h0, (C_c c).sliceMap_zero]
    have hpre : g ⁻¹' W_cor c ∈ 𝓝 p0 := ((hWcor_o c).preimage hg_cont).mem_nhds (by show g p0 ∈ W_cor c; rw [hg0]; exact hcor_Wcor c)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let δ : ℝ := min (ε / 2) ((C_c c).δ / 2)
    refine ⟨δ, lt_min (half_pos hε) (half_pos (C_c c).δ_pos),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self (C_c c).δ_pos), fun p hp => hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    have h1 : |p.1.1| < δ := by nlinarith [sq_abs p.1.1, abs_nonneg p.1.1, sq_nonneg p.1.2, lt_min (half_pos hε) (half_pos (C_c c).δ_pos)]
    have h2 : |p.1.2| < δ := by nlinarith [sq_abs p.1.2, abs_nonneg p.1.2, sq_nonneg p.1.1, lt_min (half_pos hε) (half_pos (C_c c).δ_pos)]
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    simp only [p0, Real.dist_eq, sub_zero]
    exact max_lt (lt_trans h1 hδ_lt) (lt_trans h2 hδ_lt)
  choose δ_c hδc_pos hδc_lt hδc_in using hex_δc
  -- Step 6: Define `dir` and `φ` uniformly on `Ioo 0 1`!
  let dir : StubIdx F_cor → ℤ × ℤ
    | .horLeft => vL_raw
    | .horRight => vR_raw
    | .end01 => (0, 1)
    | .end10 => (1, 0)
    | .corner c false => vL_c c
    | .corner c true => vR_c c
  have hdir_prim : ∀ s, PrimitiveLatticeVec (dir s) := fun s => by
    cases s with
    | horLeft => exact hvL
    | horRight => exact hvR
    | end01 => exact by show Int.gcd 0 1 = 1; norm_num
    | end10 => exact by show Int.gcd 1 0 = 1; norm_num
    | corner c b => cases b; exact (C_c c).vL_prim; exact (C_c c).vR_prim
  -- Parameterizations `φ s : ℝ → BAll S`
  let φ_horL : ℝ → BAll S := fun t =>
    qAll S ⟨S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ 0)),
      (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _)⟩
  let φ_horR : ℝ → BAll S := fun t =>
    qAll S ⟨S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ hm.L_H)),
      (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _)⟩
  let radOfT : ℝ → ℝ := fun t => R_cut + (1 - t) / max t (1 / 2000)
  -- Actually simpler: `R_cut + (1 - t) / t` is continuous on `Ioo 0 1`, equals `R_cut + 1` at `t = 1/2`!
  let radEnd : ℝ → ℝ := stubRadEnd R_cut
  have hradEnd_gt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R_cut < radEnd t := fun t ht => by
    dsimp only [radEnd, stubRadEnd]; have : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht.2) ht.1; linarith
  have hradEnd_half : radEnd (1 / 2) = R_cut + 1 := by dsimp only [radEnd, stubRadEnd]; norm_num
  have hradEnd_ge_iff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R_cut + 1 ≤ radEnd t ↔ t ≤ 1 / 2 := fun t ht => by
    dsimp only [radEnd, stubRadEnd]
    have h1 : 1 ≤ (1 - t) / t ↔ t ≤ 1 / 2 := by
      rw [one_le_div ht.1]; constructor <;> intro h <;> linarith
    constructor <;> intro h
    · exact h1.mp (by linarith)
    · linarith [h1.mpr h]
  have hradEnd_gt_iff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R_cut + 1 < radEnd t ↔ t < 1 / 2 := fun t ht => by
    dsimp only [radEnd, stubRadEnd]
    have h1 : 1 < (1 - t) / t ↔ t < 1 / 2 := by
      rw [one_lt_div ht.1]; constructor <;> intro h <;> linarith
    constructor <;> intro h
    · exact h1.mp (by linarith)
    · linarith [h1.mpr h]
  have hend01_mem_sl : ∀ r : ℝ, S.R_end < r → S.endChart ![0, r, 0, 0, 0] ∈ S.slice :=
    fun _ hr => end01_mem_slice S hr
  have hend10_mem_sl : ∀ r : ℝ, S.R_end < r → S.endChart ![0, 0, 0, r, 0] ∈ S.slice :=
    fun _ hr => end10_mem_slice S hr
  let φ_e01 : ℝ → BAll S := fun t =>
    qAll S ⟨S.endChart ![0, max R_cut (radEnd t), 0, 0, 0],
      hend01_mem_sl _ (lt_of_lt_of_le hRcut_end (le_max_left _ _))⟩
  let φ_e10 : ℝ → BAll S := fun t =>
    qAll S ⟨S.endChart ![0, 0, 0, max R_cut (radEnd t), 0],
      hend10_mem_sl _ (lt_of_lt_of_le hRcut_end (le_max_left _ _))⟩
  let φ_corL : {p : S.M // p ∈ F_cor} → ℝ → BAll S := fun c t =>
    inclIntToAll S (qInt S ((C_c c).sliceMap ![0, 0, t * δ_c c, 0]))
  let φ_corR : {p : S.M // p ∈ F_cor} → ℝ → BAll S := fun c t =>
    inclIntToAll S (qInt S ((C_c c).sliceMap ![t * δ_c c, 0, 0, 0]))
  let φ : StubIdx F_cor → ℝ → BAll S
    | .horLeft => φ_horL
    | .horRight => φ_horR
    | .end01 => φ_e01
    | .end10 => φ_e10
    | .corner c false => φ_corL c
    | .corner c true => φ_corR c
  -- Continuity on `Ioo 0 1`
  have hφ_cont : ∀ s, ContinuousOn (φ s) (Set.Ioo 0 1) := fun s => by
    cases s with
    | horLeft =>
      refine ((sliceAllAction S).continuous_proj.comp (Continuous.subtype_mk ?_ _)).continuousOn
      exact S.sliceCollar.embedded.contMDiff.continuous.comp
        ((continuous_const.max (continuous_id.mul continuous_const)).prodMk continuous_const)
    | horRight =>
      refine ((sliceAllAction S).continuous_proj.comp (Continuous.subtype_mk ?_ _)).continuousOn
      exact S.sliceCollar.embedded.contMDiff.continuous.comp
        ((continuous_const.max (continuous_id.mul continuous_const)).prodMk continuous_const)
    | end01 =>
      have hrad_c : ContinuousOn radEnd (Set.Ioo 0 1) :=
        continuousOn_const.add ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun t ht => ht.1.ne')
      have hx_c : ContinuousOn (fun t : ℝ => (![0, max R_cut (radEnd t), 0, 0, 0] : Coord5)) (Set.Ioo 0 1) := by
        rw [continuousOn_pi]; intro i; fin_cases i
        · exact continuousOn_const
        · exact (continuous_const.max continuous_id).comp_continuousOn hrad_c
        · exact continuousOn_const
        · exact continuousOn_const
        · exact continuousOn_const
      have hm_c : ContinuousOn (fun t : ℝ => S.endChart ![0, max R_cut (radEnd t), 0, 0, 0]) (Set.Ioo 0 1) :=
        S.endChart_smooth.continuousOn.comp hx_c fun t _ => by
          show S.R_end < spatialRadius _; unfold spatialRadius
          have hpos : 0 ≤ max R_cut (radEnd t) := le_trans hRcut_pos.le (le_max_left _ _)
          have hsq : (![0, max R_cut (radEnd t), 0, 0, 0] : Coord5) 1 ^ 2 +
              (![0, max R_cut (radEnd t), 0, 0, 0] : Coord5) 2 ^ 2 +
              (![0, max R_cut (radEnd t), 0, 0, 0] : Coord5) 3 ^ 2 +
              (![0, max R_cut (radEnd t), 0, 0, 0] : Coord5) 4 ^ 2 = max R_cut (radEnd t) ^ 2 := by simp
          rw [hsq, Real.sqrt_sq hpos]; exact lt_of_lt_of_le hRcut_end (le_max_left _ _)
      exact (sliceAllAction S).continuous_proj.comp_continuousOn
        (continuousOn_iff_continuous_domRestrict.mpr ((continuousOn_iff_continuous_domRestrict.mp hm_c).subtype_mk _))
    | end10 =>
      have hrad_c : ContinuousOn radEnd (Set.Ioo 0 1) :=
        continuousOn_const.add ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun t ht => ht.1.ne')
      have hx_c : ContinuousOn (fun t : ℝ => (![0, 0, 0, max R_cut (radEnd t), 0] : Coord5)) (Set.Ioo 0 1) := by
        rw [continuousOn_pi]; intro i; fin_cases i
        · exact continuousOn_const
        · exact continuousOn_const
        · exact continuousOn_const
        · exact (continuous_const.max continuous_id).comp_continuousOn hrad_c
        · exact continuousOn_const
      have hm_c : ContinuousOn (fun t : ℝ => S.endChart ![0, 0, 0, max R_cut (radEnd t), 0]) (Set.Ioo 0 1) :=
        S.endChart_smooth.continuousOn.comp hx_c fun t _ => by
          show S.R_end < spatialRadius _; unfold spatialRadius
          have hpos : 0 ≤ max R_cut (radEnd t) := le_trans hRcut_pos.le (le_max_left _ _)
          have hsq : (![0, 0, 0, max R_cut (radEnd t), 0] : Coord5) 1 ^ 2 +
              (![0, 0, 0, max R_cut (radEnd t), 0] : Coord5) 2 ^ 2 +
              (![0, 0, 0, max R_cut (radEnd t), 0] : Coord5) 3 ^ 2 +
              (![0, 0, 0, max R_cut (radEnd t), 0] : Coord5) 4 ^ 2 = max R_cut (radEnd t) ^ 2 := by simp
          rw [hsq, Real.sqrt_sq hpos]; exact lt_of_lt_of_le hRcut_end (le_max_left _ _)
      exact (sliceAllAction S).continuous_proj.comp_continuousOn
        (continuousOn_iff_continuous_domRestrict.mpr ((continuousOn_iff_continuous_domRestrict.mp hm_c).subtype_mk _))
    | corner c b =>
      cases b
      · have hw_c : ContinuousOn (fun t : ℝ => (![0, 0, t * δ_c c, 0] : Coord4)) (Set.Ioo 0 1) := by
          rw [continuousOn_pi]; intro i; fin_cases i
          · exact continuousOn_const
          · exact continuousOn_const
          · exact continuousOn_id.mul continuousOn_const
          · exact continuousOn_const
        have hs_c := (C_c c).sliceMap_smooth.continuousOn.comp hw_c fun t ht => by
          show ∑ i : Fin 4, (![0, 0, t * δ_c c, 0] : Coord4) i ^ 2 < (C_c c).r_euc ^ 2
          simp [Fin.sum_univ_four]
          have h1 : t * δ_c c < (C_c c).r_euc := by
            have hlt : t * δ_c c < δ_c c := by nlinarith [ht.2, hδc_pos c]
            linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
          nlinarith [mul_pos ht.1 (hδc_pos c), h1]
        exact ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).comp_continuousOn hs_c
      · have hw_c : ContinuousOn (fun t : ℝ => (![t * δ_c c, 0, 0, 0] : Coord4)) (Set.Ioo 0 1) := by
          rw [continuousOn_pi]; intro i; fin_cases i
          · exact continuousOn_id.mul continuousOn_const
          · exact continuousOn_const
          · exact continuousOn_const
          · exact continuousOn_const
        have hs_c := (C_c c).sliceMap_smooth.continuousOn.comp hw_c fun t ht => by
          show ∑ i : Fin 4, (![t * δ_c c, 0, 0, 0] : Coord4) i ^ 2 < (C_c c).r_euc ^ 2
          simp [Fin.sum_univ_four]
          have h1 : t * δ_c c < (C_c c).r_euc := by
            have hlt : t * δ_c c < δ_c c := by nlinarith [ht.2, hδc_pos c]
            linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
          nlinarith [mul_pos ht.1 (hδc_pos c), h1]
        exact ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).comp_continuousOn hs_c
  -- Injectivity on `Ioo 0 1`
  have hφ_inj : ∀ s, Set.InjOn (φ s) (Set.Ioo 0 1) := fun s t₁ ht₁ t₂ ht₂ heq => by
    cases s with
    | horLeft =>
      obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp heq
      have hact' : S.axialFlow θ₁ θ₂ (S.sliceCollar.map (horizonMk S (max 0 (t₁ * ρ_H)) (hm.γ 0))) =
          S.sliceCollar.map (horizonMk S (max 0 (t₂ * ρ_H)) (hm.γ 0)) := congrArg Subtype.val hact
      have hval : S.axialFlow θ₁ θ₂ (S.sliceCollar.map (t₁ * ρ_H, hm.γ 0)) =
          S.sliceCollar.map (t₂ * ρ_H, hm.γ 0) := by
        simpa [horizonMk, max_eq_right (mul_nonneg ht₁.1.le hρH_pos.le),
          max_eq_right (mul_nonneg ht₂.1.le hρH_pos.le)] using hact'
      rw [S.sliceCollar_axial θ₁ θ₂ (t₁ * ρ_H) (hm.γ 0) (axialH S θ₁ θ₂ (hm.γ 0))
        (horizonEmb_axialH S θ₁ θ₂ (hm.γ 0)).symm] at hval
      have hpair := S.sliceCollar.embedded.isEmbedding.injective hval
      have h1 : t₁ * ρ_H = t₂ * ρ_H := congrArg Prod.fst hpair
      exact mul_right_cancel₀ hρH_pos.ne' h1
    | horRight =>
      obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp heq
      have hact' : S.axialFlow θ₁ θ₂ (S.sliceCollar.map (horizonMk S (max 0 (t₁ * ρ_H)) (hm.γ hm.L_H))) =
          S.sliceCollar.map (horizonMk S (max 0 (t₂ * ρ_H)) (hm.γ hm.L_H)) := congrArg Subtype.val hact
      have hval : S.axialFlow θ₁ θ₂ (S.sliceCollar.map (t₁ * ρ_H, hm.γ hm.L_H)) =
          S.sliceCollar.map (t₂ * ρ_H, hm.γ hm.L_H) := by
        simpa [horizonMk, max_eq_right (mul_nonneg ht₁.1.le hρH_pos.le),
          max_eq_right (mul_nonneg ht₂.1.le hρH_pos.le)] using hact'
      rw [S.sliceCollar_axial θ₁ θ₂ (t₁ * ρ_H) (hm.γ hm.L_H) (axialH S θ₁ θ₂ (hm.γ hm.L_H))
        (horizonEmb_axialH S θ₁ θ₂ (hm.γ hm.L_H)).symm] at hval
      have h1 : t₁ * ρ_H = t₂ * ρ_H := congrArg Prod.fst (S.sliceCollar.embedded.isEmbedding.injective hval)
      exact mul_right_cancel₀ hρH_pos.ne' h1
    | end01 =>
      obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp heq
      have hact' : S.axialFlow θ₁ θ₂ (S.endChart ![0, max R_cut (radEnd t₁), 0, 0, 0]) =
          S.endChart ![0, max R_cut (radEnd t₂), 0, 0, 0] := congrArg Subtype.val hact
      have hval : S.axialFlow θ₁ θ₂ (S.endChart ![0, radEnd t₁, 0, 0, 0]) =
          S.endChart ![0, radEnd t₂, 0, 0, 0] := by
        simpa [max_eq_right (hradEnd_gt t₁ ht₁).le, max_eq_right (hradEnd_gt t₂ ht₂).le] using hact'
      have hpos1 : 0 < radEnd t₁ := lt_trans hRcut_pos (hradEnd_gt t₁ ht₁)
      have hpos2 : 0 < radEnd t₂ := lt_trans hRcut_pos (hradEnd_gt t₂ ht₂)
      have hsr1 : spatialRadius ![0, radEnd t₁, 0, 0, 0] = radEnd t₁ := by
        unfold spatialRadius
        have hsq : (![0, radEnd t₁, 0, 0, 0] : Coord5) 1 ^ 2 + (![0, radEnd t₁, 0, 0, 0] : Coord5) 2 ^ 2 +
            (![0, radEnd t₁, 0, 0, 0] : Coord5) 3 ^ 2 + (![0, radEnd t₁, 0, 0, 0] : Coord5) 4 ^ 2 = radEnd t₁ ^ 2 := by simp
        rw [hsq, Real.sqrt_sq hpos1.le]
      have hsr2 : spatialRadius ![0, radEnd t₂, 0, 0, 0] = radEnd t₂ := by
        unfold spatialRadius
        have hsq : (![0, radEnd t₂, 0, 0, 0] : Coord5) 1 ^ 2 + (![0, radEnd t₂, 0, 0, 0] : Coord5) 2 ^ 2 +
            (![0, radEnd t₂, 0, 0, 0] : Coord5) 3 ^ 2 + (![0, radEnd t₂, 0, 0, 0] : Coord5) 4 ^ 2 = radEnd t₂ ^ 2 := by simp
        rw [hsq, Real.sqrt_sq hpos2.le]
      have hdom1 : (![0, radEnd t₁, 0, 0, 0] : Coord5) ∈ endDomain S.R_end := by
        show S.R_end < spatialRadius _; rw [hsr1]; exact lt_trans hRcut_end (hradEnd_gt t₁ ht₁)
      have hdom2 : (![0, radEnd t₂, 0, 0, 0] : Coord5) ∈ endDomain S.R_end := by
        show S.R_end < spatialRadius _; rw [hsr2]; exact lt_trans hRcut_end (hradEnd_gt t₂ ht₂)
      rw [← S.endChart_axial θ₁ θ₂ _ hdom1] at hval
      have hinv := congrArg S.endChartInv hval
      rw [S.endChart_left_inv _ (by show S.R_end < spatialRadius _; rw [spatialRadius_axialRot5]; exact hdom1),
          S.endChart_left_inv _ hdom2] at hinv
      have hrad := congrArg spatialRadius hinv
      rw [spatialRadius_axialRot5, hsr1, hsr2] at hrad
      dsimp only [radEnd, stubRadEnd] at hrad
      have hdiv : (1 - t₁) / t₁ = (1 - t₂) / t₂ := by linarith
      rw [div_eq_div_iff ht₁.1.ne' ht₂.1.ne'] at hdiv; linarith
    | end10 =>
      obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp heq
      have hact' : S.axialFlow θ₁ θ₂ (S.endChart ![0, 0, 0, max R_cut (radEnd t₁), 0]) =
          S.endChart ![0, 0, 0, max R_cut (radEnd t₂), 0] := congrArg Subtype.val hact
      have hval : S.axialFlow θ₁ θ₂ (S.endChart ![0, 0, 0, radEnd t₁, 0]) =
          S.endChart ![0, 0, 0, radEnd t₂, 0] := by
        simpa [max_eq_right (hradEnd_gt t₁ ht₁).le, max_eq_right (hradEnd_gt t₂ ht₂).le] using hact'
      have hpos1 : 0 < radEnd t₁ := lt_trans hRcut_pos (hradEnd_gt t₁ ht₁)
      have hpos2 : 0 < radEnd t₂ := lt_trans hRcut_pos (hradEnd_gt t₂ ht₂)
      have hsr1 : spatialRadius ![0, 0, 0, radEnd t₁, 0] = radEnd t₁ := by
        unfold spatialRadius
        have hsq : (![0, 0, 0, radEnd t₁, 0] : Coord5) 1 ^ 2 + (![0, 0, 0, radEnd t₁, 0] : Coord5) 2 ^ 2 +
            (![0, 0, 0, radEnd t₁, 0] : Coord5) 3 ^ 2 + (![0, 0, 0, radEnd t₁, 0] : Coord5) 4 ^ 2 = radEnd t₁ ^ 2 := by simp
        rw [hsq, Real.sqrt_sq hpos1.le]
      have hsr2 : spatialRadius ![0, 0, 0, radEnd t₂, 0] = radEnd t₂ := by
        unfold spatialRadius
        have hsq : (![0, 0, 0, radEnd t₂, 0] : Coord5) 1 ^ 2 + (![0, 0, 0, radEnd t₂, 0] : Coord5) 2 ^ 2 +
            (![0, 0, 0, radEnd t₂, 0] : Coord5) 3 ^ 2 + (![0, 0, 0, radEnd t₂, 0] : Coord5) 4 ^ 2 = radEnd t₂ ^ 2 := by simp
        rw [hsq, Real.sqrt_sq hpos2.le]
      have hdom1 : (![0, 0, 0, radEnd t₁, 0] : Coord5) ∈ endDomain S.R_end := by
        show S.R_end < spatialRadius _; rw [hsr1]; exact lt_trans hRcut_end (hradEnd_gt t₁ ht₁)
      have hdom2 : (![0, 0, 0, radEnd t₂, 0] : Coord5) ∈ endDomain S.R_end := by
        show S.R_end < spatialRadius _; rw [hsr2]; exact lt_trans hRcut_end (hradEnd_gt t₂ ht₂)
      rw [← S.endChart_axial θ₁ θ₂ _ hdom1] at hval
      have hinv := congrArg S.endChartInv hval
      rw [S.endChart_left_inv _ (by show S.R_end < spatialRadius _; rw [spatialRadius_axialRot5]; exact hdom1),
          S.endChart_left_inv _ hdom2] at hinv
      have hrad := congrArg spatialRadius hinv
      rw [spatialRadius_axialRot5, hsr1, hsr2] at hrad
      dsimp only [radEnd, stubRadEnd] at hrad
      have hdiv : (1 - t₁) / t₁ = (1 - t₂) / t₂ := by linarith
      rw [div_eq_div_iff ht₁.1.ne' ht₂.1.ne'] at hdiv; linarith
    | corner c b =>
      have hlt1 : t₁ * δ_c c < (C_c c).r_euc := by
        have hlt : t₁ * δ_c c < δ_c c := by nlinarith [ht₁.2, hδc_pos c]
        linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
      have hlt2 : t₂ * δ_c c < (C_c c).r_euc := by
        have hlt : t₂ * δ_c c < δ_c c := by nlinarith [ht₂.2, hδc_pos c]
        linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
      cases b
      · have hq := (inclIntToAll_isOpenEmbedding S).injective heq
        have hp1 : ((0 : ℝ), t₁ * δ_c c) ∈ QuadDisk (C_c c).r_euc :=
          ⟨le_rfl, mul_nonneg ht₁.1.le (hδc_pos c).le, by nlinarith [mul_pos ht₁.1 (hδc_pos c), hlt1]⟩
        have hp2 : ((0 : ℝ), t₂ * δ_c c) ∈ QuadDisk (C_c c).r_euc :=
          ⟨le_rfl, mul_nonneg ht₂.1.le (hδc_pos c).le, by nlinarith [mul_pos ht₂.1 (hδc_pos c), hlt2]⟩
        have hsub : (C_c c).quotHomeo.symm ⟨(0, t₁ * δ_c c), hp1⟩ = (C_c c).quotHomeo.symm ⟨(0, t₂ * δ_c c), hp2⟩ :=
          Subtype.ext hq
        have h2 := congrArg (fun p : QuadDisk (C_c c).r_euc => p.1.2) ((C_c c).quotHomeo.symm.injective hsub)
        exact mul_right_cancel₀ (hδc_pos c).ne' h2
      · have hq := (inclIntToAll_isOpenEmbedding S).injective heq
        have hp1 : (t₁ * δ_c c, (0 : ℝ)) ∈ QuadDisk (C_c c).r_euc :=
          ⟨mul_nonneg ht₁.1.le (hδc_pos c).le, le_rfl, by nlinarith [mul_pos ht₁.1 (hδc_pos c), hlt1]⟩
        have hp2 : (t₂ * δ_c c, (0 : ℝ)) ∈ QuadDisk (C_c c).r_euc :=
          ⟨mul_nonneg ht₂.1.le (hδc_pos c).le, le_rfl, by nlinarith [mul_pos ht₂.1 (hδc_pos c), hlt2]⟩
        have hsub : (C_c c).quotHomeo.symm ⟨(t₁ * δ_c c, 0), hp1⟩ = (C_c c).quotHomeo.symm ⟨(t₂ * δ_c c, 0), hp2⟩ :=
          Subtype.ext hq
        have h1 := congrArg (fun p : QuadDisk (C_c c).r_euc => p.1.1) ((C_c c).quotHomeo.symm.injective hsub)
        exact mul_right_cancel₀ (hδc_pos c).ne' h1
  -- Membership in `OpenAxisB S` and `HasAxisDir`
  have hφ_mem_dir : ∀ s, ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ s t ∈ OpenAxisB S ∧ HasAxisDir S (φ s t) (dir s) := by
    intro s t ht
    cases s with
    | horLeft =>
      have hpos : 0 < t * ρ_H := mul_pos ht.1 hρH_pos
      have hmx : max 0 (t * ρ_H) = t * ρ_H := max_eq_right hpos.le
      have hv_van : (vL_raw.1 : ℝ) • S.Φ₁ (S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ 0))) +
          (vL_raw.2 : ℝ) • S.Φ₂ (S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ 0))) = 0 := by
        rw [sliceCollar_lincomb_eq_zero_iff]
        apply mfderiv_horizonEmb_inj S (hm.γ 0)
        rw [map_add, map_smul, map_smul, map_zero, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂]
        exact hm.s_pole_left (hm.γ 0) (hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩)
      have hv_ne : vL_raw ≠ (0, 0) := fun h0 => by rw [h0] at hvL; simp [PrimitiveLatticeVec] at hvL
      refine ⟨?_, ?_⟩
      · dsimp only [φ, φ_horL]; rw [qAll_mem_OpenAxisB_iff]
        simp only [hmx]
        refine ⟨⟨(S.sliceCollar_mem_slice_iff _ _).mpr hpos.le,
          S.sliceCollar_pos_mem_exterior _ _ hpos⟩, fun hreg => ?_, fun hcor => ?_⟩
        · have hc := hreg.2 ![(vL_raw.1 : ℝ), (vL_raw.2 : ℝ)] hv_van
          have h0 : (vL_raw.1 : ℝ) = 0 := by simpa using congrFun hc 0
          have h1 : (vL_raw.2 : ℝ) = 0 := by simpa using congrFun hc 1
          exact hv_ne (Prod.ext (Int.cast_eq_zero.mp h0) (Int.cast_eq_zero.mp h1))
        · rcases horizon_ΦH_not_both_zero S (hm.γ 0) with h1 | h2
          · apply h1
            have h := (sliceCollar_lincomb_eq_zero_iff S (t * ρ_H) (hm.γ 0) 1 0).mp (by simp [hcor.2.1])
            simpa using h
          · apply h2
            have h := (sliceCollar_lincomb_eq_zero_iff S (t * ρ_H) (hm.γ 0) 0 1).mp (by simp [hcor.2.2])
            simpa using h
      · dsimp only [φ, φ_horL, dir]
        refine hasAxisDir_of_rep S hvL ?_
        change (vL_raw.1 : ℝ) • S.Φ₁ (S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ 0))) +
          (vL_raw.2 : ℝ) • S.Φ₂ (S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ 0))) = 0
        rw [hmx]; exact hv_van
    | horRight =>
      have hpos : 0 < t * ρ_H := mul_pos ht.1 hρH_pos
      have hmx : max 0 (t * ρ_H) = t * ρ_H := max_eq_right hpos.le
      have hv_van : (vR_raw.1 : ℝ) • S.Φ₁ (S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ hm.L_H))) +
          (vR_raw.2 : ℝ) • S.Φ₂ (S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ hm.L_H))) = 0 := by
        rw [sliceCollar_lincomb_eq_zero_iff]
        apply mfderiv_horizonEmb_inj S (hm.γ hm.L_H)
        rw [map_add, map_smul, map_smul, map_zero, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂]
        exact hm.s_pole_right (hm.γ hm.L_H) (hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩)
      have hv_ne : vR_raw ≠ (0, 0) := fun h0 => by rw [h0] at hvR; simp [PrimitiveLatticeVec] at hvR
      refine ⟨?_, ?_⟩
      · dsimp only [φ, φ_horR]; rw [qAll_mem_OpenAxisB_iff]
        simp only [hmx]
        refine ⟨⟨(S.sliceCollar_mem_slice_iff _ _).mpr hpos.le,
          S.sliceCollar_pos_mem_exterior _ _ hpos⟩, fun hreg => ?_, fun hcor => ?_⟩
        · have hc := hreg.2 ![(vR_raw.1 : ℝ), (vR_raw.2 : ℝ)] hv_van
          have h0 : (vR_raw.1 : ℝ) = 0 := by simpa using congrFun hc 0
          have h1 : (vR_raw.2 : ℝ) = 0 := by simpa using congrFun hc 1
          exact hv_ne (Prod.ext (Int.cast_eq_zero.mp h0) (Int.cast_eq_zero.mp h1))
        · rcases horizon_ΦH_not_both_zero S (hm.γ hm.L_H) with h1 | h2
          · apply h1
            have h := (sliceCollar_lincomb_eq_zero_iff S (t * ρ_H) (hm.γ hm.L_H) 1 0).mp (by simp [hcor.2.1])
            simpa using h
          · apply h2
            have h := (sliceCollar_lincomb_eq_zero_iff S (t * ρ_H) (hm.γ hm.L_H) 0 1).mp (by simp [hcor.2.2])
            simpa using h
      · dsimp only [φ, φ_horR, dir]
        refine hasAxisDir_of_rep S hvR ?_
        change (vR_raw.1 : ℝ) • S.Φ₁ (S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ hm.L_H))) +
          (vR_raw.2 : ℝ) • S.Φ₂ (S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ hm.L_H))) = 0
        rw [hmx]; exact hv_van
    | end01 =>
      have hgt : R_cut < radEnd t := hradEnd_gt t ht
      have hmx : max R_cut (radEnd t) = radEnd t := max_eq_right hgt.le
      have hr_pos : 0 < radEnd t := lt_trans hRcut_pos hgt
      have hsr : spatialRadius ![0, radEnd t, 0, 0, 0] = radEnd t := by
        unfold spatialRadius
        have hsq : (![0, radEnd t, 0, 0, 0] : Coord5) 1 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 2 ^ 2 +
            (![0, radEnd t, 0, 0, 0] : Coord5) 3 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
        rw [hsq, Real.sqrt_sq hr_pos.le]
      have hdom : (![0, radEnd t, 0, 0, 0] : Coord5) ∈ endDomain S.R_end := by
        show S.R_end < spatialRadius _; rw [hsr]; exact lt_trans hRcut_end hgt
      have hrad : S.R_end < Real.sqrt (radEnd t ^ 2 + 0 ^ 2) := by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr_pos.le]; exact lt_trans hRcut_end hgt
      have hΦ2 : S.Φ₂ (S.endChart ![0, radEnd t, 0, 0, 0]) = 0 := by
        rw [endChart_Φ₂_eq S hrad, zero_smul]
      have hΦ1_ne : S.Φ₁ (S.endChart ![0, radEnd t, 0, 0, 0]) ≠ 0 := by
        rw [endChart_Φ₁_eq S hrad]; intro h0
        have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart ![0, radEnd t, 0, 0, 0] (Pi.single 2 1) = 0 :=
          (smul_eq_zero.mp h0).resolve_left hr_pos.ne'
        have h2 := mfderiv_endChart_injective S hdom (h1.trans (map_zero _).symm)
        have h2' : (Pi.single 2 (1 : ℝ) : Fin 5 → ℝ) 2 = 0 := congrFun h2 2
        simp at h2'
      refine ⟨?_, ?_⟩
      · dsimp only [φ, φ_e01]; rw [qAll_mem_OpenAxisB_iff]
        simp only [hmx]
        refine ⟨⟨hend01_mem_sl _ (lt_trans hRcut_end hgt),
          endRegion_subset_exterior S ⟨![0, radEnd t, 0, 0, 0], hdom, rfl⟩⟩,
          fun hreg => by
            have hc := hreg.2 ![0, 1] (by simp [hΦ2])
            have h1 := congrFun hc 1; norm_num at h1,
          fun hcor => hΦ1_ne hcor.2.1⟩
      · dsimp only [φ, φ_e01, dir]
        refine hasAxisDir_of_rep S (hdir_prim .end01) ?_
        change ((0 : ℤ) : ℝ) • S.Φ₁ (S.endChart ![0, max R_cut (radEnd t), 0, 0, 0]) +
          ((1 : ℤ) : ℝ) • S.Φ₂ (S.endChart ![0, max R_cut (radEnd t), 0, 0, 0]) = 0
        rw [hmx]; simp [hΦ2]
    | end10 =>
      have hgt : R_cut < radEnd t := hradEnd_gt t ht
      have hmx : max R_cut (radEnd t) = radEnd t := max_eq_right hgt.le
      have hr_pos : 0 < radEnd t := lt_trans hRcut_pos hgt
      have hsr : spatialRadius ![0, 0, 0, radEnd t, 0] = radEnd t := by
        unfold spatialRadius
        have hsq : (![0, 0, 0, radEnd t, 0] : Coord5) 1 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 2 ^ 2 +
            (![0, 0, 0, radEnd t, 0] : Coord5) 3 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
        rw [hsq, Real.sqrt_sq hr_pos.le]
      have hdom : (![0, 0, 0, radEnd t, 0] : Coord5) ∈ endDomain S.R_end := by
        show S.R_end < spatialRadius _; rw [hsr]; exact lt_trans hRcut_end hgt
      have hrad : S.R_end < Real.sqrt (0 ^ 2 + radEnd t ^ 2) := by
        rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hr_pos.le]; exact lt_trans hRcut_end hgt
      have hΦ1 : S.Φ₁ (S.endChart ![0, 0, 0, radEnd t, 0]) = 0 := by
        rw [endChart_Φ₁_eq S hrad, zero_smul]
      have hΦ2_ne : S.Φ₂ (S.endChart ![0, 0, 0, radEnd t, 0]) ≠ 0 := by
        rw [endChart_Φ₂_eq S hrad]; intro h0
        have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart ![0, 0, 0, radEnd t, 0] (Pi.single 4 1) = 0 :=
          (smul_eq_zero.mp h0).resolve_left hr_pos.ne'
        have h2 := mfderiv_endChart_injective S hdom (h1.trans (map_zero _).symm)
        have h2' : (Pi.single 4 (1 : ℝ) : Fin 5 → ℝ) 4 = 0 := congrFun h2 4
        simp at h2'
      refine ⟨?_, ?_⟩
      · dsimp only [φ, φ_e10]; rw [qAll_mem_OpenAxisB_iff]
        simp only [hmx]
        refine ⟨⟨hend10_mem_sl _ (lt_trans hRcut_end hgt),
          endRegion_subset_exterior S ⟨![0, 0, 0, radEnd t, 0], hdom, rfl⟩⟩,
          fun hreg => by
            have hc := hreg.2 ![1, 0] (by simp [hΦ1])
            have h0 := congrFun hc 0; norm_num at h0,
          fun hcor => hΦ2_ne hcor.2.2⟩
      · dsimp only [φ, φ_e10, dir]
        refine hasAxisDir_of_rep S (hdir_prim .end10) ?_
        change ((1 : ℤ) : ℝ) • S.Φ₁ (S.endChart ![0, 0, 0, max R_cut (radEnd t), 0]) +
          ((0 : ℤ) : ℝ) • S.Φ₂ (S.endChart ![0, 0, 0, max R_cut (radEnd t), 0]) = 0
        rw [hmx]; simp [hΦ1]
    | corner c b =>
      have hpos : 0 < t * δ_c c := mul_pos ht.1 (hδc_pos c)
      have hlt_δ : t * δ_c c < (C_c c).δ := lt_of_lt_of_le (by nlinarith [ht.2, hδc_pos c]) (hδc_lt c).le
      have hlt_r : (t * δ_c c) ^ 2 < (C_c c).r_euc ^ 2 := by
        have hlin : t * δ_c c < (C_c c).r_euc := by linarith [hlt_δ, (C_c c).two_δ_le, (C_c c).δ_pos]
        nlinarith [hpos, hlin]
      cases b
      · have hball : ∑ i : Fin 4, (![0, 0, t * δ_c c, 0] : Coord4) i ^ 2 < (C_c c).r_euc ^ 2 := by
          simpa [Fin.sum_univ_four] using hlt_r
        have hax := (C_c c).sliceMap_left_axis ![0, 0, t * δ_c c, 0] hball rfl rfl (Or.inl hpos.ne')
        have hv_amb : ((vL_c c).1 : ℝ) • S.Φ₁ (S.sliceMarking.map ((C_c c).sliceMap ![0, 0, t * δ_c c, 0])) +
            ((vL_c c).2 : ℝ) • S.Φ₂ (S.sliceMarking.map ((C_c c).sliceMap ![0, 0, t * δ_c c, 0])) = 0 := by
          have h := congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map _) hax.1
          rwa [map_add, map_smul, map_smul, map_zero, mfderiv_sliceMarking_ΦSlice₁,
            mfderiv_sliceMarking_ΦSlice₂] at h
        refine ⟨?_, ?_⟩
        · dsimp only [φ, φ_corL]; rw [inclIntToAll_qInt, qAll_mem_OpenAxisB_iff]
          refine ⟨⟨sliceMarking_mem_slice S _, sliceMarking_mem_exterior S _⟩, ?_, fun hcor => hax.2 ?_⟩
          · change S.sliceMarking.map ((C_c c).sliceMap ![0, 0, t * δ_c c, 0]) ∉ regularExterior S
            rw [(C_c c).sliceMap_regular_iff _ hball]; simp
          · change S.sliceMarking.map ((C_c c).sliceMap ![0, 0, t * δ_c c, 0]) ∈ axisCorners S at hcor
            apply mfderiv_sliceMarking_inj S _
            rw [map_add, map_smul, map_smul, map_zero, mfderiv_sliceMarking_ΦSlice₁,
              mfderiv_sliceMarking_ΦSlice₂, hcor.2.1, hcor.2.2, smul_zero, smul_zero, add_zero]
        · dsimp only [φ, φ_corL, dir]; rw [inclIntToAll_qInt]
          exact hasAxisDir_of_rep S (C_c c).vL_prim hv_amb
      · have hball : ∑ i : Fin 4, (![t * δ_c c, 0, 0, 0] : Coord4) i ^ 2 < (C_c c).r_euc ^ 2 := by
          simpa [Fin.sum_univ_four] using hlt_r
        have hax := (C_c c).sliceMap_right_axis ![t * δ_c c, 0, 0, 0] hball rfl rfl (Or.inl hpos.ne')
        have hv_amb : ((vR_c c).1 : ℝ) • S.Φ₁ (S.sliceMarking.map ((C_c c).sliceMap ![t * δ_c c, 0, 0, 0])) +
            ((vR_c c).2 : ℝ) • S.Φ₂ (S.sliceMarking.map ((C_c c).sliceMap ![t * δ_c c, 0, 0, 0])) = 0 := by
          have h := congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map _) hax.1
          rwa [map_add, map_smul, map_smul, map_zero, mfderiv_sliceMarking_ΦSlice₁,
            mfderiv_sliceMarking_ΦSlice₂] at h
        refine ⟨?_, ?_⟩
        · dsimp only [φ, φ_corR]; rw [inclIntToAll_qInt, qAll_mem_OpenAxisB_iff]
          refine ⟨⟨sliceMarking_mem_slice S _, sliceMarking_mem_exterior S _⟩, ?_, fun hcor => hax.2 ?_⟩
          · change S.sliceMarking.map ((C_c c).sliceMap ![t * δ_c c, 0, 0, 0]) ∉ regularExterior S
            rw [(C_c c).sliceMap_regular_iff _ hball]; simp
          · change S.sliceMarking.map ((C_c c).sliceMap ![t * δ_c c, 0, 0, 0]) ∈ axisCorners S at hcor
            apply mfderiv_sliceMarking_inj S _
            rw [map_add, map_smul, map_smul, map_zero, mfderiv_sliceMarking_ΦSlice₁,
              mfderiv_sliceMarking_ΦSlice₂, hcor.2.1, hcor.2.2, smul_zero, smul_zero, add_zero]
        · dsimp only [φ, φ_corR, dir]; rw [inclIntToAll_qInt]
          exact hasAxisDir_of_rep S (C_c c).vR_prim hv_amb
  -- Ray containment in separating sets (`W_hor`, `F_end01 R_cut`, `F_end10 R_cut`, `W_cor c`)
  have hray_in_Whor : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ .horLeft t ∈ W_hor ∧ φ .horRight t ∈ W_hor := fun t ht => by
    have hlt : |t * ρ_H| < ρ_H := by rw [abs_of_pos (mul_pos ht.1 hρH_pos)]; nlinarith [ht.2, hρH_pos]
    have hmx : max 0 (t * ρ_H) = t * ρ_H := max_eq_right (mul_pos ht.1 hρH_pos).le
    constructor
    · have h := (hρH_in (t * ρ_H) hlt (hm.γ 0)).2
      have hsl : S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ 0)) ∈ S.slice :=
        (S.sliceCollar_mem_slice_iff _ _).mpr (mul_pos ht.1 hρH_pos).le
      rcases h with hnot | ⟨p, hpW, hpeq⟩
      · exact absurd hsl hnot
      · dsimp only [φ, φ_horL]; simp only [hmx]
        have : p = ⟨S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ 0)), hsl⟩ := Subtype.ext hpeq
        rwa [← this]
    · have h := (hρH_in (t * ρ_H) hlt (hm.γ hm.L_H)).2
      have hsl : S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ hm.L_H)) ∈ S.slice :=
        (S.sliceCollar_mem_slice_iff _ _).mpr (mul_pos ht.1 hρH_pos).le
      rcases h with hnot | ⟨p, hpW, hpeq⟩
      · exact absurd hsl hnot
      · dsimp only [φ, φ_horR]; simp only [hmx]
        have : p = ⟨S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ hm.L_H)), hsl⟩ := Subtype.ext hpeq
        rwa [← this]
  have hray_in_Fend01 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ .end01 t ∈ F_end01 R_cut := fun t ht => by
    have hgt := hradEnd_gt t ht
    refine ⟨_, ⟨![0, radEnd t, 0, 0, 0], ⟨rfl, rfl, rfl, ?_⟩, ?_⟩, rfl⟩
    · unfold spatialRadius
      have hsq : (![0, radEnd t, 0, 0, 0] : Coord5) 1 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 2 ^ 2 +
          (![0, radEnd t, 0, 0, 0] : Coord5) 3 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
      rw [hsq, Real.sqrt_sq (lt_trans hRcut_pos hgt).le]; exact hgt.le
    · simp [max_eq_right hgt.le]
  have hray_in_Fend10 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ .end10 t ∈ F_end10 R_cut := fun t ht => by
    have hgt := hradEnd_gt t ht
    refine ⟨_, ⟨![0, 0, 0, radEnd t, 0], ⟨rfl, rfl, rfl, ?_⟩, ?_⟩, rfl⟩
    · unfold spatialRadius
      have hsq : (![0, 0, 0, radEnd t, 0] : Coord5) 1 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 2 ^ 2 +
          (![0, 0, 0, radEnd t, 0] : Coord5) 3 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
      rw [hsq, Real.sqrt_sq (lt_trans hRcut_pos hgt).le]; exact hgt.le
    · simp [max_eq_right hgt.le]
  have hray_in_Wcor : ∀ c, ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ (.corner c false) t ∈ W_cor c ∧ φ (.corner c true) t ∈ W_cor c :=
    fun c t ht => by
      have hpos : 0 < t * δ_c c := mul_pos ht.1 (hδc_pos c)
      have hlin : t * δ_c c < δ_c c := by nlinarith [ht.2, hδc_pos c]
      have hsq : (t * δ_c c) ^ 2 < (δ_c c) ^ 2 := by nlinarith [hpos, hlin]
      have hlinR : t * δ_c c < (C_c c).r_euc := by linarith [hlin, hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
      have hsqR : (t * δ_c c) ^ 2 < (C_c c).r_euc ^ 2 := by nlinarith [hpos, hlinR]
      constructor
      · exact hδc_in c ⟨(0, t * δ_c c), le_rfl, hpos.le, by simpa using hsqR⟩ (by simpa using hsq)
      · exact hδc_in c ⟨(t * δ_c c, 0), hpos.le, le_rfl, by simpa using hsqR⟩ (by simpa using hsq)
  -- Pairwise disjointness of ALL stub rays
  have hrays_disj : Pairwise fun s₁ s₂ => Disjoint (φ s₁ '' Set.Ioo 0 1) (φ s₂ '' Set.Ioo 0 1) := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]; rintro b ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hdisj_end01_10 : ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ u₂ ∈ Set.Ioo (0 : ℝ) 1, φ .end01 u₁ ≠ φ .end10 u₂ := by
      intro u₁ hu₁ u₂ hu₂ h
      have hdir1 := (hφ_mem_dir .end01 u₁ hu₁).2
      have hdir2 := (hφ_mem_dir .end10 u₂ hu₂).2
      rw [← h] at hdir2
      rcases hasAxisDir_eq_pm (hφ_mem_dir .end01 u₁ hu₁).1 hdir1 hdir2 with h1 | h1 <;>
        (dsimp only [dir] at h1; norm_num at h1)
    have hdisj_hor : ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ u₂ ∈ Set.Ioo (0 : ℝ) 1, φ .horLeft u₁ ≠ φ .horRight u₂ := by
      intro u₁ hu₁ u₂ hu₂ h
      obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp h
      have hact' : S.axialFlow θ₁ θ₂ (S.sliceCollar.map (horizonMk S (max 0 (u₁ * ρ_H)) (hm.γ 0))) =
          S.sliceCollar.map (horizonMk S (max 0 (u₂ * ρ_H)) (hm.γ hm.L_H)) := congrArg Subtype.val hact
      have hval : S.axialFlow θ₁ θ₂ (S.sliceCollar.map (u₁ * ρ_H, hm.γ 0)) =
          S.sliceCollar.map (u₂ * ρ_H, hm.γ hm.L_H) := by
        simpa [horizonMk, max_eq_right (mul_pos hu₁.1 hρH_pos).le,
          max_eq_right (mul_pos hu₂.1 hρH_pos).le] using hact'
      rw [S.sliceCollar_axial θ₁ θ₂ (u₁ * ρ_H) (hm.γ 0) (axialH S θ₁ θ₂ (hm.γ 0))
        (horizonEmb_axialH S θ₁ θ₂ (hm.γ 0)).symm] at hval
      have hq : axialH S θ₁ θ₂ (hm.γ 0) = hm.γ hm.L_H :=
        congrArg Prod.snd (S.sliceCollar.embedded.isEmbedding.injective hval)
      have hs := hm.s_axial θ₁ θ₂ (hm.γ 0) (hm.γ hm.L_H) (by rw [← horizonEmb_axialH, hq])
      rw [hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩, hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩] at hs
      linarith [hm.L_H_pos]
    have hdisj_cor_sides : ∀ c, ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ u₂ ∈ Set.Ioo (0 : ℝ) 1,
        φ (.corner c false) u₁ ≠ φ (.corner c true) u₂ := by
      intro c u₁ hu₁ u₂ hu₂ h
      have hq := (inclIntToAll_isOpenEmbedding S).injective h
      have hlt1 : u₁ * δ_c c < (C_c c).r_euc := by
        have hlt : u₁ * δ_c c < δ_c c := by nlinarith [hu₁.2, hδc_pos c]
        linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
      have hlt2 : u₂ * δ_c c < (C_c c).r_euc := by
        have hlt : u₂ * δ_c c < δ_c c := by nlinarith [hu₂.2, hδc_pos c]
        linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
      have hp1 : ((0 : ℝ), u₁ * δ_c c) ∈ QuadDisk (C_c c).r_euc :=
        ⟨le_rfl, (mul_pos hu₁.1 (hδc_pos c)).le, by nlinarith [mul_pos hu₁.1 (hδc_pos c), hlt1]⟩
      have hp2 : (u₂ * δ_c c, (0 : ℝ)) ∈ QuadDisk (C_c c).r_euc :=
        ⟨(mul_pos hu₂.1 (hδc_pos c)).le, le_rfl, by nlinarith [mul_pos hu₂.1 (hδc_pos c), hlt2]⟩
      have hsub : (C_c c).quotHomeo.symm ⟨(0, u₁ * δ_c c), hp1⟩ = (C_c c).quotHomeo.symm ⟨(u₂ * δ_c c, 0), hp2⟩ :=
        Subtype.ext hq
      have h1 := congrArg (fun p : QuadDisk (C_c c).r_euc => p.1.1) ((C_c c).quotHomeo.symm.injective hsub)
      linarith [mul_pos hu₂.1 (hδc_pos c)]
    cases s₁ <;> cases s₂
    · exact hne rfl
    · exact hdisj_hor t₁ ht₁ t₂ ht₂ heq.symm
    · exact (hray_in_Whor t₁ ht₁).1.2 (Or.inl (heq ▸ hray_in_Fend01 t₂ ht₂))
    · exact (hray_in_Whor t₁ ht₁).1.2 (Or.inr (heq ▸ hray_in_Fend10 t₂ ht₂))
    · rename_i c b; cases b
      · exact Set.disjoint_left.mp (hdisj_Whor_Wcor c) (hray_in_Whor t₁ ht₁).1 (heq ▸ (hray_in_Wcor c t₂ ht₂).1)
      · exact Set.disjoint_left.mp (hdisj_Whor_Wcor c) (hray_in_Whor t₁ ht₁).1 (heq ▸ (hray_in_Wcor c t₂ ht₂).2)
    · exact hdisj_hor t₂ ht₂ t₁ ht₁ heq
    · exact hne rfl
    · exact (hray_in_Whor t₁ ht₁).2.2 (Or.inl (heq ▸ hray_in_Fend01 t₂ ht₂))
    · exact (hray_in_Whor t₁ ht₁).2.2 (Or.inr (heq ▸ hray_in_Fend10 t₂ ht₂))
    · rename_i c b; cases b
      · exact Set.disjoint_left.mp (hdisj_Whor_Wcor c) (hray_in_Whor t₁ ht₁).2 (heq ▸ (hray_in_Wcor c t₂ ht₂).1)
      · exact Set.disjoint_left.mp (hdisj_Whor_Wcor c) (hray_in_Whor t₁ ht₁).2 (heq ▸ (hray_in_Wcor c t₂ ht₂).2)
    · exact (hray_in_Whor t₂ ht₂).1.2 (Or.inl (heq.symm ▸ hray_in_Fend01 t₁ ht₁))
    · exact (hray_in_Whor t₂ ht₂).2.2 (Or.inl (heq.symm ▸ hray_in_Fend01 t₁ ht₁))
    · exact hne rfl
    · exact hdisj_end01_10 t₁ ht₁ t₂ ht₂ heq.symm
    · rename_i c b; cases b
      · exact (hray_in_Wcor c t₂ ht₂).1.1.1.2 (Or.inl (heq.symm ▸ hray_in_Fend01 t₁ ht₁))
      · exact (hray_in_Wcor c t₂ ht₂).2.1.1.2 (Or.inl (heq.symm ▸ hray_in_Fend01 t₁ ht₁))
    · exact (hray_in_Whor t₂ ht₂).1.2 (Or.inr (heq.symm ▸ hray_in_Fend10 t₁ ht₁))
    · exact (hray_in_Whor t₂ ht₂).2.2 (Or.inr (heq.symm ▸ hray_in_Fend10 t₁ ht₁))
    · exact hdisj_end01_10 t₂ ht₂ t₁ ht₁ heq
    · exact hne rfl
    · rename_i c b; cases b
      · exact (hray_in_Wcor c t₂ ht₂).1.1.1.2 (Or.inr (heq.symm ▸ hray_in_Fend10 t₁ ht₁))
      · exact (hray_in_Wcor c t₂ ht₂).2.1.1.2 (Or.inr (heq.symm ▸ hray_in_Fend10 t₁ ht₁))
    · rename_i c b; cases b
      · exact Set.disjoint_left.mp (hdisj_Whor_Wcor c) (hray_in_Whor t₂ ht₂).1 (heq.symm ▸ (hray_in_Wcor c t₁ ht₁).1)
      · exact Set.disjoint_left.mp (hdisj_Whor_Wcor c) (hray_in_Whor t₂ ht₂).1 (heq.symm ▸ (hray_in_Wcor c t₁ ht₁).2)
    · rename_i c b; cases b
      · exact Set.disjoint_left.mp (hdisj_Whor_Wcor c) (hray_in_Whor t₂ ht₂).2 (heq.symm ▸ (hray_in_Wcor c t₁ ht₁).1)
      · exact Set.disjoint_left.mp (hdisj_Whor_Wcor c) (hray_in_Whor t₂ ht₂).2 (heq.symm ▸ (hray_in_Wcor c t₁ ht₁).2)
    · rename_i c b; cases b
      · exact (hray_in_Wcor c t₁ ht₁).1.1.1.2 (Or.inl (heq ▸ hray_in_Fend01 t₂ ht₂))
      · exact (hray_in_Wcor c t₁ ht₁).2.1.1.2 (Or.inl (heq ▸ hray_in_Fend01 t₂ ht₂))
    · rename_i c b; cases b
      · exact (hray_in_Wcor c t₁ ht₁).1.1.1.2 (Or.inr (heq ▸ hray_in_Fend10 t₂ ht₂))
      · exact (hray_in_Wcor c t₁ ht₁).2.1.1.2 (Or.inr (heq ▸ hray_in_Fend10 t₂ ht₂))
    · rename_i c₁ b₁ c₂ b₂
      by_cases hc : c₁ = c₂
      · subst hc
        cases b₁ <;> cases b₂
        · exact hne rfl
        · exact hdisj_cor_sides c₁ t₁ ht₁ t₂ ht₂ heq.symm
        · exact hdisj_cor_sides c₁ t₂ ht₂ t₁ ht₁ heq
        · exact hne rfl
      · cases b₁ <;> cases b₂
        · exact Set.disjoint_left.mp (hdisj_Wcor_Wcor hc) (hray_in_Wcor c₁ t₁ ht₁).1 (heq ▸ (hray_in_Wcor c₂ t₂ ht₂).1)
        · exact Set.disjoint_left.mp (hdisj_Wcor_Wcor hc) (hray_in_Wcor c₁ t₁ ht₁).1 (heq ▸ (hray_in_Wcor c₂ t₂ ht₂).2)
        · exact Set.disjoint_left.mp (hdisj_Wcor_Wcor hc) (hray_in_Wcor c₁ t₁ ht₁).2 (heq ▸ (hray_in_Wcor c₂ t₂ ht₂).1)
        · exact Set.disjoint_left.mp (hdisj_Wcor_Wcor hc) (hray_in_Wcor c₁ t₁ ht₁).2 (heq ▸ (hray_in_Wcor c₂ t₂ ht₂).2)
  exact ⟨{
    R_cut := R_cut
    hRcut_end := hRcut_end
    hRcut_pos := hRcut_pos
    ρ_H := ρ_H
    hρH_pos := hρH_pos
    hcol_push_open := hcol_push_open
    δ_c := δ_c
    hδc_pos := hδc_pos
    hδc_lt := hδc_lt
    dir := dir
    hdir_prim := hdir_prim
    hdirHL := rfl
    hdirHR := rfl
    hdirE01 := rfl
    hdirE10 := rfl
    hdirCL := fun _ => rfl
    hdirCR := fun _ => rfl
    φ := φ
    hφ_horL := rfl
    hφ_horR := rfl
    hφ_e01 := rfl
    hφ_e10 := rfl
    hφ_corL := fun _ => rfl
    hφ_corR := fun _ => rfl
    hφ_cont := hφ_cont
    hφ_inj := hφ_inj
    hφ_mem_dir := hφ_mem_dir
    hrays_disj := hrays_disj }⟩

private theorem stubBase_openInner_open {S : SmoothVacuumBlackHoleExterior}
    {F_cor : Finset S.M} {vL_raw vR_raw : ℤ × ℤ} {hm : HorizonMeridianData S vL_raw vR_raw}
    {q_c : {p : S.M // p ∈ F_cor} → S.SliceInt}
    {vL_c vR_c : {p : S.M // p ∈ F_cor} → ℤ × ℤ}
    {C_c : ∀ c : {p : S.M // p ∈ F_cor}, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c)}
    (sb : StubBase S F_cor hm q_c vL_c vR_c C_c) :
    ∀ s, ∃ U : Set (BAll S), IsOpen U ∧ U ∩ OpenAxisB S = sb.φ s '' Set.Ioo 0 (1 / 2) := by
  let R_cut := sb.R_cut; have hRcut_end := sb.hRcut_end; have hRcut_pos := sb.hRcut_pos
  let ρ_H := sb.ρ_H; have hρH_pos := sb.hρH_pos; have hcol_push_open := sb.hcol_push_open
  let δ_c := sb.δ_c; have hδc_pos := sb.hδc_pos; have hδc_lt := sb.hδc_lt
  let φ := sb.φ; have hφ_mem_dir := sb.hφ_mem_dir
  let radEnd : ℝ → ℝ := stubRadEnd R_cut
  have hradEnd_gt_iff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R_cut + 1 < radEnd t ↔ t < 1 / 2 := fun t ht => by
    dsimp only [radEnd, stubRadEnd]
    have h1 : 1 < (1 - t) / t ↔ t < 1 / 2 := by
      rw [one_lt_div ht.1]; constructor <;> intro h <;> linarith
    constructor <;> intro h
    · exact h1.mp (by linarith)
    · linarith [h1.mpr h]
  intro s
  cases s with
    | horLeft =>
      let A : Set (HorizonCylinder S.H) := Set.Ioo (-ρ_H / 2) (ρ_H / 2) ×ˢ {q : S.H | hm.s q < hm.L_H / 2}
      have hAo : IsOpen A := isOpen_Ioo.prod (isOpen_lt hm.s_cont continuous_const)
      refine ⟨qAll S '' {p : S.slice | ∃ x ∈ A, 0 ≤ x.1 ∧ S.sliceCollar.map x = p.1},
        hcol_push_open A hAo fun x hx => by rw [abs_lt]; constructor <;> linarith [hx.1.1, hx.1.2, hρH_pos], ?_⟩
      ext b; constructor
      · rintro ⟨⟨p, ⟨⟨r, q⟩, ⟨hx1, hx2⟩, hx0, hxeq⟩, rfl⟩, hbO⟩
        have hx_pos : 0 < r := lt_of_le_of_ne hx0 fun h0 => by
          have hmem : p.1 ∈ S.exterior := ((qAll_mem_OpenAxisB_iff S p).mp hbO).1.2
          have hfr : p.1 ∈ frontier S.exterior := by
            rw [← hxeq, ← h0, S.sliceCollar_zero]; exact (S.horizonEmb_range ▸ Set.mem_range_self q).2
          rw [(isOpen_exterior S).frontier_eq] at hfr; exact hfr.2 hmem
        have hnot_reg : ¬ IsRegularH S q := fun hreg =>
          ((qAll_mem_OpenAxisB_iff S p).mp hbO).2.1 (hxeq ▸ (sliceCollar_mem_regularExterior_iff S hx_pos q).mpr hreg)
        have hs0 : hm.s q = 0 := by
          have hmem := hm.s_mem q
          rcases eq_or_lt_of_le hmem.1 with h | hpos
          · exact h.symm
          · exfalso
            have hlt : hm.s q < hm.L_H := lt_trans hx2 (half_lt_self hm.L_H_pos)
            exact hnot_reg ((isRegularH_iff_ambient S q).mpr (hm.s_open_regular q ⟨hpos, hlt⟩))
        obtain ⟨θ₁, θ₂, hθ⟩ := hm.orbit_surj q
        rw [hs0] at hθ
        refine ⟨r / ρ_H, ⟨div_pos hx_pos hρH_pos, (div_lt_iff₀ hρH_pos).mpr (by linarith [hx1.2])⟩, ?_⟩
        rw [sb.hφ_horL]; dsimp only [qAll]
        rw [(sliceAllAction S).proj_eq_iff]
        refine ⟨θ₁, θ₂, Subtype.ext ?_⟩
        change S.axialFlow θ₁ θ₂ (S.sliceCollar.map (horizonMk S (max 0 (r / ρ_H * ρ_H)) (hm.γ 0))) = p.1
        rw [div_mul_cancel₀ _ hρH_pos.ne', max_eq_right hx_pos.le]
        exact (S.sliceCollar_axial θ₁ θ₂ r (hm.γ 0) q hθ).trans hxeq
      · rintro ⟨t, ht, rfl⟩
        have hpos : 0 < t * ρ_H := mul_pos ht.1 hρH_pos
        have hlt : t * ρ_H < ρ_H / 2 := by nlinarith [ht.2, hρH_pos]
        refine ⟨⟨⟨S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ 0)),
          (S.sliceCollar_mem_slice_iff _ _).mpr hpos.le⟩, ⟨horizonMk S (t * ρ_H) (hm.γ 0),
          ⟨⟨by dsimp only [horizonMk]; linarith, hlt⟩,
           by show hm.s (hm.γ 0) < hm.L_H / 2; rw [hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩]; exact half_pos hm.L_H_pos⟩,
          hpos.le, rfl⟩,
          by rw [sb.hφ_horL]; congr 1; apply Subtype.ext; dsimp only [ρ_H] at hpos ⊢; rw [max_eq_right hpos.le]⟩,
          (hφ_mem_dir .horLeft t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).1⟩
    | horRight =>
      let A : Set (HorizonCylinder S.H) := Set.Ioo (-ρ_H / 2) (ρ_H / 2) ×ˢ {q : S.H | hm.L_H / 2 < hm.s q}
      have hAo : IsOpen A := isOpen_Ioo.prod (isOpen_lt continuous_const hm.s_cont)
      refine ⟨qAll S '' {p : S.slice | ∃ x ∈ A, 0 ≤ x.1 ∧ S.sliceCollar.map x = p.1},
        hcol_push_open A hAo fun x hx => by rw [abs_lt]; constructor <;> linarith [hx.1.1, hx.1.2, hρH_pos], ?_⟩
      ext b; constructor
      · rintro ⟨⟨p, ⟨⟨r, q⟩, ⟨hx1, hx2⟩, hx0, hxeq⟩, rfl⟩, hbO⟩
        have hx_pos : 0 < r := lt_of_le_of_ne hx0 fun h0 => by
          have hmem : p.1 ∈ S.exterior := ((qAll_mem_OpenAxisB_iff S p).mp hbO).1.2
          have hfr : p.1 ∈ frontier S.exterior := by
            rw [← hxeq, ← h0, S.sliceCollar_zero]; exact (S.horizonEmb_range ▸ Set.mem_range_self q).2
          rw [(isOpen_exterior S).frontier_eq] at hfr; exact hfr.2 hmem
        have hnot_reg : ¬ IsRegularH S q := fun hreg =>
          ((qAll_mem_OpenAxisB_iff S p).mp hbO).2.1 (hxeq ▸ (sliceCollar_mem_regularExterior_iff S hx_pos q).mpr hreg)
        have hsL : hm.s q = hm.L_H := by
          have hmem := hm.s_mem q
          rcases eq_or_lt_of_le hmem.2 with h | hlt
          · exact h
          · exfalso
            exact hnot_reg ((isRegularH_iff_ambient S q).mpr (hm.s_open_regular q ⟨lt_trans (half_pos hm.L_H_pos) hx2, hlt⟩))
        obtain ⟨θ₁, θ₂, hθ⟩ := hm.orbit_surj q
        rw [hsL] at hθ
        refine ⟨r / ρ_H, ⟨div_pos hx_pos hρH_pos, (div_lt_iff₀ hρH_pos).mpr (by linarith [hx1.2])⟩, ?_⟩
        rw [sb.hφ_horR]; dsimp only [qAll]
        rw [(sliceAllAction S).proj_eq_iff]
        refine ⟨θ₁, θ₂, Subtype.ext ?_⟩
        change S.axialFlow θ₁ θ₂ (S.sliceCollar.map (horizonMk S (max 0 (r / ρ_H * ρ_H)) (hm.γ hm.L_H))) = p.1
        rw [div_mul_cancel₀ _ hρH_pos.ne', max_eq_right hx_pos.le]
        exact (S.sliceCollar_axial θ₁ θ₂ r (hm.γ hm.L_H) q hθ).trans hxeq
      · rintro ⟨t, ht, rfl⟩
        have hpos : 0 < t * ρ_H := mul_pos ht.1 hρH_pos
        have hlt : t * ρ_H < ρ_H / 2 := by nlinarith [ht.2, hρH_pos]
        refine ⟨⟨⟨S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ hm.L_H)),
          (S.sliceCollar_mem_slice_iff _ _).mpr hpos.le⟩, ⟨horizonMk S (t * ρ_H) (hm.γ hm.L_H),
          ⟨⟨by dsimp only [horizonMk]; linarith, hlt⟩,
           by show hm.L_H / 2 < hm.s (hm.γ hm.L_H); rw [hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩]; exact half_lt_self hm.L_H_pos⟩,
          hpos.le, rfl⟩,
          by rw [sb.hφ_horR]; congr 1; apply Subtype.ext; dsimp only [ρ_H] at hpos ⊢; rw [max_eq_right hpos.le]⟩,
          (hφ_mem_dir .horRight t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).1⟩
    | end01 =>
      let U01_M : Set S.M := S.endRegion ∩ S.endChartInv ⁻¹' {x : Coord5 | R_cut + 1 < spatialRadius x ∧ 0 < x 1 ^ 2 + x 2 ^ 2}
      have hrad_cont : Continuous spatialRadius := by
        unfold spatialRadius; exact Real.continuous_sqrt.comp (by fun_prop)
      have hU01M_o : IsOpen U01_M := S.endChartInv_smooth.continuousOn.isOpen_inter_preimage S.endChart_open
        ((isOpen_lt continuous_const hrad_cont).inter
          (isOpen_lt continuous_const (((continuous_apply (1 : Fin 5)).pow 2).add ((continuous_apply (2 : Fin 5)).pow 2))))
      refine ⟨qAll S '' (Subtype.val ⁻¹' U01_M), (sliceAllAction S).isOpenMap_proj _ (hU01M_o.preimage continuous_subtype_val), ?_⟩
      ext b; constructor
      · rintro ⟨⟨p, hpU, rfl⟩, hbO⟩
        have hmem : p.1 ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨p.2, hpU.1⟩
        rw [S.slice_end_compat] at hmem
        rcases hmem with ⟨x, ⟨hx_dom, hx0⟩, hxe⟩
        have hinv : S.endChartInv p.1 = x := by rw [← hxe]; exact S.endChart_left_inv x hx_dom
        have hxR : R_cut + 1 < spatialRadius x := hinv ▸ hpU.2.1
        have hx12 : 0 < x 1 ^ 2 + x 2 ^ 2 := hinv ▸ hpU.2.2
        have hx34 : x 3 ^ 2 + x 4 ^ 2 = 0 := by
          by_contra hne
          have hpos34 : 0 < x 3 ^ 2 + x 4 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
          exact ((qAll_mem_OpenAxisB_iff S p).mp hbO).2.1
            (hxe ▸ endChart_mem_regularExterior_of_both_pos S hx_dom hx0 hx12 hpos34)
        have hx3 : x 3 = 0 := by nlinarith
        have hx4 : x 4 = 0 := by nlinarith
        obtain ⟨θ₁, hθ₁⟩ := exists_rotPlane_eq_pos (x 1, x 2)
        let r : ℝ := spatialRadius x
        have hr_eq : Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = r := by
          dsimp only [r, spatialRadius]; rw [hx3, hx4]; simp
        have hrot : axialRot5 θ₁ 0 x = ![0, r, 0, 0, 0] := by
          ext i; fin_cases i
          · simp [axialRot5, hx0]
          · rw [← hr_eq]; exact congrArg Prod.fst hθ₁
          · exact congrArg Prod.snd hθ₁
          · simp [axialRot5, hx3, hx4]
          · simp [axialRot5, hx3, hx4]
        let t : ℝ := 1 / (r - R_cut + 1)
        have ht_pos : 0 < t := div_pos zero_lt_one (by linarith)
        have ht_half : t < 1 / 2 := by
          dsimp only [t]; rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith
        have hrad_t : radEnd t = r := by
          dsimp only [radEnd, stubRadEnd, t]; field_simp [show r - R_cut + 1 ≠ 0 by linarith]; ring
        refine ⟨t, ⟨ht_pos, ht_half⟩, ?_⟩
        rw [sb.hφ_e01]; dsimp only [qAll]
        symm; rw [(sliceAllAction S).proj_eq_iff]
        refine ⟨θ₁, 0, Subtype.ext ?_⟩
        change S.axialFlow θ₁ 0 p.1 = S.endChart ![0, max R_cut (radEnd t), 0, 0, 0]
        rw [hrad_t, max_eq_right (by linarith : R_cut ≤ r), ← hxe, ← S.endChart_axial θ₁ 0 x hx_dom, hrot]
      · rintro ⟨t, ht, rfl⟩
        have hgt1 : R_cut + 1 < radEnd t := (hradEnd_gt_iff t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).mpr ht.2
        have hgt : R_cut < radEnd t := by linarith
        have hr_pos : 0 < radEnd t := lt_trans hRcut_pos hgt
        have hsr : spatialRadius ![0, radEnd t, 0, 0, 0] = radEnd t := by
          unfold spatialRadius
          have hsq : (![0, radEnd t, 0, 0, 0] : Coord5) 1 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 2 ^ 2 +
              (![0, radEnd t, 0, 0, 0] : Coord5) 3 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
          rw [hsq, Real.sqrt_sq hr_pos.le]
        have hdom : (![0, radEnd t, 0, 0, 0] : Coord5) ∈ endDomain S.R_end := by
          show S.R_end < spatialRadius _; rw [hsr]; exact lt_trans hRcut_end hgt
        refine ⟨⟨⟨S.endChart ![0, radEnd t, 0, 0, 0], end01_mem_slice S (lt_trans hRcut_end hgt)⟩, ?_,
          by rw [sb.hφ_e01]; congr 1; apply Subtype.ext
             change S.endChart ![0, radEnd t, 0, 0, 0] = S.endChart ![0, max sb.R_cut (stubRadEnd sb.R_cut t), 0, 0, 0]
             dsimp only [radEnd, R_cut] at hgt ⊢; rw [max_eq_right hgt.le]⟩,
          (hφ_mem_dir .end01 t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).1⟩
        refine ⟨⟨![0, radEnd t, 0, 0, 0], hdom, rfl⟩, ?_⟩
        rw [Set.mem_preimage, S.endChart_left_inv _ hdom]
        refine ⟨?_, by simp [sq_pos_of_pos hr_pos]⟩
        rw [hsr]; exact hgt1
    | end10 =>
      let U10_M : Set S.M := S.endRegion ∩ S.endChartInv ⁻¹' {x : Coord5 | R_cut + 1 < spatialRadius x ∧ 0 < x 3 ^ 2 + x 4 ^ 2}
      have hrad_cont : Continuous spatialRadius := by
        unfold spatialRadius; exact Real.continuous_sqrt.comp (by fun_prop)
      have hU10M_o : IsOpen U10_M := S.endChartInv_smooth.continuousOn.isOpen_inter_preimage S.endChart_open
        ((isOpen_lt continuous_const hrad_cont).inter
          (isOpen_lt continuous_const (((continuous_apply (3 : Fin 5)).pow 2).add ((continuous_apply (4 : Fin 5)).pow 2))))
      refine ⟨qAll S '' (Subtype.val ⁻¹' U10_M), (sliceAllAction S).isOpenMap_proj _ (hU10M_o.preimage continuous_subtype_val), ?_⟩
      ext b; constructor
      · rintro ⟨⟨p, hpU, rfl⟩, hbO⟩
        have hmem : p.1 ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨p.2, hpU.1⟩
        rw [S.slice_end_compat] at hmem
        rcases hmem with ⟨x, ⟨hx_dom, hx0⟩, hxe⟩
        have hinv : S.endChartInv p.1 = x := by rw [← hxe]; exact S.endChart_left_inv x hx_dom
        have hxR : R_cut + 1 < spatialRadius x := hinv ▸ hpU.2.1
        have hx34 : 0 < x 3 ^ 2 + x 4 ^ 2 := hinv ▸ hpU.2.2
        have hx12 : x 1 ^ 2 + x 2 ^ 2 = 0 := by
          by_contra hne
          have hpos12 : 0 < x 1 ^ 2 + x 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
          exact ((qAll_mem_OpenAxisB_iff S p).mp hbO).2.1
            (hxe ▸ endChart_mem_regularExterior_of_both_pos S hx_dom hx0 hpos12 hx34)
        have hx1 : x 1 = 0 := by nlinarith
        have hx2 : x 2 = 0 := by nlinarith
        obtain ⟨θ₂, hθ₂⟩ := exists_rotPlane_eq_pos (x 3, x 4)
        let r : ℝ := spatialRadius x
        have hr_eq : Real.sqrt (x 3 ^ 2 + x 4 ^ 2) = r := by
          dsimp only [r, spatialRadius]; rw [hx1, hx2]; simp
        have hrot : axialRot5 0 θ₂ x = ![0, 0, 0, r, 0] := by
          ext i; fin_cases i
          · simp [axialRot5, hx0]
          · simp [axialRot5, hx1, hx2]
          · simp [axialRot5, hx1, hx2]
          · rw [← hr_eq]; exact congrArg Prod.fst hθ₂
          · exact congrArg Prod.snd hθ₂
        let t : ℝ := 1 / (r - R_cut + 1)
        have ht_pos : 0 < t := div_pos zero_lt_one (by linarith)
        have ht_half : t < 1 / 2 := by
          dsimp only [t]; rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith
        have hrad_t : radEnd t = r := by
          dsimp only [radEnd, stubRadEnd, t]; field_simp [show r - R_cut + 1 ≠ 0 by linarith]; ring
        refine ⟨t, ⟨ht_pos, ht_half⟩, ?_⟩
        rw [sb.hφ_e10]; dsimp only [qAll]
        symm; rw [(sliceAllAction S).proj_eq_iff]
        refine ⟨0, θ₂, Subtype.ext ?_⟩
        change S.axialFlow 0 θ₂ p.1 = S.endChart ![0, 0, 0, max R_cut (radEnd t), 0]
        rw [hrad_t, max_eq_right (by linarith : R_cut ≤ r), ← hxe, ← S.endChart_axial 0 θ₂ x hx_dom, hrot]
      · rintro ⟨t, ht, rfl⟩
        have hgt1 : R_cut + 1 < radEnd t := (hradEnd_gt_iff t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).mpr ht.2
        have hgt : R_cut < radEnd t := by linarith
        have hr_pos : 0 < radEnd t := lt_trans hRcut_pos hgt
        have hsr : spatialRadius ![0, 0, 0, radEnd t, 0] = radEnd t := by
          unfold spatialRadius
          have hsq : (![0, 0, 0, radEnd t, 0] : Coord5) 1 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 2 ^ 2 +
              (![0, 0, 0, radEnd t, 0] : Coord5) 3 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
          rw [hsq, Real.sqrt_sq hr_pos.le]
        have hdom : (![0, 0, 0, radEnd t, 0] : Coord5) ∈ endDomain S.R_end := by
          show S.R_end < spatialRadius _; rw [hsr]; exact lt_trans hRcut_end hgt
        refine ⟨⟨⟨S.endChart ![0, 0, 0, radEnd t, 0], end10_mem_slice S (lt_trans hRcut_end hgt)⟩, ?_,
          by rw [sb.hφ_e10]; congr 1; apply Subtype.ext
             change S.endChart ![0, 0, 0, radEnd t, 0] = S.endChart ![0, 0, 0, max sb.R_cut (stubRadEnd sb.R_cut t), 0]
             dsimp only [radEnd, R_cut] at hgt ⊢; rw [max_eq_right hgt.le]⟩,
          (hφ_mem_dir .end10 t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).1⟩
        refine ⟨⟨![0, 0, 0, radEnd t, 0], hdom, rfl⟩, ?_⟩
        rw [Set.mem_preimage, S.endChart_left_inv _ hdom]
        refine ⟨?_, by simp [sq_pos_of_pos hr_pos]⟩
        rw [hsr]; exact hgt1
    | corner c b =>
      cases b
      · let V_qd : Set (QuadDisk (C_c c).r_euc) :=
          {p : QuadDisk (C_c c).r_euc | 0 < p.1.2 ∧ p.1.2 < δ_c c / 2 ∧ p.1.1 < δ_c c / 2}
        have hV_o : IsOpen V_qd :=
          (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
            ((isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).inter
              (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const))
        let U_c : Set (BAll S) := inclIntToAll S '' (Subtype.val '' ((C_c c).quotHomeo ⁻¹' V_qd))
        have hUc_o : IsOpen U_c :=
          (inclIntToAll_isOpenEmbedding S).isOpenMap _
            ((C_c c).isOpen_quotTube.isOpenMap_subtype_val _ (hV_o.preimage (C_c c).quotHomeo.continuous))
        refine ⟨U_c, hUc_o, ?_⟩
        ext y; constructor
        · rintro ⟨⟨_, ⟨⟨x, hx_t⟩, hx_V, rfl⟩, rfl⟩, hyO⟩
          let p := (C_c c).quotHomeo ⟨x, hx_t⟩
          have hp1 : p.1.1 = 0 := by
            by_contra hne
            have hpos1 : 0 < p.1.1 := lt_of_le_of_ne p.2.1 (Ne.symm hne)
            have hreg : x ∈ BRegSet S := ((C_c c).quotHomeo_mem_BRegSet_iff ⟨x, hx_t⟩).mpr ⟨hpos1, hx_V.1⟩
            exact OpenAxisB_subset_BAllBdySet S hyO ⟨x, hreg, rfl⟩
          refine ⟨p.1.2 / δ_c c, ⟨div_pos hx_V.1 (hδc_pos c), (div_lt_iff₀ (hδc_pos c)).mpr (by linarith [hx_V.2.1])⟩, ?_⟩
          rw [sb.hφ_corL c]; dsimp only [δ_c]
          rw [div_mul_cancel₀ _ (hδc_pos c).ne']
          have hp_eq : (⟨(0, p.1.2), le_rfl, p.2.2.1, by simpa [hp1] using p.2.2.2⟩ : QuadDisk (C_c c).r_euc) = p :=
            Subtype.ext (Prod.ext hp1.symm rfl)
          have hsym : ((C_c c).quotHomeo.symm ⟨(0, p.1.2), le_rfl, p.2.2.1, by simpa [hp1] using p.2.2.2⟩).1 = x := by
            rw [hp_eq, (C_c c).quotHomeo.symm_apply_apply]
          rw [← hsym]; rfl
        · rintro ⟨t, ht, rfl⟩
          have hpos : 0 < t * δ_c c := mul_pos ht.1 (hδc_pos c)
          have hlt : t * δ_c c < δ_c c / 2 := by nlinarith [ht.2, hδc_pos c]
          have hlinR : t * δ_c c < (C_c c).r_euc := by linarith [hlt, hδc_pos c, hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
          have hp_qd : ((0 : ℝ), t * δ_c c) ∈ QuadDisk (C_c c).r_euc :=
            ⟨le_rfl, hpos.le, by nlinarith [hpos, hlinR]⟩
          refine ⟨⟨((C_c c).quotHomeo.symm ⟨(0, t * δ_c c), hp_qd⟩).1,
            ⟨(C_c c).quotHomeo.symm ⟨(0, t * δ_c c), hp_qd⟩, ?_, rfl⟩,
            by rw [sb.hφ_corL c]; rfl⟩,
            (hφ_mem_dir (.corner c false) t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).1⟩
          change (C_c c).quotHomeo ((C_c c).quotHomeo.symm ⟨(0, t * δ_c c), hp_qd⟩) ∈ V_qd
          rw [(C_c c).quotHomeo.apply_symm_apply]
          exact ⟨hpos, hlt, half_pos (hδc_pos c)⟩
      · let V_qd : Set (QuadDisk (C_c c).r_euc) :=
          {p : QuadDisk (C_c c).r_euc | 0 < p.1.1 ∧ p.1.1 < δ_c c / 2 ∧ p.1.2 < δ_c c / 2}
        have hV_o : IsOpen V_qd :=
          (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
            ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
              (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const))
        let U_c : Set (BAll S) := inclIntToAll S '' (Subtype.val '' ((C_c c).quotHomeo ⁻¹' V_qd))
        have hUc_o : IsOpen U_c :=
          (inclIntToAll_isOpenEmbedding S).isOpenMap _
            ((C_c c).isOpen_quotTube.isOpenMap_subtype_val _ (hV_o.preimage (C_c c).quotHomeo.continuous))
        refine ⟨U_c, hUc_o, ?_⟩
        ext y; constructor
        · rintro ⟨⟨_, ⟨⟨x, hx_t⟩, hx_V, rfl⟩, rfl⟩, hyO⟩
          let p := (C_c c).quotHomeo ⟨x, hx_t⟩
          have hp2 : p.1.2 = 0 := by
            by_contra hne
            have hpos2 : 0 < p.1.2 := lt_of_le_of_ne p.2.2.1 (Ne.symm hne)
            have hreg : x ∈ BRegSet S := ((C_c c).quotHomeo_mem_BRegSet_iff ⟨x, hx_t⟩).mpr ⟨hx_V.1, hpos2⟩
            exact OpenAxisB_subset_BAllBdySet S hyO ⟨x, hreg, rfl⟩
          refine ⟨p.1.1 / δ_c c, ⟨div_pos hx_V.1 (hδc_pos c), (div_lt_iff₀ (hδc_pos c)).mpr (by linarith [hx_V.2.1])⟩, ?_⟩
          rw [sb.hφ_corR c]; dsimp only [δ_c]
          rw [div_mul_cancel₀ _ (hδc_pos c).ne']
          have hp_eq : (⟨(p.1.1, 0), p.2.1, le_rfl, by simpa [hp2] using p.2.2.2⟩ : QuadDisk (C_c c).r_euc) = p :=
            Subtype.ext (Prod.ext rfl hp2.symm)
          have hsym : ((C_c c).quotHomeo.symm ⟨(p.1.1, 0), p.2.1, le_rfl, by simpa [hp2] using p.2.2.2⟩).1 = x := by
            rw [hp_eq, (C_c c).quotHomeo.symm_apply_apply]
          rw [← hsym]; rfl
        · rintro ⟨t, ht, rfl⟩
          have hpos : 0 < t * δ_c c := mul_pos ht.1 (hδc_pos c)
          have hlt : t * δ_c c < δ_c c / 2 := by nlinarith [ht.2, hδc_pos c]
          have hlinR : t * δ_c c < (C_c c).r_euc := by linarith [hlt, hδc_pos c, hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
          have hp_qd : (t * δ_c c, (0 : ℝ)) ∈ QuadDisk (C_c c).r_euc :=
            ⟨hpos.le, le_rfl, by nlinarith [hpos, hlinR]⟩
          refine ⟨⟨((C_c c).quotHomeo.symm ⟨(t * δ_c c, 0), hp_qd⟩).1,
            ⟨(C_c c).quotHomeo.symm ⟨(t * δ_c c, 0), hp_qd⟩, ?_, rfl⟩,
            by rw [sb.hφ_corR c]; rfl⟩,
            (hφ_mem_dir (.corner c true) t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).1⟩
          change (C_c c).quotHomeo ((C_c c).quotHomeo.symm ⟨(t * δ_c c, 0), hp_qd⟩) ∈ V_qd
          rw [(C_c c).quotHomeo.apply_symm_apply]
          exact ⟨hpos, hlt, half_pos (hδc_pos c)⟩

private theorem stubBase_inner_closed {S : SmoothVacuumBlackHoleExterior}
    {F_cor : Finset S.M} (hF_eq : (F_cor : Set S.M) = axisCorners S)
    {vL_raw vR_raw : ℤ × ℤ} {hm : HorizonMeridianData S vL_raw vR_raw}
    {q_c : {p : S.M // p ∈ F_cor} → S.SliceInt}
    (hq_c : ∀ c : {p : S.M // p ∈ F_cor}, S.sliceMarking.map (q_c c) = c.1)
    {vL_c vR_c : {p : S.M // p ∈ F_cor} → ℤ × ℤ}
    {C_c : ∀ c : {p : S.M // p ∈ F_cor}, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c)}
    (sb : StubBase S F_cor hm q_c vL_c vR_c C_c) :
    ∀ s, ∃ F : Set (BAll S), IsClosed F ∧ F ∩ OpenAxisB S = sb.φ s '' Set.Ioc 0 (1 / 2) := by
  let R_cut := sb.R_cut; have hRcut_end := sb.hRcut_end; have hRcut_pos := sb.hRcut_pos
  let ρ_H := sb.ρ_H
  let δ_c := sb.δ_c; have hδc_pos := sb.hδc_pos; have hδc_lt := sb.hδc_lt
  let φ := sb.φ; have hφ_mem_dir := sb.hφ_mem_dir
  let radEnd : ℝ → ℝ := stubRadEnd R_cut
  have hradEnd_ge_iff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R_cut + 1 ≤ radEnd t ↔ t ≤ 1 / 2 := fun t ht => by
    dsimp only [radEnd, stubRadEnd]
    have h1 : 1 ≤ (1 - t) / t ↔ t ≤ 1 / 2 := by
      rw [one_le_div ht.1]; constructor <;> intro h <;> linarith
    constructor <;> intro h
    · exact h1.mp (by linarith)
    · linarith [h1.mpr h]
  let corB : {p : S.M // p ∈ F_cor} → BAll S := fun c => inclIntToAll S (qInt S (q_c c))
  let F_end01 : ℝ → Set (BAll S) := fun R =>
    qAll S '' (Subtype.val ⁻¹' (S.endChart '' {x : Coord5 | x 0 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ R ≤ spatialRadius x}))
  let F_end10 : ℝ → Set (BAll S) := fun R =>
    qAll S '' (Subtype.val ⁻¹' (S.endChart '' {x : Coord5 | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ R ≤ spatialRadius x}))
  have hF01_cl : ∀ R, S.R_end < R → IsClosed (F_end01 R) := fun R hR =>
    (sliceAllAction S).isClosedMap_proj _ ((isClosed_endAxis01 S hR).preimage continuous_subtype_val)
  have hF10_cl : ∀ R, S.R_end < R → IsClosed (F_end10 R) := fun R hR =>
    (sliceAllAction S).isClosedMap_proj _ ((isClosed_endAxis10 S hR).preimage continuous_subtype_val)
  let φ_horL : ℝ → BAll S := fun t =>
    qAll S ⟨S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ 0)),
      (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _)⟩
  let φ_horR : ℝ → BAll S := fun t =>
    qAll S ⟨S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ hm.L_H)),
      (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _)⟩
  let φ_corL : {p : S.M // p ∈ F_cor} → ℝ → BAll S := fun c t =>
    inclIntToAll S (qInt S ((C_c c).sliceMap ![0, 0, t * δ_c c, 0]))
  let φ_corR : {p : S.M // p ∈ F_cor} → ℝ → BAll S := fun c t =>
    inclIntToAll S (qInt S ((C_c c).sliceMap ![t * δ_c c, 0, 0, 0]))
  intro s
  cases s with
    | horLeft =>
      let F : Set (BAll S) := φ_horL '' Set.Icc 0 (1 / 2)
      have hFc : IsClosed F :=
        (isCompact_Icc.image ((sliceAllAction S).continuous_proj.comp
          (Continuous.subtype_mk (S.sliceCollar.embedded.contMDiff.continuous.comp
            ((continuous_const.max (continuous_id.mul continuous_const)).prodMk continuous_const)) _))).isClosed
      refine ⟨F, hFc, ?_⟩
      ext b; constructor
      · rintro ⟨⟨t, ht, rfl⟩, hbO⟩
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
          subst h0
          have hmem : φ_horL 0 ∈ HorB S := ⟨hm.γ 0, by
            dsimp only [φ_horL]; congr 1; apply Subtype.ext; simp [horizonMk, S.sliceCollar_zero]⟩
          rw [OpenAxisB_eq_sdiff] at hbO; exact hbO.2 (Or.inl hmem)
        exact ⟨t, ⟨ht_pos, ht.2⟩, by rw [sb.hφ_horL]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ⟨ht.1.le, ht.2⟩, by rw [sb.hφ_horL]⟩,
          (hφ_mem_dir .horLeft t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).1⟩
    | horRight =>
      let F : Set (BAll S) := φ_horR '' Set.Icc 0 (1 / 2)
      have hFc : IsClosed F :=
        (isCompact_Icc.image ((sliceAllAction S).continuous_proj.comp
          (Continuous.subtype_mk (S.sliceCollar.embedded.contMDiff.continuous.comp
            ((continuous_const.max (continuous_id.mul continuous_const)).prodMk continuous_const)) _))).isClosed
      refine ⟨F, hFc, ?_⟩
      ext b; constructor
      · rintro ⟨⟨t, ht, rfl⟩, hbO⟩
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
          subst h0
          have hmem : φ_horR 0 ∈ HorB S := ⟨hm.γ hm.L_H, by
            dsimp only [φ_horR]; congr 1; apply Subtype.ext; simp [horizonMk, S.sliceCollar_zero]⟩
          rw [OpenAxisB_eq_sdiff] at hbO; exact hbO.2 (Or.inl hmem)
        exact ⟨t, ⟨ht_pos, ht.2⟩, by rw [sb.hφ_horR]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ⟨ht.1.le, ht.2⟩, by rw [sb.hφ_horR]⟩,
          (hφ_mem_dir .horRight t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).1⟩
    | end01 =>
      refine ⟨F_end01 (R_cut + 1), hF01_cl (R_cut + 1) (by linarith), ?_⟩
      ext b; constructor
      · rintro ⟨⟨p, ⟨x, hx, hxe⟩, rfl⟩, _⟩
        obtain ⟨θ₁, hθ₁⟩ := exists_rotPlane_eq_pos (x 1, x 2)
        let r : ℝ := spatialRadius x
        have hr_ge : R_cut + 1 ≤ r := hx.2.2.2
        have hr_eq : Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = r := by
          dsimp only [r, spatialRadius]; rw [hx.2.1, hx.2.2.1]; simp
        have hrot : axialRot5 θ₁ 0 x = ![0, r, 0, 0, 0] := by
          ext i; fin_cases i
          · simp [axialRot5, hx.1]
          · rw [← hr_eq]; exact congrArg Prod.fst hθ₁
          · exact congrArg Prod.snd hθ₁
          · simp [axialRot5, hx.2.1, hx.2.2.1]
          · simp [axialRot5, hx.2.1, hx.2.2.1]
        let t : ℝ := 1 / (r - R_cut + 1)
        have ht_pos : 0 < t := div_pos zero_lt_one (by linarith)
        have ht_le : t ≤ 1 / 2 := by
          dsimp only [t]; rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
        have hrad_t : radEnd t = r := by
          dsimp only [radEnd, stubRadEnd, t]; field_simp [show r - R_cut + 1 ≠ 0 by linarith]; ring
        refine ⟨t, ⟨ht_pos, ht_le⟩, ?_⟩
        rw [sb.hφ_e01]; dsimp only [qAll]
        symm; rw [(sliceAllAction S).proj_eq_iff]
        refine ⟨θ₁, 0, Subtype.ext ?_⟩
        change S.axialFlow θ₁ 0 p.1 = S.endChart ![0, max R_cut (radEnd t), 0, 0, 0]
        rw [hrad_t, max_eq_right (by linarith), ← hxe,
          ← S.endChart_axial θ₁ 0 x (by show S.R_end < spatialRadius x; linarith), hrot]
      · rintro ⟨t, ht, rfl⟩
        have hge : R_cut + 1 ≤ radEnd t := (hradEnd_ge_iff t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).mpr ht.2
        have hgt : R_cut < radEnd t := by linarith
        refine ⟨⟨⟨S.endChart ![0, radEnd t, 0, 0, 0], end01_mem_slice S (lt_trans hRcut_end hgt)⟩,
          ⟨![0, radEnd t, 0, 0, 0], ⟨rfl, rfl, rfl, ?_⟩, rfl⟩,
          by rw [sb.hφ_e01]; congr 1; apply Subtype.ext
             change S.endChart ![0, radEnd t, 0, 0, 0] = S.endChart ![0, max sb.R_cut (stubRadEnd sb.R_cut t), 0, 0, 0]
             dsimp only [radEnd, R_cut] at hgt ⊢; rw [max_eq_right hgt.le]⟩,
          (hφ_mem_dir .end01 t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).1⟩
        unfold spatialRadius
        have hsq : (![0, radEnd t, 0, 0, 0] : Coord5) 1 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 2 ^ 2 +
            (![0, radEnd t, 0, 0, 0] : Coord5) 3 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
        rw [hsq, Real.sqrt_sq (lt_trans hRcut_pos hgt).le]; exact hge
    | end10 =>
      refine ⟨F_end10 (R_cut + 1), hF10_cl (R_cut + 1) (by linarith), ?_⟩
      ext b; constructor
      · rintro ⟨⟨p, ⟨x, hx, hxe⟩, rfl⟩, _⟩
        obtain ⟨θ₂, hθ₂⟩ := exists_rotPlane_eq_pos (x 3, x 4)
        let r : ℝ := spatialRadius x
        have hr_ge : R_cut + 1 ≤ r := hx.2.2.2
        have hr_eq : Real.sqrt (x 3 ^ 2 + x 4 ^ 2) = r := by
          dsimp only [r, spatialRadius]; rw [hx.2.1, hx.2.2.1]; simp
        have hrot : axialRot5 0 θ₂ x = ![0, 0, 0, r, 0] := by
          ext i; fin_cases i
          · simp [axialRot5, hx.1]
          · simp [axialRot5, hx.2.1, hx.2.2.1]
          · simp [axialRot5, hx.2.1, hx.2.2.1]
          · rw [← hr_eq]; exact congrArg Prod.fst hθ₂
          · exact congrArg Prod.snd hθ₂
        let t : ℝ := 1 / (r - R_cut + 1)
        have ht_pos : 0 < t := div_pos zero_lt_one (by linarith)
        have ht_le : t ≤ 1 / 2 := by
          dsimp only [t]; rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
        have hrad_t : radEnd t = r := by
          dsimp only [radEnd, stubRadEnd, t]; field_simp [show r - R_cut + 1 ≠ 0 by linarith]; ring
        refine ⟨t, ⟨ht_pos, ht_le⟩, ?_⟩
        rw [sb.hφ_e10]; dsimp only [qAll]
        symm; rw [(sliceAllAction S).proj_eq_iff]
        refine ⟨0, θ₂, Subtype.ext ?_⟩
        change S.axialFlow 0 θ₂ p.1 = S.endChart ![0, 0, 0, max R_cut (radEnd t), 0]
        rw [hrad_t, max_eq_right (by linarith), ← hxe,
          ← S.endChart_axial 0 θ₂ x (by show S.R_end < spatialRadius x; linarith), hrot]
      · rintro ⟨t, ht, rfl⟩
        have hge : R_cut + 1 ≤ radEnd t := (hradEnd_ge_iff t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).mpr ht.2
        have hgt : R_cut < radEnd t := by linarith
        refine ⟨⟨⟨S.endChart ![0, 0, 0, radEnd t, 0], end10_mem_slice S (lt_trans hRcut_end hgt)⟩,
          ⟨![0, 0, 0, radEnd t, 0], ⟨rfl, rfl, rfl, ?_⟩, rfl⟩,
          by rw [sb.hφ_e10]; congr 1; apply Subtype.ext
             change S.endChart ![0, 0, 0, radEnd t, 0] = S.endChart ![0, 0, 0, max sb.R_cut (stubRadEnd sb.R_cut t), 0]
             dsimp only [radEnd, R_cut] at hgt ⊢; rw [max_eq_right hgt.le]⟩,
          (hφ_mem_dir .end10 t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).1⟩
        unfold spatialRadius
        have hsq : (![0, 0, 0, radEnd t, 0] : Coord5) 1 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 2 ^ 2 +
            (![0, 0, 0, radEnd t, 0] : Coord5) 3 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
        rw [hsq, Real.sqrt_sq (lt_trans hRcut_pos hgt).le]; exact hge
    | corner c b =>
      cases b
      · have hcont : ContinuousOn (φ_corL c) (Set.Icc 0 (1 / 2)) := by
          have hw : ContinuousOn (fun t : ℝ => (![0, 0, t * δ_c c, 0] : Coord4)) (Set.Icc 0 (1 / 2)) := by
            rw [continuousOn_pi]; intro i; fin_cases i
            · exact continuousOn_const
            · exact continuousOn_const
            · exact continuousOn_id.mul continuousOn_const
            · exact continuousOn_const
          exact ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).comp_continuousOn
            ((C_c c).sliceMap_smooth.continuousOn.comp hw fun t ht => by
              show ∑ i : Fin 4, (![0, 0, t * δ_c c, 0] : Coord4) i ^ 2 < (C_c c).r_euc ^ 2
              simp [Fin.sum_univ_four]
              have hnn : 0 ≤ t * δ_c c := mul_nonneg ht.1 (hδc_pos c).le
              have hlin : t * δ_c c < (C_c c).r_euc := by
                have hlt : t * δ_c c < δ_c c := by nlinarith [ht.2, hδc_pos c]
                linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
              nlinarith [hnn, hlin])
        refine ⟨φ_corL c '' Set.Icc 0 (1 / 2), (isCompact_Icc.image_of_continuousOn hcont).isClosed, ?_⟩
        ext y; constructor
        · rintro ⟨⟨t, ht, rfl⟩, hyO⟩
          have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
            subst h0
            have h0eq : φ_corL c 0 = corB c := by
              dsimp only [φ_corL, corB]
              have hz : (![0, 0, 0 * δ_c c, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp
              rw [hz, (C_c c).sliceMap_zero]
            rw [h0eq, OpenAxisB_eq_sdiff] at hyO
            exact hyO.2 (Or.inr ⟨sliceIntToSlice S (q_c c), by change S.sliceMarking.map (q_c c) ∈ axisCorners S; rw [hq_c c]; exact hF_eq ▸ c.2, inclIntToAll_qInt S (q_c c)⟩)
          exact ⟨t, ⟨ht_pos, ht.2⟩, by rw [sb.hφ_corL c]⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨t, ⟨ht.1.le, ht.2⟩, by rw [sb.hφ_corL c]⟩,
            (hφ_mem_dir (.corner c false) t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).1⟩
      · have hcont : ContinuousOn (φ_corR c) (Set.Icc 0 (1 / 2)) := by
          have hw : ContinuousOn (fun t : ℝ => (![t * δ_c c, 0, 0, 0] : Coord4)) (Set.Icc 0 (1 / 2)) := by
            rw [continuousOn_pi]; intro i; fin_cases i
            · exact continuousOn_id.mul continuousOn_const
            · exact continuousOn_const
            · exact continuousOn_const
            · exact continuousOn_const
          exact ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).comp_continuousOn
            ((C_c c).sliceMap_smooth.continuousOn.comp hw fun t ht => by
              show ∑ i : Fin 4, (![t * δ_c c, 0, 0, 0] : Coord4) i ^ 2 < (C_c c).r_euc ^ 2
              simp [Fin.sum_univ_four]
              have hnn : 0 ≤ t * δ_c c := mul_nonneg ht.1 (hδc_pos c).le
              have hlin : t * δ_c c < (C_c c).r_euc := by
                have hlt : t * δ_c c < δ_c c := by nlinarith [ht.2, hδc_pos c]
                linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
              nlinarith [hnn, hlin])
        refine ⟨φ_corR c '' Set.Icc 0 (1 / 2), (isCompact_Icc.image_of_continuousOn hcont).isClosed, ?_⟩
        ext y; constructor
        · rintro ⟨⟨t, ht, rfl⟩, hyO⟩
          have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
            subst h0
            have h0eq : φ_corR c 0 = corB c := by
              dsimp only [φ_corR, corB]
              have hz : (![0 * δ_c c, 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp
              rw [hz, (C_c c).sliceMap_zero]
            rw [h0eq, OpenAxisB_eq_sdiff] at hyO
            exact hyO.2 (Or.inr ⟨sliceIntToSlice S (q_c c), by change S.sliceMarking.map (q_c c) ∈ axisCorners S; rw [hq_c c]; exact hF_eq ▸ c.2, inclIntToAll_qInt S (q_c c)⟩)
          exact ⟨t, ⟨ht_pos, ht.2⟩, by rw [sb.hφ_corR c]⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨t, ⟨ht.1.le, ht.2⟩, by rw [sb.hφ_corR c]⟩,
            (hφ_mem_dir (.corner c true) t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).1⟩

private theorem stubBase_core_compact {S : SmoothVacuumBlackHoleExterior}
    {F_cor : Finset S.M} (hF_eq : (F_cor : Set S.M) = axisCorners S)
    {vL_raw vR_raw : ℤ × ℤ} {hm : HorizonMeridianData S vL_raw vR_raw}
    {q_c : {p : S.M // p ∈ F_cor} → S.SliceInt}
    (hq_c : ∀ c : {p : S.M // p ∈ F_cor}, S.sliceMarking.map (q_c c) = c.1)
    {vL_c vR_c : {p : S.M // p ∈ F_cor} → ℤ × ℤ}
    {C_c : ∀ c : {p : S.M // p ∈ F_cor}, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c)}
    (sb : StubBase S F_cor hm q_c vL_c vR_c C_c) :
    IsCompact (OpenAxisB S \ ⋃ s, sb.φ s '' Set.Ioo 0 (1 / 2)) := by
  let R_cut := sb.R_cut; have hRcut_end := sb.hRcut_end; have hRcut_pos := sb.hRcut_pos
  let ρ_H := sb.ρ_H; have hρH_pos := sb.hρH_pos; have hcol_push_open := sb.hcol_push_open
  let δ_c := sb.δ_c; have hδc_pos := sb.hδc_pos; have hδc_lt := sb.hδc_lt
  let φ := sb.φ
  let radEnd : ℝ → ℝ := stubRadEnd R_cut
  have hradEnd_gt_iff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R_cut + 1 < radEnd t ↔ t < 1 / 2 := fun t ht => by
    dsimp only [radEnd, stubRadEnd]
    have h1 : 1 < (1 - t) / t ↔ t < 1 / 2 := by
      rw [one_lt_div ht.1]; constructor <;> intro h <;> linarith
    constructor <;> intro h
    · exact h1.mp (by linarith)
    · linarith [h1.mpr h]
  let corB : {p : S.M // p ∈ F_cor} → BAll S := fun c => inclIntToAll S (qInt S (q_c c))
  let U_H : Set (BAll S) :=
    qAll S '' {p : S.slice | ∃ x : HorizonCylinder S.H, |x.1| < ρ_H / 2 ∧ 0 ≤ x.1 ∧ S.sliceCollar.map x = p.1}
  have hUH_o : IsOpen U_H :=
    hcol_push_open {x : HorizonCylinder S.H | |x.1| < ρ_H / 2}
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const)
      fun x hx => lt_trans hx (half_lt_self hρH_pos)
  let U_C : {p : S.M // p ∈ F_cor} → Set (BAll S) := fun c =>
    inclIntToAll S '' (Subtype.val '' ((C_c c).quotHomeo ⁻¹' {p : QuadDisk (C_c c).r_euc | p.1.1 < δ_c c / 2 ∧ p.1.2 < δ_c c / 2}))
  have hUC_o : ∀ c, IsOpen (U_C c) := fun c =>
    (inclIntToAll_isOpenEmbedding S).isOpenMap _
      ((C_c c).isOpen_quotTube.isOpenMap_subtype_val _
        (((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)).preimage (C_c c).quotHomeo.continuous))
  let U_E : Set (BAll S) := qAll S '' (Subtype.val ⁻¹' (S.slice ∩ endRegionOf S.endChart (R_cut + 1)))
  have hUE_o : IsOpen U_E :=
    (sliceAllAction S).isOpenMap_proj _
      ((isOpen_endRegionOf S (R := R_cut + 1) (by linarith)).preimage continuous_subtype_val |> fun h => by
        convert h using 1; ext ⟨p, hp⟩; simp)
  let U_cov : Set (BAll S) := U_H ∪ U_E ∪ ⋃ c, U_C c
  have hUcov_o : IsOpen U_cov := (hUH_o.union hUE_o).union (isOpen_iUnion hUC_o)
  have hK_eq : OpenAxisB S \ (⋃ s, φ s '' Set.Ioo 0 (1 / 2)) = BAllBdySet S \ U_cov := by
    ext b; constructor
    · rintro ⟨hbO, hb_notU⟩
      refine ⟨OpenAxisB_subset_BAllBdySet S hbO, ?_⟩
      rintro ((hbH | hbE) | hbC)
      · rcases hbH with ⟨p, ⟨⟨r, q⟩, hx1, hx0, hxeq⟩, rfl⟩
        have hx_pos : 0 < r := lt_of_le_of_ne hx0 fun h0 => by
          have hmem : p.1 ∈ S.exterior := ((qAll_mem_OpenAxisB_iff S p).mp hbO).1.2
          have hfr : p.1 ∈ frontier S.exterior := by
            rw [← hxeq, ← h0, S.sliceCollar_zero]; exact (S.horizonEmb_range ▸ Set.mem_range_self q).2
          rw [(isOpen_exterior S).frontier_eq] at hfr; exact hfr.2 hmem
        have hnot_reg : ¬ IsRegularH S q := fun hreg =>
          ((qAll_mem_OpenAxisB_iff S p).mp hbO).2.1 (hxeq ▸ (sliceCollar_mem_regularExterior_iff S hx_pos q).mpr hreg)
        have ht_mem : r / ρ_H ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
          ⟨div_pos hx_pos hρH_pos, (div_lt_iff₀ hρH_pos).mpr (by linarith [(abs_lt.mp hx1).2])⟩
        have hsmem := hm.s_mem q
        rcases eq_or_lt_of_le hsmem.1 with h0 | hpos_s
        · obtain ⟨θ₁, θ₂, hθ⟩ := hm.orbit_surj q; rw [← h0] at hθ
          apply hb_notU; refine Set.mem_iUnion.mpr ⟨.horLeft, r / ρ_H, ht_mem, ?_⟩
          dsimp only [φ]; rw [sb.hφ_horL]; dsimp only [qAll]; rw [(sliceAllAction S).proj_eq_iff]
          refine ⟨θ₁, θ₂, Subtype.ext ?_⟩
          change S.axialFlow θ₁ θ₂ (S.sliceCollar.map (horizonMk S (max 0 (r / ρ_H * ρ_H)) (hm.γ 0))) = p.1
          rw [div_mul_cancel₀ _ hρH_pos.ne', max_eq_right hx_pos.le]
          exact (S.sliceCollar_axial θ₁ θ₂ r (hm.γ 0) q hθ).trans hxeq
        · rcases eq_or_lt_of_le hsmem.2 with hL | hlt_s
          · obtain ⟨θ₁, θ₂, hθ⟩ := hm.orbit_surj q; rw [hL] at hθ
            apply hb_notU; refine Set.mem_iUnion.mpr ⟨.horRight, r / ρ_H, ht_mem, ?_⟩
            dsimp only [φ]; rw [sb.hφ_horR]; dsimp only [qAll]; rw [(sliceAllAction S).proj_eq_iff]
            refine ⟨θ₁, θ₂, Subtype.ext ?_⟩
            change S.axialFlow θ₁ θ₂ (S.sliceCollar.map (horizonMk S (max 0 (r / ρ_H * ρ_H)) (hm.γ hm.L_H))) = p.1
            rw [div_mul_cancel₀ _ hρH_pos.ne', max_eq_right hx_pos.le]
            exact (S.sliceCollar_axial θ₁ θ₂ r (hm.γ hm.L_H) q hθ).trans hxeq
          · exact hnot_reg ((isRegularH_iff_ambient S q).mpr (hm.s_open_regular q ⟨hpos_s, hlt_s⟩))
      · rcases hbE with ⟨p, hp_e, rfl⟩
        have hmem : p.1 ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨p.2, by
          rcases hp_e.2 with ⟨x, hx, hxe⟩; exact ⟨x, by show S.R_end < spatialRadius x; linarith [show R_cut + 1 < spatialRadius x from hx], hxe⟩⟩
        rw [S.slice_end_compat] at hmem
        rcases hmem with ⟨x, ⟨hx_dom, hx0⟩, hxe⟩
        have hxR : R_cut + 1 < spatialRadius x := by
          rcases hp_e.2 with ⟨y, hy, hye⟩
          have hy_dom : y ∈ endDomain S.R_end := by show S.R_end < spatialRadius y; linarith [show R_cut + 1 < spatialRadius y from hy]
          have hxy : x = y := by
            rw [← S.endChart_left_inv x hx_dom, hxe, ← hye, S.endChart_left_inv y hy_dom]
          rwa [hxy]
        have hnot_both : ¬ (0 < x 1 ^ 2 + x 2 ^ 2 ∧ 0 < x 3 ^ 2 + x 4 ^ 2) := by
          rintro ⟨h12, h34⟩
          exact ((qAll_mem_OpenAxisB_iff S p).mp hbO).2.1
            (hxe ▸ endChart_mem_regularExterior_of_both_pos S hx_dom hx0 h12 h34)
        let r : ℝ := spatialRadius x
        let t : ℝ := 1 / (r - R_cut + 1)
        have ht_mem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
          ⟨div_pos zero_lt_one (by linarith), by dsimp only [t]; rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith⟩
        have hrad_t : radEnd t = r := by
          dsimp only [radEnd, stubRadEnd, t]; field_simp [show r - R_cut + 1 ≠ 0 by linarith]; ring
        by_cases h12 : 0 < x 1 ^ 2 + x 2 ^ 2
        · have h34 : x 3 ^ 2 + x 4 ^ 2 = 0 := le_antisymm (not_lt.mp fun h => hnot_both ⟨h12, h⟩) (by positivity)
          have hx3 : x 3 = 0 := by nlinarith
          have hx4 : x 4 = 0 := by nlinarith
          obtain ⟨θ₁, hθ₁⟩ := exists_rotPlane_eq_pos (x 1, x 2)
          have hr_eq : Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = r := by dsimp only [r, spatialRadius]; rw [hx3, hx4]; simp
          have hrot : axialRot5 θ₁ 0 x = ![0, r, 0, 0, 0] := by
            ext i; fin_cases i
            · simp [axialRot5, hx0]
            · rw [← hr_eq]; exact congrArg Prod.fst hθ₁
            · exact congrArg Prod.snd hθ₁
            · simp [axialRot5, hx3, hx4]
            · simp [axialRot5, hx3, hx4]
          apply hb_notU; refine Set.mem_iUnion.mpr ⟨.end01, t, ht_mem, ?_⟩
          dsimp only [φ]; rw [sb.hφ_e01]; dsimp only [qAll]
          symm; rw [(sliceAllAction S).proj_eq_iff]
          refine ⟨θ₁, 0, Subtype.ext ?_⟩
          change S.axialFlow θ₁ 0 p.1 = S.endChart ![0, max R_cut (radEnd t), 0, 0, 0]
          rw [hrad_t, max_eq_right (by linarith), ← hxe, ← S.endChart_axial θ₁ 0 x hx_dom, hrot]
        · have h12z : x 1 ^ 2 + x 2 ^ 2 = 0 := le_antisymm (not_lt.mp h12) (by positivity)
          have hx1 : x 1 = 0 := by nlinarith
          have hx2 : x 2 = 0 := by nlinarith
          obtain ⟨θ₂, hθ₂⟩ := exists_rotPlane_eq_pos (x 3, x 4)
          have hr_eq : Real.sqrt (x 3 ^ 2 + x 4 ^ 2) = r := by dsimp only [r, spatialRadius]; rw [hx1, hx2]; simp
          have hrot : axialRot5 0 θ₂ x = ![0, 0, 0, r, 0] := by
            ext i; fin_cases i
            · simp [axialRot5, hx0]
            · simp [axialRot5, hx1, hx2]
            · simp [axialRot5, hx1, hx2]
            · rw [← hr_eq]; exact congrArg Prod.fst hθ₂
            · exact congrArg Prod.snd hθ₂
          apply hb_notU; refine Set.mem_iUnion.mpr ⟨.end10, t, ht_mem, ?_⟩
          dsimp only [φ]; rw [sb.hφ_e10]; dsimp only [qAll]
          symm; rw [(sliceAllAction S).proj_eq_iff]
          refine ⟨0, θ₂, Subtype.ext ?_⟩
          change S.axialFlow 0 θ₂ p.1 = S.endChart ![0, 0, 0, max R_cut (radEnd t), 0]
          rw [hrad_t, max_eq_right (by linarith), ← hxe, ← S.endChart_axial 0 θ₂ x hx_dom, hrot]
      · rcases Set.mem_iUnion.mp hbC with ⟨c, _, ⟨⟨x, hx_t⟩, hxV, rfl⟩, rfl⟩
        let p := (C_c c).quotHomeo ⟨x, hx_t⟩
        have hnot_both : ¬ (0 < p.1.1 ∧ 0 < p.1.2) := fun h =>
          OpenAxisB_subset_BAllBdySet S hbO ⟨x, ((C_c c).quotHomeo_mem_BRegSet_iff ⟨x, hx_t⟩).mpr h, rfl⟩
        by_cases h1 : 0 < p.1.1
        · have hp2 : p.1.2 = 0 := le_antisymm (not_lt.mp fun h2 => hnot_both ⟨h1, h2⟩) p.2.2.1
          apply hb_notU; refine Set.mem_iUnion.mpr ⟨.corner c true, p.1.1 / δ_c c,
            ⟨div_pos h1 (hδc_pos c), (div_lt_iff₀ (hδc_pos c)).mpr (by linarith [hxV.1])⟩, ?_⟩
          dsimp only [φ]; rw [sb.hφ_corR c]; dsimp only [δ_c]; rw [div_mul_cancel₀ _ (hδc_pos c).ne']
          have hp_eq : (⟨(p.1.1, 0), p.2.1, le_rfl, by simpa [hp2] using p.2.2.2⟩ : QuadDisk (C_c c).r_euc) = p :=
            Subtype.ext (Prod.ext rfl hp2.symm)
          have hsym : ((C_c c).quotHomeo.symm ⟨(p.1.1, 0), p.2.1, le_rfl, by simpa [hp2] using p.2.2.2⟩).1 = x := by
            rw [hp_eq, (C_c c).quotHomeo.symm_apply_apply]
          rw [← hsym]; rfl
        · have hp1 : p.1.1 = 0 := le_antisymm (not_lt.mp h1) p.2.1
          by_cases h2 : 0 < p.1.2
          · apply hb_notU; refine Set.mem_iUnion.mpr ⟨.corner c false, p.1.2 / δ_c c,
              ⟨div_pos h2 (hδc_pos c), (div_lt_iff₀ (hδc_pos c)).mpr (by linarith [hxV.2])⟩, ?_⟩
            dsimp only [φ]; rw [sb.hφ_corL c]; dsimp only [δ_c]; rw [div_mul_cancel₀ _ (hδc_pos c).ne']
            have hp_eq : (⟨(0, p.1.2), le_rfl, p.2.2.1, by simpa [hp1] using p.2.2.2⟩ : QuadDisk (C_c c).r_euc) = p :=
              Subtype.ext (Prod.ext hp1.symm rfl)
            have hsym : ((C_c c).quotHomeo.symm ⟨(0, p.1.2), le_rfl, p.2.2.1, by simpa [hp1] using p.2.2.2⟩).1 = x := by
              rw [hp_eq, (C_c c).quotHomeo.symm_apply_apply]
            rw [← hsym]; rfl
          · have hp2 : p.1.2 = 0 := le_antisymm (not_lt.mp h2) p.2.2.1
            have hp_eq : (⟨(0, 0), le_rfl, le_rfl, by simp [sq_pos_of_pos (C_c c).r_euc_pos]⟩ : QuadDisk (C_c c).r_euc) = p :=
              Subtype.ext (Prod.ext hp1.symm hp2.symm)
            have hx_eq : x = qInt S (q_c c) := by
              have hsym : ((C_c c).quotHomeo.symm ⟨(0, 0), le_rfl, le_rfl, by simp [sq_pos_of_pos (C_c c).r_euc_pos]⟩).1 = x := by
                rw [hp_eq, (C_c c).quotHomeo.symm_apply_apply]
              rw [← hsym, RawAxisCornerChart.quotHomeo_symm_val]
              have h0 : (![(0 : ℝ), 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
              rw [h0, (C_c c).sliceMap_zero]
            dsimp only at hbO
            rw [hx_eq, OpenAxisB_eq_sdiff] at hbO
            exact hbO.2 (Or.inr ⟨sliceIntToSlice S (q_c c), by change S.sliceMarking.map (q_c c) ∈ axisCorners S; rw [hq_c c]; exact hF_eq ▸ c.2, inclIntToAll_qInt S (q_c c)⟩)
    · rintro ⟨hb_bdy, hb_not⟩
      have hbO : b ∈ OpenAxisB S := by
        rw [OpenAxisB_eq_sdiff]; refine ⟨hb_bdy, ?_⟩
        rintro (⟨q, rfl⟩ | ⟨p, hp_cor, rfl⟩)
        · apply hb_not; left; left
          exact ⟨_, ⟨horizonMk S 0 q,
            by change |(0 : ℝ)| < ρ_H / 2; rw [abs_zero]; exact half_pos hρH_pos,
            le_rfl, by simp [horizonMk, S.sliceCollar_zero]⟩, rfl⟩
        · apply hb_not; right
          have hpF : p.1 ∈ F_cor := Finset.mem_coe.mp (hF_eq.symm ▸ hp_cor)
          let c : {p : S.M // p ∈ F_cor} := ⟨p.1, hpF⟩
          refine Set.mem_iUnion.mpr ⟨c, ?_⟩
          have hp_eq : qAll S p = corB c := by
            dsimp only [corB]; rw [inclIntToAll_qInt]
            exact congrArg (qAll S) (Subtype.ext (hq_c c).symm)
          rw [hp_eq]
          have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ QuadDisk (C_c c).r_euc := ⟨le_rfl, le_rfl, by simp [sq_pos_of_pos (C_c c).r_euc_pos]⟩
          refine ⟨((C_c c).quotHomeo.symm ⟨(0, 0), hp0⟩).1,
            ⟨(C_c c).quotHomeo.symm ⟨(0, 0), hp0⟩, ?_, rfl⟩, ?_⟩
          · rw [Set.mem_preimage, (C_c c).quotHomeo.apply_symm_apply]
            exact ⟨half_pos (hδc_pos c), half_pos (hδc_pos c)⟩
          · dsimp only [corB]; congr 1
            rw [RawAxisCornerChart.quotHomeo_symm_val]
            have h0 : (![(0 : ℝ), 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
            rw [h0, (C_c c).sliceMap_zero]
      refine ⟨hbO, fun hu => hb_not ?_⟩
      rcases Set.mem_iUnion.mp hu with ⟨s, t, ht, rfl⟩
      cases s with
      | horLeft =>
        left; left
        have hpos : 0 < t * ρ_H := mul_pos ht.1 hρH_pos
        exact ⟨⟨S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ 0)),
          (S.sliceCollar_mem_slice_iff _ _).mpr hpos.le⟩,
          ⟨horizonMk S (t * ρ_H) (hm.γ 0),
          by dsimp only [horizonMk]; rw [abs_of_pos hpos]; nlinarith [ht.2, hρH_pos], hpos.le, rfl⟩,
          by dsimp only [φ]; rw [sb.hφ_horL]; congr 1; apply Subtype.ext; dsimp only [ρ_H] at hpos ⊢; rw [max_eq_right hpos.le]⟩
      | horRight =>
        left; left
        have hpos : 0 < t * ρ_H := mul_pos ht.1 hρH_pos
        exact ⟨⟨S.sliceCollar.map (horizonMk S (t * ρ_H) (hm.γ hm.L_H)),
          (S.sliceCollar_mem_slice_iff _ _).mpr hpos.le⟩,
          ⟨horizonMk S (t * ρ_H) (hm.γ hm.L_H),
          by dsimp only [horizonMk]; rw [abs_of_pos hpos]; nlinarith [ht.2, hρH_pos], hpos.le, rfl⟩,
          by dsimp only [φ]; rw [sb.hφ_horR]; congr 1; apply Subtype.ext; dsimp only [ρ_H] at hpos ⊢; rw [max_eq_right hpos.le]⟩
      | end01 =>
        left; right
        have hgt1 := (hradEnd_gt_iff t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).mpr ht.2
        have hgt : R_cut < radEnd t := by linarith
        refine ⟨⟨S.endChart ![0, radEnd t, 0, 0, 0], end01_mem_slice S (lt_trans hRcut_end hgt)⟩,
          ⟨end01_mem_slice S (lt_trans hRcut_end hgt), ⟨![0, radEnd t, 0, 0, 0], ?_, rfl⟩⟩,
          by dsimp only [φ]; rw [sb.hφ_e01]; congr 1; apply Subtype.ext
             change S.endChart ![0, radEnd t, 0, 0, 0] = S.endChart ![0, max sb.R_cut (stubRadEnd sb.R_cut t), 0, 0, 0]
             dsimp only [radEnd, R_cut] at hgt ⊢; rw [max_eq_right hgt.le]⟩
        show R_cut + 1 < spatialRadius _; unfold spatialRadius
        have hsq : (![0, radEnd t, 0, 0, 0] : Coord5) 1 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 2 ^ 2 +
            (![0, radEnd t, 0, 0, 0] : Coord5) 3 ^ 2 + (![0, radEnd t, 0, 0, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
        rw [hsq, Real.sqrt_sq (lt_trans hRcut_pos hgt).le]; exact hgt1
      | end10 =>
        left; right
        have hgt1 := (hradEnd_gt_iff t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).mpr ht.2
        have hgt : R_cut < radEnd t := by linarith
        refine ⟨⟨S.endChart ![0, 0, 0, radEnd t, 0], end10_mem_slice S (lt_trans hRcut_end hgt)⟩,
          ⟨end10_mem_slice S (lt_trans hRcut_end hgt), ⟨![0, 0, 0, radEnd t, 0], ?_, rfl⟩⟩,
          by dsimp only [φ]; rw [sb.hφ_e10]; congr 1; apply Subtype.ext
             change S.endChart ![0, 0, 0, radEnd t, 0] = S.endChart ![0, 0, 0, max sb.R_cut (stubRadEnd sb.R_cut t), 0]
             dsimp only [radEnd, R_cut] at hgt ⊢; rw [max_eq_right hgt.le]⟩
        show R_cut + 1 < spatialRadius _; unfold spatialRadius
        have hsq : (![0, 0, 0, radEnd t, 0] : Coord5) 1 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 2 ^ 2 +
            (![0, 0, 0, radEnd t, 0] : Coord5) 3 ^ 2 + (![0, 0, 0, radEnd t, 0] : Coord5) 4 ^ 2 = radEnd t ^ 2 := by simp
        rw [hsq, Real.sqrt_sq (lt_trans hRcut_pos hgt).le]; exact hgt1
      | corner c b =>
        right; refine Set.mem_iUnion.mpr ⟨c, ?_⟩
        have hpos : 0 < t * δ_c c := mul_pos ht.1 (hδc_pos c)
        have hlt : t * δ_c c < δ_c c / 2 := by nlinarith [ht.2, hδc_pos c]
        have hlinR : t * δ_c c < (C_c c).r_euc := by linarith [hlt, hδc_pos c, hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
        cases b
        · have hp_qd : ((0 : ℝ), t * δ_c c) ∈ QuadDisk (C_c c).r_euc := ⟨le_rfl, hpos.le, by nlinarith [hpos, hlinR]⟩
          refine ⟨((C_c c).quotHomeo.symm ⟨(0, t * δ_c c), hp_qd⟩).1,
            ⟨(C_c c).quotHomeo.symm ⟨(0, t * δ_c c), hp_qd⟩, ?_, rfl⟩,
            by dsimp only [φ]; rw [sb.hφ_corL c]; rfl⟩
          rw [Set.mem_preimage, (C_c c).quotHomeo.apply_symm_apply]; exact ⟨half_pos (hδc_pos c), hlt⟩
        · have hp_qd : (t * δ_c c, (0 : ℝ)) ∈ QuadDisk (C_c c).r_euc := ⟨hpos.le, le_rfl, by nlinarith [hpos, hlinR]⟩
          refine ⟨((C_c c).quotHomeo.symm ⟨(t * δ_c c, 0), hp_qd⟩).1,
            ⟨(C_c c).quotHomeo.symm ⟨(t * δ_c c, 0), hp_qd⟩, ?_, rfl⟩,
            by dsimp only [φ]; rw [sb.hφ_corR c]; rfl⟩
          rw [Set.mem_preimage, (C_c c).quotHomeo.apply_symm_apply]; exact ⟨hlt, half_pos (hδc_pos c)⟩
  change IsCompact (OpenAxisB S \ ⋃ s, φ s '' Set.Ioo 0 (1 / 2))
  rw [hK_eq]
  have hK_le : IsCompact (qAll S '' (Subtype.val ⁻¹' (S.slice \ endRegionOf S.endChart (R_cut + 1)))) := by
    have h1 : IsCompact (S.slice \ endRegionOf S.endChart (R_cut + 1)) :=
      isCompact_slice_le_radius S (by linarith)
    have h2 : IsCompact (Subtype.val ⁻¹' (S.slice \ endRegionOf S.endChart (R_cut + 1)) : Set S.slice) := by
      have hsub : Subtype.val '' (Subtype.val ⁻¹' (S.slice \ endRegionOf S.endChart (R_cut + 1)) : Set S.slice) =
          S.slice \ endRegionOf S.endChart (R_cut + 1) := by
        ext p; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_sdiff]
        constructor
        · rintro ⟨q, hq, ⟨_, hnot⟩, rfl⟩; exact ⟨hq, hnot⟩
        · rintro ⟨hp, hnot⟩; exact ⟨p, hp, ⟨hp, hnot⟩, rfl⟩
      exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by rw [hsub]; exact h1)
    exact h2.image (sliceAllAction S).continuous_proj
  refine hK_le.of_isClosed_subset ((isClosed_BAllBdySet S).sdiff hUcov_o) fun b ⟨_, hb_notU⟩ => ?_
  obtain ⟨p, rfl⟩ := (sliceAllAction S).proj_surj b
  refine ⟨p, ⟨p.2, fun hpE => hb_notU (Or.inl (Or.inr ⟨p, ⟨p.2, hpE⟩, rfl⟩))⟩, rfl⟩

private theorem stubBase_flip_join {S : SmoothVacuumBlackHoleExterior}
    {F_cor : Finset S.M} (hF_eq : (F_cor : Set S.M) = axisCorners S)
    {vL_raw vR_raw : ℤ × ℤ} {hm : HorizonMeridianData S vL_raw vR_raw}
    {q_c : {p : S.M // p ∈ F_cor} → S.SliceInt}
    (hq_c : ∀ c : {p : S.M // p ∈ F_cor}, S.sliceMarking.map (q_c c) = c.1)
    {vL_c vR_c : {p : S.M // p ∈ F_cor} → ℤ × ℤ}
    {C_c : ∀ c : {p : S.M // p ∈ F_cor}, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c)}
    (sb : StubBase S F_cor hm q_c vL_c vR_c C_c) :
    ∀ s, s ≠ .end01 → s ≠ .end10 →
      JoinedIn (BAllBdySet S \ Set.range fun s' : StubIdx F_cor => sb.φ s' (1 / 2))
        (sb.φ s (1 / 4)) (sb.φ (stubFlip s) (1 / 4)) := by
  let ρ_H := sb.ρ_H
  let δ_c := sb.δ_c; have hδc_pos := sb.hδc_pos; have hδc_lt := sb.hδc_lt
  let φ := sb.φ; have hφ_inj := sb.hφ_inj; have hφ_mem_dir := sb.hφ_mem_dir; have hrays_disj := sb.hrays_disj
  let corB : {p : S.M // p ∈ F_cor} → BAll S := fun c => inclIntToAll S (qInt S (q_c c))
  let φ_horL : ℝ → BAll S := fun t =>
    qAll S ⟨S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ 0)),
      (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _)⟩
  let φ_horR : ℝ → BAll S := fun t =>
    qAll S ⟨S.sliceCollar.map (horizonMk S (max 0 (t * ρ_H)) (hm.γ hm.L_H)),
      (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _)⟩
  let φ_corL : {p : S.M // p ∈ F_cor} → ℝ → BAll S := fun c t =>
    inclIntToAll S (qInt S ((C_c c).sliceMap ![0, 0, t * δ_c c, 0]))
  let φ_corR : {p : S.M // p ∈ F_cor} → ℝ → BAll S := fun c t =>
    inclIntToAll S (qInt S ((C_c c).sliceMap ![t * δ_c c, 0, 0, 0]))
  let Tips : Set (BAll S) := Set.range fun s' : StubIdx F_cor => φ s' (1 / 2)
  have hnot_tip_of_lt : ∀ (s : StubIdx F_cor) (t : ℝ), 0 < t → t < 1 / 2 → φ s t ∉ Tips := by
    rintro s t ht0 ht1 ⟨s', heq⟩
    by_cases hs : s = s'
    · subst hs
      have h := hφ_inj s ⟨ht0, lt_trans ht1 (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ heq.symm
      linarith
    · exact Set.disjoint_left.mp (hrays_disj hs)
        ⟨t, ⟨ht0, lt_trans ht1 (by norm_num)⟩, rfl⟩
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, heq⟩
  have hHor_not_tip : ∀ b ∈ HorB S, b ∉ Tips := by
    rintro b hbH ⟨s', rfl⟩
    have hbO := (hφ_mem_dir s' (1 / 2) ⟨by norm_num, by norm_num⟩).1
    rw [OpenAxisB_eq_sdiff] at hbO; exact hbO.2 (Or.inl hbH)
  have hCor_not_tip : ∀ b ∈ CornerB S, b ∉ Tips := by
    rintro b hbC ⟨s', rfl⟩
    have hbO := (hφ_mem_dir s' (1 / 2) ⟨by norm_num, by norm_num⟩).1
    rw [OpenAxisB_eq_sdiff] at hbO; exact hbO.2 (Or.inr hbC)
  have hhor_bridge : JoinedIn (BAllBdySet S \ Tips) (φ .horLeft (1 / 4)) (φ .horRight (1 / 4)) := by
    have hjL : JoinedIn (BAllBdySet S \ Tips) (φ .horLeft (1 / 4)) (φ_horL 0) := by
      refine ⟨{
        toFun := fun u => φ_horL ((1 - (u : ℝ)) * (1 / 4))
        continuous_toFun := ((sliceAllAction S).continuous_proj.comp (Continuous.subtype_mk
          (S.sliceCollar.embedded.contMDiff.continuous.comp
            ((continuous_const.max (((continuous_const.sub continuous_subtype_val).mul continuous_const).mul continuous_const)).prodMk
              continuous_const)) (fun u => (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _))))
        source' := by dsimp only [φ]; rw [sb.hφ_horL]; dsimp only [φ_horL, ρ_H]; simp
        target' := by simp }, fun u => ?_⟩
      change φ_horL ((1 - (u : ℝ)) * (1 / 4)) ∈ BAllBdySet S \ Tips
      by_cases hu1 : (u : ℝ) = 1
      · have h0 : (1 - (u : ℝ)) * (1 / 4) = 0 := by rw [hu1]; ring
        rw [h0]
        have hmem : φ_horL 0 ∈ HorB S := ⟨hm.γ 0, by dsimp only [φ_horL]; congr 1; apply Subtype.ext; simp [horizonMk, S.sliceCollar_zero]⟩
        refine ⟨fun hreg => ?_, hHor_not_tip _ hmem⟩
        rw [HorB_eq_compl_range_inclIntToAll] at hmem
        rcases hreg with ⟨x, _, hx⟩; exact hmem ⟨x, hx⟩
      · have ht_pos : 0 < (1 - (u : ℝ)) * (1 / 4) := by have := lt_of_le_of_ne u.2.2 hu1; linarith
        have ht_lt : (1 - (u : ℝ)) * (1 / 4) < 1 / 2 := by linarith [u.2.1]
        have hEq : φ_horL ((1 - (u : ℝ)) * (1 / 4)) = φ .horLeft ((1 - (u : ℝ)) * (1 / 4)) := by
          dsimp only [φ]; rw [sb.hφ_horL]
        rw [hEq]
        exact ⟨OpenAxisB_subset_BAllBdySet S (hφ_mem_dir .horLeft _ ⟨ht_pos, lt_trans ht_lt (by norm_num)⟩).1,
          hnot_tip_of_lt .horLeft _ ht_pos ht_lt⟩
    have hjH : JoinedIn (BAllBdySet S \ Tips) (φ_horL 0) (φ_horR 0) := by
      have hγ_c : Continuous (fun u : unitInterval => hm.γ ((u : ℝ) * hm.L_H)) :=
        hm.γ_smooth.continuousOn.comp_continuous (continuous_subtype_val.mul continuous_const) fun u =>
          ⟨by linarith [mul_nonneg u.2.1 hm.L_H_pos.le, hm.ε_pos],
           by nlinarith [u.2.2, hm.L_H_pos, hm.ε_pos]⟩
      refine ⟨{
        toFun := fun u => qAll S ⟨S.horizonEmb (hm.γ ((u : ℝ) * hm.L_H)),
          (S.horizonEmb_range ▸ Set.mem_range_self _).1⟩
        continuous_toFun := (sliceAllAction S).continuous_proj.comp
          (((horizonEmb_contMDiff S).continuous.comp hγ_c).subtype_mk
            (fun u => (S.horizonEmb_range ▸ Set.mem_range_self (hm.γ ((u : ℝ) * hm.L_H))).1))
        source' := by dsimp only [φ_horL]; congr 1; apply Subtype.ext; simp [horizonMk, S.sliceCollar_zero]
        target' := by dsimp only [φ_horR]; congr 1; apply Subtype.ext; simp [horizonMk, S.sliceCollar_zero] }, fun u => ?_⟩
      change qAll S ⟨S.horizonEmb (hm.γ ((u : ℝ) * hm.L_H)),
          (S.horizonEmb_range ▸ Set.mem_range_self _).1⟩ ∈ BAllBdySet S \ Tips
      have hmem : qAll S ⟨S.horizonEmb (hm.γ ((u : ℝ) * hm.L_H)),
          (S.horizonEmb_range ▸ Set.mem_range_self _).1⟩ ∈ HorB S := ⟨_, rfl⟩
      refine ⟨fun hreg => ?_, hHor_not_tip _ hmem⟩
      rw [HorB_eq_compl_range_inclIntToAll] at hmem
      rcases hreg with ⟨x, _, hx⟩; exact hmem ⟨x, hx⟩
    have hjR : JoinedIn (BAllBdySet S \ Tips) (φ_horR 0) (φ .horRight (1 / 4)) := by
      refine ⟨{
        toFun := fun u => φ_horR ((u : ℝ) * (1 / 4))
        continuous_toFun := ((sliceAllAction S).continuous_proj.comp (Continuous.subtype_mk
          (S.sliceCollar.embedded.contMDiff.continuous.comp
            ((continuous_const.max ((continuous_subtype_val.mul continuous_const).mul continuous_const)).prodMk
              continuous_const)) (fun u => (S.sliceCollar_mem_slice_iff _ _).mpr (le_max_left _ _))))
        source' := by simp
        target' := by dsimp only [φ]; rw [sb.hφ_horR]; dsimp only [φ_horR, ρ_H]; simp }, fun u => ?_⟩
      change φ_horR ((u : ℝ) * (1 / 4)) ∈ BAllBdySet S \ Tips
      by_cases hu0 : (u : ℝ) = 0
      · have h0 : (u : ℝ) * (1 / 4) = 0 := by rw [hu0]; ring
        rw [h0]
        have hmem : φ_horR 0 ∈ HorB S := ⟨hm.γ hm.L_H, by dsimp only [φ_horR]; congr 1; apply Subtype.ext; simp [horizonMk, S.sliceCollar_zero]⟩
        refine ⟨fun hreg => ?_, hHor_not_tip _ hmem⟩
        rw [HorB_eq_compl_range_inclIntToAll] at hmem
        rcases hreg with ⟨x, _, hx⟩; exact hmem ⟨x, hx⟩
      · have ht_pos : 0 < (u : ℝ) * (1 / 4) := by have := lt_of_le_of_ne u.2.1 (Ne.symm hu0); linarith
        have ht_lt : (u : ℝ) * (1 / 4) < 1 / 2 := by linarith [u.2.2]
        have hEq : φ_horR ((u : ℝ) * (1 / 4)) = φ .horRight ((u : ℝ) * (1 / 4)) := by
          dsimp only [φ]; rw [sb.hφ_horR]
        rw [hEq]
        exact ⟨OpenAxisB_subset_BAllBdySet S (hφ_mem_dir .horRight _ ⟨ht_pos, lt_trans ht_lt (by norm_num)⟩).1,
          hnot_tip_of_lt .horRight _ ht_pos ht_lt⟩
    exact (hjL.trans hjH).trans hjR
  have hcor_bridge : ∀ c, JoinedIn (BAllBdySet S \ Tips) (φ (.corner c false) (1 / 4)) (φ (.corner c true) (1 / 4)) := by
    intro c
    have hcor_mem : corB c ∈ CornerB S :=
      ⟨sliceIntToSlice S (q_c c), by change S.sliceMarking.map (q_c c) ∈ axisCorners S; rw [hq_c c]; exact hF_eq ▸ c.2, inclIntToAll_qInt S (q_c c)⟩
    have hcor_bdy : corB c ∈ BAllBdySet S := fun hreg => by
      rcases hreg with ⟨x, hx, hxe⟩
      have hxq : x = qInt S (q_c c) := (inclIntToAll_isOpenEmbedding S).injective hxe
      rw [hxq] at hx
      have hq_reg : q_c c ∈ sliceIntReg S := by
        have h := qInt_preimage_BRegSet S; exact (Set.ext_iff.mp h (q_c c)).mp hx
      have hcor : c.1 ∈ axisCorners S := hF_eq ▸ Finset.mem_coe.mpr c.2
      have h0 : S.Φ₁ (S.sliceMarking.map (q_c c)) = 0 := hq_c c ▸ hcor.2.1
      have hc := hq_reg.2 ![1, 0] (by simp [h0])
      have h1 := congrFun hc 0; norm_num at h1
    have hjL : JoinedIn (BAllBdySet S \ Tips) (φ (.corner c false) (1 / 4)) (corB c) := by
      have hw : Continuous (fun u : unitInterval => (![0, 0, ((1 - (u : ℝ)) * (1 / 4)) * δ_c c, 0] : Coord4)) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).mul continuous_const
        · exact continuous_const
      have hcont : Continuous (fun u : unitInterval => φ_corL c ((1 - (u : ℝ)) * (1 / 4))) :=
        ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).comp
          ((C_c c).sliceMap_smooth.continuousOn.comp_continuous hw fun u => by
            show ∑ i : Fin 4, (![0, 0, ((1 - (u : ℝ)) * (1 / 4)) * δ_c c, 0] : Coord4) i ^ 2 < (C_c c).r_euc ^ 2
            simp [Fin.sum_univ_four]
            have hnn : 0 ≤ ((1 - (u : ℝ)) * (1 / 4)) * δ_c c :=
              mul_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) (by norm_num)) (hδc_pos c).le
            have hlin : ((1 - (u : ℝ)) * (1 / 4)) * δ_c c < (C_c c).r_euc := by
              have hlt : ((1 - (u : ℝ)) * (1 / 4)) * δ_c c < δ_c c := by nlinarith [u.2.1, u.2.2, hδc_pos c]
              linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
            nlinarith [hnn, hlin])
      refine ⟨{
        toFun := fun u => φ_corL c ((1 - (u : ℝ)) * (1 / 4))
        continuous_toFun := hcont
        source' := by dsimp only [φ]; rw [sb.hφ_corL c]; dsimp only [φ_corL, δ_c]; simp
        target' := by
          change inclIntToAll S (qInt S ((C_c c).sliceMap ![0, 0, (1 - (1 : ℝ)) * (1 / 4) * δ_c c, 0])) =
            inclIntToAll S (qInt S (q_c c))
          have hz : (![0, 0, (1 - (1 : ℝ)) * (1 / 4) * δ_c c, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp
          rw [hz, (C_c c).sliceMap_zero] }, fun u => ?_⟩
      change φ_corL c ((1 - (u : ℝ)) * (1 / 4)) ∈ BAllBdySet S \ Tips
      by_cases hu1 : (u : ℝ) = 1
      · have hz : (![0, 0, (1 - (u : ℝ)) * (1 / 4) * δ_c c, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp [hu1]
        have heq : φ_corL c ((1 - (u : ℝ)) * (1 / 4)) = corB c := by
          dsimp only [φ_corL, corB]; rw [hz, (C_c c).sliceMap_zero]
        rw [heq]; exact ⟨hcor_bdy, hCor_not_tip _ hcor_mem⟩
      · have ht_pos : 0 < (1 - (u : ℝ)) * (1 / 4) := by have := lt_of_le_of_ne u.2.2 hu1; linarith
        have ht_lt : (1 - (u : ℝ)) * (1 / 4) < 1 / 2 := by linarith [u.2.1]
        have hEq : φ_corL c ((1 - (u : ℝ)) * (1 / 4)) = φ (.corner c false) ((1 - (u : ℝ)) * (1 / 4)) := by
          dsimp only [φ]; rw [sb.hφ_corL c]
        rw [hEq]
        exact ⟨OpenAxisB_subset_BAllBdySet S (hφ_mem_dir (.corner c false) _ ⟨ht_pos, lt_trans ht_lt (by norm_num)⟩).1,
          hnot_tip_of_lt (.corner c false) _ ht_pos ht_lt⟩
    have hjR : JoinedIn (BAllBdySet S \ Tips) (corB c) (φ (.corner c true) (1 / 4)) := by
      have hw : Continuous (fun u : unitInterval => (![((u : ℝ) * (1 / 4)) * δ_c c, 0, 0, 0] : Coord4)) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact (continuous_subtype_val.mul continuous_const).mul continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
      have hcont : Continuous (fun u : unitInterval => φ_corR c ((u : ℝ) * (1 / 4))) :=
        ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).comp
          ((C_c c).sliceMap_smooth.continuousOn.comp_continuous hw fun u => by
            show ∑ i : Fin 4, (![((u : ℝ) * (1 / 4)) * δ_c c, 0, 0, 0] : Coord4) i ^ 2 < (C_c c).r_euc ^ 2
            simp [Fin.sum_univ_four]
            have hnn : 0 ≤ ((u : ℝ) * (1 / 4)) * δ_c c :=
              mul_nonneg (mul_nonneg u.2.1 (by norm_num)) (hδc_pos c).le
            have hlin : ((u : ℝ) * (1 / 4)) * δ_c c < (C_c c).r_euc := by
              have hlt : ((u : ℝ) * (1 / 4)) * δ_c c < δ_c c := by nlinarith [u.2.1, u.2.2, hδc_pos c]
              linarith [hδc_lt c, (C_c c).two_δ_le, (C_c c).δ_pos]
            nlinarith [hnn, hlin])
      refine ⟨{
        toFun := fun u => φ_corR c ((u : ℝ) * (1 / 4))
        continuous_toFun := hcont
        source' := by
          change inclIntToAll S (qInt S ((C_c c).sliceMap ![(0 : ℝ) * (1 / 4) * δ_c c, 0, 0, 0])) =
            inclIntToAll S (qInt S (q_c c))
          have hz : (![(0 : ℝ) * (1 / 4) * δ_c c, 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp
          rw [hz, (C_c c).sliceMap_zero]
        target' := by dsimp only [φ]; rw [sb.hφ_corR c]; dsimp only [φ_corR, δ_c]; simp }, fun u => ?_⟩
      change φ_corR c ((u : ℝ) * (1 / 4)) ∈ BAllBdySet S \ Tips
      by_cases hu0 : (u : ℝ) = 0
      · have hz : (![(u : ℝ) * (1 / 4) * δ_c c, 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> simp [hu0]
        have heq : φ_corR c ((u : ℝ) * (1 / 4)) = corB c := by
          dsimp only [φ_corR, corB]; rw [hz, (C_c c).sliceMap_zero]
        rw [heq]; exact ⟨hcor_bdy, hCor_not_tip _ hcor_mem⟩
      · have ht_pos : 0 < (u : ℝ) * (1 / 4) := by have := lt_of_le_of_ne u.2.1 (Ne.symm hu0); linarith
        have ht_lt : (u : ℝ) * (1 / 4) < 1 / 2 := by linarith [u.2.2]
        have hEq : φ_corR c ((u : ℝ) * (1 / 4)) = φ (.corner c true) ((u : ℝ) * (1 / 4)) := by
          dsimp only [φ]; rw [sb.hφ_corR c]
        rw [hEq]
        exact ⟨OpenAxisB_subset_BAllBdySet S (hφ_mem_dir (.corner c true) _ ⟨ht_pos, lt_trans ht_lt (by norm_num)⟩).1,
          hnot_tip_of_lt (.corner c true) _ ht_pos ht_lt⟩
    exact hjL.trans hjR
  intro s hne1 hne2
  cases s with
  | horLeft => exact hhor_bridge
  | horRight => exact hhor_bridge.symm
  | end01 => exact absurd rfl hne1
  | end10 => exact absurd rfl hne2
  | corner c b => cases b; exact hcor_bridge c; exact (hcor_bridge c).symm

/-- Construct a concrete `StubSystem` from `F_cor`, `hm_raw`, and raw corner charts at each
axis-axis corner. -/
private theorem exists_stubSystem (S : SmoothVacuumBlackHoleExterior)
    (F_cor : Finset S.M) (hF_eq : (F_cor : Set S.M) = axisCorners S)
    {vL_raw vR_raw : ℤ × ℤ} (hvL : PrimitiveLatticeVec vL_raw) (hvR : PrimitiveLatticeVec vR_raw)
    (hm : HorizonMeridianData S vL_raw vR_raw)
    (q_c : {p : S.M // p ∈ F_cor} → S.SliceInt)
    (hq_c : ∀ c : {p : S.M // p ∈ F_cor}, S.sliceMarking.map (q_c c) = c.1)
    (vL_c vR_c : {p : S.M // p ∈ F_cor} → ℤ × ℤ)
    (C_c : ∀ c : {p : S.M // p ∈ F_cor}, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c)) :
    ∃ st : StubSystem S F_cor,
      st.dir .horLeft = vL_raw ∧
      st.dir .horRight = vR_raw ∧
      st.dir .end01 = (0, 1) ∧
      st.dir .end10 = (1, 0) ∧
      (∀ c, st.dir (.corner c false) = vL_c c) ∧
      (∀ c, st.dir (.corner c true) = vR_c c) := by
  obtain ⟨sb⟩ := exists_stubBase S F_cor hF_eq hvL hvR hm q_c hq_c vL_c vR_c C_c
  exact ⟨{
    dir := sb.dir
    dir_prim := sb.hdir_prim
    φ := sb.φ
    φ_cont := sb.hφ_cont
    φ_inj := sb.hφ_inj
    φ_mem := fun s t ht => (sb.hφ_mem_dir s t ht).1
    φ_dir := fun s t ht => (sb.hφ_mem_dir s t ht).2
    rays_disjoint := sb.hrays_disj
    openInner_open := stubBase_openInner_open sb
    inner_closed := stubBase_inner_closed hF_eq hq_c sb
    core_compact := stubBase_core_compact hF_eq hq_c sb
    flip_join := stubBase_flip_join hF_eq hq_c sb },
    sb.hdirHL, sb.hdirHR, sb.hdirE01, sb.hdirE10, sb.hdirCL, sb.hdirCR⟩

/-! ## Section 6: Sign Propagation and Complete `RodChainData S` -/

/-- Backward sign-propagation along a finite chain of `n` circularized corner charts:
fixes the outer rod vector to `v_outer` and aligns adjacent charts on the nose by applying
`AxisCornerBochnerChart.negRight` at each step. -/
private theorem align_rod_chain {S : SmoothVacuumBlackHoleExterior} :
    ∀ (n : ℕ) (v_start v_outer : ℤ × ℤ) (_ : PrimitiveLatticeVec v_start) (_ : PrimitiveLatticeVec v_outer)
      (cor : Fin n → S.M) (wL wR : Fin n → ℤ × ℤ)
      (_ : ∀ i : Fin n, AxisCornerBochnerChart S (cor i) (wL i) (wR i))
      (_ : ∀ i : Fin n, ∀ h : i.1 + 1 < n,
        wR i = wL ⟨i.1 + 1, h⟩ ∨ wR i = (-(wL ⟨i.1 + 1, h⟩).1, -(wL ⟨i.1 + 1, h⟩).2))
      (_ : n = 0 → v_start = v_outer ∨ v_start = (-v_outer.1, -v_outer.2))
      (_ : ∀ h : 0 < n, wR ⟨n - 1, by omega⟩ = v_outer ∨ wR ⟨n - 1, by omega⟩ = (-v_outer.1, -v_outer.2))
      (_ : ∀ h : 0 < n, v_start = wL ⟨0, h⟩ ∨ v_start = (-(wL ⟨0, h⟩).1, -(wL ⟨0, h⟩).2)),
    ∃ (rod : Fin (n + 1) → ℤ × ℤ),
      (∀ i, PrimitiveLatticeVec (rod i)) ∧
      rod (Fin.last n) = v_outer ∧
      (rod 0 = v_start ∨ rod 0 = (-v_start.1, -v_start.2)) ∧
      Nonempty (∀ i : Fin n, AxisCornerBochnerChart S (cor i) (rod i.castSucc) (rod i.succ)) := by
  intro n
  induction n with
  | zero =>
    intro v_start v_outer _ hv_outer _ _ _ _ _ h0 _ _
    refine ⟨fun _ => v_outer, fun _ => hv_outer, rfl, ?_, ⟨fun i => Fin.elim0 i⟩⟩
    rcases h0 rfl with h | h
    · exact Or.inl h.symm
    · right; rcases v_start with ⟨a, b⟩; rcases v_outer with ⟨c, d⟩
      simp only [Prod.mk.injEq] at h ⊢; omega
  | succ m ih =>
    intro v_start v_outer hv_start hv_outer cor wL wR ch hstep _ hlast hfirst
    let C_last_raw := ch (Fin.last m)
    have hlast_pm : wR (Fin.last m) = v_outer ∨ wR (Fin.last m) = (-v_outer.1, -v_outer.2) :=
      hlast (Nat.succ_pos m)
    have hC_last : Nonempty (AxisCornerBochnerChart S (cor (Fin.last m)) (wL (Fin.last m)) v_outer) := by
      rcases hlast_pm with h | h
      · exact ⟨h ▸ C_last_raw⟩
      · refine ⟨?_⟩
        have hneg : (-(wR (Fin.last m)).1, -(wR (Fin.last m)).2) = v_outer := by
          rcases v_outer with ⟨a, b⟩; rw [h]; simp
        exact hneg ▸ AxisCornerBochnerChart.negRight C_last_raw
    rcases hC_last with ⟨C_last⟩
    -- Recurse on the first `m` corners with outer target `wL (Fin.last m)`!
    have hm0 : m = 0 → v_start = wL (Fin.last m) ∨ v_start = (-(wL (Fin.last m)).1, -(wL (Fin.last m)).2) := by
      intro hm; subst hm; exact hfirst (Nat.succ_pos 0)
    have hmlast : ∀ h : 0 < m, wR (⟨m - 1, by omega⟩ : Fin m).castSucc = wL (Fin.last m) ∨
        wR (⟨m - 1, by omega⟩ : Fin m).castSucc = (-(wL (Fin.last m)).1, -(wL (Fin.last m)).2) := fun h => by
      have hs := hstep ⟨m - 1, by omega⟩ (by dsimp; omega)
      have heq : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rwa [heq] at hs
    have hmfirst : ∀ h : 0 < m, v_start = wL (⟨0, h⟩ : Fin m).castSucc ∨
        v_start = (-(wL (⟨0, h⟩ : Fin m).castSucc).1, -(wL (⟨0, h⟩ : Fin m).castSucc).2) := fun _ =>
      hfirst (Nat.succ_pos m)
    obtain ⟨rod_prev, hprim_prev, hlast_prev, hfirst_prev, ⟨ch_prev⟩⟩ :=
      ih v_start (wL (Fin.last m)) hv_start C_last.vL_prim
        (fun i => cor i.castSucc) (fun i => wL i.castSucc) (fun i => wR i.castSucc)
        (fun i => ch i.castSucc)
        (fun i hi => hstep i.castSucc (by dsimp [Fin.castSucc]; omega)) hm0 hmlast hmfirst
    let rod : Fin (m + 2) → ℤ × ℤ := Fin.lastCases v_outer rod_prev
    have hrod_cast : ∀ i : Fin (m + 1), rod i.castSucc = rod_prev i := fun i => by simp [rod]
    have hrod_last : rod (Fin.last (m + 1)) = v_outer := by simp [rod]
    have hrod_0 : rod 0 = rod_prev 0 := by
      have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0]; exact hrod_cast 0
    refine ⟨rod, fun i => Fin.lastCases (motive := fun i => PrimitiveLatticeVec (rod i))
        (hrod_last ▸ hv_outer) (fun j => hrod_cast j ▸ hprim_prev j) i,
      hrod_last, by rwa [hrod_0], ⟨fun i => ?_⟩⟩
    refine Fin.lastCases (motive := fun i => AxisCornerBochnerChart S (cor i) (rod i.castSucc) (rod i.succ))
      ?_ (fun j => ?_) i
    · have hc1 : rod (Fin.last m).castSucc = wL (Fin.last m) := (hrod_cast (Fin.last m)).trans hlast_prev
      have hc2 : rod (Fin.last m).succ = v_outer := hrod_last
      exact hc1 ▸ hc2 ▸ C_last
    · have hc1 : rod j.castSucc.castSucc = rod_prev j.castSucc := hrod_cast j.castSucc
      have hc2 : rod j.castSucc.succ = rod_prev j.succ := by
        have h : j.castSucc.succ = j.succ.castSucc := rfl
        rw [h]; exact hrod_cast j.succ
      exact hc1 ▸ hc2 ▸ ch_prev j

/-- Complete horizon, rod-chain, axis-corner, and open-axis package feeding `OrbitManifoldData S`. -/
structure RodChainData (S : SmoothVacuumBlackHoleExterior) where
  vL_hor : ℤ × ℤ
  vR_hor : ℤ × ℤ
  vL_hor_prim : PrimitiveLatticeVec vL_hor
  vR_hor_prim : PrimitiveLatticeVec vR_hor
  horizonHomeoRaw : S.H ≃ₜ TorusGluedSpace vL_hor vR_hor
  horizonHomeoRaw_equiv : ∀ (θ₁ θ₂ : ℝ) (q : S.H),
    S.horizonEmb (horizonHomeoRaw.symm
      (torusGluedAct vL_hor vR_hor θ₁ θ₂ (horizonHomeoRaw q))) =
    S.axialFlow θ₁ θ₂ (S.horizonEmb q)
  horizonMeridian : HorizonMeridianData S vL_hor vR_hor
  nLeft : ℕ
  nRight : ℕ
  rodLeft : Fin (nLeft + 1) → ℤ × ℤ
  rodRight : Fin (nRight + 1) → ℤ × ℤ
  rodLeft_zero : rodLeft 0 = vL_hor
  rodRight_zero : rodRight 0 = vR_hor
  rodLeft_outer : rodLeft (Fin.last nLeft) = (0, 1)
  rodRight_outer : rodRight (Fin.last nRight) = (1, 0)
  rodLeft_prim : ∀ i, PrimitiveLatticeVec (rodLeft i)
  rodRight_prim : ∀ j, PrimitiveLatticeVec (rodRight j)
  rodLeft_unimod : ∀ i : Fin nLeft, VacuumLens.index (rodLeft i.castSucc) (rodLeft i.succ) = 1
  rodRight_unimod : ∀ j : Fin nRight, VacuumLens.index (rodRight j.castSucc) (rodRight j.succ) = 1
  cornerLeft : Fin nLeft → S.M
  cornerRight : Fin nRight → S.M
  cornerLeft_mem : ∀ i, cornerLeft i ∈ axisCorners S
  cornerRight_mem : ∀ j, cornerRight j ∈ axisCorners S
  cornerLeft_inj : Function.Injective cornerLeft
  cornerRight_inj : Function.Injective cornerRight
  corners_disjoint : ∀ i j, cornerLeft i ≠ cornerRight j
  corners_cover : ∀ p ∈ axisCorners S,
    (∃ i : Fin nLeft, cornerLeft i = p) ∨ (∃ j : Fin nRight, cornerRight j = p)
  cornerLeftChart : ∀ i : Fin nLeft,
    AxisCornerBochnerChart S (cornerLeft i) (rodLeft i.castSucc) (rodLeft i.succ)
  cornerRightChart : ∀ j : Fin nRight,
    AxisCornerBochnerChart S (cornerRight j) (rodRight j.castSucc) (rodRight j.succ)
  openAxisCharts : ∀ p ∈ S.slice ∩ S.exterior, p ∉ regularExterior S → p ∉ axisCorners S →
    ∃ v : ℤ × ℤ, Nonempty (OpenAxisBochnerChart S p v)

/-- Unconditional existence of `RodChainData S` for every `S : SmoothVacuumBlackHoleExterior`. -/
theorem rodChainData_exists (S : SmoothVacuumBlackHoleExterior) : Nonempty (RodChainData S) := by
  classical
  -- Step 1: Raw horizon meridian & raw corner charts at the finite set `F_cor` of axis corners
  obtain ⟨vL_raw, vR_raw, hvL_raw, hvR_raw, ⟨hm_raw⟩⟩ := exists_horizonMeridianRaw S
  let F_cor : Finset S.M := (axisCorners_finite S).toFinset
  have hF_eq : (F_cor : Set S.M) = axisCorners S := (axisCorners_finite S).coe_toFinset
  have hex_qc : ∀ c : {p : S.M // p ∈ F_cor}, ∃ q : S.SliceInt, S.sliceMarking.map q = c.1 := fun c => by
    have hc : c.1 ∈ axisCorners S := hF_eq ▸ c.2
    have hmem : c.1 ∈ Set.range S.sliceMarking.map := by
      rw [S.sliceMarking_range]; exact axisCorners_subset_exterior S hc
    exact hmem
  choose q_c hq_c using hex_qc
  have hex_Cc : ∀ c : {p : S.M // p ∈ F_cor},
      ∃ vL vR : ℤ × ℤ, Nonempty (RawAxisCornerChart S (q_c c) vL vR) := fun c =>
    rawAxisCornerChart_exists S (by rw [hq_c c]; exact hF_eq ▸ c.2)
  choose vL_c vR_c hCc_ne using hex_Cc
  let C_c : ∀ c, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c) := fun c => Classical.choice (hCc_ne c)
  -- Step 2: Build `StubSystem` and linearize all stubs via `dihedral_single_chain`
  obtain ⟨st, hdirHL, hdirHR, hdirE01, hdirE10, hdirCL, hdirCR⟩ :=
    exists_stubSystem S F_cor hF_eq hvL_raw hvR_raw hm_raw q_c hq_c vL_c vR_c C_c
  obtain ⟨L, hL1, e, he0, heL, hep, hef⟩ :=
    dihedral_single_chain st.partner stubFlip (.end01 : StubIdx F_cor) (.end10 : StubIdx F_cor)
      (by intro h; cases h) st.partner_invol st.partner_ne stubFlip_invol stubFlip_eq_self_iff
      (fun k hk seq hinj hno hp hf => st.no_alternating_cycle hk seq hinj hno hp hf)
  -- Locate the unique index `k_H < L - 1` where the flip-edge `{e (2L - 1 - k), e (k + 1)}` is `{horLeft, horRight}`!
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1' : L = 1 := by omega
    have hcard : Fintype.card (StubIdx F_cor) = 2 * L := by
      rw [← Fintype.card_fin (2 * L)]; exact (Fintype.card_congr e).symm
    have hge4 : 4 ≤ Fintype.card (StubIdx F_cor) := by
      let f4 : Fin 4 → StubIdx F_cor := ![.horLeft, .horRight, .end01, .end10]
      have hinj4 : Function.Injective f4 := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [f4] at hij ⊢
      simpa using Fintype.card_le_of_injective f4 hinj4
    omega
  -- Every flip-edge `k : Fin (L - 1)` pairs `e (2L - 1 - k)` (coming from `e 0 = end01`) with `e (k + 1)` (going to `e L = end10`)!
  let idxH := e.symm .horLeft
  have hidxH_ne0 : idxH.1 ≠ 0 := fun h0 => by
    have : e idxH = e ⟨0, by omega⟩ := congrArg e (Fin.ext h0)
    rw [e.apply_symm_apply, he0] at this; cases this
  have hidxH_neL : idxH.1 ≠ L := fun hL' => by
    have : e idxH = e ⟨L, by omega⟩ := congrArg e (Fin.ext hL')
    rw [e.apply_symm_apply, heL] at this; cases this
  -- Normalize `k_H : Fin (L - 1)` and `horReversed : Bool` so that:
  -- `{e (2L - 1 - k_H), e (k_H + 1)} = {horLeft, horRight}`!
  let k_H : ℕ := if idxH.1 < L then idxH.1 - 1 else 2 * L - 1 - idxH.1
  have hkH_lt : k_H < L - 1 := by
    dsimp only [k_H]; split_ifs <;> omega
  let horLeft_on_end01 : Bool := decide (e ⟨2 * L - 1 - k_H, by omega⟩ = .horLeft)
  have hhor_edge :
      (horLeft_on_end01 = true ∧ e ⟨2 * L - 1 - k_H, by omega⟩ = .horLeft ∧ e ⟨k_H + 1, by omega⟩ = .horRight) ∨
      (horLeft_on_end01 = false ∧ e ⟨2 * L - 1 - k_H, by omega⟩ = .horRight ∧ e ⟨k_H + 1, by omega⟩ = .horLeft) := by
    have hfH := hef ⟨k_H, hkH_lt⟩
    by_cases hlt : idxH.1 < L
    · have hk1 : k_H + 1 = idxH.1 := by simp only [k_H, hlt, ↓reduceIte]; omega
      have hR : e ⟨k_H + 1, by omega⟩ = .horLeft := by
        have : (⟨k_H + 1, by omega⟩ : Fin (2 * L)) = idxH := Fin.ext hk1
        rw [this, e.apply_symm_apply]
      have hL_eq : e ⟨2 * L - 1 - k_H, by omega⟩ = .horRight := by
        have h := congrArg stubFlip hfH
        rw [stubFlip_invol, hR] at h; exact h
      right
      refine ⟨by dsimp only [horLeft_on_end01]; rw [hL_eq]; simp, hL_eq, hR⟩
    · have hk2 : 2 * L - 1 - k_H = idxH.1 := by simp only [k_H, hlt, ↓reduceIte]; omega
      have hL_eq : e ⟨2 * L - 1 - k_H, by omega⟩ = .horLeft := by
        have : (⟨2 * L - 1 - k_H, by omega⟩ : Fin (2 * L)) = idxH := Fin.ext hk2
        rw [this, e.apply_symm_apply]
      have hR : e ⟨k_H + 1, by omega⟩ = .horRight := by
        rw [← hfH, hL_eq]; rfl
      left
      refine ⟨by dsimp only [horLeft_on_end01]; rw [hL_eq]; simp, hL_eq, hR⟩
  -- Every index `k : Fin (L - 1)` with `k ≠ k_H` gives a corner `(c, b_in)` where `e (k + 1) = corner c b_in`!
  have hcor_at : ∀ k : ℕ, (hk : k < L - 1) → k ≠ k_H →
      ∃ (c : {p : S.M // p ∈ F_cor}) (b_out : Bool),
        e ⟨2 * L - 1 - k, by omega⟩ = .corner c b_out ∧
        e ⟨k + 1, by omega⟩ = .corner c (!b_out) := by
    intro k hk hne
    have hnot_e01 : e ⟨2 * L - 1 - k, by omega⟩ ≠ .end01 := fun h => by
      have := e.injective (h.trans he0.symm); simp only [Fin.mk.injEq] at this; omega
    have hnot_e10 : e ⟨2 * L - 1 - k, by omega⟩ ≠ .end10 := fun h => by
      have := e.injective (h.trans heL.symm); simp only [Fin.mk.injEq] at this; omega
    have hnot_hL : e ⟨2 * L - 1 - k, by omega⟩ ≠ .horLeft := fun h => by
      rcases hhor_edge with ⟨_, h1, _⟩ | ⟨_, _, h2⟩
      · have := e.injective (h.trans h1.symm); simp only [Fin.mk.injEq] at this; omega
      · have := e.injective (h.trans h2.symm); simp only [Fin.mk.injEq] at this; omega
    have hnot_hR : e ⟨2 * L - 1 - k, by omega⟩ ≠ .horRight := fun h => by
      rcases hhor_edge with ⟨_, _, h2⟩ | ⟨_, h1, _⟩
      · have := e.injective (h.trans h2.symm); simp only [Fin.mk.injEq] at this; omega
      · have := e.injective (h.trans h1.symm); simp only [Fin.mk.injEq] at this; omega
    cases hval : e ⟨2 * L - 1 - k, by omega⟩ with
    | horLeft => exact absurd hval hnot_hL
    | horRight => exact absurd hval hnot_hR
    | end01 => exact absurd hval hnot_e01
    | end10 => exact absurd hval hnot_e10
    | corner c b_out =>
      refine ⟨c, b_out, rfl, ?_⟩
      rw [← hef ⟨k, hk⟩, hval]; rfl
  -- Step 3: Left chain (`nLeft = k_H`, walking from `k_H - 1` down to `0` toward `end01`)
  -- and Right chain (`nRight = L - 2 - k_H`, walking from `k_H + 1` up to `L - 2` toward `end10`)!
  let nLeft : ℕ := k_H
  let nRight : ℕ := L - 2 - k_H
  have hnL_eq : nLeft = k_H := rfl
  have hnR_eq : nRight = L - 2 - k_H := rfl
  -- For `i : Fin nLeft`, let `kL i := nLeft - 1 - i.1` (so `i = 0` is nearest horizon `k_H - 1`, `i = nLeft - 1` is nearest `end01` at `k = 0`!).
  -- Entering from horizon side is `e (kL i + 1)` (`!b_out`); exiting toward `end01` is `e (2L - 1 - kL i)` (`b_out`)!
  have hL_ex : ∀ i : Fin nLeft, ∃ (c : {p : S.M // p ∈ F_cor}) (b_out : Bool),
      e ⟨2 * L - 1 - (nLeft - 1 - i.1), by omega⟩ = .corner c b_out ∧
      e ⟨(nLeft - 1 - i.1) + 1, by omega⟩ = .corner c (!b_out) := fun i =>
    hcor_at (nLeft - 1 - i.1) (by omega) (by omega)
  choose cL bL_out hcL_out hcL_in using hL_ex
  -- For `j : Fin nRight`, let `kR j := k_H + 1 + j.1` (so `j = 0` is nearest horizon `k_H + 1`, `j = nRight - 1` is nearest `end10` at `k = L - 2`!).
  -- Entering from horizon side is `e (2L - 1 - kR j)` (`b_out`); exiting toward `end10` is `e (kR j + 1)` (`!b_out`)!
  have hR_ex : ∀ j : Fin nRight, ∃ (c : {p : S.M // p ∈ F_cor}) (b_in : Bool),
      e ⟨2 * L - 1 - (k_H + 1 + j.1), by omega⟩ = .corner c b_in ∧
      e ⟨(k_H + 1 + j.1) + 1, by omega⟩ = .corner c (!b_in) := fun j =>
    hcor_at (k_H + 1 + j.1) (by omega) (by omega)
  choose cR bR_in hcR_in hcR_out using hR_ex
  -- Orient circularized Bochner charts at each corner so `vL` = horizon-facing stub, `vR` = end-facing stub!
  let orientCornerChart : ∀ (c : {p : S.M // p ∈ F_cor}) (b_hor : Bool),
      AxisCornerBochnerChart S c.1 (st.dir (.corner c b_hor)) (st.dir (.corner c (!b_hor))) := fun c b_hor => by
    have hbase : AxisCornerBochnerChart S c.1 (vL_c c) (vR_c c) :=
      hq_c c ▸ (C_c c).toAxisCornerBochnerChart
    cases b_hor
    · exact hdirCL c ▸ hdirCR c ▸ hbase
    · exact hdirCR c ▸ hdirCL c ▸ AxisCornerBochnerChart.swap hbase
  -- Align left chain (from `vL_start := st.dir (e (2L - 1 - k_H))` to `(0, 1)`)!
  let vL_start : ℤ × ℤ := st.dir (e ⟨2 * L - 1 - k_H, by omega⟩)
  let vR_start : ℤ × ℤ := st.dir (e ⟨k_H + 1, by omega⟩)
  have hpartner_idx : ∀ m : ℕ, (hm : m < L) →
      st.dir (e ⟨m, by omega⟩) = st.dir (e ⟨2 * L - 1 - m, by omega⟩) ∨
      st.dir (e ⟨m, by omega⟩) = (-(st.dir (e ⟨2 * L - 1 - m, by omega⟩)).1, -(st.dir (e ⟨2 * L - 1 - m, by omega⟩)).2) := by
    intro m hm
    have h := st.partner_dir_eq_pm (e ⟨m, by omega⟩)
    rwa [hep ⟨m, by omega⟩] at h
  have hsym_pm : ∀ u v : ℤ × ℤ, (u = v ∨ u = (-v.1, -v.2)) → (v = u ∨ v = (-u.1, -u.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ (h | h)
    · exact Or.inl h.symm
    · right; simp only [Prod.mk.injEq] at h ⊢; omega
  obtain ⟨rodLeft, hrodL_prim, hrodL_outer, hrodL_first_pm, ⟨chLeft⟩⟩ :=
    align_rod_chain nLeft vL_start (0, 1) (st.dir_prim _) (by show Int.gcd 0 1 = 1; norm_num)
      (fun i => (cL i).1)
      (fun i => st.dir (.corner (cL i) (!bL_out i)))
      (fun i => st.dir (.corner (cL i) (bL_out i)))
      (fun i => by
        let ch := orientCornerChart (cL i) (!bL_out i)
        rw [Bool.not_not] at ch
        exact ch)
      (fun i hi => by
        rw [← hcL_out i, ← hcL_in ⟨i.1 + 1, hi⟩]
        have hm_eq : (nLeft - 1 - (i.1 + 1)) + 1 = nLeft - 1 - i.1 := by omega
        have hidx : (⟨(nLeft - 1 - (i.1 + 1)) + 1, by omega⟩ : Fin (2 * L)) = ⟨nLeft - 1 - i.1, by omega⟩ :=
          Fin.ext hm_eq
        rw [hidx]
        exact hsym_pm _ _ (hpartner_idx (nLeft - 1 - i.1) (by omega)))
      (fun h0 => by
        dsimp only [vL_start]
        have hidx : (⟨2 * L - 1 - k_H, by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - 0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        have hp0 := hsym_pm _ _ (hpartner_idx 0 (by omega))
        rw [he0, hdirE01] at hp0
        exact hp0)
      (fun hpos => by
        rw [← hcL_out ⟨nLeft - 1, by omega⟩]
        have hidx : (⟨2 * L - 1 - (nLeft - 1 - (nLeft - 1)), by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - 0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        have hp0 := hsym_pm _ _ (hpartner_idx 0 (by omega))
        rw [he0, hdirE01] at hp0
        exact hp0)
      (fun hpos => by
        dsimp only [vL_start]; rw [← hcL_in ⟨0, hpos⟩]
        have hidx : (⟨(nLeft - 1 - 0) + 1, by omega⟩ : Fin (2 * L)) = ⟨k_H, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact hsym_pm _ _ (hpartner_idx k_H (by omega)))
  -- Align right chain (from `vR_start := st.dir (e (k_H + 1))` to `(1, 0)`)!
  obtain ⟨rodRight, hrodR_prim, hrodR_outer, hrodR_first_pm, ⟨chRight⟩⟩ :=
    align_rod_chain nRight vR_start (1, 0) (st.dir_prim _) (by show Int.gcd 1 0 = 1; norm_num)
      (fun j => (cR j).1)
      (fun j => st.dir (.corner (cR j) (bR_in j)))
      (fun j => st.dir (.corner (cR j) (!bR_in j)))
      (fun j => orientCornerChart (cR j) (bR_in j))
      (fun j hj => by
        rw [← hcR_out j, ← hcR_in ⟨j.1 + 1, hj⟩]
        have hidx : (⟨2 * L - 1 - (k_H + 1 + (j.1 + 1)), by omega⟩ : Fin (2 * L)) =
            ⟨2 * L - 1 - ((k_H + 1 + j.1) + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact hpartner_idx ((k_H + 1 + j.1) + 1) (by omega))
      (fun h0 => by
        dsimp only [vR_start]
        have hidx : (⟨k_H + 1, by omega⟩ : Fin (2 * L)) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hLidx : (⟨L, by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - (L - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        have hpL := hpartner_idx (L - 1) (by omega)
        rw [← hLidx, heL, hdirE10] at hpL
        exact hpL)
      (fun hpos => by
        rw [← hcR_out ⟨nRight - 1, by omega⟩]
        have h1 : (k_H + 1 + (nRight - 1)) + 1 = L - 1 := by omega
        have hidx1 : (⟨(k_H + 1 + (nRight - 1)) + 1, by omega⟩ : Fin (2 * L)) = ⟨L - 1, by omega⟩ := Fin.ext h1
        have hLidx : (⟨L, by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - (L - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx1]
        have hpL := hpartner_idx (L - 1) (by omega)
        rw [← hLidx, heL, hdirE10] at hpL
        exact hpL)
      (fun hpos => by
        dsimp only [vR_start]; rw [← hcR_in ⟨0, hpos⟩]
        have hidx : (⟨2 * L - 1 - (k_H + 1 + 0), by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - (k_H + 1), by omega⟩ :=
          Fin.ext (by simp)
        rw [hidx]
        exact hpartner_idx (k_H + 1) (by omega))
  -- Step 4: Orient the horizon meridian so `vL_hor = rodLeft 0` and `vR_hor = rodRight 0`!
  have hhm_aligned : Nonempty (HorizonMeridianData S (rodLeft 0) (rodRight 0)) := by
    have hhm_dir : Nonempty (HorizonMeridianData S vL_start vR_start) := by
      rcases hhor_edge with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · have hv1 : vL_start = vL_raw := by dsimp only [vL_start]; rw [h1, hdirHL]
        have hv2 : vR_start = vR_raw := by dsimp only [vR_start]; rw [h2, hdirHR]
        exact ⟨hv1 ▸ hv2 ▸ hm_raw⟩
      · have hv1 : vL_start = vR_raw := by dsimp only [vL_start]; rw [h1, hdirHR]
        have hv2 : vR_start = vL_raw := by dsimp only [vR_start]; rw [h2, hdirHL]
        exact ⟨hv1 ▸ hv2 ▸ HorizonMeridianData.reverse hm_raw⟩
    rcases hhm_dir with ⟨hm1⟩
    have hhm2 : Nonempty (HorizonMeridianData S (rodLeft 0) vR_start) := by
      rcases hrodL_first_pm with h | h
      · exact ⟨h ▸ hm1⟩
      · exact ⟨h ▸ HorizonMeridianData.negLeft hm1⟩
    rcases hhm2 with ⟨hm2⟩
    rcases hrodR_first_pm with h | h
    · exact ⟨h ▸ hm2⟩
    · exact ⟨h ▸ HorizonMeridianData.negRight hm2⟩
  rcases hhm_aligned with ⟨hm_final⟩
  obtain ⟨e_hor, he_hor_eq⟩ := horizonHomeo_of_meridian (hrodL_prim 0) (hrodR_prim 0) hm_final
  -- Step 5: Verify injectivity, disjointness, and coverage of `cornerLeft` & `cornerRight`!
  have hc_unique : ∀ (k₁ k₂ : ℕ) (hk1 : k₁ < L - 1) (hk2 : k₂ < L - 1) (c : {p : S.M // p ∈ F_cor}) (b₁ b₂ : Bool),
      e ⟨2 * L - 1 - k₁, by omega⟩ = .corner c b₁ →
      e ⟨k₁ + 1, by omega⟩ = .corner c (!b₁) →
      e ⟨2 * L - 1 - k₂, by omega⟩ = .corner c b₂ →
      e ⟨k₂ + 1, by omega⟩ = .corner c (!b₂) → k₁ = k₂ := by
    intro k₁ k₂ hk1 hk2 c b₁ b₂ h1a h1b h2a h2b
    by_cases hb : b₁ = b₂
    · subst hb
      have := e.injective (h1a.trans h2a.symm); simp only [Fin.mk.injEq] at this; omega
    · have hnotb : (!b₁) = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      rw [← hnotb] at h2a
      have := e.injective (h1b.trans h2a.symm); simp only [Fin.mk.injEq] at this; omega
  have hcorL_inj : Function.Injective (fun i : Fin nLeft => (cL i).1) := fun i₁ i₂ h => by
    have hsub : cL i₁ = cL i₂ := Subtype.ext h
    have hk := hc_unique (nLeft - 1 - i₁.1) (nLeft - 1 - i₂.1) (by omega) (by omega) (cL i₁)
      (bL_out i₁) (bL_out i₂) (hcL_out i₁) (hcL_in i₁) (hsub ▸ hcL_out i₂) (hsub ▸ hcL_in i₂)
    exact Fin.ext (by omega)
  have hcorR_inj : Function.Injective (fun j : Fin nRight => (cR j).1) := fun j₁ j₂ h => by
    have hsub : cR j₁ = cR j₂ := Subtype.ext h
    have hk := hc_unique (k_H + 1 + j₁.1) (k_H + 1 + j₂.1) (by omega) (by omega) (cR j₁)
      (bR_in j₁) (bR_in j₂) (hcR_in j₁) (hcR_out j₁) (hsub ▸ hcR_in j₂) (hsub ▸ hcR_out j₂)
    exact Fin.ext (by omega)
  have hcor_disj : ∀ (i : Fin nLeft) (j : Fin nRight), (cL i).1 ≠ (cR j).1 := fun i j h => by
    have hsub : cL i = cR j := Subtype.ext h
    have hk := hc_unique (nLeft - 1 - i.1) (k_H + 1 + j.1) (by omega) (by omega) (cL i)
      (bL_out i) (bR_in j) (hcL_out i) (hcL_in i) (hsub ▸ hcR_in j) (hsub ▸ hcR_out j)
    omega
  have hcor_cover : ∀ p ∈ axisCorners S,
      (∃ i : Fin nLeft, (cL i).1 = p) ∨ (∃ j : Fin nRight, (cR j).1 = p) := by
    intro p hp
    let c : {x : S.M // x ∈ F_cor} := ⟨p, Finset.mem_coe.mp (hF_eq.symm ▸ hp)⟩
    let idx := e.symm (.corner c false)
    have hidx_ne0 : idx.1 ≠ 0 := fun h0 => by
      have : e idx = e ⟨0, by omega⟩ := congrArg e (Fin.ext h0)
      rw [e.apply_symm_apply, he0] at this; cases this
    have hidx_neL : idx.1 ≠ L := fun hL' => by
      have : e idx = e ⟨L, by omega⟩ := congrArg e (Fin.ext hL')
      rw [e.apply_symm_apply, heL] at this; cases this
    let k : ℕ := if idx.1 < L then idx.1 - 1 else 2 * L - 1 - idx.1
    have hk_lt : k < L - 1 := by dsimp only [k]; split_ifs <;> omega
    have hk_edge : (e ⟨2 * L - 1 - k, by omega⟩ = .corner c false ∧ e ⟨k + 1, by omega⟩ = .corner c true) ∨
        (e ⟨2 * L - 1 - k, by omega⟩ = .corner c true ∧ e ⟨k + 1, by omega⟩ = .corner c false) := by
      have hfk := hef ⟨k, hk_lt⟩
      by_cases hlt : idx.1 < L
      · have h1 : k + 1 = idx.1 := by simp only [k, hlt, ↓reduceIte]; omega
        have hR : e ⟨k + 1, by omega⟩ = .corner c false := by
          have : (⟨k + 1, by omega⟩ : Fin (2 * L)) = idx := Fin.ext h1
          rw [this, e.apply_symm_apply]
        have hL' : e ⟨2 * L - 1 - k, by omega⟩ = .corner c true := by
          have h := congrArg stubFlip hfk; rw [stubFlip_invol, hR] at h; exact h
        exact Or.inr ⟨hL', hR⟩
      · have h1 : 2 * L - 1 - k = idx.1 := by simp only [k, hlt, ↓reduceIte]; omega
        have hL' : e ⟨2 * L - 1 - k, by omega⟩ = .corner c false := by
          have : (⟨2 * L - 1 - k, by omega⟩ : Fin (2 * L)) = idx := Fin.ext h1
          rw [this, e.apply_symm_apply]
        have hR : e ⟨k + 1, by omega⟩ = .corner c true := by rw [← hfk, hL']; rfl
        exact Or.inl ⟨hL', hR⟩
    have hk_neH : k ≠ k_H := by
      intro hk_eq
      have hidx_eq : (⟨2 * L - 1 - k, by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - k_H, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx_eq] at hk_edge
      rcases hhor_edge with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> rcases hk_edge with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        (have h3 := h1.symm.trans h2; cases h3)
    rcases lt_or_gt_of_ne hk_neH with hlt | hgt
    · left
      let i : Fin nLeft := ⟨nLeft - 1 - k, by omega⟩
      refine ⟨i, ?_⟩
      have hki : nLeft - 1 - i.1 = k := by dsimp only [i]; omega
      have h1 := hcL_out i
      have hidx_eq : (⟨2 * L - 1 - (nLeft - 1 - i.1), by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx_eq] at h1
      rcases hk_edge with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        (have h3 := h1.symm.trans h2; injection h3 with hc_eq _; exact congrArg Subtype.val hc_eq)
    · right
      let j : Fin nRight := ⟨k - k_H - 1, by omega⟩
      refine ⟨j, ?_⟩
      have hkj : k_H + 1 + j.1 = k := by dsimp only [j]; omega
      have h1 := hcR_in j
      have hidx_eq : (⟨2 * L - 1 - (k_H + 1 + j.1), by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx_eq] at h1
      rcases hk_edge with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        (have h3 := h1.symm.trans h2; injection h3 with hc_eq _; exact congrArg Subtype.val hc_eq)
  -- Step 6: Open-axis Bochner charts from `openAxisSliceChart_exists`
  have hopenAxisCharts : ∀ p ∈ S.slice ∩ S.exterior, p ∉ regularExterior S → p ∉ axisCorners S →
      ∃ v : ℤ × ℤ, Nonempty (OpenAxisBochnerChart S p v) := by
    intro p hp hnot_reg hnot_cor
    have hmem : p ∈ Set.range S.sliceMarking.map := by rw [S.sliceMarking_range]; exact hp
    rcases hmem with ⟨q₀, hq₀⟩
    obtain ⟨v, ⟨C⟩⟩ := openAxisSliceChart_exists S (q₀ := q₀)
      (fun hreg => hnot_reg (hq₀ ▸ hreg)) (by rwa [hq₀])
    exact ⟨v, ⟨hq₀ ▸ C.toOpenAxisBochnerChart⟩⟩
  exact ⟨{
    vL_hor := rodLeft 0
    vR_hor := rodRight 0
    vL_hor_prim := hrodL_prim 0
    vR_hor_prim := hrodR_prim 0
    horizonHomeoRaw := e_hor
    horizonHomeoRaw_equiv := he_hor_eq
    horizonMeridian := hm_final
    nLeft := nLeft
    nRight := nRight
    rodLeft := rodLeft
    rodRight := rodRight
    rodLeft_zero := rfl
    rodRight_zero := rfl
    rodLeft_outer := hrodL_outer
    rodRight_outer := hrodR_outer
    rodLeft_prim := hrodL_prim
    rodRight_prim := hrodR_prim
    rodLeft_unimod := fun i => (chLeft i).unimodular
    rodRight_unimod := fun j => (chRight j).unimodular
    cornerLeft := fun i => (cL i).1
    cornerRight := fun j => (cR j).1
    cornerLeft_mem := fun i => hF_eq ▸ (cL i).2
    cornerRight_mem := fun j => hF_eq ▸ (cR j).2
    cornerLeft_inj := hcorL_inj
    cornerRight_inj := hcorR_inj
    corners_disjoint := hcor_disj
    corners_cover := hcor_cover
    cornerLeftChart := chLeft
    cornerRightChart := chRight
    openAxisCharts := hopenAxisCharts }⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
