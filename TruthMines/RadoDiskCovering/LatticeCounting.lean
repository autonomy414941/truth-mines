import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TruthMines.RadoDiskCovering.Defs

/-!
# General-Dimension Blichfeldt Lattice-Counting Identity

For any continuous linear equivalence `L : ℝ^d ≃L[ℝ] ℝ^d` and half-open fundamental parallelepiped
`fundCell L = L '' [0, 1)^d`, this module proves:
1. `volume_fundCell_pos : 0 < volume (fundCell L)`
2. `volume_fundCell_le : volume (fundCell L) ≤ ENNReal.ofReal |LinearMap.det L.toLinearMap|`
3. **Blichfeldt Sum-Lintegral Identity** (`lintegral_lattice_count_eq_volume`): for any measurable
   set `S ⊆ ℝ^d` and any finite box `B : Finset (Fin d → ℤ)` covering all integer lattice points
   `z` with `(fundCell L + L z) ∩ S ≠ ∅`,
   `∫⁻ t in fundCell L, (∑ z ∈ B, S.indicator 1 (t + L (intVec z))) = volume S`.
-/

set_option autoImplicit false

namespace TruthMines.RadoDiskCovering

open MeasureTheory Set Finset Function

/-- The half-open unit cube `[0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, 0 ≤ x k ∧ x k < 1}

/-- The closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1}

/-- The open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, 0 < x k ∧ x k < 1}

/-- Embed an integer lattice coordinate `z : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intVec {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => (z k : ℝ))

@[simp]
theorem intVec_apply {d : ℕ} (z : Fin d → ℤ) (k : Fin d) :
    intVec z k = (z k : ℝ) := rfl

/-- The half-open fundamental parallelepiped `L '' [0, 1)^d` of an invertible linear map `L`. -/
def fundCell {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  L '' unitCube d

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d = ⋂ k : Fin d,
      {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x k} ∩ {x : EuclideanSpace ℝ (Fin d) | x k < 1} := by
    ext x
    simp [unitCube]
  rw [heq]
  refine MeasurableSet.iInter fun k => ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x k) :=
    PiLp.continuous_apply 2 (fun _ => ℝ) k
  exact (isClosed_le continuous_const hcont).measurableSet.inter
    (isOpen_lt hcont continuous_const).measurableSet

theorem measurableSet_fundCell {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (fundCell L) := by
  have heq : fundCell L = L.symm ⁻¹' unitCube d := by
    ext y
    simp only [fundCell, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨L.symm y, hy, by simp⟩
  rw [heq]
  exact (measurableSet_unitCube d).preimage L.symm.continuous.measurable

/-- `closedUnitCube d` equals the parallelepiped of the standard orthonormal basis of `ℝ^d`. -/
theorem closedUnitCube_eq_parallelepiped (d : ℕ) :
    closedUnitCube d = parallelepiped (EuclideanSpace.basisFun (Fin d) ℝ) := by
  ext x
  simp only [closedUnitCube, parallelepiped, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · intro hx
    refine ⟨fun k => x k, ⟨fun k => (hx k).1, fun k => (hx k).2⟩, ?_⟩
    ext k
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ k
    have hk : (∑ i : Fin d, t i • (EuclideanSpace.basisFun (Fin d) ℝ) i) k = t k := by
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [hk]
    exact ⟨ht0 k, ht1 k⟩

theorem volume_unitCube_le_one (d : ℕ) : volume (unitCube d) ≤ 1 := by
  have hsub : unitCube d ⊆ closedUnitCube d := fun x hx k => ⟨(hx k).1, (hx k).2.le⟩
  calc
    volume (unitCube d) ≤ volume (closedUnitCube d) := measure_mono hsub
    _ = volume (parallelepiped (EuclideanSpace.basisFun (Fin d) ℝ)) := by
          rw [closedUnitCube_eq_parallelepiped]
    _ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).volume_parallelepiped

theorem volume_fundCell_le {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    volume (fundCell L) ≤ ENNReal.ofReal |LinearMap.det L.toLinearMap| := by
  unfold fundCell
  have himg : (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) '' unitCube d =
      (L.toLinearMap) '' unitCube d := rfl
  rw [himg, Measure.addHaar_image_linearMap]
  calc
    ENNReal.ofReal |LinearMap.det L.toLinearMap| * volume (unitCube d)
        ≤ ENNReal.ofReal |LinearMap.det L.toLinearMap| * 1 := by
            gcongr
            exact volume_unitCube_le_one d
    _ = ENNReal.ofReal |LinearMap.det L.toLinearMap| := mul_one _

theorem volume_fundCell_pos {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    0 < volume (fundCell L) := by
  have hopen_cube : IsOpen (openUnitCube d) := by
    have heq : openUnitCube d = ⋂ k : Fin d,
        {x : EuclideanSpace ℝ (Fin d) | 0 < x k} ∩ {x : EuclideanSpace ℝ (Fin d) | x k < 1} := by
      ext x
      simp [openUnitCube]
    rw [heq]
    refine isOpen_iInter_of_finite fun k => ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x k) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) k
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hne_cube : (openUnitCube d).Nonempty := by
    refine ⟨(WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ => (1 / 2 : ℝ)), fun k => ?_⟩
    change (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  have hopen_img : IsOpen (L '' openUnitCube d) := by
    have heq : L '' openUnitCube d = L.symm ⁻¹' openUnitCube d := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨L.symm y, hy, by simp⟩
    rw [heq]
    exact hopen_cube.preimage L.symm.continuous
  have hsub : L '' openUnitCube d ⊆ fundCell L :=
    Set.image_mono (fun x hx k => ⟨(hx k).1.le, (hx k).2⟩)
  exact (hopen_img.measure_pos volume (hne_cube.image L)).trans_le (measure_mono hsub)

/-- Every point `y ∈ ℝ^d` admits a unique decomposition `y = t + L (intVec z)` with
`t ∈ fundCell L` and `z : Fin d → ℤ`. -/
theorem existsUnique_fundCell_add_lattice {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃! p : EuclideanSpace ℝ (Fin d) × (Fin d → ℤ),
      p.1 ∈ fundCell L ∧ y = p.1 + L (intVec p.2) := by
  let x : EuclideanSpace ℝ (Fin d) := L.symm y
  let z : Fin d → ℤ := fun k => ⌊x k⌋
  let u : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => x k - (z k : ℝ))
  have hu : u ∈ unitCube d := fun k => by
    change 0 ≤ x k - (⌊x k⌋ : ℝ) ∧ x k - (⌊x k⌋ : ℝ) < 1
    exact ⟨sub_nonneg.mpr (Int.floor_le (x k)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x k))⟩
  have hsum : u + intVec z = x := by
    ext k
    change (x k - (z k : ℝ)) + (z k : ℝ) = x k
    ring
  refine ⟨(L u, z), ⟨⟨u, hu, rfl⟩, ?_⟩, ?_⟩
  · calc
      y = L x := (L.apply_symm_apply y).symm
      _ = L (u + intVec z) := by rw [hsum]
      _ = L u + L (intVec z) := map_add L u (intVec z)
  · rintro ⟨t, z'⟩ ⟨⟨u', hu', rfl⟩, hy⟩
    have hEq : u' + intVec z' = x := by
      apply L.injective
      rw [map_add, L.apply_symm_apply, ← hy]
    have hz : z' = z := by
      funext k
      have hk : u' k + (z' k : ℝ) = x k := by
        simpa [intVec] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) => v k) hEq
      have hlo : (z' k : ℝ) ≤ x k := by linarith [(hu' k).1]
      have hhi : x k < (z' k : ℝ) + 1 := by linarith [(hu' k).2]
      exact (Int.floor_eq_iff.mpr ⟨hlo, hhi⟩).symm
    subst hz
    have hu'eq : u' = u := by
      have : u' + intVec z = u + intVec z := hEq.trans hsum.symm
      exact add_right_cancel this
    subst hu'eq
    rfl

/-- Distinct lattice translates of `fundCell L` are pairwise disjoint. -/
theorem pairwise_disjoint_fundCell_translates {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Pairwise (Disjoint on fun z : Fin d → ℤ =>
      (fun t => t + L (intVec z)) '' fundCell L) := by
  intro z₁ z₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hy⟩
  have huniq := existsUnique_fundCell_add_lattice L (t₁ + L (intVec z₁))
  have h1 : (t₁, z₁) = (t₂, z₂) := huniq.unique ⟨ht₁, rfl⟩ ⟨ht₂, hy.symm⟩
  exact hne (congr_arg Prod.snd h1)

/-- For any bounded set `S ⊆ ℝ^d` and invertible `L`, there exists a finite integer box
`B : Finset (Fin d → ℤ)` containing every `z` whose translated cell `(fundCell L + L z)` meets `S`. -/
theorem exists_finset_box_covering {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    ∃ B : Finset (Fin d → ℤ),
      ∀ t ∈ fundCell L, ∀ z : Fin d → ℤ, t + L (intVec z) ∈ S → z ∈ B := by
  have hpre : Bornology.IsBounded (L.symm '' S) := L.symm.lipschitzWith.isBounded_image hS
  obtain ⟨R, hR⟩ := hpre.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let N : ℕ := Nat.ceil (max R 0) + 1
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let B : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => I)
  refine ⟨B, fun t ht z hz => ?_⟩
  rcases ht with ⟨u, hu, rfl⟩
  have hmem : u + intVec z ∈ L.symm '' S := by
    refine ⟨L u + L (intVec z), hz, ?_⟩
    rw [← map_add, L.symm_apply_apply]
  have hnorm : ‖u + intVec z‖ ≤ R := by
    have := hR hmem
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  rw [Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  have hcoord : |u k + (z k : ℝ)| ≤ R := by
    have h1 : |((u + intVec z) k)| ≤ ‖u + intVec z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u + intVec z) k
    simpa [intVec] using h1.trans hnorm
  have hN : max R 0 ≤ (N : ℝ) - 1 := by
    have hceil : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hRle : R ≤ (N : ℝ) - 1 := (le_max_left R 0).trans hN
  have habs := abs_le.mp hcoord
  have hu0 : 0 ≤ u k := (hu k).1
  have hu1 : u k < 1 := (hu k).2
  have hzlo : (-(N : ℤ) : ℝ) ≤ (z k : ℝ) := by
    push_cast
    linarith
  have hzhi : (z k : ℝ) ≤ (N : ℤ) := by
    push_cast
    linarith
  exact ⟨by exact_mod_cast hzlo, by exact_mod_cast hzhi⟩

/-- **Blichfeldt Sum-Lintegral Identity**: for any measurable set `S ⊆ ℝ^d` and any finite set
`B : Finset (Fin d → ℤ)` covering all `z` with `(fundCell L + L z) ∩ S ≠ ∅`,
`∫⁻ t in fundCell L, (∑ z ∈ B, S.indicator 1 (t + L (intVec z))) = volume S`. -/
theorem lintegral_lattice_count_eq_volume {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {B : Finset (Fin d → ℤ)}
    (hB : ∀ t ∈ fundCell L, ∀ z : Fin d → ℤ, t + L (intVec z) ∈ S → z ∈ B) :
    ∫⁻ t in fundCell L,
      (∑ z ∈ B, S.indicator (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ENNReal)) (t + L (intVec z))) =
      volume S := by
  have hmeas_term : ∀ z : Fin d → ℤ,
      Measurable (fun t : EuclideanSpace ℝ (Fin d) =>
        S.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))) := by
    intro z
    exact (measurable_const.indicator hS).comp (measurable_id.add measurable_const)
  rw [lintegral_finsetSum _ (fun z _ => hmeas_term z)]
  have hterm : ∀ z : Fin d → ℤ,
      ∫⁻ t in fundCell L, S.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z)) =
        volume (S ∩ ((fun t => t + L (intVec z)) '' fundCell L)) := by
    intro z
    have hind : (fun t => S.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))) =
        ((fun t => t + L (intVec z)) ⁻¹' S).indicator (fun _ => (1 : ENNReal)) := by
      funext t
      by_cases h : t + L (intVec z) ∈ S <;> simp [Set.indicator, h]
    have hpre_meas : MeasurableSet ((fun t => t + L (intVec z)) ⁻¹' S) :=
      hS.preimage (measurable_id.add measurable_const)
    rw [hind, lintegral_indicator hpre_meas, lintegral_const, one_mul,
      Measure.restrict_apply_univ, Measure.restrict_apply hpre_meas]
    have himg : volume (((fun t => t + L (intVec z)) ⁻¹' S) ∩ fundCell L) =
        volume ((fun t => t + L (intVec z)) '' (((fun t => t + L (intVec z)) ⁻¹' S) ∩ fundCell L)) :=
      (volume_image_add_right _ _).symm
    rw [himg]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨t, ⟨htS, htf⟩, rfl⟩
      exact ⟨htS, t, htf, rfl⟩
    · rintro ⟨hyS, t, htf, rfl⟩
      exact ⟨t, ⟨hyS, htf⟩, rfl⟩
  simp_rw [hterm]
  have hdisj : (B : Set (Fin d → ℤ)).PairwiseDisjoint
      (fun z => S ∩ ((fun t => t + L (intVec z)) '' fundCell L)) := by
    intro z₁ _ z₂ _ hne
    exact (pairwise_disjoint_fundCell_translates L hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas_piece : ∀ z ∈ B, MeasurableSet (S ∩ ((fun t => t + L (intVec z)) '' fundCell L)) := by
    intro z _
    refine hS.inter ?_
    have heq : (fun t => t + L (intVec z)) '' fundCell L =
        (fun y => y - L (intVec z)) ⁻¹' fundCell L := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩
        simpa using ht
      · intro hy
        exact ⟨y - L (intVec z), hy, sub_add_cancel y _⟩
    rw [heq]
    exact (measurableSet_fundCell L).preimage (measurable_id.sub measurable_const)
  rw [← measure_biUnion_finset hdisj hmeas_piece]
  congr 1
  ext y
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨z, _, hyS, _⟩
    exact hyS
  · intro hyS
    obtain ⟨⟨t, z⟩, ⟨ht, hy⟩, _⟩ := existsUnique_fundCell_add_lattice L y
    have hzB : z ∈ B := hB t ht z (hy ▸ hyS)
    exact ⟨z, hzB, hyS, t, ht, hy.symm⟩

end TruthMines.RadoDiskCovering
