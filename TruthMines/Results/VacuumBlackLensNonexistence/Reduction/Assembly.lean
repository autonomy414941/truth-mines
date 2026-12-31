module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import TruthMines.Results.VacuumBlackLensNonexistence.LensTopology
import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners
import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge

/-!
# Assembly of the Four Manifold-to-Weyl Reduction Seams

Composes the four unconditional reduction seams (`OrbitManifold`, `GlobalWeylMap`,
`InfinityAndCorners`, and `DegenerateHorizonBridge`) with `WeylMap.exterior_bridge` and
`weylLensExclusion_proof` to establish unconditional horizon topology classification (`S³` or
`S¹ × S²`) and nontrivial lens-space exclusion (`p ≥ 2`) for every
`S : SmoothVacuumBlackHoleExterior`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction

open TruthMines.Results.WeylBlackLens
open GlobalWeylMap
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-- Assemble `WeylMap.B1WeylChartData c2.w c2.e` from Seams C2 and C3. -/
theorem b1WeylChartData_of_seams {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (c2 : GlobalWeylMapData S c1)
    (c3 : InfinityAndCornersData S c1 c2) :
    WeylMap.B1WeylChartData c2.w c2.e where
  chart := c2.chart
  length := c2.length
  time := c2.time
  pullback := c2.pullback
  openRods := c2.openRods
  angularPos := c2.angularPos
  lapseBounded := c3.lapseBounded
  lapseFar := c3.lapseFar

/-- Assemble `WeylMap.AsymptoticCornerData c2.w c2.e` from Seams C2 and C3. -/
theorem asymptoticCornerData_of_seams {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (c2 : GlobalWeylMapData S c1)
    (c3 : InfinityAndCornersData S c1 c2) :
    WeylMap.AsymptoticCornerData c2.w c2.e where
  flat := c3.flat
  ends d :=
    { start := c2.ends_start d
      last := c2.ends_last d
      bounds := c2.ends_bounds d
      far := c2.ends_far d
      primitive := c2.ends_primitive d
      basis := c2.ends_basis d
      fixed := c3.fixed d
      outer := c3.outer d }
  orientation := c2.orientation
  first := c3.first
  next := c3.next

/-- Assemble `WeylMap.HorizonPackage c2.w c2.e` across both surface-gravity regimes
(`S.κ > 0` via Seam C3, `S.κ = 0` via Seam C4 consuming `c3`). -/
theorem horizonPackage_of_seams {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (c2 : GlobalWeylMapData S c1)
    (c3 : InfinityAndCornersData S c1 c2)
    (hc4 : S.κ = 0 → Nonempty (DegenerateHorizonData S c1 c2 c3)) :
    WeylMap.HorizonPackage c2.w c2.e := by
  rcases S.κ_nonneg.eq_or_lt with hκ0 | hκpos
  · obtain ⟨c4⟩ := hc4 hκ0.symm
    exact WeylMap.HorizonPackage.degenerate (c2.degenerate_iff.mpr hκ0.symm)
      c4.puncture c4.polar c4.horizonLapse
  · have hhpos : 0 < c2.e.h :=
      lt_of_le_of_ne c2.length (fun h => hκpos.ne' (c2.degenerate_iff.mp h.symm))
    exact WeylMap.HorizonPackage.nondegenerate hhpos
      (c3.nondeg_segment hκpos) (c3.nondeg_midCont hκpos)
      (c3.nondeg_midAngPos hκpos) (c3.nondeg_currentBound hκpos)

/-- Assemble a full geometrically faithful `WeylReductionData S c2.w c2.e` from Seams C1–C4. -/
def weylReductionData_of_seams {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (c2 : GlobalWeylMapData S c1)
    (c3 : InfinityAndCornersData S c1 c2)
    (hc4 : S.κ = 0 → Nonempty (DegenerateHorizonData S c1 c2 c3)) :
    WeylReductionData S c2.w c2.e where
  exterior := WeylMap.exterior_bridge
    (b1WeylChartData_of_seams c2 c3)
    (horizonPackage_of_seams c2 c3 hc4)
    (asymptoticCornerData_of_seams c2 c3)
  degenerate_iff := c2.degenerate_iff
  timeScale := 1
  timeScale_pos := zero_lt_one
  basis := c2.basis
  basis_unimodular := by
    rcases c2.basis_std_or_swap with h1 | hswap
    · left; rw [h1, Matrix.det_one]
    · right; rw [hswap]; simp [Bridges.angularSwapMat, Matrix.det_fin_two]
  orbitMap := c2.orbitMap
  orbitMap_continuous := c2.orbitMap_continuous
  orbitMap_smooth_regular := c2.orbitMap_smooth_regular
  orbitMap_station := c2.orbitMap_station
  orbitMap_axial := c2.orbitMap_axial
  orbitMap_nonneg := c2.orbitMap_nonneg
  orbitMap_pos_iff := c2.orbitMap_pos_iff
  orbitMap_surj_open := c2.orbitMap_surj_open
  gram_pullback := c2.gram_pullback
  generator_eq := by simpa only [one_smul] using c2.generator_eq
  horizonHomeo := c2.horizonHomeo
  horizon_equivariant := c2.horizon_equivariant

private theorem axisCorners_card {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (c2 : GlobalWeylMapData S c1)
    (cover : ∀ p ∈ axisCorners S, ∃ d : End, ∃ i ∈ (c2.e.chain d).sites.erase c2.e.h,
      c2.orbitMap p = (0, d.height c2.e.h i)) :
    Nat.card (axisCorners S) =
      (c2.e.left.sites.erase c2.e.h).card + (c2.e.right.sites.erase c2.e.h).card := by
  classical
  have sameCorner {p p' : S.M} (hp : p ∈ axisCorners S) (hp' : p' ∈ axisCorners S)
      (heq : c2.orbitMap p = c2.orbitMap p') : p = p' := by
    obtain ⟨t, θ₁, θ₂, ht⟩ := (c2.orbitMap_fiber_eq p (axisCorner_mem_exterior (c1 := c1) hp)
      p' (axisCorner_mem_exterior (c1 := c1) hp')).mp heq
    have h₁ : S.axialFlow θ₁ 0 p = p := by
      simpa using axialFlow_fixed_of_vec_zero S p (1, 0) (by simp [hp.2.1]) θ₁
    have h₂ : S.axialFlow 0 θ₂ p = p := by
      simpa using axialFlow_fixed_of_vec_zero S p (0, 1) (by simp [hp.2.2]) θ₂
    have haxial : S.axialFlow θ₁ θ₂ p = p := by
      simpa [h₁, h₂] using S.axial_add θ₁ 0 0 θ₂ p
    rw [haxial] at ht
    have hex := S.slice_meets_orbits p (axisCorner_mem_exterior (c1 := c1) hp)
    have ht0 : t = 0 :=
      hex.unique (ht.symm ▸ hp'.1) (by simpa only [S.station_zero] using hp.1)
    simpa only [ht0, S.station_zero] using ht
  let Left := ↥(c2.e.left.sites.erase c2.e.h)
  let Right := ↥(c2.e.right.sites.erase c2.e.h)
  let cornerAt (d : End) (i : ℝ) (hi : i ∈ (c2.e.chain d).sites.erase c2.e.h) : axisCorners S :=
    ⟨(c2.corners_correspondence d i hi).choose, (c2.corners_correspondence d i hi).choose_spec.1⟩
  have horbit (d : End) (i : ℝ) (hi : i ∈ (c2.e.chain d).sites.erase c2.e.h) :
      c2.orbitMap (cornerAt d i hi) = (0, d.height c2.e.h i) :=
    (c2.corners_correspondence d i hi).choose_spec.2
  let f : Left ⊕ Right → axisCorners S :=
    Sum.elim (fun i => cornerAt .left i i.2) (fun i => cornerAt .right i i.2)
  have hf : Function.Injective f := by
    have left_ne_right (i : Left) (j : Right) : f (.inl i) ≠ f (.inr j) := by
      intro heq
      have hheight := congrArg (fun p : axisCorners S => (c2.orbitMap p).2) heq
      change (c2.orbitMap (cornerAt .left i i.2)).2 =
        (c2.orbitMap (cornerAt .right j j.2)).2 at hheight
      rw [horbit .left i i.2, horbit .right j j.2] at hheight
      change c2.e.h - i.val = j.val at hheight
      have hi := Finset.mem_erase.mp i.2
      have hj := Finset.mem_erase.mp j.2
      have hleft := lt_of_le_of_ne (c2.ends_bounds .left i hi.2).1 (Ne.symm hi.1)
      have hright := lt_of_le_of_ne (c2.ends_bounds .right j hj.2).1 (Ne.symm hj.1)
      linarith [c2.length]
    intro a b heq
    rcases a with i | i <;> rcases b with j | j
    · congr 1
      apply Subtype.ext
      have hheight := congrArg (fun p : axisCorners S => (c2.orbitMap p).2) heq
      change (c2.orbitMap (cornerAt .left i i.2)).2 =
        (c2.orbitMap (cornerAt .left j j.2)).2 at hheight
      rw [horbit .left i i.2, horbit .left j j.2] at hheight
      change c2.e.h - i.val = c2.e.h - j.val at hheight
      linarith
    · exact (left_ne_right i j heq).elim
    · exact (left_ne_right j i heq.symm).elim
    · congr 1
      apply Subtype.ext
      have hheight := congrArg (fun p : axisCorners S => (c2.orbitMap p).2) heq
      change (c2.orbitMap (cornerAt .right i i.2)).2 =
        (c2.orbitMap (cornerAt .right j j.2)).2 at hheight
      rw [horbit .right i i.2, horbit .right j j.2] at hheight
      exact hheight
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨d, i, hi, heq⟩ := cover p p.2
    have h := sameCorner (cornerAt d i hi).2 p.2 ((horbit d i hi).trans heq.symm)
    cases d
    · exact ⟨.inl ⟨i, hi⟩, Subtype.ext h⟩
    · exact ⟨.inr ⟨i, hi⟩, Subtype.ext h⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf, hsurj⟩), Nat.card_sum]
  change Nat.card ↥(c2.e.left.sites.erase c2.e.h) + Nat.card ↥(c2.e.right.sites.erase c2.e.h) = _
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Conditional manifold-to-Weyl reduction assembled from the four reduction seams. -/
theorem weylReduction_of_seams
    (h1 : ∀ S : SmoothVacuumBlackHoleExterior, Nonempty (OrbitManifoldData S))
    (h2 : ∀ S (c1 : OrbitManifoldData S), ∃ c2 : GlobalWeylMapData S c1,
      ∀ p ∈ axisCorners S, ∃ d : End, ∃ i ∈ (c2.e.chain d).sites.erase c2.e.h,
        c2.orbitMap p = (0, d.height c2.e.h i))
    (h3 : ∀ S c1 (c2 : GlobalWeylMapData S c1), Nonempty (InfinityAndCornersData S c1 c2))
    (h4 : ∀ S c1 (c2 : GlobalWeylMapData S c1) (c3 : InfinityAndCornersData S c1 c2), S.κ = 0 →
      Nonempty (DegenerateHorizonData S c1 c2 c3)) :
    ∀ S : SmoothVacuumBlackHoleExterior, ∃ w e, WeylReduction S w e ∧
      Nat.card (axisCorners S) = (e.left.sites.erase e.h).card + (e.right.sites.erase e.h).card := by
  intro S
  obtain ⟨c1⟩ := h1 S
  obtain ⟨c2, cover⟩ := h2 S c1
  obtain ⟨c3⟩ := h3 S c1 c2
  exact ⟨c2.w, c2.e, ⟨weylReductionData_of_seams c2 c3 (h4 S c1 c2 c3)⟩,
    axisCorners_card c2 cover⟩

/-- Flagship black-lens non-existence theorem assembled from the four reduction seams via
`weylReduction_of_seams` and `weylLensExclusion_proof`. -/
theorem vacuumBlackLensNonexistence_of_seams
    (h1 : ∀ S : SmoothVacuumBlackHoleExterior, Nonempty (OrbitManifoldData S))
    (h2 : ∀ S (c1 : OrbitManifoldData S), ∃ c2 : GlobalWeylMapData S c1,
      ∀ p ∈ axisCorners S, ∃ d : End, ∃ i ∈ (c2.e.chain d).sites.erase c2.e.h,
        c2.orbitMap p = (0, d.height c2.e.h i))
    (h3 : ∀ S c1 (c2 : GlobalWeylMapData S c1), Nonempty (InfinityAndCornersData S c1 c2))
    (h4 : ∀ S c1 (c2 : GlobalWeylMapData S c1) (c3 : InfinityAndCornersData S c1 c2), S.κ = 0 →
      Nonempty (DegenerateHorizonData S c1 c2 c3)) :
    ∀ S : SmoothVacuumBlackHoleExterior,
      ((Nonempty (S.H ≃ₜ S3) ∧ Nat.card (axisCorners S) = 0) ∨
        (Nonempty (S.H ≃ₜ S1xS2) ∧ Nat.card (axisCorners S) = 1)) ∧
      ∀ (p q : ℕ) [NeZero p], 2 ≤ p → Nat.Coprime p q →
        ¬ Nonempty (S.H ≃ₜ LensSpace p q) := by
  intro S
  obtain ⟨w, e, hred, hcornerCard⟩ := weylReduction_of_seams h1 h2 h3 h4 S
  exact weylLensExclusion_proof S w e hred hcornerCard

/-- Unconditional smooth 5D pure-vacuum horizon topology classification and black-lens
exclusion (`p ≥ 2`), discharged by composing Seams C1–C4 (`orbitManifoldData_exists`,
`globalWeylMapData_exists`, `infinityAndCornersData_exists`, `degenerateHorizonData_exists`). -/
theorem vacuumBlackLensNonexistence_unconditional :
    ∀ S : SmoothVacuumBlackHoleExterior,
      ((Nonempty (S.H ≃ₜ S3) ∧ Nat.card (axisCorners S) = 0) ∨
        (Nonempty (S.H ≃ₜ S1xS2) ∧ Nat.card (axisCorners S) = 1)) ∧
      ∀ (p q : ℕ) [NeZero p], 2 ≤ p → Nat.Coprime p q →
        ¬ Nonempty (S.H ≃ₜ LensSpace p q) :=
  vacuumBlackLensNonexistence_of_seams
    orbitManifoldData_exists
    globalWeylMapData_exists
    infinityAndCornersData_exists
    degenerateHorizonData_exists

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction
