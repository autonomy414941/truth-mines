module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.FieldTransport
public import TruthMines.ChowdhuryArcMatrixRankSeparation.RepresentativeArcs
public import TruthMines.ChowdhuryArcMatrixRankSeparation.Hyperplane
public import TruthMines.ChowdhuryArcMatrixRankSeparation.RepresentativeRanks
public import TruthMines.ChowdhuryArcMatrixRankSeparation.DeficientKernel
public import TruthMines.ChowdhuryArcMatrixRankSeparation.Separation9

/-! # Exact ranks and coordinate-unit counts of the two eight-point arc classes -/

@[expose] public section

open Matrix Finset TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

/-- Rank and number of standard coordinate vectors in the image of a matrix. -/
noncomputable def rankAndUnits {I J F : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] (M : Matrix I J F) : ℕ × ℕ :=
  (M.rank, Nat.card {i : I // Pi.single i 1 ∈ Set.range M.mulVec})

theorem rankAndUnits_congr {I J F E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] [Field E] (M : Matrix I J F) (N : Matrix I J E)
    (hr : M.rank = N.rank) (σ : Equiv.Perm I)
    (hu : ∀ i, Pi.single i 1 ∈ Set.range M.mulVec ↔ Pi.single (σ i) 1 ∈ Set.range N.mulVec) :
    rankAndUnits M = rankAndUnits N :=
  Prod.ext hr (Nat.card_congr (σ.subtypeEquiv hu))

private theorem row_card : Fintype.card (Row 8 4) = 70 := by
  rw [Fintype.card_subtype, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- The full-rank class contains every unit. The deficient class has a
one-dimensional left kernel whose ten zeros are the ten units in its image. -/
theorem orbitRep_rankAndUnits (r : Fin 2) :
    rankAndUnits (chowdhury (orbitFrame (orbitRep r)) 1) =
      if r = 0 then (70,70) else (69,10) := by
  classical
  have hl := orbitRep_rank_lower r
  fin_cases r
  · let M := chowdhury (b := 4) (orbitFrame (orbitRep 0)) 1
    have h : M.rank = Fintype.card (Row 8 4) := le_antisymm M.rank_le_card_height (by
      rw [row_card]; exact hl)
    have hu (i : Row 8 4) : Pi.single i 1 ∈ Set.range M.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr h _
    change (M.rank, Nat.card {i : Row 8 4 // Pi.single i 1 ∈ Set.range M.mulVec}) = (70,70)
    apply Prod.ext (h.trans row_card)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, show
      (univ.filter (fun i : Row 8 4 => Pi.single i 1 ∈ Set.range M.mulVec)) = univ
        from filter_true_of_mem (fun i _ ↦ hu i), card_univ, row_card]
  · let M := chowdhury (b := 4) (orbitFrame (orbitRep 1)) 1
    obtain ⟨w,hn,hk,hz⟩ := deficient_frame_kernel
    change 69 ≤ M.rank at hl
    have ⟨hr,hu⟩ := coordinate_units_of_corank_one M w hn hk (by rw [row_card]; omega)
    rw [row_card] at hr
    change (M.rank, Nat.card {i : Row 8 4 // Pi.single i 1 ∈ Set.range M.mulVec}) = (69,10)
    apply Prod.ext (by change M.rank = 69; omega)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa only [hu] using hz

/-- The two possible pairs for every eight-point arc over the nine-element field. -/
theorem field9_rankAndUnits (v : Matrix (Fin 8) (Fin 5) K9) (hv : IsArc v) :
    rankAndUnits (chowdhury v 1) = (70,70) ∨ rankAndUnits (chowdhury v 1) = (69,10) := by
  obtain ⟨r,hr,σ,hu⟩ := field9_representatives v hv
  rw [rankAndUnits_congr _ _ hr σ hu, orbitRep_rankAndUnits]
  split <;> simp

/-- The two representatives are projectively inequivalent, since their ranks differ. -/
theorem orbitReps_inequivalent : ¬ ProjectivelyEquivalent
    (orbitFrame (orbitRep 0)) (orbitFrame (orbitRep 1)) := by
  intro h
  obtain ⟨hr,σ,hσ⟩ := h.signature 1
  have he := rankAndUnits_congr _ _ hr σ hσ
  rw [orbitRep_rankAndUnits, orbitRep_rankAndUnits] at he
  exact (by decide : (70,70) ≠ ((69,10) : ℕ × ℕ)) he

theorem orbit_record_rankAndUnits (d : K9Orbit) (hd : d ∈ orbits9) :
    rankAndUnits (chowdhury (orbitFrame d.key) 1) =
      if d.representative = 0 then (70,70) else (69,10) := by
  obtain ⟨hr,σ,hu⟩ := orbitPasses_signature d (orbits9_checked d hd)
  exact (rankAndUnits_congr _ _ hr σ hu).trans (orbitRep_rankAndUnits _)

/-- Over every model of the field of order nine, both pairs occur and there are
no other possibilities. -/
theorem exact_field9_profiles (F : Type*) [Field F] [Finite F] (hq : Nat.card F = 9)
    (s : ℕ × ℕ) :
    (∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧ rankAndUnits (chowdhury v 1) = s) ↔
      s = (70,70) ∨ s = (69,10) := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hr,hu⟩ := field9_signature_transport hq v hv
    rw [rankAndUnits_congr _ _ hr (Equiv.refl _) hu]
    exact field9_rankAndUnits w hw
  · have realize (r : Fin 2) : ∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧
        rankAndUnits (chowdhury v 1) = (if r = 0 then (70,70) else (69,10)) := by
      obtain ⟨v,hv,hr,hu⟩ := exists_arc_of_K9_model hq (orbitFrame (orbitRep r)) (orbitRep_isArc r)
      exact ⟨v,hv,(rankAndUnits_congr _ _ hr (Equiv.refl _) hu).trans (orbitRep_rankAndUnits r)⟩
    rintro (rfl | rfl)
    · exact realize 0
    · exact realize 1

end TruthMines.ChowdhuryArcMatrixRankSeparation
