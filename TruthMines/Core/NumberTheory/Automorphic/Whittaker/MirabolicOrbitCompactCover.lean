module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnLattice

/-!
# Compact representatives in the nonzero mirabolic row orbit

The genuine continuous local sections on coordinate charts lift a compact
set of nonzero rows to compact representatives modulo the row stabilizer.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open NumberField Set Filter Topology
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)

/-- Every compact row set disjoint from zero has a compact family of
representatives in the actual mirabolic group. -/
theorem exists_mirabolicColumnOrbit_compact_cover
    (C : Set (Fin (n + 1) → Fv)) (hC : IsCompact C) (hzero : 0 ∉ C) :
    ∃ D : Set (mirabolicSubgroup (n + 2) Fv), IsCompact D ∧
      ∀ p : mirabolicSubgroup (n + 2) Fv, mirabolicColumnOrbitRow p ∈ C →
        ∃ h : mirabolicColumnOrbitStabilizer n Fv, ∃ q ∈ D, p = h.val * q := by
  have hN : Cᶜ ∈ 𝓝 (0 : Fin (n + 1) → Fv) := hC.isClosed.isOpen_compl.mem_nhds hzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  let a := ε / 2
  have ha : 0 < a := half_pos hε
  have haε : a < ε := half_lt_self hε
  have hNorm (x : Fin (n + 1) → Fv) (hx : x ∈ C) : ε ≤ ‖x‖ := by
    by_contra! h
    exact (hball (by simpa only [Metric.mem_ball, dist_zero_right] using h)) hx
  have hCoord (x : Fin (n + 1) → Fv) (hx : x ∈ C) : ∃ j, a ≤ ‖x j‖ := by
    by_contra! hn
    have hle : ‖x‖ ≤ a :=
      (pi_norm_le_iff_of_nonneg ha.le).2 fun j => (hn j).le
    exact (hNorm x hx).not_gt (hle.trans_lt haε)
  let Chart (j : Fin (n + 1)) := C ∩ {x | a ≤ ‖x j‖}
  have hChart (j : Fin (n + 1)) : IsCompact (Chart j) :=
    hC.inter_right (isClosed_le continuous_const (continuous_norm.comp (continuous_apply j)))
  let lift (j : Fin (n + 1)) (x : Chart j) : mirabolicSubgroup (n + 2) Fv :=
    mirabolicColumnOrbitSection j ⟨x.val, norm_pos_iff.mp (ha.trans_le x.prop.2)⟩
  have hLift (j : Fin (n + 1)) : IsCompact (Set.range (lift j)) := by
    let _ : CompactSpace (Chart j) := isCompact_iff_compactSpace.mp (hChart j)
    apply isCompact_range
    apply (continuous_mirabolicColumnOrbitSection j).comp
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  refine ⟨⋃ j, Set.range (lift j), isCompact_iUnion hLift, ?_⟩
  intro p hp
  obtain ⟨j, hj⟩ := hCoord (mirabolicColumnOrbitRow p) hp
  let x : Chart j := ⟨mirabolicColumnOrbitRow p, hp, hj⟩
  let q := lift j x
  have hq : mirabolicColumnOrbitRow q = mirabolicColumnOrbitRow p :=
    mirabolicColumnOrbitRow_section j _
  refine ⟨⟨p * q⁻¹, (mirabolicColumnOrbitRow_eq_iff p q).1 hq.symm⟩,
    q, mem_iUnion_of_mem j ⟨x, rfl⟩, ?_⟩
  simp

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
