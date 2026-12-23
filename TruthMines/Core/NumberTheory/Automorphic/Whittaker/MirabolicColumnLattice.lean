module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnPairing

/-!
# Compact column lattices and their actual annihilators

The arithmetic dual radius, not an assumption of self-duality of the
integer ring, identifies the annihilator of every scaled integer lattice.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open NumberField Set Filter Topology
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {m : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Ov" => Place.subring (Place.fin v)

/-- The existing scaled integer columns as an actual subgroup of the full column. -/
def mirabolicScaledColumnLattice (m : ℕ) (c : Fv) : Subgroup (Multiplicative (Fin m → Fv)) :=
  (scaledIntegerColumn v m c).toMultiplicative.range

theorem isCompact_mirabolicScaledColumnLattice (c : Fv) :
    IsCompact (mirabolicScaledColumnLattice v m c : Set (Multiplicative (Fin m → Fv))) := by
  let _ : CompactSpace Ov :=
    isCompact_iff_compactSpace.mp ((Place.fin v).isCompact_subring (by simp))
  let _ : CompactSpace (Multiplicative (Fin m → Ov)) :=
    inferInstanceAs (CompactSpace (Fin m → Ov))
  change IsCompact (Set.range (scaledIntegerColumn v m c).toMultiplicative)
  apply isCompact_range
  change Continuous (scaledIntegerColumn v m c)
  apply continuous_pi
  intro i
  exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))

theorem mem_mirabolicScaledColumnLattice_iff (c : Fv) (hc : c ≠ 0) (b : (Multiplicative (Fin m → Fv))) :
    b ∈ mirabolicScaledColumnLattice v m c ↔ ∀ i, ‖b.toAdd i‖ ≤ ‖c‖ := by
  constructor
  · rintro ⟨a, rfl⟩ i
    change ‖c * ((a.toAdd i : Ov) : Fv)‖ ≤ ‖c‖
    have ha : ‖((a.toAdd i : Ov) : Fv)‖ ≤ 1 := by
      have he := (Place.mem_subring_fin v _).1 (a.toAdd i).prop
      simpa only [Metric.mem_closedBall, dist_zero_right] using he
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ha (norm_nonneg c)).trans_eq (mul_one _)
  · intro hb
    let a : Fin m → Ov := fun i => ⟨b.toAdd i / c, (Place.mem_subring_fin v _).2 (by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hc), one_mul]
      exact hb i)⟩
    refine ⟨Multiplicative.ofAdd a, Multiplicative.ext (funext fun i => ?_)⟩
    change c * (b.toAdd i / c) = b.toAdd i
    field_simp [hc]

theorem isOpen_mirabolicScaledColumnLattice (c : Fv) (hc : c ≠ 0) :
    IsOpen (mirabolicScaledColumnLattice v m c : Set (Multiplicative (Fin m → Fv))) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  let S : Set (Fin m → Fv) := fun x => Multiplicative.ofAdd x ∈ mirabolicScaledColumnLattice v m c
  change S ∈ 𝓝 (0 : Fin m → Fv)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (norm_pos_iff.mpr hc)) ?_
  intro x hx
  have hx' : ‖x‖ ≤ ‖c‖ := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le
  change Multiplicative.ofAdd x ∈ mirabolicScaledColumnLattice v m c
  exact (mem_mirabolicScaledColumnLattice_iff v c hc _).2
    ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).1 hx')

/-- A chosen dual radius gives the exact scaled annihilator. -/
theorem mirabolicColumnAnnihilator_lattice (c : Fv) (hc : c ≠ 0) (d : Fvˣ)
    (hd : (Place.fin v).dualBall = Metric.closedBall 0 ‖d.val‖) :
    mirabolicColumnAnnihilator v (mirabolicScaledColumnLattice v m c) =
      mirabolicScaledColumnLattice v m (d.val / c) := by
  ext b
  have hb := mirabolicColumnAnnihilator_scaled_iff v c b.toAdd
  rw [ofAdd_toAdd] at hb
  change b ∈ mirabolicColumnAnnihilator v (mirabolicScaledColumnLattice v m c) ↔ _
    at hb
  rw [hb, mem_mirabolicScaledColumnLattice_iff v _ (div_ne_zero d.ne_zero hc), hd]
  simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_div]
  exact forall_congr' fun _ => (le_div_iff₀ (norm_pos_iff.mpr hc)).symm

theorem mirabolicColumnAnnihilator_lattice_involutive (c : Fv) (hc : c ≠ 0) :
    mirabolicColumnAnnihilator v
        (mirabolicColumnAnnihilator v (mirabolicScaledColumnLattice v m c)) =
      mirabolicScaledColumnLattice v m c := by
  obtain ⟨d, hd⟩ := Place.exists_dual_radius v
  rw [mirabolicColumnAnnihilator_lattice v c hc d hd,
    mirabolicColumnAnnihilator_lattice v _ (div_ne_zero d.ne_zero hc) d hd]
  congr 1
  field_simp [hc, d.ne_zero]

theorem isCompact_mirabolicColumnAnnihilator_lattice (c : Fv) (hc : c ≠ 0) :
    IsCompact (mirabolicColumnAnnihilator v (mirabolicScaledColumnLattice v m c) : Set (Multiplicative (Fin m → Fv))) := by
  obtain ⟨d, hd⟩ := Place.exists_dual_radius v
  rw [mirabolicColumnAnnihilator_lattice v c hc d hd]
  exact isCompact_mirabolicScaledColumnLattice v _

theorem isOpen_mirabolicColumnAnnihilator_lattice (c : Fv) (hc : c ≠ 0) :
    IsOpen (mirabolicColumnAnnihilator v (mirabolicScaledColumnLattice v m c) : Set (Multiplicative (Fin m → Fv))) := by
  obtain ⟨d, hd⟩ := Place.exists_dual_radius v
  rw [mirabolicColumnAnnihilator_lattice v c hc d hd]
  exact isOpen_mirabolicScaledColumnLattice v _ (div_ne_zero d.ne_zero hc)

/-- Small scaled lattices form a neighborhood basis at the identity column. -/
theorem exists_mirabolicScaledColumnLattice_subset_nhds {S : Set (Multiplicative (Fin m → Fv))} (hS : S ∈ 𝓝 1) :
    ∃ c : Fv, c ≠ 0 ∧ (mirabolicScaledColumnLattice v m c : Set (Multiplicative (Fin m → Fv))) ⊆ S := by
  let S' : Set (Fin m → Fv) := fun x => Multiplicative.ofAdd x ∈ S
  have hS' : S' ∈ 𝓝 (0 : Fin m → Fv) := hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS'
  obtain ⟨c, hcpos, hcε⟩ := NormedField.exists_norm_lt (α := Fv) hε
  have hc := norm_pos_iff.mp hcpos
  refine ⟨c, hc, fun b hb => hball ?_⟩
  change b.toAdd ∈ Metric.ball (0 : Fin m → Fv) ε
  rw [Metric.mem_ball, dist_zero_right]
  exact ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2
    ((mem_mirabolicScaledColumnLattice_iff v c hc b).1 hb)).trans_lt hcε

/-- Any finite set of columns is contained in one compact column lattice. -/
theorem exists_mirabolicScaledColumnLattice_contains_finset
    (S : Finset (Multiplicative (Fin m → Fv))) :
    ∃ c : Fv, c ≠ 0 ∧ ∀ b ∈ S, b ∈ mirabolicScaledColumnLattice v m c := by
  classical
  let bounds : Finset ℝ := insert 0 (S.image (fun b => ‖b.toAdd‖))
  let M := bounds.max' (Finset.insert_nonempty _ _)
  obtain ⟨c, hbig⟩ := NormedField.exists_lt_norm (α := Fv) M
  have hM : 0 ≤ M := bounds.le_max' _ (Finset.mem_insert_self _ _)
  have hc := norm_pos_iff.mp (hM.trans_lt hbig)
  refine ⟨c, hc, fun b hb => ?_⟩
  have hNorm : ‖b.toAdd‖ ≤ ‖c‖ :=
    (bounds.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb, rfl⟩))).trans hbig.le
  exact (mem_mirabolicScaledColumnLattice_iff v c hc _).2
    ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).1 hNorm)

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
