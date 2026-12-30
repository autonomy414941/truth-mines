module

public import TruthMines.Results.DigitIndependence.Directions
public import TruthMines.Results.DigitIndependence.Tables

/-!
# Blocks and coefficient rings in the field of sequences
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable [Sampling] {x : Limit} {u : ℕ → ℚ} {w : Place ℚ} {c : ℝ}

theorem value_inv (h : Moderate u) : value u⁻¹ = (value u)⁻¹ := by
  by_cases hn : atScale u = 0
  · rw [(value_eq_zero h).mpr hn,inv_zero,value_eq_zero (moderate_inv h)]
    rw [← map_zero atScale]
    apply atScale_eq.mpr
    filter_upwards [atScale_eq.mp (hn.trans (map_zero _).symm)] with n he
    simp [he]
  have h0 := mt (value_eq_zero h).mp hn
  apply mul_left_cancel₀ h0
  rw [mul_inv_cancel₀ h0, ← value_mul h (moderate_inv h),← value_one,
    value_eq (h.mul (moderate_inv h)) (show Moderate (1 : ℕ → ℚ) from Moderate.const 1)]
  apply atScale_eq.mpr
  filter_upwards [ne_along hn] with n he
  simp [he]

/-- All rational blocks of linear logarithmic height on the sampling scales. -/
def blocks : IntermediateField ℚ Limit where
  carrier := {x | ∃ u : ℕ → ℚ, Moderate u ∧ value u = x}
  zero_mem' := ⟨0,Moderate.const 0,value_zero⟩
  one_mem' := ⟨1,Moderate.const 1,value_one⟩
  add_mem' := by
    rintro x y ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,hu.add hv,value_add hu hv⟩
  mul_mem' := by
    rintro x y ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,hu.mul hv,value_mul hu hv⟩
  inv_mem' := by
    rintro x ⟨u,hu,rfl⟩
    exact ⟨_,moderate_inv hu,value_inv hu⟩
  algebraMap_mem' a := by rw [eq_ratCast]; exact ⟨_,Moderate.const a,value_const a⟩

theorem mem_blocks : x ∈ blocks ↔ ∃ u : ℕ → ℚ, Moderate u ∧ value u = x := Iff.rfl

theorem InBand.block {P : ℝ → ℝ → Prop} (h : InBand w P x) : x ∈ blocks := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨_,coeff_moderate (band_coeff hu),rfl⟩

def alongLine (w : Place ℚ) (c : ℝ) : Submonoid (ℕ → ℚ) where
  carrier := {u | u ∈ shifts ℚ ∧ line c (rate realPlace u) (rate w u)}
  one_mem' := by
    refine ⟨(shifts ℚ).one_mem,?_⟩
    change line c (rate realPlace (fun _ => 1)) (rate w (fun _ => 1))
    simp [rate_const,line]
  mul_mem' := by
    rintro u v ⟨hu,ha⟩ ⟨hv,hb⟩
    refine ⟨(shifts ℚ).mul_mem hu hv, ?_⟩
    unfold line at *
    rw [shift_rate_mul _ hu hv,shift_rate_mul _ hu hv,ha,hb,mul_add]

/-- The subalgebra consists exactly of evaluations of finite sums
over this multiplicative family. -/
structure Generated (R : Subalgebra ℚ Limit) (S : Submonoid (ℕ → ℚ)) : Prop where
  le : S ≤ shifts ℚ
  mem : ∀ {x : Limit}, x ∈ R ↔ ∃ u ∈ coeffOn S, value u = x

theorem generated_line (w : Place ℚ) (c : ℝ) : Generated (sums w c) (alongLine w c) :=
  ⟨fun _ h => h.1, Iff.rfl⟩

/-- All finite sums of shifts, with no restriction on direction. -/
def allSums : Subalgebra ℚ Limit where
  carrier := {x | InBand realPlace (fun _ _ => True) x}
  zero_mem' := InBand.zero
  one_mem' := by simpa using InBand.rat (w := realPlace) (P := fun _ _ => True) trivial 1
  add_mem' hx hy := InBand.add hx hy
  mul_mem' hx hy := InBand.mul hx hy fun _ _ _ _ _ _ => trivial
  algebraMap_mem' a := by rw [eq_ratCast]; exact InBand.rat trivial _

theorem generated_all : Generated allSums (shifts ℚ) := by
  refine ⟨le_rfl,fun {x} => ?_⟩
  change InBand realPlace (fun _ _ => True) x ↔ ∃ u ∈ coeff ℚ, value u = x
  simp only [InBand,band,coeff,coeffOn,and_true]
  rfl

theorem InBand.all {P : ℝ → ℝ → Prop} (h : InBand w P x) : x ∈ allSums := by
  obtain ⟨u,hu,rfl⟩ := h
  exact generated_all.mem.mpr ⟨_,band_coeff hu,rfl⟩

theorem all_le_blocks : allSums ≤ blocks.toSubalgebra :=
  fun _ h => InBand.block (w := realPlace) (P := fun _ _ => True) h

theorem sums_le_all (w : Place ℚ) (c : ℝ) : sums w c ≤ allSums :=
  fun _ h => (mem_sums.mp h).all

theorem limits_mono {R T : Subalgebra ℚ Limit} (h : R ≤ T) : limits R ≤ limits T := by
  rintro x ⟨u,hu,hu'⟩
  exact ⟨_,fun i => h (hu i),hu'⟩

end TruthMines.DigitIndependence
