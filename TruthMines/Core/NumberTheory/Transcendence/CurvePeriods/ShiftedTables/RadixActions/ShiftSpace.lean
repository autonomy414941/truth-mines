module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Radices

/-!
# Variable positions in approximants

We can use any finite sum of shifts in the prescribed bases. The
number of positions is allowed to depend on the requested precision.
Only the list of bases and the ordinary degree budget must be fixed.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence Filter

variable {F : IntermediateField ℚ ℂ}

variable {B C : Finset Radix} {ι κ : Type}

def shifts (F : IntermediateField ℚ ℂ) (B : Finset Radix) : Submodule F (ℕ → ℂ) :=
  Submodule.span F (Set.range fun s => complexify (shift B s))

theorem mem_shifts (B : Finset Radix) (s : Positions) : complexify (shift B s) ∈ shifts F B :=
  Submodule.subset_span (Set.mem_range_self _)

theorem one_le_shifts : 1 ≤ shifts F B := by
  rw [Submodule.one_le]
  simpa only [shift_zero, map_one] using mem_shifts (F := F) B 0

theorem shifts_mul : shifts F B * shifts F B ≤ shifts F B := by
  unfold shifts
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  dsimp only
  rw [← map_mul, ← shift_add]
  exact mem_shifts B _

theorem shifts_mono (h : B ⊆ C) : shifts F B ≤ shifts F C := by
  apply Submodule.span_mono
  rintro _ ⟨s, rfl⟩
  refine ⟨fun b => if b ∈ B then s b else 0, ?_⟩
  dsimp only
  congr 1
  funext n
  unfold shift
  rw [← Finset.prod_subset h (fun b _ hb => by simp [hb])]
  exact Finset.prod_congr rfl fun b hb => by simp [hb]

def shiftSpan (F : IntermediateField ℚ ℂ) (B : Finset Radix) (f : κ → Positions) : Submodule F (ℕ → ℂ) :=
  Submodule.span F (Set.range fun j => complexify (shift B (f j)))

private theorem directed_span (B : Finset Radix) :
    Monotone fun S : Finset Positions => shiftSpan F B (fun j : S => j.val) := by
  intro S T h
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨j.val, h j.property⟩, rfl⟩

private theorem shifts_le (B : Finset Radix) :
    shifts F B ≤ ⨆ S : Finset Positions, shiftSpan F B (fun j : S => j.val) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  apply Submodule.mem_iSup_of_mem ({s} : Finset Positions)
  apply Submodule.subset_span
  exact ⟨⟨s, Finset.mem_singleton_self _⟩, rfl⟩

theorem finite_shifts [Fintype ι] {M : Submodule F (ℕ → ℂ)} {x : ι → ℕ → ℂ}
    (h : ∀ i, x i ∈ M * shifts F B) :
    ∃ S : Finset Positions, ∀ i, x i ∈ M * shiftSpan F B (fun j : S => j.val) := by
  classical
  have hm : Monotone (fun S : Finset Positions => M * shiftSpan F B (fun j : S => j.val)) :=
    fun _ _ hab => mul_le_mul' le_rfl (directed_span B hab)
  have he (i : ι) : ∃ S : Finset Positions, x i ∈ M * shiftSpan F B (fun j : S => j.val) := by
    apply (Submodule.mem_iSup_of_directed _ hm.directed_le).mp
    rw [← Submodule.mul_iSup]
    exact (mul_le_mul' le_rfl (shifts_le B)) (h i)
  choose S hS using he
  exact ⟨Finset.univ.biUnion S, fun i =>
    hm (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) (hS i)⟩

variable [Sampling] {x : ι → ℕ → ℚ} {y : κ → ℕ → ℚ} {k l : ℕ} {a b : ℂ}

/-- Approximation of fixed filtered degree with unrestricted shifts. -/
def ShiftApprox (F : IntermediateField ℚ ℂ) (B : Finset Radix) (x : ι → ℕ → ℚ) (k : ℕ) (a : ℂ) : Prop :=
  ∀ w : ℝ, ∃ u ∈ level F x k * shifts F B, (fun _ : ℕ => a) - u ∈ growth (-w)

theorem ShiftApprox.plain
    (h : ∀ w : ℝ, ∃ u ∈ level F x k, (fun _ : ℕ => a) - u ∈ growth (-w)) :
    ShiftApprox F ∅ x k a := by
  intro w
  obtain ⟨u, hu, he⟩ := h w
  refine ⟨u, ?_, he⟩
  simpa only [mul_one] using Submodule.mul_mem_mul hu (Submodule.one_le.mp (one_le_shifts (F := F) (B := ∅)))

theorem ShiftApprox.mono (h : ShiftApprox F B x k a) (hBC : B ⊆ C)
    (hxy : Set.range x ⊆ Set.range y) (hkl : k ≤ l) : ShiftApprox F C y l a := by
  intro w
  obtain ⟨u, hu, he⟩ := h w
  exact ⟨u, (mul_le_mul' ((level_mono_coords hxy).trans (level_mono hkl)) (shifts_mono hBC)) hu, he⟩

theorem ShiftApprox.algebraic (x : ι → ℕ → ℚ) (a : F) :
    ShiftApprox F ∅ x 0 (a : ℂ) := by
  apply ShiftApprox.plain
  intro w
  refine ⟨fun _ => a, pow_le_level ?_, by rw [sub_self]; exact Submodule.zero_mem _⟩
  rw [pow_zero]
  exact Submodule.mem_one.mpr ⟨a, rfl⟩

theorem ShiftApprox.add (ha : ShiftApprox F B x k a) (hb : ShiftApprox F B x l b) :
    ShiftApprox F B x (max k l) (a + b) := by
  intro w
  obtain ⟨u, hu, he⟩ := ha w
  obtain ⟨v, hv, hf⟩ := hb w
  refine ⟨u + v, Submodule.add_mem _
    ((mul_le_mul' (level_mono (le_max_left k l)) le_rfl) hu)
    ((mul_le_mul' (level_mono (le_max_right k l)) le_rfl) hv), ?_⟩
  convert (growth (-w)).add_mem he hf using 1
  ext n
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem ShiftApprox.mul (ha : ShiftApprox F B x k a) (hb : ShiftApprox F B x l b) :
    ShiftApprox F B x (k + l) (a * b) := by
  intro w
  obtain ⟨u, hu, he⟩ := ha (max w 0)
  obtain ⟨v, hv, hf⟩ := hb w
  have huv := Submodule.mul_mem_mul hu hv
  rw [mul_mul_mul_comm] at huv
  refine ⟨u * v, (mul_le_mul' level_mul shifts_mul) huv, ?_⟩
  have hu' : u ∈ growth 0 := by
    have := (growth 0).sub_mem (growth.const a)
      (growth.mono (neg_nonpos.mpr (le_max_right _ _)) he)
    rwa [sub_sub_cancel] at this
  have h₁ := growth.mul (growth.mono (neg_le_neg (le_max_left w 0)) he) (growth.const b)
  have h₂ := growth.mul hu' hf
  rw [add_zero] at h₁
  rw [zero_add] at h₂
  convert (growth (-w)).add_mem h₁ h₂ using 1
  ext n
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  ring

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
