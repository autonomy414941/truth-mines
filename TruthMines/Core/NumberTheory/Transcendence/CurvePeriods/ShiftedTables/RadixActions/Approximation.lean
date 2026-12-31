module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.SampledLevels
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ResidueAction

/-!
# Multiplication at fixed precision

A single approximant at precision w + KH acts on all observed spaces
of degree at most K at precision w. It raises the ordinary degree by its
degree budget, and the multiplicity allowed for positions by just one.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence

variable {F : IntermediateField ℚ ℂ}

variable [Sampling] {ι κ : Type} [Fintype κ] {B : Finset Radix}
    {x : ι → ℕ → ℚ} {f : κ → Positions} {w H : ℝ} {a : ℂ} {d k m : ℕ}

/-- An approximation with a finite list of available shift positions. -/
def ApproxAt (F : IntermediateField ℚ ℂ) (B : Finset Radix) (x : ι → ℕ → ℚ) (f : κ → Positions) (d : ℕ)
    (a : ℂ) (w : ℝ) : Prop :=
  ∃ z ∈ level F x d * shiftSpan F B f, (fun _ : ℕ => a) - z ∈ growth (-w)

omit [Fintype κ] in
theorem common_positions {I : Type} [Fintype I] {y : I → ℂ}
    (h : ∀ i, ShiftApprox F B x d (y i)) (w : ℝ) :
    ∃ S : Finset Positions, ∀ i, ApproxAt F B x (fun j : S => j.val) d (y i) w := by
  choose z hz he using fun i => h i w
  obtain ⟨S, hS⟩ := finite_shifts hz
  exact ⟨S, fun i => ⟨_, hS i, he i⟩⟩

theorem ApproxAt.acts (h : ApproxAt F B x f d a w)
    (hx : generators F x ≤ (growth H).restrictScalars F)
    (hc : ∀ b ∈ B, complexify b.clock ∈ parameters F x) :
    Acts F x (ResidueFamily.digits B f) w d 1 (fun _ => a) := by
  obtain ⟨z, hz, he⟩ := h
  refine Acts.approx ?_ he
  apply Acts.of_basis
  intro m i
  have ha := Submodule.mul_mem_mul (level_one F x 0) (mem_residueSpan (F := F) B f i)
  rw [one_mul] at ha
  have hh := multiply_shift hx hc w (Submodule.mul_mem_mul ha hz)
  rw [zero_add] at hh
  exact hh

variable {C : ℝ} {R : ResidueFamily C}

omit [Fintype κ] in
theorem Acts.sampled {W : ℝ} (h : Acts F x R W d 1 (fun _ => a))
    (hx : generators F x ≤ (growth H).restrictScalars F) (hW : w + k * H ≤ W) :
    ∀ u ∈ observed F R x w k m, a • u ∈ observed F R x w (k + d) (m + 1) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨p,hp,t,ht,he⟩ := Submodule.mem_sup.mp (h.extend hx hW hv)
  refine ⟨p,hp,?_⟩
  have ha : v * (fun _ => a) = a • v := by ext; simp [mul_comm]
  change sample w p = a • sample w v
  rw [← map_smul, ← ha]
  apply sample_eq.mpr
  rw [← he, sub_add_eq_sub_sub, sub_self, zero_sub]
  exact (growth (-w)).neg_mem ht

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
