module

public import TruthMines.MahlerPeriods.SampledLevels

/-!
# Multiplication at fixed precision

A single approximant at precision w + KH acts on all observed spaces
of degree at most K at precision w. It raises the ordinary degree by its
degree budget, and the multiplicity allowed for positions by just one.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence

variable [Sampling] {ι κ : Type} [Fintype κ] {B : Finset Radix}
    {x : ι → ℕ → ℚ} {f : κ → Positions} {w H : ℝ} {a : ℂ} {d k m : ℕ}

/-- An approximation with a finite list of available shift positions. -/
def ApproxAt (B : Finset Radix) (x : ι → ℕ → ℚ) (f : κ → Positions) (d : ℕ)
    (a : ℂ) (w : ℝ) : Prop :=
  ∃ z ∈ level x d * shiftSpan B f, (fun _ : ℕ => a) - z ∈ growth (-w)

omit [Fintype κ] in
theorem common_positions {I : Type} [Fintype I] {y : I → ℂ}
    (h : ∀ i, ShiftApprox B x d (y i)) (w : ℝ) :
    ∃ S : Finset Positions, ∀ i, ApproxAt B x (fun j : S => j.val) d (y i) w := by
  choose z hz he using fun i => h i w
  obtain ⟨S, hS⟩ := finite_shifts hz
  exact ⟨S, fun i => ⟨_, hS i, he i⟩⟩

theorem ApproxAt.acts {W : ℝ} (h : ApproxAt B x f d a W)
    (hx : generators x ≤ (growth H).restrictScalars qbar)
    (hc : ∀ b ∈ B, complexify b.clock ∈ parameters x) (hW : w + k * H ≤ W) :
    ∀ u ∈ observed B x f w k m, a • u ∈ observed B x f w (k + d) (m + 1) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨z, hz, he⟩ := h
  have ha : sample w (v * z) = a • sample w v := by
    rw [← map_smul, eq_comm, sample_eq]
    have hmul := growth.mul he (show v ∈ growth (k * H) from product_growth hx hv)
    rw [sub_mul, mul_comm z] at hmul
    exact growth.mono (show -W + k * H ≤ -w by linarith) hmul
  obtain ⟨p, hp, t, ht, heq⟩ := Submodule.mem_sup.mp
    (multiply_shift hx hc w (Submodule.mul_mem_mul hv hz))
  refine ⟨p, hp, ?_⟩
  change sample w p = a • sample w v
  rwa [← heq, map_add, sample_eq_zero.mpr ht, add_zero] at ha

end TruthMines.MahlerPeriods
