module

public import TruthMines.Results.LiftComposition.Compile
public import TruthMines.Results.LiftComposition.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Transfer on physical qubits, including normalization after reconstruction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {R T : Type} [Fintype R] [Fintype T] {m h k : ℕ}

namespace Replacement
open TruthMines.Results.LiftComposition.Frame

variable (H : Replacement R T m h k)

theorem measured_state {ψ : Layout R (Bits m) → ℂ} (hψ : unit ψ) :
    H.measured.state (analysis (globalRead R m) ψ) := by
  refine ⟨(preserve_norm (tensor_columns (read_columns m)) ψ).trans hψ,?_⟩
  intro a ω
  cases a <;> exact lift_slice (Frame.read m) ψ _ ω

theorem recover {v : Site R → Record m → ℂ} (hv : H.measured.legal v) :
    ∃ u : Site R → Bits m → ℂ, (∀ a, unit (u a)) ∧
      analysis (globalRead R m) (tensor u) = tensor v := by
  have he (a : Site R) : v a ∈ LinearMap.range (analysis (Frame.read m)) := by
    have hh := (hv a).2
    cases a <;> exact hh
  choose u hu using he
  refine ⟨u,fun a => ?_,?_⟩
  · have h := preserve_norm (read_columns m) (u a)
    rw [hu] at h
    exact h.symm.trans (hv a).1
  unfold globalRead
  rw [lift_tensor]
  exact congrArg tensor (funext hu)

private theorem record_size (h : ℕ) : Fintype.card (Record h) = 6^h := by
  simp [Record, Outcome]

theorem lift [Nonempty R] (hh : 0 < h) {ψ : Layout R (Bits m) → ℂ} (hψ : unit ψ) :
    ∃ u : Site R → Bits m → ℂ, (∀ a, unit (u a)) ∧ unit (tensor u) ∧
        H.energy (crossed R) (tensor u) ≤ H.energy (parallel R) ψ +
          4 * 3^k * Real.sqrt (h * Real.log 6 / Fintype.card (Part R)) := by
  have hu : 2 ≤ Fintype.card (Record h) := by
    rw [record_size]
    have hs : (6:ℕ)^1 ≤ 6^h := Nat.pow_le_pow_right (by decide) hh
    exact le_trans (by decide : (2:ℕ) ≤ 6^1) hs
  obtain ⟨v,hv,he⟩ := Sheet.transfer H.measured (3^k) (by positivity) hu
    H.measured_bound _ (H.measured_state hψ) (crossed R)
  obtain ⟨u,h,hg⟩ := H.recover hv
  refine ⟨u,h,tensor_unit u h,?_⟩
  rw [← H.measured.product_eq hv, ← hg,energy_eq,energy_eq,
    record_size,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he
  exact he

end Replacement

end TruthMines.Results.LiftComposition
