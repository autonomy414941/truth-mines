module

public import TruthMines.Results.BitConsensus.Execution

/-!
# Safety for the concrete protocol

A returned state remains returned across every later step.
Combining this fact with the evidence invariant allows the
trace theorems to apply to every deterministic run.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

variable {hk : 0 < k} {input : Input k} {σ : Schedule k}

theorem done_state (h : (protocol hk).Returns input σ t i v) :
    pc hk input σ t i = .done v := by
  change next hk (pc hk input σ t i) = .done v at h
  cases e : pc hk input σ t i with
  | scan z n w todo buf => cases todo <;> simp [e,next] at h
  | put => simp [e,next] at h
  | done z => simp [e,next] at h; rw [h]

theorem remains (h : pc hk input σ t i = .done v) (le : t ≤ u) :
    pc hk input σ u i = .done v := by
  induction u,le using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    by_cases eq : i = σ u
    · subst i
      rw [own,ih]
      rfl
    rw [other eq,ih]

theorem chosen (h : (protocol hk).Returns input σ t i v) :
    (trace hk input σ).Chosen i v t := by
  have inv := record hk input σ t i
  have eq := done_state h
  rw [eq] at inv
  refine ⟨inv,?_⟩
  intro b u lo _ hw he
  change σ u = i at he
  simp [trace,he,remains eq lo,Local.posts] at hw

theorem safe (hk : 0 < k) : (protocol hk).Safe := by
  intro input σ t i v ret
  have valid := law hk input σ
  exact ⟨valid.participation hk (initial_balanced hk) (chosen ret),
    fun _ _ _ ret' => valid.agreement hk (chosen ret) (chosen ret')⟩

end TruthMines.Results.BitConsensus
