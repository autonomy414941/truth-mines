module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CliffordEvolution

/-! Pauli label updates are genuinely local to the selected gates. These
facts use the actual full wire-partitioned layers, including their
identity padding, and not a simplified noise model. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

private theorem hadamardLeft_ne_one : gateHadamardLeft ≠ 1 := by
  intro h
  have hh := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
    M (0,0) (1,0)) h
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ))))
  simp [gateHadamardLeft, hadamard1Q, hne] at hh

private theorem hadamardLeft_ne_cnot : gateHadamardLeft ≠ gateCtrl1 pauliXMat := by
  intro h
  have hh := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
    M (0,0) (1,0)) h
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ))))
  simp [gateHadamardLeft, hadamard1Q, gateCtrl1, hne] at hh

private theorem cnot_ne_one : gateCtrl1 pauliXMat ≠ 1 := by
  intro h
  have hh := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
    M (1,1) (1,0)) h
  simp [gateCtrl1, pauliXMat, SinglePauli.mat] at hh

theorem gateBellConj_identity {n : ℕ} (g : ABNTwoQubitGate n) (hI : g.U=1)
    (Q : Fin n → ABNBellLabel) : gateBellConj g Q = Q := by
  unfold gateBellConj
  simp [hI, Ne.symm hadamardLeft_ne_one, Ne.symm cnot_ne_one]

theorem gateBellConj_outside {n : ℕ} (g : ABNTwoQubitGate n)
    (Q : Fin n → ABNBellLabel) (u : Fin n) (h₁ : u≠g.j₁) (h₂ : u≠g.j₂) :
    gateBellConj g Q u = Q u := by
  unfold gateBellConj
  split_ifs <;> simp [Function.update_of_ne, h₁,h₂]

theorem gateBellConj_hadamard {n : ℕ} (g : ABNTwoQubitGate n)
    (hH : g.U=gateHadamardLeft) (Q : Fin n → ABNBellLabel) :
    gateBellConj g Q g.j₁ = bellHadamardLabel (Q g.j₁) ∧
      gateBellConj g Q g.j₂ = Q g.j₂ := by
  simp [gateBellConj, hH, Function.update_of_ne, Ne.symm g.hne]

theorem gateBellConj_cnot {n : ℕ} (g : ABNTwoQubitGate n)
    (hC : g.U=gateCtrl1 pauliXMat) (Q : Fin n → ABNBellLabel) :
    gateBellConj g Q g.j₁ = bellCnotControl (Q g.j₁) (Q g.j₂) ∧
      gateBellConj g Q g.j₂ = bellCnotTarget (Q g.j₁) (Q g.j₂) := by
  simp [gateBellConj, hC, Ne.symm hadamardLeft_ne_cnot, Function.update_of_ne, g.hne]

private theorem gateBellConj_pair_congr {n : ℕ} (g : ABNTwoQubitGate n)
    (Q V : Fin n → ABNBellLabel) (h₁ : Q g.j₁=V g.j₁) (h₂ : Q g.j₂=V g.j₂)
    (u : Fin n) (hu : u=g.j₁ ∨ u=g.j₂) : gateBellConj g Q u = gateBellConj g V u := by
  rcases hu with rfl | rfl <;> unfold gateBellConj <;> split_ifs <;>
    simp [h₁,h₂,Function.update_of_ne,g.hne,Ne.symm g.hne]

theorem layerBellConj_append {n : ℕ} (gs hs : List (ABNTwoQubitGate n)) (Q : Fin n → ABNBellLabel) :
    layerBellConj (gs++hs) Q = layerBellConj gs (layerBellConj hs Q) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [layerBellConj,ih]

theorem layerBellConj_outside {n : ℕ} (gs : List (ABNTwoQubitGate n)) (Q : Fin n → ABNBellLabel)
    (u : Fin n) (h : ∀ g ∈ gs, u ≠ g.j₁ ∧ u ≠ g.j₂) :
    layerBellConj gs Q u = Q u := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gateBellConj g (layerBellConj gs Q) u = Q u
    rw [gateBellConj_outside g _ _ (h g List.mem_cons_self).1 (h g List.mem_cons_self).2]
    exact ih (fun k hk => h k (List.mem_cons_of_mem g hk))

/-- An actual wire whose only incident gates are identity padding has
unchanged Pauli label. -/
theorem layerBellConj_idle_wire {n : ℕ} (gs : List (ABNTwoQubitGate n))
    (Q : Fin n → ABNBellLabel) (u : Fin n)
    (h : ∀ g ∈ gs, u=g.j₁ ∨ u=g.j₂ → g.U=1) :
    layerBellConj gs Q u = Q u := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gateBellConj g (layerBellConj gs Q) u = Q u
    by_cases hu : u=g.j₁ ∨ u=g.j₂
    · rw [gateBellConj_identity g (h g List.mem_cons_self hu)]
      exact ih (fun k hk => h k (List.mem_cons_of_mem g hk))
    · push Not at hu
      rw [gateBellConj_outside g _ _ hu.1 hu.2]
      exact ih (fun k hk => h k (List.mem_cons_of_mem g hk))

/-- In a full disjoint layer, only the unique incident gate can modify
the two attached labels, and it sees the original labels on those wires. -/
theorem layerBellConj_onGate {n : ℕ} {gs : List (ABNTwoQubitGate n)}
    (hL : IsWirePartitionLayer gs) {g : ABNTwoQubitGate n} (hg : g∈gs)
    (Q : Fin n → ABNBellLabel) (u : Fin n) (hu : u=g.j₁ ∨ u=g.j₂) :
    layerBellConj gs Q u = gateBellConj g Q u := by
  obtain ⟨L₁,L₂,rfl⟩ := List.append_of_mem hg
  have hdisj_of_wire : ∀ w : Fin n, (w = g.j₁ ∨ w = g.j₂) →
      (∀ h ∈ L₁, w ≠ h.j₁ ∧ w ≠ h.j₂) ∧ (∀ h ∈ L₂, w ≠ h.j₁ ∧ w ≠ h.j₂) := by
    intro w hw
    have hcount := hL.2 w
    rw [List.filter_append, List.length_append, List.filter_cons] at hcount
    have htrue : decide (w = g.j₁ ∨ w = g.j₂) = true := decide_eq_true hw
    rw [htrue] at hcount
    simp only [↓reduceIte, List.length_cons] at hcount
    have hlen1 : (L₁.filter fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 0 := by omega
    have hlen2 : (L₂.filter fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 0 := by omega
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hlen1 hlen2
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · have hf := hlen1 h hh
      rw [decide_eq_true_eq] at hf; tauto
    · have hf := hlen2 h hh
      rw [decide_eq_true_eq] at hf; tauto
  rw [layerBellConj_append]
  change layerBellConj L₁ (gateBellConj g (layerBellConj L₂ Q)) u = _
  rw [layerBellConj_outside _ _ _ (hdisj_of_wire u hu).1]
  exact gateBellConj_pair_congr g _ _
    (layerBellConj_outside L₂ Q g.j₁ (hdisj_of_wire _ (Or.inl rfl)).2)
    (layerBellConj_outside L₂ Q g.j₂ (hdisj_of_wire _ (Or.inr rfl)).2) u hu

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
