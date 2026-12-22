/- SPDX-License-Identifier: MIT -/
module

import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.KempeRegev.Verifier

/-!
# Small-register checks for the physical three-local verifier

Two identity gates give exact acceptance with an output-one witness and exact
rejection when the output bit is initialized to zero. The illegal clock word
is tested both in the energy estimate and in the actual off-diagonal entry.
-/

set_option autoImplicit false

open Finset
open scoped Matrix Kronecker BigOperators ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev.KempeRegev

noncomputable section

private def idGate : Gate 2 where
  sites := univ
  card_le := by simp
  matrix := 1

private def idCircuit (T : ℕ) : Circuit T 2 := fun _ => idGate

private theorem gateId : idGate.onRegister = 1 := by
  change lift _ 1 = 1
  apply inflate_one

private theorem idPrefix {T : ℕ} (t : Fin (T + 1)) :
    circuitPrefix (idCircuit T) t = 1 := by
  have h (k : ℕ) : prefixNat (idCircuit T) k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [prefixNat]
      split
      · simp [idCircuit, gateId, ih]
      · exact ih
  exact h t.val

private def goodWord : Data 2 := fun j => if j = 1 then 1 else 0
private def goodWitness : Data 2 → ℂ := Pi.single goodWord 1

private theorem goodInput : isVerifierInput ({0} : Finset (Fin 2)) goodWitness := by
  classical
  intro x hx
  have hne : x ≠ goodWord := by
    rintro rfl
    apply hx
    intro j hj
    obtain rfl := mem_singleton.mp hj
    rfl
  simp [goodWitness, hne]

private theorem single_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    vectorNormSq (Pi.single x (1 : ℂ)) = 1 := by
  rw [vectorNormSq, sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

private theorem goodAccept : verifierAcceptMass (idCircuit 2) 1 goodWitness = 1 := by
  rw [verifierAcceptMass, idPrefix, Matrix.one_mulVec]
  have h : (fun x : Data 2 => if x 1 = 1 then goodWitness x else 0) = goodWitness := by
    funext x
    by_cases hx : x = goodWord
    · subst x
      simp [goodWord]
    · simp [goodWitness, hx]
  rw [h]
  exact single_mass goodWord

private theorem badAccept (w : Data 2 → ℂ) (hw : isVerifierInput {1} w) :
    verifierAcceptMass (idCircuit 2) 1 w = 0 := by
  rw [verifierAcceptMass, idPrefix, Matrix.one_mulVec, vectorNormSq]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : x 1 = 1
  · have hz : w x = 0 := hw x fun h => by simpa [hx] using h 1 (mem_singleton_self 1)
    simp [hx, hz]
  · simp [hx]

private theorem badPromise (w : Data 2 → ℂ) (hw : isVerifierInput {1} w) :
    verifierAcceptMass (idCircuit 2) 1 w ≤ 0 * vectorNormSq w := by
  simp [badAccept w hw]

private def brokenClock : Clock 2 := fun i => if i = 0 then 0 else 1
private def brokenBasis : Basis 2 2 := (brokenClock, goodWord)

-- Both branches of the complete 3-local finite verifier on actual qubits.
example : energy (threeVerifierHamiltonian (by decide) (idCircuit 2) {0} 1 0)
    (historyOf (idCircuit 2) goodWitness) = 0 := by
  have h := three_local_verifier_history_energy (by decide) (idCircuit 2) {0} 1 0
    goodWitness goodInput (single_mass goodWord)
  simpa [goodAccept] using h

private theorem twoGateExample_scale (a : Fin 2) :
    computationalBudget 2 ({a} : Finset (Fin 2)) + rejectionRate 2 0 / 2 +
      2 * (computationalBudget 2 ({a} : Finset (Fin 2))) ^ 2 / rejectionRate 2 0 ≤ 16207 := by
  norm_num [computationalBudget, rejectionRate]

example : ∃ i : Basis 2 2,
    (threeVerifierHamiltonian_hermitian (by decide) (idCircuit 2) {0} 1 16207).eigenvalues i ≤ 0 := by
  obtain ⟨_, _, _, hYes, _⟩ := three_local_verifier_spectral_promise (by decide) (idCircuit 2) {0} 1
    1 0 16207 (by norm_num) (by norm_num) (by norm_num) (twoGateExample_scale 0)
  simpa using hYes goodWitness goodInput (single_mass goodWord) (by rw [goodAccept])

example (i : Basis 2 2) : (1 / 450 : ℝ) ≤
    (threeVerifierHamiltonian_hermitian (by decide) (idCircuit 2) {1} 1 16207).eigenvalues i := by
  obtain ⟨_, _, _, _, hNo⟩ := three_local_verifier_spectral_promise (by decide) (idCircuit 2) {1} 1
    1 0 16207 (by norm_num) (by norm_num) (by norm_num) (twoGateExample_scale 1)
  have h := hNo badPromise i
  norm_num [rejectionRate] at h
  exact h

example : ¬ IsLegal brokenClock ∧ (1 / 450 : ℝ) ≤
    energy (threeVerifierHamiltonian (by decide) (idCircuit 2) {1} 1 16207)
      (Pi.single brokenBasis 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    have hv : Violation (0 : Fin (2 - 1)) brokenClock := ⟨rfl, rfl⟩
    exact unary_no_violation 0 t (ht ▸ hv)
  · have h := three_local_verifier_full_space_soundness (by decide) (idCircuit 2) {1} 1
      0 16207 (by norm_num) (by norm_num) badPromise (twoGateExample_scale 1) (Pi.single brokenBasis 1)
    rw [single_mass, mul_one] at h
    norm_num [rejectionRate] at h
    exact h

-- A published-surface regression: the true three-local matrix has a
-- nonzero entry between the legal 00 and illegal 01 clock words.
example (J : ℝ) : threeVerifierHamiltonian (by decide) (idCircuit 2) ∅ 1 J
    (brokenClock, goodWord) (unary 0, goodWord) = -(1 / 2 : ℂ) := by
  classical
  let p : Basis 2 2 := (brokenClock, goodWord)
  let q : Basis 2 2 := (unary 0, goodWord)
  let g := idGate
  have hne : p ≠ q := by
    intro h
    have hh := congrArg (fun z : Basis 2 2 => z.1 (1 : Fin 2)) h
    simp [p, q, brokenClock, unary] at hh
  have hc : clockChecksThree 2 2 p q = 0 := by
    simp [clockChecksThree, Matrix.sum_apply, orderedPenalty, coordinateMask, hne]
  have hd (k : Fin 2) : propagationDiagonal 2 k p q = 0 := by simp [propagationDiagonal, hne]
  have hout : readoutPenalty (by decide : 0 < 2) (1 : Fin 2) p q = 0 := by
    simp [readoutPenalty, endpointBitPenalty, hne]
  have hs₀ : (splitPair ({0} : Finset (Fin 2)) g.sites p).2 ≠
      (splitPair ({0} : Finset (Fin 2)) g.sites q).2 := by
    intro h
    have hh := congrFun (congrArg Prod.fst h) ⟨1, by simp⟩
    change brokenClock 1 = unary 0 (1 : Fin 2) at hh
    simp [brokenClock, unary] at hh
  have hs₁ : (splitPair ({1} : Finset (Fin 2)) g.sites p).2 =
      (splitPair ({1} : Finset (Fin 2)) g.sites q).2 := by
    apply Prod.ext
    · funext j
      have hj : j.val ≠ (1 : Fin 2) := fun h => j.property (mem_singleton.mpr h)
      have h0 : j.val = 0 := by
        apply Fin.ext
        have ht := j.val.isLt
        have hz : j.val.val ≠ 1 := fun e => hj (Fin.ext e)
        change j.val.val = 0
        omega
      change brokenClock j.val = unary 0 j.val
      rw [h0]
      rfl
    · rfl
  have hhop₀ : unguardedHop (0 : Fin 2) (idCircuit 2 0) p q = 0 := by
    change unguardedHop (0 : Fin 2) g p q = 0
    simp [unguardedHop, liftPair, inflate_apply, hs₀]
  have hhop₁ : unguardedHop (1 : Fin 2) (idCircuit 2 1) p q = -(1 / 2 : ℂ) := by
    change unguardedHop (1 : Fin 2) g p q = _
    let s : Finset (Fin 2) := {1}
    let i : {k // k ∈ s} := ⟨1, by simp [s]⟩
    have hp1 : ((splitPair s g.sites p).1).1 i = 1 := rfl
    have hq0 : ((splitPair s g.sites q).1).1 i = 0 := rfl
    have hu : ((splitPair s g.sites p).1).2 = ((splitPair s g.sites q).1).2 := rfl
    have hg : g.matrix.val = (1 : Op (On g.sites)) := rfl
    change (inflate (splitPair s g.sites) ((-(1 / 2) : ℂ) •
      ((localLadder 1 ⊗ₖ g.matrix.val) + (localLadder 1 ⊗ₖ g.matrix.val)ᴴ))) p q = _
    rw [inflate_apply, ite_eq_left hs₁]
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, localLadder,
      hp1, hq0, hu, hg, i, Matrix.one_apply]
  change threeVerifierHamiltonian (by decide) (idCircuit 2) ∅ 1 J p q = _
  simp [threeVerifierHamiltonian, computationalThree, Fin.sum_univ_two,
    unguardedPropagation, hc, hd, hout, hhop₀, hhop₁]

end
