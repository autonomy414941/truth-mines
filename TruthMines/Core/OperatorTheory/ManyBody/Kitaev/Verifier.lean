/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.InterpolationVariational

/-!
# Physical unary-clock verifier Hamiltonian

The verifier input is an arbitrary data amplitude vector with a designated
subset of ancillas set to zero. The circuit and register support are inherited
from the physical five-local unary-clock endpoint. The final output bit is
checked by a new two-site penalty, not by assuming a legal clock subspace.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

/-- An allowed input only has amplitudes on initialized data words. -/
def isVerifierInput (ancilla : Finset (Fin n)) (w : Data n → ℂ) : Prop :=
  ∀ x, ¬ initializedOn ancilla x → w x = 0

/-- The final physical clock bit is set precisely at the last legal time. -/
def lastClockBit (hT : 0 < T) : Fin T := ⟨T-1, by omega⟩

/-- The rejection penalty checks the last physical clock bit and the output bit. -/
def readoutPenalty (hT : 0 < T) (out : Fin n) : Op (Basis T n) :=
  endpointBitPenalty (lastClockBit hT) out 1 0

/-- The output check is supported on two qubit sites. -/
theorem readoutPenalty_local (hT : 0 < T) (out : Fin n) :
    IsLocal 2 (readoutPenalty hT out) :=
  endpointBitPenalty_local (lastClockBit hT) out 1 0

/-- The verifier's squared acceptance mass, homogeneous in the input amplitude. -/
def verifierAcceptMass (G : Circuit T n) (out : Fin n) (w : Data n → ℂ) : ℝ :=
  vectorNormSq (fun x => if x out = 1 then (circuitPrefix G (Fin.last T) *ᵥ w) x else 0)

/-- Clock, selected ancillas, gates, and the final output test. -/
abbrev VerifierTermIndex (T : ℕ) {n : ℕ} (ancilla : Finset (Fin n)) :=
  Fin (T-1) ⊕ ({j // j ∈ ancilla} ⊕ (Fin T ⊕ Unit))

/-- A genuine local term on the whole binary unary-clock register. -/
def verifierTerm (hT : 0 < T) (G : Circuit T n) (ancilla : Finset (Fin n)) (out : Fin n) :
    VerifierTermIndex T ancilla → Op (Basis T n)
  | .inl j => clockPenalty n j
  | .inr (.inl j) => inputPenalty hT j.val
  | .inr (.inr (.inl k)) => propagationTerm G k
  | .inr (.inr (.inr _)) => readoutPenalty hT out

/-- The unpadded physical verifier-to-Hamiltonian construction. -/
def verifierHamiltonian (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) : Op (Basis T n) :=
  ∑ q, verifierTerm hT G ancilla out q

theorem verifierTerm_posSemidef (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (q : VerifierTermIndex T ancilla) :
    (verifierTerm hT G ancilla out q).PosSemidef := by
  rcases q with j | j | k | u
  · exact endpointTerm_posSemidef hT G (.inl j)
  · exact endpointTerm_posSemidef hT G (.inr (.inl j.val))
  · exact endpointTerm_posSemidef hT G (.inr (.inr k))
  · exact endpointBitPenalty_posSemidef (lastClockBit hT) out 1 0

theorem verifierTerm_local (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (q : VerifierTermIndex T ancilla) :
    IsLocal 5 (verifierTerm hT G ancilla out q) := by
  rcases q with j | j | k | u
  · exact endpointTerm_local hT G (.inl j)
  · exact endpointTerm_local hT G (.inr (.inl j.val))
  · exact endpointTerm_local hT G (.inr (.inr k))
  · obtain ⟨S, R, A, hc, h⟩ := readoutPenalty_local hT out
    exact ⟨S, R, A, hc.trans (by decide), h⟩

theorem verifierHamiltonian_posSemidef (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) :
    (verifierHamiltonian hT G ancilla out).PosSemidef :=
  Matrix.posSemidef_sum _ fun q _ => verifierTerm_posSemidef hT G ancilla out q

/-- The exact target for physical completeness and full-space soundness.
No abstract path Hamiltonian or promised legal-clock subspace is used. -/
def VerifierCorrectness (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) : Prop :=
  (∀ w : Data n → ℂ, isVerifierInput ancilla w → vectorNormSq w = 1 →
    vectorNormSq (historyOf G w) = 1 ∧
      energy (verifierHamiltonian hT G ancilla out) (historyOf G w) =
        (1 - verifierAcceptMass G out w) / ((T : ℝ)+1)) ∧
  (∀ b : ℝ, 0 ≤ b → b < 1 →
    (∀ w : Data n → ℂ, isVerifierInput ancilla w →
      verifierAcceptMass G out w ≤ b * vectorNormSq w) →
    ∀ ψ : Basis T n → ℂ, ((1-b)/(25*((T : ℝ)+1)^2))*vectorNormSq ψ ≤
      energy (verifierHamiltonian hT G ancilla out) ψ)

private def rejectMask (out : Fin n) (v : Data n → ℂ) : Data n → ℂ :=
  fun x => if x out = 0 then v x else 0

private theorem lastClockBit_unary (hT : 0 < T) (t : Fin (T + 1)) :
    unary t (lastClockBit hT) = 1 ↔ t = Fin.last T := by
  unfold unary
  have ht := t.isLt
  change (if T - 1 < t.val then (1 : Fin 2) else 0) = 1 ↔ t = Fin.last T
  constructor
  · intro h
    split at h
    · apply Fin.ext
      change t.val = T
      omega
    · omega
  · rintro rfl
    simp [show T - 1 < T by omega]

private theorem readoutPenalty_cost (hT : 0 < T) (out : Fin n) (ψ : Basis T n → ℂ) :
    energy (readoutPenalty hT out) ψ =
      ∑ x : Clock T, if x (lastClockBit hT) = 1 then
        vectorNormSq (rejectMask out (dataSlice ψ x)) else 0 := by
  rw [readoutPenalty, endpointBitPenalty_cost]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x (lastClockBit hT) = 1
  · simp only [hx, true_and, ite_true, vectorNormSq, rejectMask, dataSlice]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y out = 0 <;> simp [hy]
  · simp [hx]

private theorem rejectMask_smul (out : Fin n) (a : ℝ) (v : Data n → ℂ) :
    rejectMask out (a • v) = a • rejectMask out v := by
  funext x
  by_cases h : x out = 0 <;> simp [rejectMask, h]

private theorem verifierAcceptMass_add_reject (G : Circuit T n) (out : Fin n) (w : Data n → ℂ) :
    verifierAcceptMass G out w +
      vectorNormSq (rejectMask out (circuitPrefix G (Fin.last T) *ᵥ w)) = vectorNormSq w := by
  rw [← vectorNormSq_unitary (prefix_unitary G (Fin.last T)) w]
  simp only [verifierAcceptMass, vectorNormSq, rejectMask, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h0 : x out = 0
  · simp [h0]
  · have h1 : x out = 1 := by
      have hx := (x out).isLt
      have hn : (x out).val ≠ 0 := fun eq => h0 (Fin.ext eq)
      exact Fin.ext (by change (x out).val = 1; omega)
    simp [h1]

private theorem readoutPenalty_history (hT : 0 < T) (G : Circuit T n) (out : Fin n)
    (w : Data n → ℂ) : energy (readoutPenalty hT out) (historyOf G w) =
      (vectorNormSq w - verifierAcceptMass G out w) / ((T : ℝ) + 1) := by
  classical
  let f (x : Clock T) : ℝ := if x (lastClockBit hT) = 1 then
    vectorNormSq (rejectMask out (dataSlice (historyOf G w) x)) else 0
  have hz : (∑ x : Clock T, f x) = ∑ x : Clock T, if IsLegal x then f x else 0 := by
    refine sum_congr rfl fun x _ => ?_
    by_cases h : IsLegal x
    · simp [h]
    · simp [h, f, historyOf_illegal G w x h, rejectMask, vectorNormSq]
  rw [readoutPenalty_cost]
  change (∑ x : Clock T, f x) = _
  rw [hz, sum_legal]
  simp only [f, lastClockBit_unary]
  rw [sum_ite_eq', ite_eq_left (mem_univ _), historyOf_legal, rejectMask_smul, vectorNormSq_smul_real,
    inv_pow, Real.sq_sqrt (by positivity)]
  have h := verifierAcceptMass_add_reject G out w
  rw [show vectorNormSq (rejectMask out (circuitPrefix G (Fin.last T) *ᵥ w)) =
    vectorNormSq w - verifierAcceptMass G out w by linarith, div_eq_mul_inv, mul_comm]

private theorem energy_zero_of_annihilates {ι : Type*} [Fintype ι] (A : Op ι) (v : ι → ℂ)
    (h : A *ᵥ v = 0) : energy A v = 0 := by
  simp [energy, h, overlap, dotProduct]

/-- The normalized legal history has only the final rejection energy. -/
theorem verifierHistory_correctness (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (w : Data n → ℂ)
    (hw : isVerifierInput ancilla w) (hunit : vectorNormSq w = 1) :
    vectorNormSq (historyOf G w) = 1 ∧
      energy (verifierHamiltonian hT G ancilla out) (historyOf G w) =
        (1 - verifierAcceptMass G out w) / ((T : ℝ) + 1) := by
  refine ⟨(historyOf_norm G w).trans hunit, ?_⟩
  classical
  rw [verifierHamiltonian, energy_sum]
  simp only [Fintype.sum_sum_type, verifierTerm]
  have hc : ∑ j : Fin (T - 1), energy (clockPenalty n j) (historyOf G w) = 0 :=
    sum_eq_zero fun j _ => energy_zero_of_annihilates _ _ (clockPenalty_historyOf_zero G w j)
  have hi : ∑ j : {j // j ∈ ancilla}, energy (inputPenalty hT j.val) (historyOf G w) = 0 := by
    refine sum_eq_zero fun j _ => energy_zero_of_annihilates _ _ (inputPenalty_historyOf_zero hT G w j ?_)
    intro x hx
    exact hw x fun hi => by simpa [hx] using hi j.val j.property
  have hp : ∑ k : Fin T, energy (propagationTerm G k) (historyOf G w) = 0 :=
    sum_eq_zero fun k _ => energy_zero_of_annihilates _ _ (propagationTerm_historyOf_zero G w k)
  rw [hc, hi, hp]
  simp [readoutPenalty_history, hunit]

private def allowedPart (ancilla : Finset (Fin n)) (v : Data n → ℂ) : Data n → ℂ := by
  classical
  exact fun x => if initializedOn ancilla x then v x else 0

private theorem allowedPart_input (ancilla : Finset (Fin n)) (v : Data n → ℂ) :
    isVerifierInput ancilla (allowedPart ancilla v) := by
  classical
  intro x hx
  simp [allowedPart, hx]

private theorem allowedPart_error (G : Circuit T n) (ancilla : Finset (Fin n)) (ψ : Basis T n → ℂ) :
    vectorNormSq (gauge G ψ 0 - allowedPart ancilla (gauge G ψ 0)) =
      selectedInputError G ψ ancilla := by
  classical
  simp only [vectorNormSq, selectedInputError]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : initializedOn ancilla x <;> simp [allowedPart, hx]

private theorem rejectMask_sub (out : Fin n) (v w : Data n → ℂ) :
    rejectMask out (v - w) = rejectMask out v - rejectMask out w := by
  funext x
  by_cases hx : x out = 0 <;> simp [rejectMask, hx]

private theorem rejectMask_norm_le (out : Fin n) (v : Data n → ℂ) :
    vectorNormSq (rejectMask out v) ≤ vectorNormSq v := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x out = 0 <;> simp [rejectMask, hx]

private theorem vectorNormSq_add_three_le {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    vectorNormSq (u + v + w) ≤ 3 * (vectorNormSq u + vectorNormSq v + vectorNormSq w) := by
  simp only [vectorNormSq, ← sum_add_distrib, mul_sum, Pi.add_apply]
  refine sum_le_sum fun x _ => ?_
  have ht : ‖u x + v x + w x‖ ≤ ‖u x‖ + ‖v x‖ + ‖w x‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [hs, sq_nonneg (‖u x‖ - ‖v x‖), sq_nonneg (‖u x‖ - ‖w x‖),
    sq_nonneg (‖v x‖ - ‖w x‖)]

private theorem readout_controls_final (hT : 0 < T) (out : Fin n) (ψ : Basis T n → ℂ) :
    vectorNormSq (rejectMask out (dataSlice ψ (unary (Fin.last T)))) ≤
      energy (readoutPenalty hT out) ψ := by
  rw [readoutPenalty_cost]
  have h := single_le_sum (f := fun x : Clock T =>
      if x (lastClockBit hT) = 1 then vectorNormSq (rejectMask out (dataSlice ψ x)) else 0)
    (by intro x _; split; exacts [vectorNormSq_nonneg _, le_rfl])
    (mem_univ (unary (Fin.last T)))
  simpa only [(lastClockBit_unary hT (Fin.last T)).2 rfl, ite_true] using h

private theorem verifier_energy_controls (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (ψ : Basis T n → ℂ) :
    illegalMass ψ + selectedInputError G ψ ancilla + (1 / 2) * stepError G ψ +
      vectorNormSq (rejectMask out (dataSlice ψ (unary (Fin.last T)))) ≤
        energy (verifierHamiltonian hT G ancilla out) ψ := by
  classical
  rw [verifierHamiltonian, energy_sum]
  simp only [Fintype.sum_sum_type, verifierTerm, Fintype.sum_unique]
  have ha : selectedInputError G ψ ancilla ≤
      ∑ j : {j // j ∈ ancilla}, energy (inputPenalty hT j.val) ψ := by
    change selectedInputError G ψ ancilla ≤
      ∑ j ∈ ancilla.attach, energy (inputPenalty hT j.val) ψ
    rw [Finset.sum_attach ancilla (fun j : Fin n => energy (inputPenalty hT j) ψ)]
    exact selected_input_controls_anchor hT G ψ ancilla
  linarith only [clock_controls_illegal ψ, ha, propagation_controls_steps G ψ,
    readout_controls_final hT out ψ]

/-- A rejecting verifier has inverse-square soundness on all physical
clock and data amplitudes, without a legal-clock promise. -/
theorem verifierHamiltonian_soundness (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hpromise : ∀ w : Data n → ℂ, isVerifierInput ancilla w →
      verifierAcceptMass G out w ≤ b * vectorNormSq w)
    (ψ : Basis T n → ℂ) :
    ((1 - b) / (25 * ((T : ℝ) + 1) ^ 2)) * vectorNormSq ψ ≤
      energy (verifierHamiltonian hT G ancilla out) ψ := by
  classical
  let N := (T : ℝ) + 1
  let E := energy (verifierHamiltonian hT G ancilla out) ψ
  let F := gauge G ψ
  let z := F 0
  let v := F (Fin.last T)
  let w := allowedPart ancilla z
  let U := circuitPrefix G (Fin.last T)
  let R := vectorNormSq (rejectMask out (dataSlice ψ (unary (Fin.last T))))
  have hcost : illegalMass ψ + vectorNormSq (z - w) + (1 / 2) * stepError G ψ + R ≤ E := by
    change illegalMass ψ + vectorNormSq (gauge G ψ 0 - allowedPart ancilla (gauge G ψ 0)) +
      (1 / 2) * stepError G ψ + R ≤ E
    rw [allowedPart_error]
    exact verifier_energy_controls hT G ancilla out ψ
  have hI₀ := illegalMass_nonneg ψ
  have hA₀ := vectorNormSq_nonneg (z - w)
  have hB₀ := stepError_nonneg G ψ
  have hR₀ : 0 ≤ R := vectorNormSq_nonneg _
  have hI : illegalMass ψ ≤ E := by linarith only [hcost, hA₀, hB₀, hR₀]
  have hA : vectorNormSq (z - w) ≤ E := by linarith only [hcost, hI₀, hB₀, hR₀]
  have hB : stepError G ψ ≤ 2 * E := by linarith only [hcost, hI₀, hA₀, hR₀]
  have hR : R ≤ E := by linarith only [hcost, hI₀, hA₀, hB₀]
  have hE : 0 ≤ E := hR₀.trans hR
  have hpath (i j : Fin (T + 1)) : vectorNormSq (F i - F j) ≤ 2 * (T : ℝ) * E := calc
    _ ≤ (T : ℝ) * stepError G ψ := path_displacement_bound F i j
    _ ≤ (T : ℝ) * (2 * E) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg T)
    _ = _ := by ring
  have hU : U ∈ Matrix.unitaryGroup (Data n) ℂ := prefix_unitary G _
  have hUV : U *ᵥ v = dataSlice ψ (unary (Fin.last T)) := by
    change U *ᵥ (Uᴴ *ᵥ dataSlice ψ (unary (Fin.last T))) = _
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hW : (1 - b) * vectorNormSq w ≤ 6 * N * E := by
    let a := rejectMask out (U *ᵥ v)
    let d := rejectMask out (U *ᵥ (z - v))
    let c := rejectMask out (U *ᵥ (w - z))
    have hsplit : rejectMask out (U *ᵥ w) = a + d + c := by
      simp only [a, d, c, Matrix.mulVec_sub, rejectMask_sub]
      abel
    have ha : vectorNormSq a ≤ E := by simpa only [a, hUV] using hR
    have hd : vectorNormSq d ≤ 2 * (T : ℝ) * E := calc
      _ ≤ vectorNormSq (U *ᵥ (z - v)) := rejectMask_norm_le _ _
      _ = vectorNormSq (z - v) := vectorNormSq_unitary hU _
      _ ≤ _ := hpath 0 (Fin.last T)
    have hc : vectorNormSq c ≤ E := calc
      _ ≤ vectorNormSq (U *ᵥ (w - z)) := rejectMask_norm_le _ _
      _ = vectorNormSq (w - z) := vectorNormSq_unitary hU _
      _ ≤ _ := (vectorNormSq_sub_rev _ _).le.trans hA
    have hacc := hpromise w (allowedPart_input ancilla z)
    have hsum := verifierAcceptMass_add_reject G out w
    calc
      _ ≤ vectorNormSq (rejectMask out (U *ᵥ w)) := by
        change (1 - b) * vectorNormSq w ≤
          vectorNormSq (rejectMask out (circuitPrefix G (Fin.last T) *ᵥ w))
        linarith only [hacc, hsum]
      _ ≤ 3 * (vectorNormSq a + vectorNormSq d + vectorNormSq c) := by
        rw [hsplit]
        exact vectorNormSq_add_three_le _ _ _
      _ ≤ _ := by dsimp only [N]; linarith only [ha, hd, hc]
  have hα₀ : 0 ≤ 1 - b := by linarith
  have hα₁ : 1 - b ≤ 1 := by linarith
  have hshrink (x : Data n → ℂ) : (1 - b) * vectorNormSq x ≤ vectorNormSq x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hα₁ (vectorNormSq_nonneg x)
  have hslice (t : Fin (T + 1)) : (1 - b) * vectorNormSq (F t) ≤ 24 * N * E := by
    have hs : F t = w + (z - w) + (F t - z) := by abel
    have hn : vectorNormSq (F t) ≤
        3 * (vectorNormSq w + vectorNormSq (z - w) + vectorNormSq (F t - z)) := calc
      _ = vectorNormSq (w + (z - w) + (F t - z)) := congrArg vectorNormSq hs
      _ ≤ _ := vectorNormSq_add_three_le _ _ _
    have hA' := (hshrink (z - w)).trans hA
    have ht' := (hshrink (F t - z)).trans (hpath t 0)
    calc
      _ ≤ (1 - b) * (3 * (vectorNormSq w + vectorNormSq (z - w) + vectorNormSq (F t - z))) :=
        mul_le_mul_of_nonneg_left hn hα₀
      _ = 3 * ((1 - b) * vectorNormSq w + (1 - b) * vectorNormSq (z - w) +
          (1 - b) * vectorNormSq (F t - z)) := by ring
      _ ≤ _ := by dsimp only [N] at hW ⊢; linarith only [hW, hA', ht', hE]
  have hlegal : (1 - b) * (∑ t, vectorNormSq (F t)) ≤ 24 * N ^ 2 * E := calc
    _ = ∑ t, (1 - b) * vectorNormSq (F t) := mul_sum ..
    _ ≤ ∑ _ : Fin (T + 1), 24 * N * E := sum_le_sum fun t _ => hslice t
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, N]
      ring
  have hN : 1 ≤ N ^ 2 := by
    dsimp only [N]
    nlinarith only [Nat.cast_nonneg (α := ℝ) T, sq_nonneg (T : ℝ)]
  have hbad : (1 - b) * illegalMass ψ ≤ N ^ 2 * E := calc
    _ ≤ illegalMass ψ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hα₁ hI₀
    _ ≤ E := hI
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hN hE
  have hmass : (1 - b) * vectorNormSq ψ ≤ 25 * N ^ 2 * E := by
    rw [mass_decomposition G ψ, mul_add]
    linarith only [hbad, hlegal]
  change (1 - b) / (25 * N ^ 2) * vectorNormSq ψ ≤ E
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by dsimp only [N]; positivity)).mpr (by rwa [mul_comm E])

/-- The full physical verifier reduction has exact history completeness
and an inverse-square Rayleigh soundness bound on the entire register. -/
theorem finite_physical_verifier_hamiltonian_correctness (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) : VerifierCorrectness hT G ancilla out :=
  ⟨verifierHistory_correctness hT G ancilla out, verifierHamiltonian_soundness hT G ancilla out⟩

/-- The witness history gives an upper bound on the bottom of the native
Hermitian spectrum. -/
theorem verifierHamiltonian_eigenvalue_completeness (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (w : Data n → ℂ)
    (hw : isVerifierInput ancilla w) (hunit : vectorNormSq w = 1) :
    ∃ j : Basis T n, (verifierHamiltonian_posSemidef hT G ancilla out).isHermitian.eigenvalues j ≤
      (1 - verifierAcceptMass G out w) / ((T : ℝ) + 1) := by
  classical
  let hH := (verifierHamiltonian_posSemidef hT G ancilla out).isHermitian
  obtain ⟨j, _, hmin⟩ := exists_min_image (univ : Finset (Basis T n)) hH.eigenvalues univ_nonempty
  obtain ⟨hn, he⟩ := verifierHistory_correctness hT G ancilla out w hw hunit
  have hlower := eigenvalue_lower_energy hH (fun k => hmin k (mem_univ k)) (historyOf G w)
  exact ⟨j, by simpa only [hn, he, mul_one] using hlower⟩

/-- The rejecting-verifier lower bound holds for every Mathlib Hermitian
eigenvalue of the full Hamiltonian. -/
theorem verifierHamiltonian_eigenvalue_soundness (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hpromise : ∀ w : Data n → ℂ, isVerifierInput ancilla w →
      verifierAcceptMass G out w ≤ b * vectorNormSq w)
    (j : Basis T n) :
    (1 - b) / (25 * ((T : ℝ) + 1) ^ 2) ≤
      (verifierHamiltonian_posSemidef hT G ancilla out).isHermitian.eigenvalues j := by
  let H := verifierHamiltonian hT G ancilla out
  let hH : H.IsHermitian := (verifierHamiltonian_posSemidef hT G ancilla out).isHermitian
  let v : Basis T n → ℂ := ⇑(hH.eigenvectorBasis j)
  have hn : vectorNormSq v = 1 := vectorNormSq_eigenvectorBasis hH j
  have he : energy H v = hH.eigenvalues j := (hH.eigenvalues_eq j).symm
  have hs := verifierHamiltonian_soundness hT G ancilla out b hb₀ hb₁ hpromise v
  change (1 - b) / (25 * ((T : ℝ) + 1) ^ 2) * vectorNormSq v ≤ energy H v at hs
  rwa [hn, mul_one, he] at hs

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
