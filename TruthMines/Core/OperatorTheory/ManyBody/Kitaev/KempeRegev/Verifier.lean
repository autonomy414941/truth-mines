/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.KempeRegev.Propagation

/-!
# Physical three-local verifier correctness

The actual Kempe–Regev clock includes every ordered pair test. The
full Hamiltonian is a finite sum of Hermitian operators with support
on at most three qubits. Energy estimates and Hermitian eigenvalue
thresholds treat arbitrary amplitudes on the full binary clock.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Matrix Kronecker BigOperators ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev.KempeRegev

noncomputable section

variable {T : ℕ}

/-- An ordered pair of distinct physical clock sites. -/
abbrev OrderedClockPair (T : ℕ) := {p : Fin T × Fin T // p.1 < p.2}

/-- A zero before a one is the forbidden pattern at an ordered pair of clock sites. -/
def orderedViolation (q : OrderedClockPair T) (x : Clock T) : Prop :=
  x q.val.1 = 0 ∧ x q.val.2 = 1

/-- Test whether a zero at the first site is followed by a one at the second. -/
def orderedPenalty (n : ℕ) (q : OrderedClockPair T) : Op (Basis T n) := by
  classical
  exact coordinateMask fun x => orderedViolation q x.1

/-- The sum of all two-site unary-order checks in the Kempe–Regev clock. -/
def clockChecksThree (T n : ℕ) : Op (Basis T n) :=
  ∑ q : OrderedClockPair T, orderedPenalty n q

private theorem clockChecksThree_cost {n : ℕ} (v : Basis T n → ℂ) :
    energy (clockChecksThree T n) v = ∑ x : Clock T, ∑ q : OrderedClockPair T,
      (by classical exact if orderedViolation q x then vectorNormSq (dataSlice v x) else 0) := by
  classical
  rw [clockChecksThree, energy_sum]
  simp_rw [orderedPenalty, energy_coordinateMask, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun q _ => ?_
  by_cases h : orderedViolation q x <;> simp [h, vectorNormSq, dataSlice]

private theorem ordered_unary_no_violation (q : OrderedClockPair T) (t : Fin (T + 1)) :
    ¬ orderedViolation q (unary t) := by
  intro h
  have h₀ := (unary_bit_zero t q.val.1).1 h.1
  have h₁ := (unary_bit_one t q.val.2).1 h.2
  have hq : q.val.1.val < q.val.2.val := q.property
  omega

private theorem clockChecksThree_dominate {n : ℕ} (v : Basis T n → ℂ) :
    illegalMass v ≤ energy (clockChecksThree T n) v := by
  classical
  rw [illegalMass, clockChecksThree_cost]
  refine sum_le_sum fun x _ => ?_
  have hnon (q : OrderedClockPair T) :
      0 ≤ if orderedViolation q x then vectorNormSq (dataSlice v x) else 0 := by
    split
    · exact vectorNormSq_nonneg _
    · exact le_rfl
  by_cases hx : IsLegal x
  · simpa only [hx, ite_true] using sum_nonneg (fun q _ => hnon q)
  · obtain ⟨j, hj⟩ := (unary_or_violation x).resolve_left hx
    let q : OrderedClockPair T := ⟨(leftSite j, rightSite j), by
      change (leftSite j).val < (rightSite j).val
      simp [leftSite, rightSite]⟩
    have hv : orderedViolation q x := hj
    have hq := single_le_sum (fun i _ => hnon i) (mem_univ q)
    simpa only [hx, hv, ite_true, ite_false] using hq

private theorem clockChecksThree_zero_legal {n : ℕ} (v : Basis T n → ℂ)
    (hv : ∀ p : Basis T n, ¬ IsLegal p.1 → v p = 0) :
    energy (clockChecksThree T n) v = 0 := by
  classical
  rw [clockChecksThree_cost]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : IsLegal x
  · obtain ⟨t, rfl⟩ := hx
    exact sum_eq_zero fun q _ => ite_eq_right (ordered_unary_no_violation q t)
  · have hz : dataSlice v x = 0 := funext fun y => hv (x,y) hx
    simp [hz, vectorNormSq]

private theorem computationalThree_legal_entry {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (t s : Fin (T + 1)) (x y : Data n) :
    computationalThree hT G ancilla out (unary t, x) (unary s,y) =
      verifierHamiltonian hT G ancilla out (unary t,x) (unary s,y) := by
  classical
  simp only [computationalThree, verifierHamiltonian, Fintype.sum_sum_type, verifierTerm,
    Matrix.add_apply, Matrix.sum_apply, Fintype.sum_unique]
  have hclock : ∑ j : Fin (T-1), clockPenalty n j (unary t,x) (unary s,y) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases h : (unary t,x) = (unary s,y) <;> simp [clockPenalty, h, unary_no_violation]
  rw [hclock, zero_add]
  have he : ∑ k : Fin T, unguardedPropagation G k (unary t,x) (unary s,y) =
      ∑ k : Fin T, propagationTerm G k (unary t,x) (unary s,y) :=
    sum_congr rfl fun k _ => exact_legal_propagation_compression G k t s x y
  rw [he]

private theorem filledSupport_energy_eq {ι : Type*} [Fintype ι] (A B : Op ι) (P : ι → Prop)
    (h : ∀ x y, P x → P y → A x y = B x y)
    (v : ι → ℂ) (hv : ∀ x, ¬ P x → v x = 0) : energy A v = energy B v := by
  simp only [energy, overlap, dotProduct, Pi.star_apply, Matrix.mulVec_apply, Matrix.row]
  apply congrArg Complex.re
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : P x
  · congr 1
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : P y
    · rw [h x y hx hy]
    · simp [hv y hy]
  · simp [hv x hx]

private theorem computationalThree_compress {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (v : Basis T n → ℂ)
    (hv : ∀ p, ¬ IsLegal p.1 → v p = 0) :
    energy (computationalThree hT G ancilla out) v =
      energy (verifierHamiltonian hT G ancilla out) v := by
  refine filledSupport_energy_eq _ _ (fun p : Basis T n => IsLegal p.1) ?_ v hv
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨t,rfl⟩ ⟨s,rfl⟩
  exact computationalThree_legal_entry hT G ancilla out t s x y

private def keepLegal {n : ℕ} (v : Basis T n → ℂ) : Basis T n → ℂ := by
  classical
  exact fun p => if IsLegal p.1 then v p else 0

private def keepIllegal {n : ℕ} (v : Basis T n → ℂ) : Basis T n → ℂ := by
  classical
  exact fun p => if IsLegal p.1 then 0 else v p

private theorem legal_illegal_add {n : ℕ} (v : Basis T n → ℂ) : keepLegal v + keepIllegal v = v := by
  classical
  funext p
  by_cases h : IsLegal p.1 <;> simp [keepLegal, keepIllegal, h]

private theorem legal_illegal_mass {n : ℕ} (v : Basis T n → ℂ) :
    vectorNormSq (keepLegal v) + vectorNormSq (keepIllegal v) = vectorNormSq v := by
  classical
  simp only [vectorNormSq, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : IsLegal p.1 <;> simp [keepLegal, keepIllegal, h]

private theorem kept_illegal_mass {n : ℕ} (v : Basis T n → ℂ) :
    vectorNormSq (keepIllegal v) = illegalMass v := by
  classical
  rw [vectorNormSq, illegalMass, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : IsLegal c <;> simp [keepIllegal, dataSlice, vectorNormSq, h]

private theorem energy_add_matrix {ι : Type*} [Fintype ι] (A B : Op ι) (v : ι → ℂ) :
    energy (A+B) v = energy A v + energy B v := by
  simp [energy, overlap, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private theorem energy_add_vector {ι : Type*} [Fintype ι] (A : Op ι) (v w : ι → ℂ) :
    energy A (v+w) = energy A v + energy A w + (overlap v (A *ᵥ w)).re + (overlap w (A *ᵥ v)).re := by
  simp only [energy, overlap, Matrix.mulVec_add, star_add, dotProduct_add, add_dotProduct, Complex.add_re]
  abel

private theorem formBound_lower_re {ι : Type*} [Fintype ι] {A : Op ι} {R : ℝ}
    (h : FormBound A R) (x y : ι → ℂ) :
    -(R * (amplitude x * amplitude y)) ≤ (overlap x (A *ᵥ y)).re :=
  (abs_le.mp ((Complex.abs_re_le_norm _).trans (h x y))).1

-- This division identity certifies the explicit penalty in the native 3-local plan.
private theorem physical_mixed_penalty (delta M J a d : ℝ) (hd : 0 < delta)
    (hJ : M + delta / 2 + 2 * M ^ 2 / delta ≤ J) :
    delta / 2 * (a ^ 2 + d ^ 2) ≤
      delta * a ^ 2 - 2 * M * a * d + (J - M) * d ^ 2 := by
  have hnon : 0 ≤ delta / 2 * a ^ 2 - 2 * M * a * d + (2 * M ^ 2 / delta) * d ^ 2 := by
    have hx : delta / 2 * a ^ 2 - 2 * M * a * d + (2 * M ^ 2 / delta) * d ^ 2 =
        (delta * a - 2 * M * d) ^ 2 / (2 * delta) := by
      field_simp; ring
    rw [hx]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hJ (sq_nonneg d)
  linarith only [hm, hnon]

/-- The physical Kempe–Regev Hamiltonian at the specified real clock weight. -/
def threeVerifierHamiltonian {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (J : ℝ) : Op (Basis T n) :=
  (J : ℂ) • clockChecksThree T n + computationalThree hT G ancilla out

/-- The native five-local verifier's rejection rate, used before the clock mixing estimate. -/
def rejectionRate (T : ℕ) (b : ℝ) : ℝ :=
  (1 - b) / (25 * ((T : ℝ) + 1) ^ 2)

/-- A rejecting verifier has a Rayleigh lower bound on the entire physical basis,
including illegal clock amplitudes. -/
theorem three_local_verifier_full_space_soundness {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (b J : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hpromise : ∀ w : Data n → ℂ, isVerifierInput ancilla w →
      verifierAcceptMass G out w ≤ b * vectorNormSq w)
    (hJ : computationalBudget T ancilla + rejectionRate T b / 2 +
      2 * (computationalBudget T ancilla) ^ 2 / rejectionRate T b ≤ J)
    (v : Basis T n → ℂ) :
    (rejectionRate T b / 2) * vectorNormSq v ≤
      energy (threeVerifierHamiltonian hT G ancilla out J) v := by
  classical
  let δ := rejectionRate T b
  let M := computationalBudget T ancilla
  let D := computationalThree hT G ancilla out
  let C := clockChecksThree T n
  let q := keepLegal v
  let r := keepIllegal v
  have hδ : 0 < δ := by dsimp [δ, rejectionRate]; positivity
  have hM : 0 ≤ M := by dsimp [M, computationalBudget]; positivity
  have hJ0 : 0 ≤ J := (by positivity : 0 ≤ M + δ / 2 + 2 * M ^ 2 / δ).trans hJ
  have hmass : vectorNormSq q + vectorNormSq r = vectorNormSq v := legal_illegal_mass v
  have hclock : vectorNormSq r ≤ energy C v :=
    (kept_illegal_mass v).le.trans (clockChecksThree_dominate v)
  have heq : energy D q = energy (verifierHamiltonian hT G ancilla out) q :=
    computationalThree_compress hT G ancilla out q (fun x hx => by simp [q, keepLegal, hx])
  have hq : δ * vectorNormSq q ≤ energy D q := by
    rw [heq]
    exact verifierHamiltonian_soundness hT G ancilla out b hb₀ hb₁ hpromise q
  have hform : FormBound D M := computationalThree_formBound hT G ancilla out
  have hrr := formBound_lower_re hform r r
  rw [← pow_two, amplitude_sq] at hrr
  change -(M * vectorNormSq r) ≤ energy D r at hrr
  have hqr := formBound_lower_re hform q r
  have hrq := formBound_lower_re hform r q
  have hD : energy D v =
      energy D q + energy D r + (overlap q (D *ᵥ r)).re + (overlap r (D *ᵥ q)).re :=
    (congrArg (energy D) (legal_illegal_add v).symm).trans (energy_add_vector D q r)
  calc
    _ = δ / 2 * (amplitude q ^ 2 + amplitude r ^ 2) := by rw [amplitude_sq, amplitude_sq, hmass]
    _ ≤ δ * amplitude q ^ 2 - 2 * M * amplitude q * amplitude r +
        (J - M) * amplitude r ^ 2 := physical_mixed_penalty δ M J _ _ hδ hJ
    _ ≤ _ := by
      rw [amplitude_sq, amplitude_sq, threeVerifierHamiltonian, energy_add_matrix, energy_real_scale]
      change _ ≤ J * energy C v + energy D v
      rw [hD]
      have hc := mul_le_mul_of_nonneg_left hclock hJ0
      linarith only [hc, hq, hrr, hqr, hrq]

/-- An allowed unit witness has the exact rejection energy on its normalized history. -/
theorem three_local_verifier_history_energy {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (J : ℝ) (w : Data n → ℂ)
    (hw : isVerifierInput ancilla w) (hn : vectorNormSq w = 1) :
    energy (threeVerifierHamiltonian hT G ancilla out J) (historyOf G w) =
      (1 - verifierAcceptMass G out w) / ((T : ℝ) + 1) := by
  have hs (x : Basis T n) (hx : ¬ IsLegal x.1) : historyOf G w x = 0 :=
    congrFun (historyOf_illegal G w x.1 hx) x.2
  rw [threeVerifierHamiltonian, energy_add_matrix, energy_real_scale,
    clockChecksThree_zero_legal _ hs, mul_zero, zero_add,
    computationalThree_compress hT G ancilla out _ hs]
  exact (verifierHistory_correctness hT G ancilla out w hw hn).2


private theorem isLocal_weaken {n : ℕ} {H : Op (Basis T n)} {m l : ℕ}
    (h : IsLocal m H) (hle : m ≤ l) : IsLocal l H := by
  obtain ⟨S, R, A, hc, rfl⟩ := h
  exact ⟨S, R, A, hc.trans hle, rfl⟩

private theorem isLocal_scale {n : ℕ} {H : Op (Basis T n)} {m : ℕ}
    (h : IsLocal m H) (z : ℂ) : IsLocal m (z • H) := by
  obtain ⟨S, R, A, hc, rfl⟩ := h
  exact ⟨S, R, z • A, hc, (inflate_smul (splitPair S R) z A).symm⟩

private theorem clockSubsetMask_local (n : ℕ) (S : Finset (Fin T))
    (P : On S → Prop) [DecidablePred P] :
    IsLocal S.card (coordinateMask (fun x : Basis T n => P ((splitSites S x.1).1))) := by
  let A : Op (On S × On (∅ : Finset (Fin n))) := coordinateMask (fun x => P x.1)
  refine ⟨S, ∅, A, by simp, ?_⟩
  change Matrix.diagonal _ = inflate (splitPair S (∅ : Finset (Fin n))) (Matrix.diagonal _)
  rw [inflate_diagonal]
  rfl

private theorem clock_pair_card_le_two (k l : Fin T) :
    ({k,l} : Finset (Fin T)).card ≤ 2 :=
  (Finset.card_insert_le k ({l} : Finset (Fin T))).trans (by simp)

/-- The unguarded lower-endpoint diagonal selector on the physical register. -/
def lowerPairMask (n : ℕ) (k : Fin T) : Op (Basis T n) := by
  classical
  exact coordinateMask (fun x => lowerClockPair k x.1)

/-- The unguarded upper-endpoint diagonal selector on the physical register. -/
def upperPairMask (n : ℕ) (k : Fin T) : Op (Basis T n) := by
  classical
  exact coordinateMask (fun x => upperClockPair k x.1)

private theorem lowerPairMask_local (n : ℕ) (k : Fin T) : IsLocal 2 (lowerPairMask n k) := by
  classical
  let S : Finset (Fin T) := {k, prevSite k}
  let a : {i // i ∈ S} := ⟨k, by simp [S]⟩
  let b : {i // i ∈ S} := ⟨prevSite k, by simp [S]⟩
  let P (x : On S) := x a = 0 ∧ (0 < k.val → x b = 1)
  have hp : (fun x : Basis T n => P ((splitSites S x.1).1)) = fun x => lowerClockPair k x.1 := by
    funext x
    rfl
  have hh := clockSubsetMask_local n S P
  have he : coordinateMask (fun x : Basis T n => P ((splitSites S x.1).1)) =
      lowerPairMask n k := by
    change coordinateMask _ = coordinateMask _
    exact coordinateMask_congr _ _ (fun x => Iff.of_eq (congrFun hp x))
  rw [he] at hh
  exact isLocal_weaken hh (clock_pair_card_le_two _ _)

private theorem upperPairMask_local (n : ℕ) (k : Fin T) : IsLocal 2 (upperPairMask n k) := by
  classical
  let S : Finset (Fin T) := {k, nextSite k}
  let a : {i // i ∈ S} := ⟨k, by simp [S]⟩
  let b : {i // i ∈ S} := ⟨nextSite k, by simp [S]⟩
  let P (x : On S) := x a = 1 ∧ (k.val + 1 < T → x b = 0)
  have hp : (fun x : Basis T n => P ((splitSites S x.1).1)) = fun x => upperClockPair k x.1 := by
    funext x
    apply propext
    change (x.1 k = 1 ∧ (k.val + 1 < T → x.1 (nextSite k) = 0)) ↔ upperClockPair k x.1
    by_cases hk : k.val + 1 < T <;> simp [upperClockPair, nextSite, hk]
  have hh := clockSubsetMask_local n S P
  have he : coordinateMask (fun x : Basis T n => P ((splitSites S x.1).1)) =
      upperPairMask n k := by
    change coordinateMask _ = coordinateMask _
    exact coordinateMask_congr _ _ (fun x => Iff.of_eq (congrFun hp x))
  rw [he] at hh
  exact isLocal_weaken hh (clock_pair_card_le_two _ _)

private theorem orderedPenalty_local (n : ℕ) (q : OrderedClockPair T) :
    IsLocal 2 (orderedPenalty n q) := by
  classical
  let S : Finset (Fin T) := {q.val.1, q.val.2}
  let a : {i // i ∈ S} := ⟨q.val.1, by simp [S]⟩
  let b : {i // i ∈ S} := ⟨q.val.2, by simp [S]⟩
  let P (x : On S) := x a = 0 ∧ x b = 1
  have hh := clockSubsetMask_local n S P
  have he : coordinateMask (fun x : Basis T n => P ((splitSites S x.1).1)) =
      orderedPenalty n q := by
    change coordinateMask _ = coordinateMask _
    exact coordinateMask_congr _ _ (fun _ => Iff.rfl)
  rw [he] at hh
  exact isLocal_weaken hh (clock_pair_card_le_two _ _)

private theorem propagationDiagonal_components (n : ℕ) (k : Fin T) :
    propagationDiagonal n k = lowerPairMask n k + upperPairMask n k := by
  classical
  ext x y
  by_cases h : x = y <;> simp [propagationDiagonal, lowerPairMask, upperPairMask, coordinateMask, h]

/-- The two weighted diagonal parts and one Hermitian hop for a gate. -/
def threeGatePart {n : ℕ} (G : Circuit T n) (k : Fin T) : Fin 3 → Op (Basis T n) :=
  Fin.cases ((1 / 2 : ℂ) • lowerPairMask n k)
    (Fin.cases ((1 / 2 : ℂ) • upperPairMask n k) (fun _ => unguardedHop k (G k)))

private theorem threeGatePart_local {n : ℕ} (G : Circuit T n) (k : Fin T) (j : Fin 3) :
    IsLocal 3 (threeGatePart G k j) := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) j
  · exact isLocal_weaken (isLocal_scale (lowerPairMask_local n k) _) (by decide)
  · exact isLocal_weaken (isLocal_scale (upperPairMask_local n k) _) (by decide)
  · exact unguardedHop_local k (G k)

private theorem threeGatePart_sum {n : ℕ} (G : Circuit T n) (k : Fin T) :
    (∑ j, threeGatePart G k j) = unguardedPropagation G k := by
  classical
  have h₀ : threeGatePart G k 0 = (1 / 2 : ℂ) • lowerPairMask n k := rfl
  have h₁ : threeGatePart G k 1 = (1 / 2 : ℂ) • upperPairMask n k := rfl
  have h₂ : threeGatePart G k 2 = unguardedHop k (G k) := rfl
  simp only [Fin.sum_univ_three, h₀, h₁, h₂, unguardedPropagation, propagationDiagonal_components, smul_add]

/-- Indices for clock pairs, initialized inputs, three propagation pieces per gate, and output. -/
abbrev ThreeTermIndex (T : ℕ) {n : ℕ} (ancilla : Finset (Fin n)) :=
  OrderedClockPair T ⊕ ({j // j ∈ ancilla} ⊕ ((Fin T × Fin 3) ⊕ Unit))

/-- One actual Hermitian term supported on at most three physical sites. -/
def threeVerifierTerm {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (J : ℝ) : ThreeTermIndex T ancilla → Op (Basis T n)
  | .inl q => (J : ℂ) • orderedPenalty n q
  | .inr (.inl j) => inputPenalty hT j.val
  | .inr (.inr (.inl ⟨k,j⟩)) => threeGatePart G k j
  | .inr (.inr (.inr _)) => readoutPenalty hT out

/-- The physical support of each elementary term has at most three qubits. -/
theorem threeVerifierTerm_local {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (J : ℝ) (q : ThreeTermIndex T ancilla) :
    IsLocal 3 (threeVerifierTerm hT G ancilla out J q) := by
  rcases q with q | j | ⟨k,i⟩ | u
  · exact isLocal_weaken (isLocal_scale (orderedPenalty_local n q) _) (by decide)
  · exact isLocal_weaken (endpointBitPenalty_local ⟨0,hT⟩ j.val 0 1) (by decide)
  · exact threeGatePart_local G k i
  · exact isLocal_weaken (readoutPenalty_local hT out) (by decide)

/-- The explicit three-local summands reconstruct the actual Hamiltonian. -/
theorem threeVerifierHamiltonian_sum {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (J : ℝ) :
    (∑ q, threeVerifierTerm hT G ancilla out J q) =
      threeVerifierHamiltonian hT G ancilla out J := by
  classical
  simp only [Fintype.sum_sum_type, threeVerifierTerm, Fintype.sum_prod_type,
    threeGatePart_sum, Fintype.sum_unique]
  rw [← smul_sum]
  rfl


private theorem coordinateMask_hermitian {ι : Type*} [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] : (coordinateMask P).IsHermitian := by
  change (coordinateMask P)ᴴ = coordinateMask P
  ext x y
  by_cases h : x = y
  · subst y
    by_cases hp : P x <;> simp [coordinateMask, hp]
  · simp [coordinateMask, h, Ne.symm h]

private theorem hermitian_smul_fixed {ι : Type*} {A : Op ι} (hA : A.IsHermitian) (z : ℂ)
    (hz : star z = z) : (z • A).IsHermitian := by
  change (z • A)ᴴ = z • A
  rw [Matrix.conjTranspose_smul, hA.eq, hz]

private theorem threeGatePart_hermitian {n : ℕ} (G : Circuit T n) (k : Fin T) (j : Fin 3) :
    (threeGatePart G k j).IsHermitian := by
  classical
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.star_def, Complex.conj_ofReal]
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) j
  · exact hermitian_smul_fixed (coordinateMask_hermitian (fun x : Basis T n => lowerClockPair k x.1))
      _ hhalf
  · exact hermitian_smul_fixed (coordinateMask_hermitian (fun x : Basis T n => upperClockPair k x.1))
      _ hhalf
  · exact unguardedHop_hermitian k (G k)

/-- Every elementary term is Hermitian; individual hopping terms need not be positive. -/
theorem threeVerifierTerm_hermitian {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (J : ℝ) (q : ThreeTermIndex T ancilla) :
    (threeVerifierTerm hT G ancilla out J q).IsHermitian := by
  classical
  rcases q with q | j | ⟨k,i⟩ | u
  · exact hermitian_smul_fixed
      (coordinateMask_hermitian (fun x : Basis T n => orderedViolation q x.1))
      (J : ℂ) (Complex.conj_ofReal J)
  · exact coordinateMask_hermitian (fun x : Basis T n => x.1 ⟨0,hT⟩ = 0 ∧ x.2 j.val = 1)
  · exact threeGatePart_hermitian G k i
  · exact coordinateMask_hermitian (fun x : Basis T n => x.1 (lastClockBit hT) = 1 ∧ x.2 out = 0)

/-- The full physical three-local Hamiltonian is Hermitian. -/
theorem threeVerifierHamiltonian_hermitian {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (J : ℝ) :
    (threeVerifierHamiltonian hT G ancilla out J).IsHermitian := by
  rw [← threeVerifierHamiltonian_sum]
  change (∑ q, threeVerifierTerm hT G ancilla out J q)ᴴ = _
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine sum_congr rfl fun q _ => ?_
  exact congrArg (fun A : Op (Basis T n) => A x y) (threeVerifierTerm_hermitian hT G ancilla out J q).eq

/-- The rejecting-verifier lower bound holds for every native Hermitian eigenvalue. -/
theorem three_local_verifier_eigenvalue_soundness {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (b J : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hpromise : ∀ w : Data n → ℂ, isVerifierInput ancilla w →
      verifierAcceptMass G out w ≤ b * vectorNormSq w)
    (hJ : computationalBudget T ancilla + rejectionRate T b / 2 +
      2 * (computationalBudget T ancilla) ^ 2 / rejectionRate T b ≤ J)
    (i : Basis T n) :
    rejectionRate T b / 2 ≤ (threeVerifierHamiltonian_hermitian hT G ancilla out J).eigenvalues i := by
  let hH := threeVerifierHamiltonian_hermitian hT G ancilla out J
  let v : Basis T n → ℂ := ⇑(hH.eigenvectorBasis i)
  have hn : vectorNormSq v = 1 := vectorNormSq_eigenvectorBasis hH i
  have he : energy (threeVerifierHamiltonian hT G ancilla out J) v = hH.eigenvalues i :=
    (hH.eigenvalues_eq i).symm
  have hs := three_local_verifier_full_space_soundness hT G ancilla out b J hb₀ hb₁ hpromise hJ v
  rwa [hn, mul_one, he] at hs

/-- An allowed witness produces an eigenvalue at most its exact history energy. -/
theorem three_local_verifier_eigenvalue_completeness {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (J : ℝ) (w : Data n → ℂ)
    (hw : isVerifierInput ancilla w) (hn : vectorNormSq w = 1) :
    ∃ i : Basis T n, (threeVerifierHamiltonian_hermitian hT G ancilla out J).eigenvalues i ≤
      (1 - verifierAcceptMass G out w) / ((T : ℝ) + 1) := by
  classical
  let hH := threeVerifierHamiltonian_hermitian hT G ancilla out J
  obtain ⟨i, _, hmin⟩ := exists_min_image (univ : Finset (Basis T n)) hH.eigenvalues univ_nonempty
  have he := three_local_verifier_history_energy hT G ancilla out J w hw hn
  have hnH := (historyOf_norm G w).trans hn
  have hb := eigenvalue_lower_energy hH (fun j => hmin j (mem_univ j)) (historyOf G w)
  exact ⟨i, by simpa only [hnH, he, mul_one] using hb⟩


/-- For an amplified acceptance promise, the explicit three-local decomposition
has strictly separated native spectral thresholds in the YES and NO cases. -/
theorem three_local_verifier_spectral_promise {n : ℕ} (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (p b J : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hgap : 1 - p < (1 - b) / (50 * ((T : ℝ) + 1)))
    (hJ : computationalBudget T ancilla + rejectionRate T b / 2 +
      2 * (computationalBudget T ancilla) ^ 2 / rejectionRate T b ≤ J) :
    let eigenvalues := (threeVerifierHamiltonian_hermitian hT G ancilla out J).eigenvalues
    (∑ q, threeVerifierTerm hT G ancilla out J q) =
      threeVerifierHamiltonian hT G ancilla out J ∧
    (∀ q, (threeVerifierTerm hT G ancilla out J q).IsHermitian ∧
      IsLocal 3 (threeVerifierTerm hT G ancilla out J q)) ∧
    (1 - p) / ((T : ℝ) + 1) < rejectionRate T b / 2 ∧
    (∀ w : Data n → ℂ, isVerifierInput ancilla w → vectorNormSq w = 1 →
      p ≤ verifierAcceptMass G out w →
      ∃ i, eigenvalues i ≤ (1 - p) / ((T : ℝ) + 1)) ∧
    ((∀ w : Data n → ℂ, isVerifierInput ancilla w →
        verifierAcceptMass G out w ≤ b * vectorNormSq w) →
      ∀ i, rejectionRate T b / 2 ≤ eigenvalues i) := by
  have hd : 0 < (T : ℝ) + 1 := by positivity
  have hrate :
      ((1 - b) / (50 * ((T : ℝ) + 1))) / ((T : ℝ) + 1) = rejectionRate T b / 2 := by
    rw [div_div, rejectionRate, div_div]
    congr 1
    ring
  refine ⟨threeVerifierHamiltonian_sum hT G ancilla out J, fun q => ⟨
      threeVerifierTerm_hermitian hT G ancilla out J q, threeVerifierTerm_local hT G ancilla out J q⟩,
    hrate ▸ div_lt_div_of_pos_right hgap hd, ?_, ?_⟩
  · intro w hw hn hp
    obtain ⟨i, hi⟩ := three_local_verifier_eigenvalue_completeness hT G ancilla out J w hw hn
    exact ⟨i, hi.trans (div_le_div_of_nonneg_right (sub_le_sub_left hp 1) hd.le)⟩
  · exact fun hpromise =>
      three_local_verifier_eigenvalue_soundness hT G ancilla out b J hb₀ hb₁ hpromise hJ

-- In the usual padded regime the literal Kempe–Regev scale T^12 is enough.
/-- The literal clock coefficient T^12 suffices in the usual padded regime. -/
theorem literal_kr_scale {n : ℕ} (ancilla : Finset (Fin n)) (b : ℝ)
    (hT : 4 ≤ T) (ha : ancilla.card ≤ T) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2) :
    computationalBudget T ancilla + rejectionRate T b / 2 +
      2 * (computationalBudget T ancilla) ^ 2 / rejectionRate T b ≤ (T : ℝ) ^ 12 := by
  let t : ℝ := T
  let M := computationalBudget T ancilla
  let δ := rejectionRate T b
  have h4 : 4 ≤ t := by change (4 : ℝ) ≤ (T : ℝ); exact_mod_cast hT
  have h1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have ha' : (ancilla.card : ℝ) ≤ t := by change (ancilla.card : ℝ) ≤ (T : ℝ); exact_mod_cast ha
  have hM0 : 0 ≤ M := by dsimp [M, computationalBudget]; positivity
  have hM : M ≤ 4*t := by dsimp only [M, computationalBudget]; linarith
  have hδ : 0 < δ := by
    have : 0 < 1 - b := by linarith
    dsimp [δ, rejectionRate]
    positivity
  have hδsmall : 1 / (50 * (t+1)^2) ≤ δ := by
    calc
      _ = (1 / 2 : ℝ) / (25 * (t+1)^2) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hδbig : δ ≤ 1 := by
    change (1 - b) / (25 * (t+1)^2) ≤ 1
    apply (div_le_iff₀ (show 0 < 25 * (t+1)^2 by positivity)).2
    nlinarith only [hb₀, h1, sq_nonneg t]
  have hN2 : (t+1)^2 ≤ (2*t)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hratio : 2*M^2 / δ ≤ 6400*t^4 := calc
    _ ≤ 2*(4*t)^2 / δ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hM 2) (by norm_num)) hδ.le
    _ ≤ 2*(4*t)^2 / (1/(50*(t+1)^2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hδsmall
    _ = (1600*t^2)*(t+1)^2 := by field_simp; ring
    _ ≤ (1600*t^2)*(2*t)^2 := mul_le_mul_of_nonneg_left hN2 (by positivity)
    _ = _ := by ring
  have ht4 : t ≤ t^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 4)
  have hone4 : 1 ≤ t^4 := one_le_pow₀ h1
  have hlarge : (6405 : ℝ) ≤ t^8 :=
    (by norm_num : (6405 : ℝ) ≤ 4^8).trans (pow_le_pow_left₀ (by norm_num) h4 8)
  change M + δ/2 + 2*M^2/δ ≤ t^12
  calc
    _ ≤ 6405*t^4 := by linarith only [hM, hδbig, hratio, ht4, hone4]
    _ ≤ t^8*t^4 := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by ring

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev.KempeRegev
