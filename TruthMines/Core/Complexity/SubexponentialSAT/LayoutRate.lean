module

public import TruthMines.Core.Complexity.SubexponentialSAT.ParameterRate
public import Mathlib.Data.Nat.Log

/-! Construct an actual balanced incidence placement by a polynomial
size search over seed matrices and choose the interpolation length.
The resulting exact count formula has all three exponential factors
simultaneously bounded by an arbitrary prescribed rate. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical
open Finset Polynomial

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]

/-- Logarithmic binary encodings of an arbitrary finite index set,
with a uniform explicit seed-search cardinality bound. -/
theorem exists_binary_code (X : Type) [Fintype X] :
    ∃ d : ℕ, Nonempty (X ↪ (Fin d → ZMod 2)) ∧ 2 ^ d ≤ 2 * (Fintype.card X + 1) := by
  let d := Nat.clog 2 (Fintype.card X + 1)
  have h1 : Fintype.card X + 1 ≤ 2 ^ d := Nat.le_pow_clog Nat.one_lt_two _
  have h2 : 2 ^ d ≤ 2 * (Fintype.card X + 1) := by
    by_cases hd : d = 0
    · rw [hd, pow_zero]
      omega
    · have hlt : d - 1 < Nat.clog 2 (Fintype.card X + 1) := by dsimp [d] at *; omega
      have hh := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp hlt
      have he : d = d - 1 + 1 := by omega
      rw [show 2 ^ d = 2 ^ (d - 1) * 2 from by rw [← pow_succ, ← he]]
      omega
  let e := (Fintype.equivFin X).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card X ≤ 2 ^ d by omega))
  exact ⟨d, ⟨e.trans (binaryColors d).symm.toEmbedding⟩, h2⟩

/-- The number of required array copies is the rounded-up maximum
fiber size. The harmless extra copy is covered by the stated budget. -/
theorem exists_balanced_layout {Q s kv ke : ℕ} (hQ : 0 < Q)
    (var : I → V) (factor : I → E)
    (hv : ∀ v, (univ.filter fun i : I => var i = v).card ≤ kv)
    (he : ∀ e, (univ.filter fun i : I => factor i = e).card ≤ ke)
    (hM : (kv + ke + 1) * Fintype.card (ArrayLabel (Fin Q) (Fin (2 ^ s))) ^ 2 ≤ Fintype.card I)
    (hN : (kv + ke + 1) * Q * (2 ^ s) ^ 2 ≤ Fintype.card V) :
    ∃ B : ℕ, ∃ L : IncidenceLayout var factor Q B (Fin (2 ^ s)),
      B * Fintype.card (ArrayLabel (Fin Q) (Fin (2 ^ s))) ≤ 3 * Fintype.card I ∧
      ∀ t : Fin Q, ∀ g : Fin (2 ^ s),
        (Fintype.card (GroupVariables (fun v => L.varSchedule v t) g) : ℝ) ≤
          2 * Fintype.card V / (2 : ℝ)^s := by
  classical
  let D := Fintype.card (ArrayLabel (Fin Q) (Fin (2 ^ s)))
  let M := Fintype.card I
  let N := Fintype.card V
  have hD : 0 < D := by dsimp [D]; exact Fintype.card_pos
  have hDM : D ≤ M := by
    calc
      _ ≤ D ^ 2 := by nlinarith
      _ ≤ (kv + ke + 1) * D ^ 2 := by
        simpa using Nat.mul_le_mul_right (D ^ 2) (show 1 ≤ kv + ke + 1 by omega)
      _ ≤ _ := hM
  have hMp : 0 < M := hD.trans_le hDM
  have hNp : 0 < N := by
    apply lt_of_lt_of_le _ hN
    positivity
  obtain ⟨dv, ⟨vCode⟩, hvCode⟩ := exists_binary_code V
  obtain ⟨de, ⟨eCode⟩, heCode⟩ := exists_binary_code E
  obtain ⟨z, hF, hG⟩ := exists_balanced_binary_schedules hQ hMp hNp vCode eCode var factor hv he hM hN
  let B := (2 * M) / D + 1
  have hBD : B * D ≤ 3 * M := by
    have hd := Nat.div_mul_le_self (2 * M) D
    unfold B
    rw [Nat.add_mul, one_mul]
    omega
  have hBstrict : 2 * M < B * D := by
    have hmod := Nat.mod_lt (2 * M) hD
    have hdecomp := Nat.mod_add_div (2 * M) D
    unfold B
    rw [Nat.add_mul, one_mul, Nat.mul_comm ((2 * M) / D) D]
    omega
  have hFiber (a : ArrayLabel (Fin Q) (Fin (2 ^ s))) :
      Fintype.card {i : I // (fun t => (colorSchedule z.1 (vCode (var i)) t,
        colorSchedule z.2 (eCode (factor i)) t)) = a} ≤ B := by
    have h := hF a
    rw [bucketSize_eq_card] at h
    have hc := (le_div_iff₀ (show (0 : ℝ) < D by exact_mod_cast hD)).mp h
    have h' :
        Fintype.card {i : I // (fun t => (colorSchedule z.1 (vCode (var i)) t,
          colorSchedule z.2 (eCode (factor i)) t)) = a} * D ≤ 2 * M := by
      rw [Fintype.card_subtype]
      exact_mod_cast hc
    by_contra! hn
    exact hBstrict.not_ge ((Nat.mul_le_mul_right D hn.le).trans h')
  obtain ⟨L, hLv, hLe⟩ := exists_incidenceLayout var factor
    (fun v => colorSchedule z.1 (vCode v)) (fun e => colorSchedule z.2 (eCode e)) hFiber
  refine ⟨B, L, hBD, fun t g => ?_⟩
  unfold GroupVariables
  rw [Fintype.card_subtype, hLv]
  simpa [bucketSize_eq_card] using hG t g

/-- For every fixed occurrence bound and width, a sufficiently large
finite incidence instance has an exact count expression with arbitrary
small per-jet enumeration rate. The constants do not depend on that
instance. -/
theorem exact_counting_small_enumerations (kv ke k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ s u C₁ C₂ : ℕ, 2 ≤ u ∧
      ∀ (V E I : Type) [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E],
      ∀ F : ClauseIncidenceSystem V E I,
        (∀ v, (univ.filter fun i : I => F.variableOf i = v).card ≤ kv) →
        (∀ e, (univ.filter fun i : I => F.clauseOf i = e).card ≤ ke) →
        Fintype.card I ≤ k * Fintype.card V →
        C₁ ≤ Fintype.card I → C₂ ≤ Fintype.card V →
        ∃ B J : ℕ, ∃ L : IncidenceLayout F.variableOf F.clauseOf (u ^ 4) B (Fin (2 ^ s)),
          J ≤ Fintype.card I * (2 * u ^ 3) + 1 ∧ 0 < J ∧
          Fintype.card I * (2 * u ^ 3) < u ^ 4 * J ∧
          separatedCount F L (u ^ 3) J = (countAssignments F : ℚ) ∧
          ∀ t : Fin (u ^ 4), ∀ j < J,
            (separatedEnumerationCount L (u ^ 3) t j : ℝ) ≤
              (2 : ℝ)^s * Real.exp (ε * Fintype.card V) := by
  obtain ⟨s, u, hu, a, ha, ha1, hr⟩ := exists_small_enumerationRate k ε hε
  let Q := u ^ 4
  let R := u ^ 3
  let D := Fintype.card (ArrayLabel (Fin Q) (Fin (2 ^ s)))
  let C₁ := (kv + ke + 1) * D ^ 2
  let C₂ := (kv + ke + 1) * Q * (2 ^ s) ^ 2
  refine ⟨s, u, C₁, C₂, hu, ?_⟩
  intro V E I _ _ _ _ _ F hv he hM hM0 hN0
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨B, L, hB, hG⟩ := exists_balanced_layout hQ F.variableOf F.clauseOf hv he hM0 hN0
  let m := Fintype.card I * (2 * R)
  let J := m / Q + 1
  have hdeg : m < Q * J := by
    have hm := Nat.mod_lt m hQ
    have hd := Nat.mod_add_div m Q
    unfold J
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨B, J, L, ?_, Nat.succ_pos _, hdeg, separatedCount_eq F L R J (Nat.succ_pos _) hdeg, ?_⟩
  · unfold J m R
    have hd := Nat.div_le_self (Fintype.card I * (2 * u ^ 3)) Q
    omega
  · intro t j hj
    have hj' : j * Q ≤ m := by
      have h := Nat.div_mul_le_self m Q
      exact (Nat.mul_le_mul_right Q (show j ≤ m / Q by unfold J at hj; omega)).trans h
    refine (separatedEnumeration_le_rate hu F.variableOf F.clauseOf L t j k a ha ha1 hM hB
      (hG t) hj').trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left hr.le (by positivity)

end TruthMines.Core.Complexity.SubexponentialSAT

