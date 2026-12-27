module

public import TruthMines.Core.Complexity.SubexponentialSAT.EnumerationBounds

/-! Parameter selection for counting on a balanced bounded-degree
incidence graph. The group, support, and exceptional-measurement
exponents can be made simultaneously arbitrarily small. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical Topology
open Finset Filter Real

/-- Sum of the three exponential rates after the square-root scale
choice Q=u⁴, R=u³. -/
noncomputable def enumerationRate (r u a k : ℝ) : ℝ :=
    2 * a + (2 * k / u) * (-Real.log a) +
    6 * k * r * Real.exp (-(u ^ 2) / 2) * (Real.log 3 + 2 * u ^ 4 * Real.log r) +
    2 * Real.log 2 / r

theorem exists_small_enumerationRate (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ s u : ℕ, 2 ≤ u ∧ ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      enumerationRate ((2 : ℝ) ^ s) u a k < ε := by
  have hε4 : 0 < ε / 4 := by positivity
  let a := min (1 / 2 : ℝ) (ε / 16)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have haRate : 2 * a < ε / 4 := by
    have h := min_le_right (1 / 2 : ℝ) (ε / 16)
    linarith
  have hrT : Tendsto (fun s : ℕ => (2 : ℝ) ^ s) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨s, hs⟩ := (hrT.eventually_gt_atTop (8 * Real.log 2 / ε)).exists
  let r : ℝ := (2 : ℝ) ^ s
  have hr : 0 < r := by unfold r; positivity
  have hr1 : 1 ≤ r := by unfold r; exact one_le_pow₀ (by norm_num)
  have hrRate : 2 * Real.log 2 / r < ε / 4 := by
    apply (div_lt_iff₀ hr).mpr
    have h := (div_lt_iff₀ hε).mp hs
    linarith
  let c : ℝ := 6 * k * r + 1
  have hc : 0 < c := by unfold c; positivity
  have hcRate : 0 < ε / (4 * c) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * (k : ℝ) * (-Real.log a) / ε)
  obtain ⟨u, hu, huRate⟩ := exists_small_exceptional_rate r (ε / (4 * c)) hcRate (max 2 N)
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have huN : N ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have huT : 8 * (k : ℝ) * (-Real.log a) / ε < (u : ℝ) :=
    hN.trans_le (by exact_mod_cast huN)
  have hSupportRate : (2 * (k : ℝ) / u) * (-Real.log a) < ε / 4 := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hu0).mpr
    have h := (div_lt_iff₀ hε).mp huT
    linarith
  have hErate : 6 * (k : ℝ) * r * Real.exp (-((u : ℝ)^2) / 2) *
      (Real.log 3 + 2 * (u : ℝ)^4 * Real.log r) < ε / 4 := by
    have hx : 0 ≤ Real.exp (-((u : ℝ)^2) / 2) *
      (Real.log 3 + 2 * (u : ℝ)^4 * Real.log r) := by
      have hl := Real.log_nonneg hr1
      positivity
    calc
      _ ≤ c * (Real.exp (-((u : ℝ)^2) / 2) *
        (Real.log 3 + 2 * (u : ℝ)^4 * Real.log r)) := by
          rw [mul_assoc (6 * (k : ℝ) * r)]
          exact mul_le_mul_of_nonneg_right (by unfold c; linarith) hx
      _ < c * (ε / (4 * c)) := mul_lt_mul_of_pos_left huRate hc
      _ = _ := by field_simp
  refine ⟨s, u, hu2, a, ha, ha1, ?_⟩
  unfold enumerationRate
  change 2 * a + (2 * (k : ℝ) / u) * (-Real.log a) +
    6 * (k : ℝ) * r * rexp (-((u : ℝ)^2) / 2) *
      (Real.log 3 + 2 * (u : ℝ)^4 * Real.log r) + 2 * Real.log 2 / r < ε
  linarith

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V]

omit [Fintype E] in
/-- The actual per-coefficient count using the fixed scale parameters,
provided the layout has the balancing guarantees. -/
theorem separatedEnumeration_le_rate {s u B : ℕ} (hu : 2 ≤ u)
    (var : I → V) (factor : I → E)
    (L : IncidenceLayout var factor (u ^ 4) B (Fin (2 ^ s)))
    (t : Fin (u ^ 4)) (j k : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hM : Fintype.card I ≤ k * Fintype.card V)
    (hB : B * Fintype.card (ArrayLabel (Fin (u ^ 4)) (Fin (2 ^ s))) ≤ 3 * Fintype.card I)
    (hgroup : ∀ g : Fin (2 ^ s),
      (Fintype.card (GroupVariables (fun v => L.varSchedule v t) g) : ℝ) ≤
        2 * Fintype.card V / (2 : ℝ)^s)
    (hj : j * u ^ 4 ≤ Fintype.card I * (2 * u ^ 3)) :
    (separatedEnumerationCount L (u ^ 3) t j : ℝ) ≤
      (2 : ℝ)^s * Real.exp (Fintype.card V *
        enumerationRate ((2 : ℝ)^s) u a k) := by
  let N : ℝ := Fintype.card V
  let M : ℝ := Fintype.card I
  let r : ℝ := (2 : ℝ)^s
  let f := rexp (-((u : ℝ)^2)/2)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : 1 ≤ r := by unfold r; exact one_le_pow₀ (by norm_num)
  have hn : 0 ≤ N := by unfold N; positivity
  have hm : M ≤ k * N := by dsimp [M, N]; exact_mod_cast hM
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have huQ : 0 < u ^ 4 := by positivity
  have huR : 2 ≤ u ^ 3 := by
    calc
      _ ≤ 2 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hu _
  have hj' : (j : ℝ) ≤ 2 * (k : ℝ) * N / u := by
    apply (le_div_iff₀ hu0).mpr
    have h : (j : ℝ) * (u : ℝ)^4 ≤ M * (2 * (u : ℝ)^3) := by
      dsimp [M]
      exact_mod_cast hj
    have hh : (j : ℝ) * u * (u : ℝ)^3 ≤ 2 * (k : ℝ) * N * (u : ℝ)^3 := by
      calc
        _ = (j : ℝ) * (u : ℝ)^4 := by ring
        _ ≤ _ := h
        _ ≤ (k * N) * (2 * (u : ℝ)^3) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right hh (by positivity)
  have hS := smallSupportPairs_le_exp (V := V) j a ha ha1
  have hS' : (smallSupportPairs V j : ℝ) ≤
      rexp (N * (2 * a + (2 * (k : ℝ) / u) * (-Real.log a))) := by
    refine hS.trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_right hj' (neg_nonneg.mpr (Real.log_nonpos ha.le ha1))
    dsimp [N] at *
    calc
      _ ≤ 2 * a * Fintype.card V + 2 * (k : ℝ) * Fintype.card V / u * (-Real.log a) :=
        add_le_add (le_refl _) h
      _ = _ := by ring
  have hB' : (B : ℝ) * Fintype.card (ArrayLabel (Fin (u ^ 4)) (Fin (2 ^ s))) ≤ 3 * M := by
    dsimp [M]
    exact_mod_cast hB
  have hG := groupAssignmentCount_le L t r hr hgroup
  have hY := measurementEnumerationCount_le (α := Fin (2 ^ s)) (B := B) (u ^ 3) huQ huR M hB'
  have hY' : (Fintype.card (Fin (2 ^ s) → GroupMeasurements (Fin (2 ^ s)) (u ^ 4) B (u ^ 3)) : ℝ) ≤
      rexp (N * (6 * (k : ℝ) * r * f * (Real.log 3 + 2 * (u : ℝ)^4 * Real.log r))) := by
    refine hY.trans (Real.exp_le_exp.mpr ?_)
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have he : -2 * (((u : ℝ)^3) / 2)^2 / (u : ℝ)^4 = -(u : ℝ)^2 / 2 := by
      field_simp
    rw [he]
    change 6 * M * r * f * (Real.log 3 + 2 * (u : ℝ)^4 * Real.log r) ≤ _
    have hl := Real.log_nonneg hr1
    calc
      _ ≤ 6 * (k * N) * r * f * (Real.log 3 + 2 * (u : ℝ)^4 * Real.log r) := by
        gcongr
      _ = _ := by ring
  unfold separatedEnumerationCount
  push_cast
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hG
  change (smallSupportPairs V j : ℝ) * _ * (groupAssignmentCount L t : ℝ) ≤ _
  refine (mul_le_mul (mul_le_mul hS' hY' (by positivity) (by positivity))
    hG (by positivity) (by positivity)).trans ?_
  unfold enumerationRate
  change rexp _ * rexp _ * (r * rexp _) ≤ r * rexp _
  rw [show ∀ x y z : ℝ, x * y * (r * z) = r * (x * y * z) from fun _ _ _ => by ring,
    ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply Real.exp_le_exp.mpr
  dsimp [N, f, r]
  ring_nf
  rfl
end TruthMines.Core.Complexity.SubexponentialSAT

