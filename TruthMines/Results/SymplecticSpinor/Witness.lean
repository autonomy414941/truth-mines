module

public import TruthMines.Results.SymplecticSpinor.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Independent quadrature realizations and pointwise endpoint sharpness

1. `spinorSystem_realized`: for every degree `m`, a finite quadrature on
   `Fin q × Fin 4 × Bool` realizes `SpinorSystem` with nonconstant target
   `w + 7`, `z² = P_m * spinorSq` at every index, and `exterior = ±1 ≠ 0`.
2. `adjointSystem_realized`: a finite quadrature realizes `AdjointSystem`
   with nonconstant target `w + 7`, `|lam| = 1`, and `exterior = ±1 ≠ 0`.
3. `endpoint_obstruction`: in the abstract pointwise model, relaxing
   `|sᵢ| ≤ 2` to `|sᵢ| ≤ 1 + √2` at `m = 1` admits a realization with
   arbitrarily many even-character companions `k ≤ K` whose target `f(w) = w`
   vanishes at `0`.

This file imports only `Statement.lean` and Mathlib.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SymplecticSpinor.Witness

open Fourfold SymmetricTensor Metric Finset Real

variable {q : ℕ}

def angle (j : Fin q) : ℝ := (j.val : ℝ) * π / q
def val (j : Fin q) : ℝ := 2 * cos (angle j)
def wt (j : Fin q) : ℝ := 2 * sin (angle j) ^ 2 / q
def mask (n : ℕ) (j : Fin q) : ℝ := -cos ((n + 2 : ℝ) * angle j)

private lemma character (a : ℝ) (n : ℕ) :
    V (2 * cos a) n * sin a = sin ((n + 1 : ℝ) * a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [V]
  | one => norm_num [V, sin_two_mul]; ring
  | more n h₁ h₂ =>
    rw [V, sub_mul, mul_assoc, h₁, h₂]
    push_cast
    rw [show ((n : ℝ) + 2 + 1) * a = (((n : ℝ) + 1 + 1) * a) + a by ring]
    have e := two_mul_sin_mul_cos (((n : ℝ) + 1 + 1) * a) a
    rw [show ((n : ℝ) + 1 + 1) * a - a = (n + 1 : ℝ) * a by ring] at e
    linarith only [e]

private lemma zero_cos {j : ℕ} (hj : 0 < j) (hq : j < q) :
    (∑ i : Fin q, cos (2 * j * angle i)) = 0 := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hj.trans hq
  let d := (j : ℝ) * π / q
  have hd : 0 < d := by unfold d; positivity
  have hl : d < π := by
    rw [show d = (j : ℝ) * π / q from rfl, div_lt_iff₀ hp, mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hq) pi_pos
  have hs := sin_pos_of_pos_of_lt_pi hd hl
  apply mul_left_cancel₀ (show (2 : ℝ) * sin d ≠ 0 by positivity)
  rw [mul_zero, mul_sum]
  let g := fun i : ℕ => sin ((2 * i - 1 : ℝ) * d)
  have h (i : Fin q) : 2 * sin d * cos (2 * j * angle i) = g (i.val + 1) - g i.val := by
    have h' := two_mul_sin_mul_cos d (2 * j * angle i)
    rw [show d - 2 * j * angle i = -((2 * i.val - 1 : ℝ) * d) by unfold d angle; ring,
      show d + 2 * j * angle i = (2 * ((i.val : ℝ) + 1) - 1) * d by unfold d angle; ring,
      sin_neg] at h'
    unfold g
    push_cast
    linarith only [h']
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i), sum_range_sub]
  unfold g
  rw [show (2 * (q : ℝ) - 1) * d = -d + j * (2 * π) by unfold d; field_simp; ring,
    sin_add_nat_mul_two_pi]
  simp

private lemma cos_mean {j : ℕ} (hq : j < q) :
    (∑ i : Fin q, cos (2 * j * angle i)) = if j = 0 then (q : ℝ) else 0 := by
  by_cases h : j = 0
  · simp [h]
  rw [ite_eq_right h]
  exact zero_cos (Nat.pos_of_ne_zero h) hq

private lemma diff (n : ℕ) (j : Fin q) :
    wt j * V (val j) n =
      (cos ((n : ℝ) * angle j) - cos ((n + 2 : ℝ) * angle j)) * (q : ℝ)⁻¹ := by
  unfold wt val
  rw [cos_sub_cos,
    show ((n : ℝ) * angle j + (n + 2 : ℝ) * angle j) / 2 = (n + 1 : ℝ) * angle j by ring,
    show ((n : ℝ) * angle j - (n + 2 : ℝ) * angle j) / 2 = -angle j by ring,
    sin_neg, ← character]
  ring

private lemma even_mean {j : ℕ} (hq : j + 1 < q) :
    ∑ i : Fin q, wt i * V (val i) (2 * j) = if j = 0 then 1 else 0 := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  simp_rw [diff]
  rw [← sum_mul, sum_sub_distrib]
  push_cast
  have hh := cos_mean hq
  push_cast at hh
  rw [show 2 * (j : ℝ) + 2 = 2 * ((j : ℝ) + 1) by ring, hh,
    cos_mean (show j < q by omega)]
  simp only [sub_zero]
  split <;> simp [hp.ne']

private lemma prob (hq : 1 < q) : ∑ i : Fin q, wt i = 1 := by
  simpa [V] using even_mean (j := 0) hq

private lemma square_mean {n : ℕ} (hq : n + 1 < q) :
    ∑ i : Fin q, wt i * (V (val i) n) ^ 2 = 1 := by
  have e (i : Fin q) : wt i * V (val i) n ^ 2 =
      (1 - cos (2 * (n + 1 : ℝ) * angle i)) * (q : ℝ)⁻¹ := by
    unfold wt val
    rw [mul_assoc 2, cos_two_mul', ← character]
    have hh := sin_sq_add_cos_sq ((n + 1 : ℝ) * angle i)
    rw [← character] at hh
    have hp := congrArg (fun t => t * (q : ℝ)⁻¹) hh
    rw [div_eq_mul_inv]
    linarith only [hp]
  have hh := zero_cos (Nat.succ_pos n) hq
  push_cast at hh
  have hp : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  simp_rw [e]
  rw [← sum_mul, sum_sub_distrib, hh]
  simp [hp.ne']

private lemma tested {n : ℕ} (hq : n + 2 < q) :
    ∑ i : Fin q, wt i * (mask n i * V (val i) n) = 1 / 2 := by
  have e (i : Fin q) :
      wt i * (mask n i * V (val i) n) =
        (wt i - wt i * V (val i) (2 * (n + 1))) * (1 / 2) := by
    have eq := two_mul_sin_mul_cos ((n + 1 : ℝ) * angle i) ((n + 2 : ℝ) * angle i)
    rw [show (n + 1 : ℝ) * angle i - (n + 2 : ℝ) * angle i = -angle i by ring, sin_neg,
      show (n + 1 : ℝ) * angle i + (n + 2 : ℝ) * angle i =
        (((2 * (n + 1) : ℕ) : ℝ) + 1) * angle i by push_cast; ring,
      ← character, ← character] at eq
    unfold wt val mask
    have hh := congrArg (fun t => (sin (angle i) / (q : ℝ)) * t) eq
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  simp_rw [e]
  rw [← sum_mul, sum_sub_distrib, prob (by omega), even_mean (by omega)]
  norm_num

/-- Four tempered symplectic points `{(2,-1), (-2,1), (1,0), (-1,0)}` with
`spinor = ±1`, `spinorSq = 1`, `exterior = ±1 ≠ 0`, and zero `exterior` mean. -/
def sp1 : Fin 4 → ℝ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

def sp2 : Fin 4 → ℝ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

private lemma sp_bounds (t : Fin 4) : |sp1 t| ≤ 2 ∧ |sp2 t| ≤ 2 := by
  fin_cases t <;> norm_num [sp1, sp2]

private lemma sp_sq (t : Fin 4) : (sp1 t + sp2 t) ^ 2 = 1 := by
  fin_cases t <;> norm_num [sp1, sp2]

private lemma sp_ext_sq (t : Fin 4) : (1 + sp1 t * sp2 t) ^ 2 = 1 := by
  fin_cases t <;> norm_num [sp1, sp2]

private lemma sp_sum_one : (∑ _t : Fin 4, (1 : ℝ) / 4) = 1 := by
  simp

private lemma sp_sum_ext : (∑ t : Fin 4, ((1 : ℝ) / 4) * (1 + sp1 t * sp2 t)) = 0 := by
  simp [Fin.sum_univ_four, sp1, sp2]; norm_num

private lemma sp_sum_spin : (∑ t : Fin 4, ((1 : ℝ) / 4) * (sp1 t + sp2 t)) = 0 := by
  simp [Fin.sum_univ_four, sp1, sp2]; norm_num

private lemma sp_sum_abs : (∑ t : Fin 4, ((1 : ℝ) / 4) * ((sp1 t + sp2 t) * (sp1 t + sp2 t))) = 1 := by
  simp [Fin.sum_univ_four, sp1, sp2]; norm_num

abbrev Node (q : ℕ) := Fin q × Fin 4
abbrev Label (q : ℕ) := Node q × Bool

def nodeMass (p : Node q) : ℝ := wt p.1 * (1 / 4)
def aTrace (j : Label q) : ℝ := val j.1.1
def s1Trace (j : Label q) : ℝ := sp1 j.1.2
def s2Trace (j : Label q) : ℝ := sp2 j.1.2

def spinorTarget (m : ℕ) (j : Label q) : ℝ :=
  let raw := V (val j.1.1) m * (sp1 j.1.2 + sp2 j.1.2)
  if j.2 then -raw else raw

def spinorMod (m : ℕ) (p : Node q) : ℝ :=
  2 * mask m p.1 * (sp1 p.2 + sp2 p.2)

def μSpinor (m : ℕ) (u : ℝ) (j : Label q) : ℝ :=
  nodeMass j.1 / 2 *
    (1 / u + (if j.2 then spinorMod m j.1 else -spinorMod m j.1) / (u + 7))

private lemma prod_sum (f : Fin q → ℝ) (g : Fin 4 → ℝ) :
    (∑ p : Node q, nodeMass p * (f p.1 * g p.2)) =
      (∑ i : Fin q, wt i * f i) * (∑ t : Fin 4, ((1 : ℝ) / 4) * g t) := by
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  unfold nodeMass
  ring

def target (w : ℂ) : ℂ := w + 7

private lemma target_reg {L : ℝ} (hl : 2 ≤ L) : Regular L target := by
  have de (w : ℂ) : HasDerivAt target 1 w := (hasDerivAt_id' w).add_const 7
  refine ⟨fun z _ => (de z).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro w _ h hw
    have h' := congrArg Complex.re hw
    norm_num [target] at h'
    linarith
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have e : target w = w - 1 + 8 := by unfold target; ring
  have e' : target 1 = 8 := by unfold target; ring
  rw [e, e']
  apply (norm_add_le _ _).trans
  norm_num
  linarith [Real.add_one_le_exp L]

private lemma const_reg {L : ℝ} (hl : 0 ≤ L) : Regular L (fun _ => 1) := by
  refine ⟨differentiableOn_const _, fun _ _ _ => one_ne_zero, fun _ _ => ?_⟩
  rw [norm_one, mul_one]
  linarith [Real.add_one_le_exp L]

private lemma μSpinor_nonneg (m : ℕ) (u : ℝ) (hu : 0 < u) (_hu' : u ≤ 1)
    (j : Label q) : 0 ≤ μSpinor m u j := by
  have hm1 : |mask m j.1.1| ≤ 1 := by
    rw [mask, abs_neg]; exact abs_cos_le_one _
  have hs1 : |sp1 j.1.2 + sp2 j.1.2| ≤ 1 := by
    have hsq := sp_sq j.1.2
    nlinarith [sq_abs (sp1 j.1.2 + sp2 j.1.2)]
  have hmod : |spinorMod m j.1| ≤ 2 := by
    unfold spinorMod
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (mask m j.1.1), abs_nonneg (sp1 j.1.2 + sp2 j.1.2)]
  unfold μSpinor
  refine mul_nonneg (by unfold nodeMass wt; positivity) ?_
  have he : -(if j.2 then spinorMod m j.1 else -spinorMod m j.1) ≤ 2 := by
    split <;> linarith [(abs_le.mp hmod).1, (abs_le.mp hmod).2]
  rw [← neg_le_iff_add_nonneg', ← neg_div, div_le_div_iff₀ hu (by positivity)]
  linarith [mul_le_mul_of_nonneg_right he hu.le]

private lemma comp_spinor {m : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {W : Label q → ℝ} {r : ℝ} (g : Node q → ℝ)
    (hW : ∀ j, W j = g j.1) (hr : ∑ p : Node q, nodeMass p * g p = r) :
    Companion L (μSpinor m) W r := by
  refine ⟨fun _ => 1, const_reg hL, fun u _ _ => ?_⟩
  simp only [deriv_const', zero_div, Complex.zero_re, sub_zero]
  have ss : (∑ j : Label q, μSpinor m u j * W j) = r / u := by
    rw [Fintype.sum_prod_type, ← hr, div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro p _
    simp only [Fintype.sum_bool, μSpinor, hW, Bool.false_eq_true, ite_true, ite_false]
    ring
  rw [← ss]
  exact hasSum_fintype _

/-- Non-vacuous realization of `SpinorSystem` at every degree `m`, with
non-vanishing `exterior = ±1`, exact trace equality `z² = P_m * spinorSq`,
and nonconstant target `w + 7`. -/
theorem spinorSystem_realized (m q : ℕ) (hq : 2 * m + 16 < q) :
    SpinorSystem m (2 * ((m : ℝ) + 1)) (μSpinor (q := q) m)
      aTrace s1Trace s2Trace (spinorTarget m) target ∧
    (∀ j : Label q, spinorTarget m j ^ 2 =
      P m aTrace j * spinorSq s1Trace s2Trace j) ∧
    (∀ j : Label q, exterior s1Trace s2Trace j ^ 2 = 1) ∧
    target (-7) = 0 := by
  have hsize (j : Label q) : spinorTarget m j ^ 2 =
      P m aTrace j * spinorSq s1Trace s2Trace j := by
    unfold spinorTarget P spinorSq aTrace s1Trace s2Trace
    split <;> ring
  have hext (j : Label q) : exterior s1Trace s2Trace j ^ 2 = 1 :=
    sp_ext_sq j.1.2
  have hrep : Represents (2 * ((m : ℝ) + 1)) (μSpinor (q := q) m)
      (spinorTarget m) 0 target := by
    refine ⟨target_reg (by linarith [Nat.cast_nonneg (α := ℝ) m]), fun u _ _ => ?_⟩
    have de : HasDerivAt target 1 u := (hasDerivAt_id' _).add_const 7
    have e : (deriv target (u : ℂ) / target u).re = 1 / (u + 7) := by
      rw [de.deriv]; unfold target; norm_cast
    rw [e, zero_div]
    have hmom : ∑ p : Node q, nodeMass p *
        (spinorMod m p * (V (val p.1) m * (sp1 p.2 + sp2 p.2))) = 1 := by
      have hp := prod_sum (q := q)
        (fun i => 2 * (mask m i * V (val i) m))
        (fun t => (sp1 t + sp2 t) * (sp1 t + sp2 t))
      have heq : (∑ p : Node q, nodeMass p *
          (spinorMod m p * (V (val p.1) m * (sp1 p.2 + sp2 p.2)))) =
          ∑ p : Node q, nodeMass p *
            ((2 * (mask m p.1 * V (val p.1) m)) *
             ((sp1 p.2 + sp2 p.2) * (sp1 p.2 + sp2 p.2))) := by
        apply sum_congr rfl; intro p _; unfold spinorMod; ring
      rw [heq, hp, sp_sum_abs, mul_one]
      have ht := tested (q := q) (n := m) (by omega)
      have h2 : (∑ i : Fin q, wt i * (2 * (mask m i * V (val i) m))) =
          2 * (∑ i : Fin q, wt i * (mask m i * V (val i) m)) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      rw [h2, ht]; norm_num
    have ss : (∑ j : Label q, μSpinor m u j * spinorTarget m j) = 0 - 1 / (u + 7) := by
      rw [Fintype.sum_prod_type]
      calc _ = ∑ p : Node q, (-1 / (u + 7)) * (nodeMass p *
            (spinorMod m p * (V (val p.1) m * (sp1 p.2 + sp2 p.2)))) := by
            apply sum_congr rfl; intro p _
            simp only [Fintype.sum_bool, μSpinor, spinorTarget,
              Bool.false_eq_true, ite_true, ite_false]
            ring
        _ = 0 - 1 / (u + 7) := by rw [← Finset.mul_sum, hmom]; ring
    rw [← ss]
    exact hasSum_fintype _
  refine ⟨⟨μSpinor_nonneg m, fun j => sp_bounds j.1.2, fun j => (hsize j).le,
    hrep,
    comp_spinor (by positivity) (fun p => (sp1 p.2 + sp2 p.2) ^ 2)
      (fun _ => rfl) (by
        have hp := prod_sum (q := q) (fun _ => 1) (fun t => (sp1 t + sp2 t) ^ 2)
        have heq : (∑ p : Node q, nodeMass p * (sp1 p.2 + sp2 p.2) ^ 2) =
            ∑ p : Node q, nodeMass p * (1 * (sp1 p.2 + sp2 p.2) ^ 2) := by
          apply sum_congr rfl; intro p _; ring
        have h1 : (∑ t : Fin 4, ((1 : ℝ) / 4) * (sp1 t + sp2 t) ^ 2) = 1 := by
          simpa [sq] using sp_sum_abs
        have hw1 : (∑ i : Fin q, wt i * 1) = 1 := by simpa using prob (by omega)
        rw [heq, hp, hw1, h1, mul_one]),
    fun k hk => comp_spinor (by positivity) (fun p => V (val p.1) (2 * k))
      (fun _ => rfl) (by
        have hp := prod_sum (q := q) (fun i => V (val i) (2 * k)) (fun _ => 1)
        simp only [mul_one] at hp
        rw [hp, even_mean (by omega), sp_sum_one, mul_one]),
    fun k _ => comp_spinor (by positivity)
      (fun p => (1 + sp1 p.2 * sp2 p.2) * V (val p.1) (2 * k))
      (fun _ => rfl) (by
        have hp := prod_sum (q := q) (fun i => V (val i) (2 * k))
          (fun t => 1 + sp1 t * sp2 t)
        have heq : (∑ p : Node q, nodeMass p *
            ((1 + sp1 p.2 * sp2 p.2) * V (val p.1) (2 * k))) =
            ∑ p : Node q, nodeMass p *
              (V (val p.1) (2 * k) * (1 + sp1 p.2 * sp2 p.2)) := by
          apply sum_congr rfl; intro p _; ring
        rw [heq, hp, sp_sum_ext, mul_zero])⟩,
    hsize, hext, by norm_num [target]⟩

def lamAdj (j : Label q) : ℝ := if j.2 then -(sp1 j.1.2 + sp2 j.1.2) else (sp1 j.1.2 + sp2 j.1.2)
def z0Adj (j : Label q) : ℝ := lamAdj j * spinor s1Trace s2Trace j
def z1Adj (j : Label q) : ℝ := lamAdj j * U aTrace 1 j * spinor s1Trace s2Trace j
def z2Adj (j : Label q) : ℝ := lamAdj j * U aTrace 2 j * spinor s1Trace s2Trace j

def adjMod (p : Node q) : ℝ := V (val p.1) 2

def μAdj (u : ℝ) (j : Label q) : ℝ :=
  nodeMass j.1 / 2 * (1 / u + (if j.2 then adjMod j.1 else -adjMod j.1) / (u + 7))

/-- Non-vacuous realization of `AdjointSystem` with `|lam| = 1`,
`exterior = ±1 ≠ 0`, and nonconstant target `w + 7`. -/
theorem adjointSystem_realized (q : ℕ) (hq : 5 < q) :
    AdjointSystem 2 (μAdj (q := q)) aTrace s1Trace s2Trace
      lamAdj z0Adj z1Adj z2Adj target ∧
    (∀ j : Label q, |lamAdj j| = 1) ∧
    (∀ j : Label q, exterior s1Trace s2Trace j ^ 2 = 1) ∧
    target (-7) = 0 := by
  have hlam_eq (j : Label q) : |lamAdj j| = 1 := by
    unfold lamAdj
    have hsq := sp_sq j.1.2
    have habs : |sp1 j.1.2 + sp2 j.1.2| = 1 := by
      have : |sp1 j.1.2 + sp2 j.1.2| ^ 2 = 1 ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (sp1 j.1.2 + sp2 j.1.2)]
    split
    · rw [abs_neg]; exact habs
    · exact habs
  have hμnn (u : ℝ) (hu : 0 < u) (_hu' : u ≤ 1) (j : Label q) : 0 ≤ μAdj u j := by
    have hcos := abs_le.mp (abs_cos_le_one (angle j.1.1))
    have hc2 : cos (angle j.1.1) ^ 2 ≤ 1 := by nlinarith [hcos.1, hcos.2]
    have hm1 : |adjMod j.1| ≤ 3 := by
      unfold adjMod val
      rw [abs_le]
      have hv2 : V (2 * cos (angle j.1.1)) 2 = 4 * cos (angle j.1.1) ^ 2 - 1 := by
        simp [V]; ring
      rw [hv2]
      constructor <;> nlinarith [sq_nonneg (cos (angle j.1.1))]
    unfold μAdj
    refine mul_nonneg (by unfold nodeMass wt; positivity) ?_
    have he : -(if j.2 then adjMod j.1 else -adjMod j.1) ≤ 3 := by
      split <;> linarith [(abs_le.mp hm1).1, (abs_le.mp hm1).2]
    rw [← neg_le_iff_add_nonneg', ← neg_div, div_le_div_iff₀ hu (by positivity)]
    linarith [mul_le_mul_of_nonneg_right he hu.le]
  have comp_even {W : Label q → ℝ} {r : ℝ} (g : Node q → ℝ)
      (hW : ∀ j, W j = g j.1) (hr : ∑ p : Node q, nodeMass p * g p = r) :
      Companion 2 (μAdj (q := q)) W r := by
    refine ⟨fun _ => 1, const_reg (by norm_num), fun u _ _ => ?_⟩
    simp only [deriv_const', zero_div, Complex.zero_re, sub_zero]
    have ss : (∑ j : Label q, μAdj u j * W j) = r / u := by
      rw [Fintype.sum_prod_type, ← hr, div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl; intro p _
      simp only [Fintype.sum_bool, μAdj, hW, Bool.false_eq_true, ite_true, ite_false]
      ring
    rw [← ss]; exact hasSum_fintype _
  have comp_odd {W : Label q → ℝ} (g : Node q → ℝ)
      (hW : ∀ j, W j = if j.2 then -g j.1 else g j.1)
      (hr : ∑ p : Node q, nodeMass p * (adjMod p * g p) = 0) :
      Companion 2 (μAdj (q := q)) W 0 := by
    refine ⟨fun _ => 1, const_reg (by norm_num), fun u _ _ => ?_⟩
    simp only [deriv_const', zero_div, Complex.zero_re, sub_zero]
    have ss : (∑ j : Label q, μAdj u j * W j) = 0 := by
      rw [Fintype.sum_prod_type]
      calc _ = ∑ p : Node q, (-1 / (u + 7)) * (nodeMass p * (adjMod p * g p)) := by
            apply sum_congr rfl; intro p _
            simp only [Fintype.sum_bool, μAdj, hW, Bool.false_eq_true, ite_true, ite_false]
            ring
        _ = 0 := by rw [← Finset.mul_sum, hr, mul_zero]
    rw [← ss]; exact hasSum_fintype _
  have hz_forms (j : Label q) :
      z0Adj j = (if j.2 then -1 else 1) ∧
      z1Adj j = (if j.2 then -V (val j.1.1) 2 else V (val j.1.1) 2) ∧
      z2Adj j = (if j.2 then -V (val j.1.1) 4 else V (val j.1.1) 4) := by
    unfold z0Adj z1Adj z2Adj lamAdj U spinor aTrace s1Trace s2Trace
    have hsq := sp_sq j.1.2
    refine ⟨?_, ?_, ?_⟩
    · split <;> linarith [hsq]
    · simp only [Nat.mul_one]
      split
      · calc -(sp1 j.1.2 + sp2 j.1.2) * V (val j.1.1) 2 * (sp1 j.1.2 + sp2 j.1.2)
            = -V (val j.1.1) 2 * (sp1 j.1.2 + sp2 j.1.2) ^ 2 := by ring
          _ = -V (val j.1.1) 2 := by rw [hsq]; ring
      · calc (sp1 j.1.2 + sp2 j.1.2) * V (val j.1.1) 2 * (sp1 j.1.2 + sp2 j.1.2)
            = V (val j.1.1) 2 * (sp1 j.1.2 + sp2 j.1.2) ^ 2 := by ring
          _ = V (val j.1.1) 2 := by rw [hsq]; ring
    · show (if j.2 then -(sp1 j.1.2 + sp2 j.1.2) else sp1 j.1.2 + sp2 j.1.2) *
          V (val j.1.1) 4 * (sp1 j.1.2 + sp2 j.1.2) = _
      split
      · calc -(sp1 j.1.2 + sp2 j.1.2) * V (val j.1.1) 4 * (sp1 j.1.2 + sp2 j.1.2)
            = -V (val j.1.1) 4 * (sp1 j.1.2 + sp2 j.1.2) ^ 2 := by ring
          _ = -V (val j.1.1) 4 := by rw [hsq]; ring
      · calc (sp1 j.1.2 + sp2 j.1.2) * V (val j.1.1) 4 * (sp1 j.1.2 + sp2 j.1.2)
            = V (val j.1.1) 4 * (sp1 j.1.2 + sp2 j.1.2) ^ 2 := by ring
          _ = V (val j.1.1) 4 := by rw [hsq]; ring
  have hz1_rep : Represents 2 (μAdj (q := q)) z1Adj 0 target := by
    refine ⟨target_reg (by norm_num), fun u _ _ => ?_⟩
    have de : HasDerivAt target 1 u := (hasDerivAt_id' _).add_const 7
    have e : (deriv target (u : ℂ) / target u).re = 1 / (u + 7) := by
      rw [de.deriv]; unfold target; norm_cast
    rw [e, zero_div]
    have hmom : ∑ p : Node q, nodeMass p * (adjMod p * V (val p.1) 2) = 1 := by
      have hp := prod_sum (q := q) (fun i => V (val i) 2 ^ 2) (fun _ => 1)
      simp only [mul_one] at hp
      have heq : (∑ p : Node q, nodeMass p * (adjMod p * V (val p.1) 2)) =
          ∑ p : Node q, nodeMass p * V (val p.1) 2 ^ 2 := by
        apply sum_congr rfl; intro p _; unfold adjMod; ring
      rw [heq, hp, square_mean (q := q) (n := 2) (by omega), sp_sum_one, mul_one]
    have ss : (∑ j : Label q, μAdj u j * z1Adj j) = 0 - 1 / (u + 7) := by
      rw [Fintype.sum_prod_type]
      calc _ = ∑ p : Node q, (-1 / (u + 7)) * (nodeMass p * (adjMod p * V (val p.1) 2)) := by
            apply sum_congr rfl; intro p _
            have h0 := (hz_forms (p, false)).2.1
            have h1 := (hz_forms (p, true)).2.1
            simp only [Fintype.sum_bool, μAdj, h0, h1, Bool.false_eq_true, ite_true, ite_false]
            ring
        _ = 0 - 1 / (u + 7) := by rw [← Finset.mul_sum, hmom]; ring
    rw [← ss]; exact hasSum_fintype _
  refine ⟨⟨hμnn, fun j => sp_bounds j.1.2, fun j => (hlam_eq j).le,
    fun _ => ⟨rfl, rfl, rfl⟩, hz1_rep,
    comp_even (fun _ => 1) (fun _ => rfl) (by
      have hp := prod_sum (q := q) (fun _ => 1) (fun _ => 1)
      simp only [mul_one] at hp ⊢
      rw [hp, prob (by omega), sp_sum_one, mul_one]),
    comp_even (fun p => V (val p.1) (2 * 1)) (fun _ => rfl) (by
      have hp := prod_sum (q := q) (fun i => V (val i) (2 * 1)) (fun _ => 1)
      simp only [mul_one] at hp
      rw [hp, even_mean (q := q) (j := 1) (by omega), sp_sum_one]; norm_num),
    comp_even (fun p => V (val p.1) (2 * 2)) (fun _ => rfl) (by
      have hp := prod_sum (q := q) (fun i => V (val i) (2 * 2)) (fun _ => 1)
      simp only [mul_one] at hp
      rw [hp, even_mean (q := q) (j := 2) (by omega), sp_sum_one]; norm_num),
    comp_odd (fun _ => 1) (fun j => (hz_forms j).1) (by
      have hp := prod_sum (q := q) (fun i => V (val i) (2 * 1)) (fun _ => 1)
      simp only [mul_one] at hp
      have heq : (∑ p : Node q, nodeMass p * (adjMod p * 1)) =
          ∑ p : Node q, nodeMass p * V (val p.1) (2 * 1) := by
        apply sum_congr rfl; intro p _; unfold adjMod; ring
      rw [heq, hp, even_mean (q := q) (j := 1) (by omega), sp_sum_one]; norm_num),
    comp_odd (fun p => V (val p.1) 4) (fun j => (hz_forms j).2.2) (by
      have hid (t : ℝ) : V t 2 * V t 4 = V t (2 * 1) + V t (2 * 2) + V t (2 * 3) := by
        simp [V]; ring
      have hp1 := prod_sum (q := q) (fun i => V (val i) (2 * 1)) (fun _ => 1)
      have hp2 := prod_sum (q := q) (fun i => V (val i) (2 * 2)) (fun _ => 1)
      have hp3 := prod_sum (q := q) (fun i => V (val i) (2 * 3)) (fun _ => 1)
      rw [even_mean (q := q) (j := 1) (by omega)] at hp1
      rw [even_mean (q := q) (j := 2) (by omega)] at hp2
      rw [even_mean (q := q) (j := 3) (by omega)] at hp3
      have heq : (∑ p : Node q, nodeMass p * (adjMod p * V (val p.1) 4)) =
          (∑ p : Node q, nodeMass p * (V (val p.1) (2 * 1) * 1)) +
          (∑ p : Node q, nodeMass p * (V (val p.1) (2 * 2) * 1)) +
          (∑ p : Node q, nodeMass p * (V (val p.1) (2 * 3) * 1)) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro p _
        unfold adjMod
        rw [hid (val p.1)]
        ring
      rw [heq, hp1, hp2, hp3]; norm_num),
    comp_even (fun p => 1 + sp1 p.2 * sp2 p.2) (fun _ => rfl) (by
      have hp := prod_sum (q := q) (fun _ => 1) (fun t => 1 + sp1 t * sp2 t)
      have heq : (∑ p : Node q, nodeMass p * (1 + sp1 p.2 * sp2 p.2)) =
          ∑ p : Node q, nodeMass p * (1 * (1 + sp1 p.2 * sp2 p.2)) := by
        apply sum_congr rfl; intro p _; ring
      rw [heq, hp, sp_sum_ext, mul_zero]),
    comp_even (fun p => (1 + sp1 p.2 * sp2 p.2) * V (val p.1) (2 * 1)) (fun _ => rfl) (by
      have hp := prod_sum (q := q) (fun i => V (val i) (2 * 1)) (fun t => 1 + sp1 t * sp2 t)
      have heq : (∑ p : Node q, nodeMass p * ((1 + sp1 p.2 * sp2 p.2) * V (val p.1) (2 * 1))) =
          ∑ p : Node q, nodeMass p * (V (val p.1) (2 * 1) * (1 + sp1 p.2 * sp2 p.2)) := by
        apply sum_congr rfl; intro p _; ring
      rw [heq, hp, sp_sum_ext, mul_zero]),
    comp_even (fun p => (1 + sp1 p.2 * sp2 p.2) * V (val p.1) (2 * 2)) (fun _ => rfl) (by
      have hp := prod_sum (q := q) (fun i => V (val i) (2 * 2)) (fun t => 1 + sp1 t * sp2 t)
      have heq : (∑ p : Node q, nodeMass p * ((1 + sp1 p.2 * sp2 p.2) * V (val p.1) (2 * 2))) =
          ∑ p : Node q, nodeMass p * (V (val p.1) (2 * 2) * (1 + sp1 p.2 * sp2 p.2)) := by
        apply sum_congr rfl; intro p _; ring
      rw [heq, hp, sp_sum_ext, mul_zero])⟩,
    hlam_eq, fun j => sp_ext_sq j.1.2, by norm_num [target]⟩

def endS1 (i : Fin q) : ℝ := (-val i + √(val i ^ 2 + 4)) / 2
def endS2 (i : Fin q) : ℝ := (-val i - √(val i ^ 2 + 4)) / 2
def endZ (i : Fin q) : ℝ := -(val i ^ 2)
def μEnd (u : ℝ) (i : Fin q) : ℝ := wt i / u

/-- Pointwise-model sharpness at `M = 1 + √2` (`m = 1`): for any finite moment
cutoff `K`, relaxing `|sᵢ| ≤ 2` to `|sᵢ| ≤ 1 + √2` admits a system whose target
`f(w) = w` vanishes at `0`. -/
theorem endpoint_obstruction (K q : ℕ) (hq : K + 2 < q) {L : ℝ} (hL : 3 ≤ L) :
    (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ i : Fin q, 0 ≤ μEnd u i) ∧
    (∀ i : Fin q, |endS1 i| ≤ 1 + √2 ∧ |endS2 i| ≤ 1 + √2) ∧
    (∀ i : Fin q, endZ i ^ 2 = P 1 val i * spinorSq endS1 endS2 i) ∧
    Represents L (μEnd (q := q)) endZ 0 (fun w => w) ∧
    Companion L (μEnd (q := q)) (spinorSq endS1 endS2) 1 ∧
    (∀ k ≤ K, Companion L (μEnd (q := q)) (U val k) (if k = 0 then 1 else 0)) ∧
    (∀ k ≤ K, Companion L (μEnd (q := q)) (exterior endS1 endS2 * U val k) 0) ∧
    (fun w : ℂ => w) 0 = 0 := by
  have hval_le (i : Fin q) : |val i| ≤ 2 := by
    unfold val
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_cos_le_one (angle i)]
  have hsqrt_le (i : Fin q) : √(val i ^ 2 + 4) ≤ 2 * √2 := by
    obtain ⟨hvl, hvu⟩ := abs_le.mp (hval_le i)
    have hv2 : val i ^ 2 ≤ 4 := by nlinarith
    calc √(val i ^ 2 + 4) ≤ √(4 + 4) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * √2 := by
        rw [show (4 + 4 : ℝ) = 2 ^ 2 * 2 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs_bds (i : Fin q) : |endS1 i| ≤ 1 + √2 ∧ |endS2 i| ≤ 1 + √2 := by
    have hs0 : 0 ≤ √(val i ^ 2 + 4) := Real.sqrt_nonneg _
    obtain ⟨hl, hu⟩ := abs_le.mp (hval_le i)
    have hsu := hsqrt_le i
    unfold endS1 endS2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
           abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hext0 (i : Fin q) : exterior endS1 endS2 i = 0 := by
    unfold exterior endS1 endS2
    have hsq : √(val i ^ 2 + 4) ^ 2 = val i ^ 2 + 4 :=
      Real.sq_sqrt (by positivity)
    linarith [show 1 + (-val i + √(val i ^ 2 + 4)) / 2 * ((-val i - √(val i ^ 2 + 4)) / 2) =
      1 + (val i ^ 2 - √(val i ^ 2 + 4) ^ 2) / 4 by ring]
  have hsp_sq (i : Fin q) : spinorSq endS1 endS2 i = val i ^ 2 := by
    unfold spinorSq endS1 endS2; ring
  have hid_reg : Regular L (fun w : ℂ => w) := by
    refine ⟨differentiableOn_id, ?_, ?_⟩
    · intro w _ hw h0
      change w = 0 at h0
      rw [h0] at hw
      norm_num at hw
    · intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have h13 : ‖w‖ ≤ 13 := by
        have := norm_add_le (w - 1) 1
        simp only [sub_add_cancel, norm_one] at this
        linarith
      rw [norm_one, mul_one]
      have hexp3 : (13 : ℝ) ≤ Real.exp 3 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      exact h13.trans (hexp3.trans (Real.exp_le_exp.mpr hL))
  have comp_end {W : Fin q → ℝ} {r : ℝ} (hr : ∑ i : Fin q, wt i * W i = r) :
      Companion L (μEnd (q := q)) W r := by
    refine ⟨fun _ => 1, const_reg (by linarith), fun u _ _ => ?_⟩
    simp only [deriv_const', zero_div, Complex.zero_re, sub_zero]
    have ss : (∑ i : Fin q, μEnd u i * W i) = r / u := by
      rw [← hr, div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl; intro i _; unfold μEnd; ring
    rw [← ss]; exact hasSum_fintype _
  refine ⟨fun u hu _ i => by unfold μEnd wt; positivity,
    hs_bds,
    fun i => by unfold endZ P; rw [hsp_sq]; simp [V]; ring,
    ⟨hid_reg, fun u hu _ => ?_⟩,
    comp_end (by
      have heq : (∑ i : Fin q, wt i * spinorSq endS1 endS2 i) =
          ∑ i : Fin q, wt i * V (val i) 1 ^ 2 := by
        apply sum_congr rfl; intro i _; rw [hsp_sq]; simp [V]
      rw [heq, square_mean (q := q) (n := 1) (by omega)]),
    fun k hk => comp_end (even_mean (q := q) (j := k) (by omega)),
    fun k _ => comp_end (by
      apply sum_eq_zero
      intro i _
      change wt i * (exterior endS1 endS2 i * U val k i) = 0
      rw [hext0 i, zero_mul, mul_zero]),
    rfl⟩
  rw [deriv_id'']
  change HasSum (fun j => μEnd u j * endZ j) (0 / u - ((1 : ℂ) / (u : ℂ)).re)
  rw [one_div, ← Complex.ofReal_inv, Complex.ofReal_re, zero_div]
  have ss : (∑ i : Fin q, μEnd u i * endZ i) = 0 - u⁻¹ := by
    have h1 := square_mean (q := q) (n := 1) (by omega)
    have heq : (∑ i : Fin q, μEnd u i * endZ i) =
        -(u⁻¹ * (∑ i : Fin q, wt i * V (val i) 1 ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply sum_congr rfl; intro i _; unfold μEnd endZ; simp [V]; ring
    rw [heq, h1]; ring
  rw [← ss]; exact hasSum_fintype _

end TruthMines.Results.SymplecticSpinor.Witness

