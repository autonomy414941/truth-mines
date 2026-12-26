module

public import TruthMines.Core.InformationTheory.BinaryAdder
public import TruthMines.Core.Analysis.ReverseMinkowski
public import TruthMines.Results.ManyAdder.Induction
public import TruthMines.Results.ManyAdder.Uniform
public import TruthMines.Results.ManyAdder.Minkowski
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# General PSD-kernel reduction for Gu's Conjecture 5.4 above order one

Given a symmetric reflection-invariant kernel `K = Wᵀ W` on `Fin (h + 2)` whose
shifted kernel `R((i, x), (j, y)) = K(i + y, j + x)` also factors as `Uᵀ U`:
1. The tensor energy `E_n(F) = ⟨F, K^{⊗ n} F⟩` is bounded above by `(C^n ‖F‖ₐ)²`
   via reverse Minkowski at exponent `a / 2 ∈ (1/2, 1]`.
2. For `F_k = p^{*k} * u^{*(h+1-k)}`, `R^{⊗ n} ≽ 0` gives log-convexity
   `E_n(F_k)² ≤ E_n(F_{k-1}) E_n(F_{k+1})`.
3. Reflection invariance and convexity of `E_n` give `E_n(F_0) ≤ E_n(F_1)`.
4. Combining these yields `E_n(F_0) ≤ E_n(F_{h+1}) ≤ (C^n ‖p^{*(h+1)}‖ₐ)²`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderFourth

open Finset Function Real
open scoped Classical

open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

/-- Increment a count in `Count h` by a single bit `b : Bool`. -/
def step {h : ℕ} (i : Count h) (b : Bool) : Count (h + 1) :=
  ⟨i.val + b.toNat, by cases b <;> dsimp [Bool.toNat] <;> omega⟩

/-- A factored PSD kernel `K = Wᵀ W` on `Count (h + 1)` with factored shifted
kernel `R((i, x), (j, y)) = K(i + y, j + x) = (Uᵀ U)((i, x), (j, y))`. -/
structure Kernel (h m r : ℕ) where
  W : Fin m → Count (h + 1) → ℝ
  U : Fin r → Count h × Bool → ℝ
  refl : ∀ i j : Count (h + 1),
    (∑ c : Fin m, W c i.rev * W c j.rev) = ∑ c : Fin m, W c i * W c j
  cross : ∀ (i : Count h) (x : Bool) (j : Count h) (y : Bool),
    (∑ c : Fin m, W c (step i y) * W c (step j x)) =
      ∑ t : Fin r, U t (i, x) * U t (j, y)

namespace Kernel

variable {h m r n : ℕ} (κ : Kernel h m r)

/-- The 1-coordinate kernel `K(i, j) = ∑ c, W c i * W c j`. -/
def K (i j : Count (h + 1)) : ℝ :=
  ∑ c : Fin m, κ.W c i * κ.W c j

/-- The `n`-dimensional tensor energy `E_n(f) = ∑_c (∑_s f(s) ∏_j W_{c_j}(s_j))²`. -/
def energy (f : Output (h + 1) n → ℝ) : ℝ :=
  ∑ c : Fin n → Fin m, (∑ s : Output (h + 1) n, f s * ∏ j : Fin n, κ.W (c j) (s j)) ^ 2

theorem energy_nonneg (f : Output (h + 1) n → ℝ) : 0 ≤ κ.energy f :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Quadratic-form expansion of the `n`-dimensional tensor energy. -/
theorem energy_eq_quad (f : Output (h + 1) n → ℝ) :
    κ.energy f =
      ∑ s : Output (h + 1) n, ∑ s' : Output (h + 1) n,
        f s * f s' * ∏ j : Fin n, κ.K (s j) (s' j) := by
  unfold energy K
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun s' _ ↦ ?_
  have hprod :
      (∑ c : Fin n → Fin m,
        f s * (∏ j : Fin n, κ.W (c j) (s j)) * (f s' * ∏ j : Fin n, κ.W (c j) (s' j))) =
      f s * f s' * ∑ c : Fin n → Fin m, ∏ j : Fin n, (κ.W (c j) (s j) * κ.W (c j) (s' j)) := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [prod_mul_distrib]
    ring
  rw [hprod, ← Fintype.prod_sum (fun j c ↦ κ.W c (s j) * κ.W c (s' j))]

/-- One-coordinate ℓᵃ-to-ℓ² operator bound for `W`. -/
def Bounded (a C : ℝ) : Prop :=
  ∀ v : Count (h + 1) → ℝ,
    (∑ c : Fin m, (∑ i : Count (h + 1), κ.W c i * v i) ^ 2) ≤
      C ^ 2 * lp a (fun i ↦ |v i|) ^ 2

private theorem lp_sq_eq {Ω : Type} [Fintype Ω] {a : ℝ} (ha : 0 < a) (f : Ω → ℝ) :
    lp a (fun x ↦ |f x|) ^ 2 = lp (a / 2) (fun x ↦ |f x| ^ 2) := by
  have hnonneg : ∀ x, 0 ≤ |f x| := fun x ↦ abs_nonneg _
  have hsum : ∑ x, (|f x| ^ 2) ^ (a / 2) = ∑ x, |f x| ^ a := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← rpow_natCast (|f x|) 2, ← rpow_mul (hnonneg x)]
    congr 1; push_cast; ring
  unfold lp
  rw [hsum, ← rpow_natCast _ 2, ← rpow_mul (sum_nonneg fun x _ ↦ rpow_nonneg (hnonneg x) _)]
  congr 1; push_cast; field_simp

private theorem recombine_lp {Ω : Type} [Fintype Ω] {a : ℝ} (ha : 1 < a) (hu : a ≤ 2)
    (F : Fin m → Ω → ℝ) :
    (∑ c : Fin m, lp a (fun u ↦ |F c u|) ^ 2) ≤
      lp (a / 2) (fun u ↦ ∑ c : Fin m, F c u ^ 2) := by
  have ha0 : 0 < a := by linarith
  simp_rw [lp_sq_eq ha0, show ∀ c u, |F c u| ^ 2 = F c u ^ 2 from fun _ _ ↦ sq_abs _]
  rcases hu.eq_or_lt with rfl | hlt
  · simp only [lp, div_self (by norm_num : (2 : ℝ) ≠ 0), inv_one, rpow_one]
    rw [sum_comm]
  · have hrm := reverse_minkowski (half_pos ha0) (by linarith : a / 2 < 1)
      (fun c u ↦ F c u ^ 2) (fun _ _ ↦ sq_nonneg _) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    simpa only [mul_one, one_mul] using hrm

/-- Tensorization of the 1-coordinate operator bound `Bounded a C` to `n` coordinates. -/
theorem energy_upper {a C : ℝ} (ha : 1 < a) (hu : a ≤ 2) (hC : 0 ≤ C)
    (hb : κ.Bounded a C) (f : Output (h + 1) n → ℝ) :
    κ.energy f ≤ (C ^ n * lp a (fun s ↦ |f s|)) ^ 2 := by
  have ha0 : 0 < a := by linarith
  induction n with
  | zero =>
    unfold energy
    simp only [pow_zero, one_mul, Finset.univ_unique, sum_singleton, Finset.univ_eq_empty,
      prod_empty, mul_one]
    rw [lp, Finset.univ_unique, sum_singleton, rpow_rpow_inv (abs_nonneg _) ha0.ne', sq_abs]
  | succ n ih =>
    let G (u : Output (h + 1) n) (k : Count (h + 1)) : ℝ := f (Fin.cons k u)
    let F (c : Fin m) (u : Output (h + 1) n) : ℝ := ∑ k : Count (h + 1), κ.W c k * G u k
    have hsplit : κ.energy f = ∑ c : Fin m, κ.energy (F c) := by
      unfold energy
      rw [sum_cons (α := Fin m)]
      refine sum_congr rfl fun c _ ↦ sum_congr rfl fun w _ ↦ ?_
      congr 1
      rw [sum_cons (α := Count (h + 1))]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [sum_comm]
      refine sum_congr rfl fun u _ ↦ ?_
      simp only [F, G, sum_mul]
      refine sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    have hstep :
        (∑ c : Fin m, κ.energy (F c)) ≤
          C ^ (2 * n) * ∑ c : Fin m, lp a (fun u ↦ |F c u|) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun c _ ↦ ?_
      calc κ.energy (F c) ≤ (C ^ n * lp a (fun u ↦ |F c u|)) ^ 2 := ih (F c)
        _ = C ^ (2 * n) * lp a (fun u ↦ |F c u|) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2]
    have hrec := recombine_lp ha hu F
    have hpt :
        lp (a / 2) (fun u ↦ ∑ c : Fin m, F c u ^ 2) ≤
          lp (a / 2) (fun u ↦ C ^ 2 * lp a (fun k ↦ |G u k|) ^ 2) := by
      have ha2 : 0 < a / 2 := half_pos ha0
      unfold lp
      exact rpow_le_rpow
        (sum_nonneg fun u _ ↦ rpow_nonneg (sum_nonneg fun c _ ↦ sq_nonneg _) _)
        (sum_le_sum fun u _ ↦ rpow_le_rpow (sum_nonneg fun c _ ↦ sq_nonneg _) (hb (G u)) ha2.le)
        (inv_nonneg.mpr ha2.le)
    have hscale :
        lp (a / 2) (fun u ↦ C ^ 2 * lp a (fun k ↦ |G u k|) ^ 2) =
          C ^ 2 * lp a (fun s ↦ |f s|) ^ 2 := by
      rw [lp_scale (half_pos ha0) (fun _ ↦ sq_nonneg _) (sq_nonneg C)]
      congr 1
      rw [lp_sq_eq ha0 f]
      unfold lp
      congr 1
      rw [sum_cons (α := Count (h + 1)), sum_comm]
      refine sum_congr rfl fun u _ ↦ ?_
      change (lp a (fun k ↦ |G u k|) ^ 2) ^ (a / 2) = _
      rw [lp_sq_eq ha0 (G u)]
      unfold lp
      rw [rpow_inv_rpow (sum_nonneg fun k _ ↦ rpow_nonneg (sq_nonneg _) _) (half_pos ha0).ne']
    have hcomb := hstep.trans (mul_le_mul_of_nonneg_left (hrec.trans (hpt.trans_eq hscale))
      (pow_nonneg hC _))
    calc ∑ c : Fin m, κ.energy (F c)
        ≤ C ^ (2 * n) * (C ^ 2 * lp a (fun s ↦ |f s|) ^ 2) := hcomb
      _ = (C ^ (n + 1) * lp a (fun s ↦ |f s|)) ^ 2 := by
        rw [mul_pow, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by omega, pow_add]
        ring

end Kernel

end TruthMines.Results.AdderFourth
