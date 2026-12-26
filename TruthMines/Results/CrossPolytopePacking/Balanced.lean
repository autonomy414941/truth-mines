module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Large families of words of a fixed, nearly uniform type

Split the positions into `d` blocks and a remainder. Fill the blocks
independently from a largest histogram class, cyclically shifting the
alphabet by the block index. Each symbol occurs equally often outside the
remainder, regardless of which histogram was largest.
-/

@[expose] public noncomputable section

open Finset Real Filter
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {ι : Type} [Fintype ι] {d m n : ℕ} [NeZero d]

/-- The sum of a statistic over a balanced word, with zeros for the remainder. -/
def mass (n : ℕ) (f : Fin d → ℝ) : ℝ :=
  ((n / d : ℕ) : ℝ) * (∑ j, f j) + ((n % d : ℕ) : ℝ) * f 0

lemma mass_bound {f : Fin d → ℝ} {a : ℝ} (h : d * a < ∑ j, f j) :
    ∀ᶠ n : ℕ in atTop, n * a ≤ mass n f := by
  let c := (∑ j, f j) / d
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have ha : a < c := (lt_div_iff₀ hd).mpr (by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((d * |c - f 0|)/(c-a)))] with n hn
  have h₀ : (d : ℝ) * ↑(n / d : ℕ) + ↑(n % d : ℕ) = n := by exact_mod_cast Nat.div_add_mod n d
  have h₁ : ((n % d : ℕ) : ℝ) * (c - f 0) ≤ d * |c - f 0| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n (NeZero.pos d)).le) (abs_nonneg _))
  have hc : c * d = ∑ j, f j := div_mul_cancel₀ _ hd.ne'
  unfold mass
  rw [← hc]
  linarith only [h₁, (div_le_iff₀ (sub_pos.mpr ha)).mp hn, congrArg (· * c) h₀]

lemma mass_upper {f : Fin d → ℝ} {a : ℝ} (h : (∑ j, f j) < d * a) :
    ∀ᶠ n : ℕ in atTop, mass n f ≤ n * a := by
  filter_upwards [mass_bound (f := fun j => -f j) (a := -a)
    (by rw [sum_neg_distrib, mul_neg]; exact neg_lt_neg h)] with n hn
  simp only [mass, sum_neg_distrib, mul_neg] at hn
  unfold mass
  linarith

lemma mass_add_const (n : ℕ) (f : Fin d → ℝ) (c : ℝ) :
    mass n (fun j => f j + c) = mass n f + n * c := by
  have h₀ : (d : ℝ) * ↑(n / d : ℕ) + ↑(n % d : ℕ) = n := by exact_mod_cast Nat.div_add_mod n d
  simp only [mass, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [congrArg (· * c) h₀]

private def hist (x : Fin m → Fin d) (j : Fin d) : Fin (m + 1) :=
  ⟨#{i | x i = j}, Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩

omit [NeZero d] in
private lemma hist_sum (x : Fin m → Fin d) (f : Fin d → ℝ) :
    ∑ i, f (x i) = ∑ j, (hist x j).val * f j := by
  rw [← sum_fiberwise univ x (fun i => f (x i))]
  refine sum_congr rfl fun j _ => ?_
  rw [← nsmul_eq_mul, hist, ← sum_const]
  exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2

private lemma largest (m d : ℕ) [NeZero d] :
    ∃ (T : Finset (Fin m → Fin d)), (d : ℝ)^m ≤ ((m : ℝ)+1)^d * #T ∧
      ∀ x ∈ T, ∀ y ∈ T, (∀ f : Fin d → ℝ, ∑ i, f (x i) = ∑ i, f (y i)) := by
  let U := (univ : Finset (Fin m → Fin d))
  let V := (univ : Finset (Fin d → Fin (m+1)))
  have hv : V.Nonempty := univ_nonempty
  have hv' : (0 : ℝ) < #V := by exact_mod_cast card_pos.mpr hv
  obtain ⟨h, _, hh⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (w := fun _ => (1 : ℝ)) (b := (#U : ℝ) / #V)
    (fun x (_ : x ∈ U) => show hist x ∈ V from mem_univ _) hv
    (by rw [sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ hv'.ne', mul_one])
  refine ⟨U.filter (fun x => hist x = h), ?_, ?_⟩
  · rw [sum_const, nsmul_eq_mul, mul_one, div_le_iff₀ hv', mul_comm] at hh
    simpa only [U, V, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one] using hh
  · intro x hx y hy f
    rw [hist_sum x, hist_sum y, (mem_filter.mp hx).2, (mem_filter.mp hy).2]

private lemma rotate (d m r : ℕ) [NeZero d] (T : Finset (Fin m → Fin d)) (ht : T.Nonempty)
    (hh : ∀ x ∈ T, ∀ y ∈ T, ∀ f : Fin d → ℝ, ∑ i, f (x i) = ∑ i, f (y i))
    (e : ι ≃ (Fin d × Fin m ⊕ Fin r)) :
    ∃ B : (Fin d → T) → ι → Fin d, Function.Injective B ∧
      ∀ x (f : Fin d → ℝ), (∑ i, f (B x i)) = (m : ℝ) * (∑ j, f j) + (r : ℝ) * f 0 := by
  obtain ⟨a, ha⟩ := ht
  let b (x : Fin d → T) := Sum.elim (fun p : Fin d × Fin m => p.1 + (x p.1).val p.2)
    (fun _ : Fin r => (0 : Fin d))
  refine ⟨fun x i => b x (e i), ?_, ?_⟩
  · intro x y he
    funext j
    apply Subtype.ext
    funext i
    have := congrFun he (e.symm (.inl (j, i)))
    simpa [b] using this
  intro x f
  rw [e.sum_comp (fun j => f (b x j)), Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [b, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  calc
    _ = ∑ j : Fin d, ∑ i : Fin m, f (j + a i) :=
      sum_congr rfl fun j _ => hh _ (x j).property a ha (fun z => f (j + z))
    _ = ∑ _i : Fin m, ∑ j, f j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addRight (a i)) f
    _ = _ := by simp

/-- A fixed power of `n+1` and a fixed additive cost in the logarithm
can both be absorbed by any positive exponential slack. -/
lemma polynomial_margin (A : ℝ) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, A + B * log ((n : ℝ) + 1) ≤ n * δ := by
  have h : Tendsto (fun X : ℝ => log X / X) atTop (nhds 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
      tendsto_natCast_atTop_atTop
  filter_upwards [h₁.eventually (h.eventually_lt_const
    (by positivity : 0 < δ / (2 * B))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2*A + δ)/δ))]
    with n hn hn'
  have ht := (div_lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1) (by positivity)).mp hn
  linarith only [ht, (div_le_iff₀ hδ).mp hn']

private lemma count {δ : ℝ} {M : ℕ} (hM : (d : ℝ)^(n/d) ≤ ((n/d : ℕ)+1 : ℝ)^d * M)
    (hc : d * log d + (d : ℝ)^2 * log ((n : ℝ)+1) ≤ n * δ) :
    exp (n * (log d - δ)) ≤ (M : ℝ)^d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hq : (d : ℝ) * ↑(n / d : ℕ) + ↑(n % d : ℕ) = n := by exact_mod_cast Nat.div_add_mod n d
  have hr : ((n % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt n (NeZero.pos d)).le
  have hl : 0 ≤ log d := log_nonneg (by exact_mod_cast NeZero.pos d)
  have he : exp (n * (log d - δ) + d * ((d : ℝ) * log ((n : ℝ)+1))) ≤
      exp (d * (↑(n / d : ℕ) * log d)) := by
    apply exp_le_exp.mpr
    linarith only [hc, congrArg (· * log d) hq, mul_le_mul_of_nonneg_right hr hl]
  rw [exp_add, exp_nat_mul _ d, exp_nat_mul (log ((n : ℝ)+1)), exp_log (by positivity),
    exp_nat_mul _ d, exp_nat_mul (log d) (n/d), exp_log hd] at he
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (((n : ℝ)+1)^d)^d by positivity)
  refine he.trans ?_
  rw [← mul_pow, mul_comm (M : ℝ)]
  apply pow_le_pow_left₀ (by positivity)
  exact hM.trans (by gcongr; exact Nat.div_le_self _ _)

/-- The embedding and its exact sum formula hold for every finite index
type of sufficiently large cardinality. -/
theorem balanced (d : ℕ) [NeZero d] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι], Fintype.card ι = n →
      ∃ (T : Type) (_ : Fintype T) (B : T → ι → Fin d), Function.Injective B ∧
        exp (n * (log d - δ)) ≤ Fintype.card T ∧
        ∀ x (f : Fin d → ℝ), (∑ i, f (B x i)) = mass n f := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  filter_upwards [polynomial_margin (d * log d) (show (0 : ℝ) < (d : ℝ)^2 by positivity)
    hδ] with n hn
  intro ι _ hi
  obtain ⟨T, ht, hh⟩ := largest (n/d) d
  have hne : T.Nonempty := by
    by_contra! h
    rw [h, card_empty, Nat.cast_zero, mul_zero] at ht
    exact (pow_pos hd _).not_ge ht
  let e : ι ≃ (Fin d × Fin (n/d) ⊕ Fin (n%d)) :=
    Fintype.equivOfCardEq (by simp [hi, Nat.div_add_mod])
  obtain ⟨B, hinj, hB⟩ := rotate d (n/d) (n%d) T hne hh e
  refine ⟨_, inferInstance, B, hinj, ?_, hB⟩
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  exact count ht hn

end TruthMines.Results.CrossPolytopePacking
