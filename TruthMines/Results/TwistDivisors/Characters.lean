module

public import TruthMines.Results.TwistDivisors.Statement
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The conductor-indexed family and its counting measure -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

lemma q_one (i : Twist) : 1 ≤ (i.q : ℝ) := by exact_mod_cast i.pos

lemma q_pos (i : Twist) : 0 < (i.q : ℝ) := Nat.cast_pos.mpr i.pos

@[simp] lemma dual_dual (i : Twist) : dual (dual i) = i := by
  rcases i with ⟨q,h,χ,hχ⟩
  let : NeZero q := ⟨h.ne'⟩
  have e : χ⁻¹⁻¹ = χ := inv_inv χ
  simp only [dual]
  congr 1

def reflectChar : Equiv.Perm Twist := ⟨dual, dual, dual_dual, dual_dual⟩

@[simp] lemma dual_val (i : Twist) (p : ℕ) : (dual i).χ p = conj (i.χ p) := by
  rw [← Complex.star_def, MulChar.star_apply']
  rfl

private def record (i : Twist) : Σ q : ℕ+, DirichletCharacter ℂ q :=
  ⟨⟨i.q, i.pos⟩, i.χ⟩

private lemma separate : Function.Injective record := by
  rintro ⟨q, h, χ, hχ⟩ ⟨r, k, ψ, hψ⟩ e
  have eq : q = r := congrArg (fun a => a.1.val) e
  subst r
  have : χ = ψ := eq_of_heq (Sigma.mk.inj e).2
  cases this
  rfl

private lemma count_level (q : ℕ+) (s : ℝ) :
    (∑' _χ : DirichletCharacter ℂ q, (q.val : ℝ) ^ (-s)) ≤ (q.val : ℝ) ^ (1 - s) := by
  let : NeZero q.val := ⟨q.property.ne'⟩
  have hq : 0 < (q.val : ℝ) := Nat.cast_pos.mpr q.property
  have card := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q.val
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, card, sub_eq_add_neg, Real.rpow_add hq, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q.val) (by positivity)

lemma conductor_sum {s : ℝ} (hs : 2 < s) :
    Summable fun i : Twist => (i.q : ℝ) ^ (-s) := by
  classical
  let a : (Σ q : ℕ+, DirichletCharacter ℂ q) → ℝ :=
    fun j => (j.1.val : ℝ) ^ (-s)
  have h : Summable a := by
    have hn (j) : 0 ≤ a j := Real.rpow_nonneg (Nat.cast_nonneg _) _
    apply (summable_sigma_of_nonneg (f := a) hn).mpr
    constructor
    · intro q
      exact (hasSum_fintype (fun χ : DirichletCharacter ℂ q => a ⟨q, χ⟩)).summable
    · have hp := Real.summable_nat_rpow.mpr (by linarith : 1 - s < -1)
      have hi : Function.Injective (fun q : ℕ+ => q.val) := Subtype.val_injective
      have hg := hp.comp_injective hi
      exact Summable.of_nonneg_of_le (fun q => tsum_nonneg fun χ => hn ⟨q,χ⟩)
        (fun q => count_level q s) hg
  change Summable (a ∘ record)
  exact h.comp_injective (i := record) separate

instance twistCountable : Countable Twist := Function.Injective.countable separate

namespace Data

lemma prime_pos (p : Nat.Primes) : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
lemma prime_two_le (p : Nat.Primes) : 2 ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
lemma prime_one (p : Nat.Primes) : 1 ≤ (p : ℝ) := one_le_two.trans (prime_two_le p)
lemma prime_ne_zero (p : Nat.Primes) : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
lemma norm_prime_cpow (p : Nat.Primes) (z : ℂ) :
    ‖(p : ℂ) ^ z‖ = (p : ℝ) ^ z.re := by
  simpa only [ofReal_natCast] using norm_cpow_eq_rpow_re_of_pos (prime_pos p) z

end Data

end TruthMines.Results.TwistDivisors
