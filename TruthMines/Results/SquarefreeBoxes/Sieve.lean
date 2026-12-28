module

public import TruthMines.Results.SquarefreeBoxes.Statement
public import TruthMines.Results.SquarefreeBoxes.Density
public import TruthMines.Core.NumberTheory.PowerFree.EulerSieve

/-! # The finite sieve and its limit on the cube -/

@[expose] public section

open Filter Finset MvPolynomial
open TruthMines.Core.NumberTheory.PowerFree (modulus modulus_insert modulus_injective modulus_coprime modulus_squarefree)
open scoped Classical Topology
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α]

def indicator (y : ℤ) (m : ℕ) : ℝ := if m^2 ∣ y.natAbs then 1 else 0

def survives (y : ℤ) (s : Finset Nat.Primes) : ℝ :=
  if y = 0 then 0 else ∏ p ∈ s, (1 - indicator y p.val)

def sifted (F : MvPolynomial α ℤ) (N : ℕ) (s : Finset Nat.Primes) :=
  ∑ x ∈ cube α N, survives (output F x) s

lemma survives_eventually (y : ℤ) :
    ∀ᶠ s in atTop, survives y s = if Squarefree y then 1 else 0 := by
  by_cases hn : Squarefree y
  · have hh := (TruthMines.Core.NumberTheory.PowerFree.free_two _).mpr (Int.squarefree_natAbs.mpr hn)
    apply Eventually.of_forall
    intro s
    rw [ite_eq_left hn, survives, ite_eq_right hn.ne_zero]
    exact prod_eq_one (fun p _ => by rw [indicator, ite_eq_right (hh p), sub_zero])
  · rw [ite_eq_right hn]
    rw [← Int.squarefree_natAbs, ← TruthMines.Core.NumberTheory.PowerFree.free_two, TruthMines.Core.NumberTheory.PowerFree.Free] at hn
    push Not at hn
    obtain ⟨p,hp⟩ := hn
    filter_upwards [eventually_ge_atTop ({p} : Finset Nat.Primes)] with s hs
    rw [survives]
    split
    · rfl
    · exact prod_eq_zero (singleton_subset_iff.mp hs) (by rw [indicator, ite_eq_left hp, sub_self])

lemma sifted_limit (F : MvPolynomial α ℤ) (N : ℕ) :
    Tendsto (sifted F N) atTop (𝓝 (count F N : ℝ)) := by
  apply tendsto_const_nhds.congr'
  have hu : ∀ᶠ s in atTop, ∀ x ∈ cube α N,
      survives (output F x) s = if Squarefree (output F x) then 1 else 0 :=
    (eventually_all_finset _).mpr (fun i _ => survives_eventually _)
  filter_upwards [hu] with s h
  exact ((sum_congr rfl h).trans (sum_boole _ _)).symm

lemma indicator_prod (y : ℤ) (s : Finset Nat.Primes) :
    indicator y (modulus s) = ∏ p ∈ s, indicator y p.val := by
  induction s using Finset.induction_on with
  | empty => simp [modulus, indicator]
  | @insert p s hp ih =>
    rw [prod_insert hp, ← ih, modulus_insert hp]
    have hc := (modulus_coprime hp).pow 2 2
    have hd : p.val^2 * modulus s^2 ∣ y.natAbs ↔
        p.val^2 ∣ y.natAbs ∧ modulus s^2 ∣ y.natAbs :=
      ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
       fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [indicator, mul_pow, hd]
    split_ifs <;> simp_all

lemma expand (w : Nat.Primes → ℝ) (s : Finset Nat.Primes) :
    ∏ p ∈ s, (1-w p) = ∑ t ∈ s.powerset, (-1 : ℝ)^#t * ∏ p ∈ t, w p := by
  simp only [sub_eq_add_neg, prod_one_add, prod_neg]

lemma local_expansion (F : MvPolynomial α ℤ) (s : Finset Nat.Primes) :
    localProduct F s = ∑ t ∈ s.powerset, (-1 : ℝ)^#t * frequency F (modulus t) := by
  simp only [localProduct, frequency_prod]
  exact expand _ _

lemma sifted_expansion (F : MvPolynomial α ℤ) (N : ℕ) (s : Finset Nat.Primes) :
    sifted F N s = ∑ t ∈ s.powerset, (-1 : ℝ)^#t * actual F N (modulus t) := by
  have he (m : ℕ) : actual F N m = ∑ x ∈ cube α N,
      if output F x ≠ 0 then indicator (output F x) m else 0 := by
    unfold actual hits indicator
    simp only [← ite_and, sum_boole, ← Int.natCast_dvd, Nat.cast_pow]
  simp only [sifted, he, mul_sum]
  rw [sum_comm (s := s.powerset)]
  apply sum_congr rfl
  intro x _
  by_cases hn : output F x = 0
  · simp [hn, survives]
  simp only [survives, hn, ite_false, ne_eq, not_false_eq_true, ite_true, indicator_prod]
  exact expand _ _

theorem finite_sieve (F : MvPolynomial α ℤ) (N : ℕ) (s : Finset Nat.Primes)
    (hs : Summable (deviation F N)) :
    |sifted F N s - (N : ℝ)^Fintype.card α * localProduct F s| ≤ ∑' m, deviation F N m := by
  rw [local_expansion, sifted_expansion, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (hs.sum_le_tsum (s.powerset.image modulus) (fun _ _ => deviation_nonneg ..))
  rw [sum_image modulus_injective.injOn]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm ((N : ℝ)^Fintype.card α), ← mul_sub, abs_mul, abs_neg_one_pow, one_mul,
    deviation, ite_eq_left (modulus_squarefree t)]
  exact le_rfl

end SquarefreeBoxes
