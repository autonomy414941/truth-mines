module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Ax's approximation theorem

Let `K` be a field of characteristic `0` and `L` an algebraic closure of `K` with an ultrametric
norm which is invariant under `Gal(L/K)` and satisfies `|p| < 1`. If all conjugates of `x ∈ L`
over `K` are at distance at most `Δ` from `x`, then there is `a ∈ K` with
`|x - a| ≤ |p| ^ (-p / (p - 1) ^ 2) Δ` (`exists_norm_sub_algebraMap_le`). The constant does not
depend on the degree of `x`.

The proof is Ax's induction on the degree `n` of `x`. Let `P` be the minimal polynomial of `x`.
For `0 < q < n` the polynomial `P^(q) / q!` has coefficients in `K` and leading coefficient
`n choose q`, and its value at `x` has norm at most `Δ ^ (n - q)`. So it has a root `b`, of degree
less than `n`, with `|x - b| ^ (n - q) ≤ Δ ^ (n - q) / |n choose q|` (`exists_isRoot_hasseDeriv`).

* If `n = p ^ k d` with `d > 1` prime to `p`, take `q = p ^ k`. Then `n choose q` is prime to `p`,
  and `|x - b| ≤ Δ`.
* If `n = p ^ (k + 1)`, take `q = p ^ k`. Then `|n choose q| = |p|`, and the bound for `x` is
  worse than the one for `b` by a factor `|p| ^ (-1 / (p ^ k (p - 1)))`.

The second case occurs at most once for every `k`, and `∑ 1 / (p ^ k (p - 1)) = p / (p - 1) ^ 2`.

## Reference

* J. Ax, *Zeros of polynomials over local fields — the Galois action*, J. Algebra 15 (1970),
  417–428.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Polynomial

section Roots

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

/-- If all elements of a multiset `s` of cardinality `n` have norm at most `r`, the coefficient of
`X ^ k` in `∏ (X - a)`, `a ∈ s`, has norm at most `r ^ (n - k)`. -/
theorem norm_coeff_prod_X_sub_C_le {r : ℝ} (hr : 0 ≤ r) {s : Multiset L} (h : ∀ a ∈ s, ‖a‖ ≤ r)
    {k : ℕ} (hk : k ≤ s.card) :
    ‖((s.map fun a => X - C a).prod).coeff k‖ ≤ r ^ (s.card - k) := by
  rw [Multiset.prod_X_sub_C_coeff s hk, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Multiset.esymm]
  obtain ⟨t, ht, hle⟩ := IsUltrametricDist.exists_norm_multiset_sum_le
    (s.powersetCard (s.card - k)) (f := Multiset.prod)
  refine hle.trans ?_
  have hne : s.powersetCard (s.card - k) ≠ 0 := by
    rw [← Multiset.card_pos, Multiset.card_powersetCard]
    exact Nat.choose_pos (Nat.sub_le _ _)
  obtain ⟨hts, htc⟩ := Multiset.mem_powersetCard.1 (ht hne)
  rw [← htc]
  clear ht hle htc
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_of_le hts (Multiset.mem_cons_self a t)))
      (ih ((Multiset.le_cons_self t a).trans hts)) (norm_nonneg _) hr

variable [IsAlgClosed L]

/-- Let `P` be monic of degree `n` with all roots at distance at most `r` from `x`. Then the
polynomial `P^(q) / q!` has a root `b` with `|x - b| ^ (n - q) ≤ r ^ (n - q) / |n choose q|`. -/
theorem exists_isRoot_hasseDeriv {P : L[X]} (hP : P.Monic) {x : L} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ P.roots, ‖a - x‖ ≤ r) {q : ℕ} (hq : q < P.natDegree)
    (hc : ((P.natDegree.choose q : ℕ) : L) ≠ 0) :
    ∃ b, (hasseDeriv q P).IsRoot b ∧
      ‖x - b‖ ^ (P.natDegree - q) * ‖((P.natDegree.choose q : ℕ) : L)‖ ≤ r ^ (P.natDegree - q) := by
  classical
  set n := P.natDegree with hn
  set Q := hasseDeriv q P with hQ
  have hcoeff : Q.coeff (n - q) = (n.choose q : ℕ) := by
    rw [hQ, hasseDeriv_coeff, Nat.sub_add_cancel hq.le, hP.coeff_natDegree, mul_one]
  have hdeg : Q.natDegree = n - q :=
    le_antisymm (natDegree_hasseDeriv_le P q) (le_natDegree_of_ne_zero (by rwa [hcoeff]))
  have hlead : Q.leadingCoeff = (n.choose q : ℕ) := by rw [leadingCoeff, hdeg, hcoeff]
  have hQs : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = n - q := by rw [← hQs.natDegree_eq_card_roots, hdeg]
  -- the value of `Q` at `x` is a coefficient of `P (X + x)`
  have hval : ‖Q.eval x‖ ≤ r ^ (n - q) := by
    have hPs : P.Splits := IsAlgClosed.splits P
    have hcardP : P.roots.card = n := hPs.natDegree_eq_card_roots.symm
    have ht : taylor x P = ((P.roots.map fun a => a - x).map fun a => X - C a).prod := by
      conv_lhs => rw [hPs.eq_prod_roots_of_monic hP]
      rw [taylor_apply, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a _ => ?_
      simp only [Function.comp_apply, sub_comp, X_comp, C_comp, C_sub]
      ring
    rw [hQ, ← taylor_coeff, ht]
    have := norm_coeff_prod_X_sub_C_le hr (s := P.roots.map fun a => a - x)
      (by simpa only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        using h) (k := q) (by rw [Multiset.card_map, hcardP]; exact hq.le)
    rwa [Multiset.card_map, hcardP] at this
  have hne : Q.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hcard]
    exact Nat.sub_pos_of_lt hq
  obtain ⟨b, hb, hmin⟩ := Q.roots.toFinset.exists_min_image (fun b => ‖x - b‖) hne
  refine ⟨b, isRoot_of_mem_roots (Multiset.mem_toFinset.1 hb), ?_⟩
  refine le_trans ?_ hval
  rw [hQs.eval_eq_prod_roots, norm_mul, hlead, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← hcard]
  have key : ∀ s : Multiset L, (∀ a ∈ s, ‖x - b‖ ≤ ‖x - a‖) →
      ‖x - b‖ ^ s.card ≤ ‖(s.map fun a => x - a).prod‖ := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
        (ih fun c hc => hs c (Multiset.mem_cons_of_mem hc)) (by positivity) (norm_nonneg _)
  exact key _ fun a ha => hmin a (Multiset.mem_toFinset.2 ha)

end Roots

section Binomial

variable {L : Type*} [NormedField L] [IsUltrametricDist L] {p : ℕ} [hp : Fact p.Prime]

/-- If `|p| < 1`, integers prime to `p` have norm `1`. -/
theorem norm_natCast_eq_one_of_not_dvd (hp1 : ‖(p : L)‖ < 1) {m : ℕ} (hm : ¬ p ∣ m) :
    ‖(m : L)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one L m) ?_
  have hco : IsCoprime (m : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp.1).2 hm).symm
  obtain ⟨u, v, huv⟩ := hco
  by_contra! hlt
  have h1 : (u : L) * m + v * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → L) huv
  have h2 : ‖(u : L) * m + v * p‖ < 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one L u)).trans_lt hlt
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one L v)).trans_lt hp1
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

theorem norm_choose_prime_pow_mul (hp1 : ‖(p : L)‖ < 1) (k : ℕ) {d : ℕ} (hd : ¬ p ∣ d) :
    ‖(((p ^ k * d).choose (p ^ k) : ℕ) : L)‖ = 1 :=
  norm_natCast_eq_one_of_not_dvd hp1 fun h => hd <| by
    have h1 := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := k) (a := d) (b := 1)
    rw [mul_one, Nat.choose_one_right] at h1
    exact (h1.dvd_iff dvd_rfl).1 h

theorem norm_choose_prime_pow_succ (hp1 : ‖(p : L)‖ < 1) (k : ℕ) :
    ‖(((p ^ (k + 1)).choose (p ^ k) : ℕ) : L)‖ = ‖(p : L)‖ := by
  have hfac : ((p ^ (k + 1)).choose (p ^ k)).factorization p = 1 := by
    rw [Nat.factorization_choose_prime_pow hp.1 (Nat.pow_le_pow_right hp.1.pos k.le_succ)
      (pow_ne_zero _ hp.1.ne_zero), Nat.factorization_pow_self hp.1]
    omega
  have hne : (p ^ (k + 1)).choose (p ^ k) ≠ 0 :=
    (Nat.choose_pos (Nat.pow_le_pow_right hp.1.pos k.le_succ)).ne'
  have he := Nat.ordProj_mul_ordCompl_eq_self ((p ^ (k + 1)).choose (p ^ k)) p
  rw [hfac, pow_one] at he
  have hnd := Nat.not_dvd_ordCompl hp.1 hne
  rw [hfac, pow_one] at hnd
  rw [← he, Nat.cast_mul, norm_mul, norm_natCast_eq_one_of_not_dvd hp1 hnd, mul_one]

end Binomial

section Approximation

variable {K L : Type*} [Field K] [NormedField L] [IsUltrametricDist L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [IsAlgClosed L] {p : ℕ} [hp : Fact p.Prime]

/-- If the conjugates of `x` are at distance at most `Δ` from `x`, there is an element `b` of
smaller degree with `|x - b| ^ (n - q) ≤ Δ ^ (n - q) / |n choose q|`, where `n` is the degree of
`x`. -/
theorem exists_norm_sub_pow_mul_norm_choose_le {x : L} {Δ : ℝ}
    (hΔ : ∀ σ : Gal(L/K), ‖σ x - x‖ ≤ Δ) {q : ℕ} (hq0 : 0 < q)
    (hq : q < (minpoly K x).natDegree)
    (hc : (((minpoly K x).natDegree.choose q : ℕ) : L) ≠ 0) :
    ∃ b : L, (minpoly K b).natDegree < (minpoly K x).natDegree ∧
      ‖x - b‖ ^ ((minpoly K x).natDegree - q) * ‖(((minpoly K x).natDegree.choose q : ℕ) : L)‖ ≤
        Δ ^ ((minpoly K x).natDegree - q) := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hnormal : Normal K L := (⟨‹_›, ‹_›⟩ : IsAlgClosure K L).normal
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔ 1)
  have hmon := (minpoly.monic hx).map (algebraMap K L)
  have hdeg : ((minpoly K x).map (algebraMap K L)).natDegree = (minpoly K x).natDegree :=
    natDegree_map _
  obtain ⟨b, hb, hle⟩ := exists_isRoot_hasseDeriv hmon (x := x) hΔ0 (fun a ha => by
    have h1 : aeval a (minpoly K x) = 0 := by
      rw [aeval_def, ← eval_map]
      exact isRoot_of_mem_roots ha
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' hx.isAlgebraic h1
    exact hΔ σ) (q := q) (by rwa [hdeg]) (by rwa [hdeg])
  rw [hdeg] at hle
  refine ⟨b, ?_, hle⟩
  have hcK : (((minpoly K x).natDegree.choose q : ℕ) : K) ≠ 0 := fun h0 => hc (by
    rw [← map_natCast (algebraMap K L), h0, map_zero])
  have hne : hasseDeriv q (minpoly K x) ≠ 0 := fun h0 => hcK (by
    have := congrArg (fun f => coeff f ((minpoly K x).natDegree - q)) h0
    simpa [hasseDeriv_coeff, Nat.sub_add_cancel hq.le, (minpoly.monic hx).coeff_natDegree]
      using this)
  have hroot : aeval b (hasseDeriv q (minpoly K x)) = 0 := by
    rw [aeval_def, ← eval_map, ← hasseDeriv_map]
    exact hb
  calc (minpoly K b).natDegree ≤ (hasseDeriv q (minpoly K x)).natDegree :=
        natDegree_le_of_dvd (minpoly.dvd K b hroot) hne
    _ ≤ (minpoly K x).natDegree - q := natDegree_hasseDeriv_le _ _
    _ < (minpoly K x).natDegree := by omega

/-- Ax's approximation theorem with a constant which depends on the degree `n` of `x`. -/
theorem exists_norm_sub_algebraMap_le_of_natDegree [CharZero L]
    (hG : ∀ (σ : Gal(L/K)) (y : L), ‖σ y‖ = ‖y‖) (hp1 : ‖(p : L)‖ < 1) (n : ℕ) :
    ∀ (x : L), (minpoly K x).natDegree = n → ∀ (Δ : ℝ), (∀ σ : Gal(L/K), ‖σ x - x‖ ≤ Δ) →
      ∃ a : K, ‖x - algebraMap K L a‖ ≤
        ‖(p : L)‖ ^ (-∑ i ∈ Finset.range (Nat.log p n), 1 / ((p : ℝ) ^ i * (p - 1))) * Δ := by
  have hp0 : 0 < ‖(p : L)‖ := norm_pos_iff.2 (by exact_mod_cast hp.1.ne_zero)
  have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  have hterm (i : ℕ) : 0 ≤ 1 / ((p : ℝ) ^ i * (p - 1)) := by
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hxn Δ hΔ
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔ 1)
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hnpos : 0 < n := hxn ▸ minpoly.natDegree_pos hx
  rcases Nat.lt_or_ge 1 n with hn | hn
  swap
  · have h1 : (minpoly K x).natDegree = 1 := by omega
    obtain ⟨a, rfl⟩ := minpoly.natDegree_eq_one_iff.1 h1
    refine ⟨a, ?_⟩
    rw [sub_self, norm_zero]
    positivity
  -- an element `b` of smaller degree with `|x - b| ≤ C Δ`, `C ≥ 1`, has conjugates within `C Δ`
  have step {b : L} {C : ℝ} (hC : 1 ≤ C) (hb : ‖x - b‖ ≤ C * Δ) (σ : Gal(L/K)) :
      ‖σ b - b‖ ≤ C * Δ := by
    have h1 : σ b - b = -(σ (x - b)) + (σ x - x) + (x - b) := by rw [map_sub]; ring
    have h2 : ‖σ x - x‖ ≤ C * Δ := (hΔ σ).trans (le_mul_of_one_le_left hΔ0 hC)
    rw [h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hb)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h2)
    rwa [norm_neg, hG]
  have finish {b : L} {C : ℝ} (hC : 1 ≤ C) (hb : ‖x - b‖ ≤ C * Δ)
      (hbn : (minpoly K b).natDegree < n) {l : ℕ} (hl : Nat.log p (minpoly K b).natDegree ≤ l) :
      ∃ a : K, ‖x - algebraMap K L a‖ ≤
        ‖(p : L)‖ ^ (-∑ i ∈ Finset.range l, 1 / ((p : ℝ) ^ i * (p - 1))) * (C * Δ) := by
    obtain ⟨a, ha⟩ := ih _ hbn b rfl (C * Δ) (step hC hb)
    have hmono : ‖(p : L)‖ ^ (-∑ i ∈ Finset.range (Nat.log p (minpoly K b).natDegree),
          1 / ((p : ℝ) ^ i * (p - 1))) ≤
        ‖(p : L)‖ ^ (-∑ i ∈ Finset.range l, 1 / ((p : ℝ) ^ i * (p - 1))) := by
      refine Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (neg_le_neg ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) fun i _ _ => hterm i
    have h1 : 1 ≤ ‖(p : L)‖ ^ (-∑ i ∈ Finset.range l, 1 / ((p : ℝ) ^ i * (p - 1))) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp0 hp1.le
        (neg_nonpos.2 (Finset.sum_nonneg fun i _ => hterm i))
    refine ⟨a, ?_⟩
    have h2 : x - algebraMap K L a = (x - b) + (b - algebraMap K L a) := by ring
    rw [h2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hb.trans (le_mul_of_one_le_left (by positivity) h1)
    · exact ha.trans (mul_le_mul_of_nonneg_right hmono (by positivity))
  obtain ⟨k, d, hd, hnd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hnpos.ne' p hp.1.ne_one
  rcases Nat.lt_or_ge 1 d with hd1 | hd1
  · -- `n` is not a power of `p`
    have hc := norm_choose_prime_pow_mul (L := L) hp1 k hd
    rw [← hnd, ← hxn] at hc
    have hq : p ^ k < (minpoly K x).natDegree := by
      rw [hxn, hnd]
      exact lt_mul_of_one_lt_right (pow_pos hp.1.pos k) hd1
    obtain ⟨b, hbn, hb⟩ := exists_norm_sub_pow_mul_norm_choose_le hΔ (pow_pos hp.1.pos k) hq
      (norm_ne_zero_iff.1 (hc ▸ one_ne_zero))
    rw [hc, mul_one] at hb
    have hb' : ‖x - b‖ ≤ 1 * Δ := by
      rw [one_mul]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hΔ0 (Nat.sub_pos_of_lt hq).ne').1 hb
    rw [hxn] at hbn
    obtain ⟨a, ha⟩ := finish le_rfl hb' hbn (Nat.log_mono_right hbn.le)
    exact ⟨a, by rwa [one_mul] at ha⟩
  · -- `n` is a power of `p`
    have hd0 : d = 1 := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp at hd
      · omega
    rw [hd0, mul_one] at hnd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by
      rintro rfl
      rw [pow_zero] at hnd
      omega)
    have hc := norm_choose_prime_pow_succ (L := L) hp1 k
    rw [← hnd, ← hxn] at hc
    have hq : p ^ k < (minpoly K x).natDegree := by
      rw [hxn, hnd]
      exact Nat.pow_lt_pow_right hp.1.one_lt k.lt_succ_self
    obtain ⟨b, hbn, hb⟩ := exists_norm_sub_pow_mul_norm_choose_le hΔ (pow_pos hp.1.pos k) hq
      (norm_ne_zero_iff.1 (hc ▸ hp0.ne'))
    rw [hc] at hb
    rw [hxn] at hbn
    set m := (minpoly K x).natDegree - p ^ k with hm
    have hm0 : m ≠ 0 := (Nat.sub_pos_of_lt hq).ne'
    have hmR : (m : ℝ) = (p : ℝ) ^ k * (p - 1) := by
      rw [hm, Nat.cast_sub hq.le, hxn, hnd]
      push_cast
      ring
    have hC : 1 ≤ ‖(p : L)‖ ^ (-(1 / (m : ℝ))) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp0 hp1.le (neg_nonpos.2 (by positivity))
    have hb' : ‖x - b‖ ≤ ‖(p : L)‖ ^ (-(1 / (m : ℝ))) * Δ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hm0).1 ?_
      have h1 : (‖(p : L)‖ ^ (-(1 / (m : ℝ)))) ^ m = ‖(p : L)‖⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
        have : -(1 / (m : ℝ)) * m = -1 := by field_simp
        rw [this, Real.rpow_neg_one]
      rw [mul_pow, h1, ← div_eq_inv_mul, le_div_iff₀ hp0]
      exact hb
    have hl : Nat.log p (minpoly K b).natDegree ≤ k :=
      Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (minpoly.natDegree_pos
        (Algebra.IsIntegral.isIntegral b)).ne' (hnd ▸ hbn))
    obtain ⟨a, ha⟩ := finish hC hb' hbn hl
    refine ⟨a, ha.trans (le_of_eq ?_)⟩
    rw [hnd, Nat.log_pow hp.1.one_lt, Finset.sum_range_succ, ← mul_assoc, ← Real.rpow_add hp0,
      hmR, neg_add]

/-- **Ax's approximation theorem.** If all conjugates of `x` over `K` are at distance at most `Δ`
from `x`, there is `a ∈ K` with `|x - a| ≤ |p| ^ (-p / (p - 1) ^ 2) Δ`. -/
theorem exists_norm_sub_algebraMap_le [CharZero L]
    (hG : ∀ (σ : Gal(L/K)) (y : L), ‖σ y‖ = ‖y‖) (hp1 : ‖(p : L)‖ < 1) {x : L} {Δ : ℝ}
    (hΔ : ∀ σ : Gal(L/K), ‖σ x - x‖ ≤ Δ) :
    ∃ a : K, ‖x - algebraMap K L a‖ ≤ ‖(p : L)‖ ^ (-((p : ℝ) / (p - 1) ^ 2)) * Δ := by
  obtain ⟨a, ha⟩ := exists_norm_sub_algebraMap_le_of_natDegree hG hp1 _ x rfl Δ hΔ
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔ 1)
  have hp0 : 0 < ‖(p : L)‖ := norm_pos_iff.2 (by exact_mod_cast hp.1.ne_zero)
  have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  refine ⟨a, ha.trans (mul_le_mul_of_nonneg_right ?_ hΔ0)⟩
  refine Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (neg_le_neg ?_)
  set l := Nat.log p (minpoly K x).natDegree
  have h1 : (0 : ℝ) < p - 1 := by linarith
  have hsum : ∑ i ∈ Finset.range l, 1 / ((p : ℝ) ^ i * (p - 1)) =
      (∑ i ∈ Finset.range l, ((p : ℝ)⁻¹) ^ i) * ((p : ℝ) - 1)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_div, mul_inv, inv_pow]
  have hgeom : ∑ i ∈ Finset.range l, ((p : ℝ)⁻¹) ^ i ≤ (1 - (p : ℝ)⁻¹)⁻¹ :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp2)).sum_le_tsum _
      (fun i _ => by positivity) |>.trans_eq
      (tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp2))
  rw [hsum]
  refine (mul_le_mul_of_nonneg_right hgeom (inv_nonneg.2 h1.le)).trans_eq ?_
  field_simp

end Approximation

end TruthMines.Core.NumberTheory.PadicHodge
