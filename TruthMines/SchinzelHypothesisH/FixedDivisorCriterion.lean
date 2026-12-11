import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import TruthMines.SchinzelHypothesisH.Defs

/-!
# Finite `(D + 1)`-Point GCD Decidability, Bateman–Horn Local Positivity, and Sharp Degree Bounds for Condition `(S)`

Let `F : Finset ℤ[X]` have product polynomial `P_F(X) = ∏ f ∈ F, f(X)` of total degree
`D = ∑ f ∈ F, deg(f)`. This module proves three unconditional structural theorems for Schinzel's
fixed-divisor condition `HasNoFixedPrimeDivisor F`:

1. **Bateman–Horn Local Factor Positivity (`hasNoFixedPrimeDivisor_iff_localRootCount_lt`)**:
   `HasNoFixedPrimeDivisor F` holds if and only if for every prime `p`, the local congruence root
   count `ω_F(p) = #{r ∈ {0, …, p - 1} : p ∣ P_F(r)}` satisfies `ω_F(p) < p`.
2. **Universal `(D + 1)`-Point Consecutive Window & Single-GCD Criterion
   (`forall_dvd_eval_iff_dvd_window`, `hasNoFixedPrimeDivisor_iff_windowGcd_eq_one`)**:
   For **every** polynomial `P ∈ ℤ[X]` with `P.natDegree ≤ D`, every starting integer `a ∈ ℤ`, and
   every prime `p` (both `p ≤ D + 1` and `p > D + 1`),
   `(∀ n : ℤ, (p : ℤ) ∣ P.eval n) ↔ (∀ j ∈ Finset.range (D + 1), (p : ℤ) ∣ P.eval (a + j))`.
   Hence `HasNoFixedPrimeDivisor F` holds if and only if the finite `(D + 1)`-point evaluation GCD
   `gcd(|P_F(a)|, |P_F(a + 1)|, …, |P_F(a + D)|)` equals `1`.
3. **Sharp Lagrange Total-Degree Prime Bound vs. Failure of `p ≤ |F|` Beyond Linear Tuples
   (`localRootCount_le_sum_natDegree_of_isPrimitive`, `hasNoFixedPrimeDivisor_iff_primes_le_totalDegree`,
   `quadraticPair_blocked_by_three_gt_card`)**:
   When every `f ∈ F` is primitive, no prime `p > ∑ f ∈ F, deg(f)` can ever be a fixed prime
   divisor (`ω_F(p) ≤ ∑ deg(f) < p`). For linear tuples (`deg = 1`), this reduces Condition `(S)` to
   primes `p ≤ |F|`, whereas for the explicit monic irreducible quadratic pair
   `{X² + 2, X² + X + 3}` (`|F| = 2`, not blocked at `p = 2`), the prime `p = 3 > |F|` IS a fixed
   prime divisor (`3 ∣ (n² + 2)(n² + n + 3)` for all `n ∈ ℤ`).
-/

set_option autoImplicit false

namespace TruthMines.SchinzelHypothesisH

open Polynomial

noncomputable section

/-- Product polynomial `P_F(X) = ∏ f ∈ F, f` of a finite polynomial tuple `F ⊆ ℤ[X]`. -/
def prodPoly (F : Finset ℤ[X]) : ℤ[X] :=
  ∏ f ∈ F, f

theorem eval_prodPoly (F : Finset ℤ[X]) (n : ℤ) :
    (prodPoly F).eval n = ∏ f ∈ F, f.eval n := by
  unfold prodPoly
  exact Polynomial.eval_prod F (fun f => f) n

theorem prodPoly_leadingCoeff_pos {F : Finset ℤ[X]}
    (hpos : ∀ f ∈ F, 0 < f.leadingCoeff) :
    0 < (prodPoly F).leadingCoeff := by
  classical
  unfold prodPoly
  rw [Polynomial.leadingCoeff_prod]
  exact Finset.prod_pos hpos

theorem prodPoly_ne_zero {F : Finset ℤ[X]}
    (hpos : ∀ f ∈ F, 0 < f.leadingCoeff) :
    prodPoly F ≠ 0 := by
  intro h0
  have := prodPoly_leadingCoeff_pos hpos
  simp [h0] at this

theorem prodPoly_natDegree_eq_sum {F : Finset ℤ[X]}
    (hne : ∀ f ∈ F, f ≠ 0) :
    (prodPoly F).natDegree = ∑ f ∈ F, f.natDegree := by
  unfold prodPoly
  exact Polynomial.natDegree_prod F (fun f => f) hne

theorem prodPoly_isPrimitive {F : Finset ℤ[X]}
    (hprim : ∀ f ∈ F, f.IsPrimitive) :
    (prodPoly F).IsPrimitive := by
  classical
  unfold prodPoly
  induction F using Finset.induction_on with
  | empty => simp
  | insert g S hg ih =>
    rw [Finset.prod_insert hg]
    exact (hprim g (Finset.mem_insert_self g S)).mul
      (ih fun f hf => hprim f (Finset.mem_insert_of_mem hf))

/-! ## Mod-`p` Periodicity and Bateman–Horn Local Root Count `ω_F(p)` -/

theorem dvd_eval_iff_of_dvd_sub (P : ℤ[X]) {m a b : ℤ} (hm : m ∣ a - b) :
    m ∣ P.eval a ↔ m ∣ P.eval b := by
  have hsub : m ∣ P.eval a - P.eval b :=
    dvd_trans hm (Polynomial.sub_dvd_eval_sub a b P)
  constructor <;> intro h
  · have := dvd_sub h hsub
    rwa [sub_sub_cancel] at this
  · have := dvd_add hsub h
    rwa [sub_add_cancel] at this

theorem dvd_eval_iff_dvd_emod (P : ℤ[X]) {m : ℤ} (n : ℤ) :
    m ∣ P.eval n ↔ m ∣ P.eval (n % m) := by
  refine dvd_eval_iff_of_dvd_sub P ?_
  refine ⟨n / m, ?_⟩
  have h := Int.mul_ediv_add_emod n m
  linarith

/-- Local root count `ω_F(p) = #{r ∈ {0, …, p - 1} : p ∣ P_F(r)}` appearing in the Bateman–Horn
singular series `∏_p (1 - ω_F(p)/p) / (1 - 1/p)^|F|`. -/
def localRootCount (F : Finset ℤ[X]) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ (prodPoly F).eval (r : ℤ))).card

theorem localRootCount_le (F : Finset ℤ[X]) (p : ℕ) :
    localRootCount F p ≤ p := by
  unfold localRootCount
  calc ((Finset.range p).filter _).card
    _ ≤ (Finset.range p).card := Finset.card_filter_le _ _
    _ = p := Finset.card_range p

/-- **Bateman–Horn Local Factor Positivity Equivalence**:
`HasNoFixedPrimeDivisor F` holds if and only if `localRootCount F p < p` for every prime `p`. -/
theorem hasNoFixedPrimeDivisor_iff_localRootCount_lt {F : Finset ℤ[X]} :
    HasNoFixedPrimeDivisor F ↔ ∀ p : ℕ, Nat.Prime p → localRootCount F p < p := by
  constructor
  · intro hS p hp
    obtain ⟨n, hn⟩ := hS p hp
    rw [← eval_prodPoly, dvd_eval_iff_dvd_emod] at hn
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hr_nn : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hp_pos.ne'
    have hr_lt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hp_pos
    let r : ℕ := (n % (p : ℤ)).toNat
    have hr_eq : (r : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg hr_nn
    have hr_mem : r ∈ Finset.range p := by
      rw [Finset.mem_range]
      have : (r : ℤ) < (p : ℤ) := by rwa [hr_eq]
      exact_mod_cast this
    have hr_not : r ∉ (Finset.range p).filter (fun j : ℕ => (p : ℤ) ∣ (prodPoly F).eval (j : ℤ)) := by
      simp only [Finset.mem_filter, not_and]
      intro _
      rwa [hr_eq]
    have hlt := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨r, hr_mem, hr_not⟩)
    unfold localRootCount
    simpa using hlt
  · intro hlt p hp
    have hc : ((Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ (prodPoly F).eval (r : ℤ))).card <
        (Finset.range p).card := by
      have := hlt p hp
      unfold localRootCount at this
      simpa using this
    have hneq : (Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ (prodPoly F).eval (r : ℤ)) ≠
        Finset.range p := fun heq => by rw [heq] at hc; exact lt_irrefl _ hc
    have hnot_sub : ¬ Finset.range p ⊆
        (Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ (prodPoly F).eval (r : ℤ)) :=
      fun hsub => hneq (Finset.Subset.antisymm (Finset.filter_subset _ _) hsub)
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨r, hr_mem, hr_not⟩
    simp only [Finset.mem_filter, hr_mem, true_and] at hr_not
    exact ⟨(r : ℤ), by rwa [← eval_prodPoly]⟩

/-! ## Universal `(D + 1)`-Point Consecutive Window and Single-GCD Criterion -/

private theorem zmod_eval_map_eq_zero_iff (P : ℤ[X]) {p : ℕ} (n : ℤ) :
    (P.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = 0 ↔ (p : ℤ) ∣ P.eval n := by
  have hev : (P.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = ((P.eval n : ℤ) : ZMod p) := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial k c => simp
  rw [hev, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Universal `(D + 1)`-Point Fixed Prime Divisor Equivalence**:
For any `P ∈ ℤ[X]` of degree at most `D`, any starting integer `a ∈ ℤ`, and any prime `p`,
`p` divides `P(n)` for all `n ∈ ℤ` if and only if `p` divides `P(a + j)` for all `0 ≤ j ≤ D`. -/
theorem forall_dvd_eval_iff_dvd_window (P : ℤ[X]) {D : ℕ} (hD : P.natDegree ≤ D)
    (a : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    (∀ n : ℤ, (p : ℤ) ∣ P.eval n) ↔
      (∀ j ∈ Finset.range (D + 1), (p : ℤ) ∣ P.eval (a + (j : ℤ))) := by
  refine ⟨fun h j _ => h (a + (j : ℤ)), fun hwin => ?_⟩
  by_cases hpD : p ≤ D + 1
  · intro n
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    let r : ℤ := (n - a) % (p : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg (n - a) hp_pos.ne'
    have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos (n - a) hp_pos
    let j : ℕ := r.toNat
    have hj_eq : (j : ℤ) = r := Int.toNat_of_nonneg hr_nn
    have hj_lt_p : j < p := by
      have : (j : ℤ) < (p : ℤ) := by rwa [hj_eq]
      exact_mod_cast this
    have hj_mem : j ∈ Finset.range (D + 1) := Finset.mem_range.mpr (lt_of_lt_of_le hj_lt_p hpD)
    have hdvd_sub : (p : ℤ) ∣ n - (a + (j : ℤ)) := by
      rw [hj_eq]
      refine ⟨(n - a) / (p : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod (n - a) (p : ℤ)
      dsimp [r]
      linarith
    exact (dvd_eval_iff_of_dvd_sub P hdvd_sub).mpr (hwin j hj_mem)
  · push Not at hpD
    have : Fact p.Prime := ⟨hp⟩
    let Q : (ZMod p)[X] := P.map (Int.castRingHom (ZMod p))
    have hQ0 : Q = 0 := by
      by_contra hQ_ne
      let φ : ℕ → ZMod p := fun j => ((a + (j : ℤ) : ℤ) : ZMod p)
      have hinj : Set.InjOn φ (Finset.range (D + 1) : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        dsimp [φ] at heq
        have hdiff : (((a + (j₁ : ℤ)) - (a + (j₂ : ℤ)) : ℤ) : ZMod p) = 0 := by
          rw [Int.cast_sub, heq, sub_self]
        have hdvd_z : (p : ℤ) ∣ (a + (j₁ : ℤ)) - (a + (j₂ : ℤ)) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdiff
        have hsub : (a + (j₁ : ℤ)) - (a + (j₂ : ℤ)) = (j₁ : ℤ) - (j₂ : ℤ) := by ring
        rw [hsub] at hdvd_z
        have hnat_dvd : p ∣ ((j₁ : ℤ) - (j₂ : ℤ)).natAbs :=
          Int.ofNat_dvd_left.mp hdvd_z
        have hnat_lt : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs < p := by omega
        have hzero : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs = 0 :=
          Nat.eq_zero_of_dvd_of_lt hnat_dvd hnat_lt
        omega
      let S : Finset (ZMod p) := (Finset.range (D + 1)).image φ
      have hScard : S.card = D + 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have hS_sub : S ⊆ Q.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨j, hj, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        exact (zmod_eval_map_eq_zero_iff P (a + (j : ℤ))).mpr (hwin j hj)
      have hle1 : D + 1 ≤ Q.roots.card := by
        calc D + 1 = S.card := hScard.symm
          _ ≤ Q.roots.toFinset.card := Finset.card_le_card hS_sub
          _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      have hle2 : Q.roots.card ≤ D :=
        (Polynomial.card_roots' Q).trans (Polynomial.natDegree_map_le.trans hD)
      omega
    intro n
    rw [← zmod_eval_map_eq_zero_iff P n]
    change Q.eval (n : ZMod p) = 0
    simp [hQ0]

/-- Finite `(D + 1)`-point consecutive evaluation GCD `gcd(|P_F(a)|, |P_F(a + 1)|, …, |P_F(a + D)|)`. -/
def windowGcd (F : Finset ℤ[X]) (a : ℤ) : ℕ :=
  (Finset.range ((prodPoly F).natDegree + 1)).fold Nat.gcd 0
    (fun j : ℕ => ((prodPoly F).eval (a + (j : ℤ))).natAbs)

private theorem dvd_fold_gcd_iff {α : Type*} (s : Finset α) (f : α → ℕ) (d : ℕ) :
    d ∣ s.fold Nat.gcd 0 f ↔ ∀ x ∈ s, d ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.fold_insert hx, Nat.dvd_gcd_iff, ih, Finset.forall_mem_insert]

theorem windowGcd_pos_of_prodPoly_ne_zero {F : Finset ℤ[X]}
    (hne : prodPoly F ≠ 0) (a : ℤ) :
    0 < windowGcd F a := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hall0 : ∀ j ∈ Finset.range ((prodPoly F).natDegree + 1),
      0 ∣ ((prodPoly F).eval (a + (j : ℤ))).natAbs := by
    rw [← dvd_fold_gcd_iff]
    unfold windowGcd at h0
    simp [h0]
  let D := (prodPoly F).natDegree
  let φ : ℕ → ℤ := fun j => a + (j : ℤ)
  have hinj : Function.Injective φ := fun j₁ j₂ h => by dsimp [φ] at h; omega
  let S : Finset ℤ := (Finset.range (D + 1)).image φ
  have hScard : S.card = D + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : S ⊆ (prodPoly F).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    have h0j := zero_dvd_iff.mp (hall0 j hj)
    exact Int.natAbs_eq_zero.mp h0j
  have h1 : D + 1 ≤ (prodPoly F).roots.card := by
    calc D + 1 = S.card := hScard.symm
      _ ≤ (prodPoly F).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (prodPoly F).roots.card := Multiset.toFinset_card_le _
  have h2 : (prodPoly F).roots.card ≤ D := Polynomial.card_roots' (prodPoly F)
  omega

/-- **Exact Single-GCD Decidability Theorem for Schinzel's Condition `(S)`**:
Whenever `prodPoly F ≠ 0` (in particular whenever `∀ f ∈ F, 0 < f.leadingCoeff`), `F` has no fixed
prime divisor if and only if `windowGcd F a = 1` for any starting integer `a ∈ ℤ`. -/
theorem hasNoFixedPrimeDivisor_iff_windowGcd_eq_one {F : Finset ℤ[X]}
    (hne : prodPoly F ≠ 0) (a : ℤ) :
    HasNoFixedPrimeDivisor F ↔ windowGcd F a = 1 := by
  have hpos : 0 < windowGcd F a := windowGcd_pos_of_prodPoly_ne_zero hne a
  constructor
  · intro hS
    by_contra hne1
    let p : ℕ := (windowGcd F a).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hp_dvd_g : p ∣ windowGcd F a := Nat.minFac_dvd _
    unfold windowGcd at hp_dvd_g
    rw [dvd_fold_gcd_iff] at hp_dvd_g
    have hwin : ∀ j ∈ Finset.range ((prodPoly F).natDegree + 1),
        (p : ℤ) ∣ (prodPoly F).eval (a + (j : ℤ)) := fun j hj =>
      Int.ofNat_dvd_left.mpr (hp_dvd_g j hj)
    have hall := (forall_dvd_eval_iff_dvd_window (prodPoly F) le_rfl a hp).mpr hwin
    obtain ⟨n, hn⟩ := hS p hp
    rw [← eval_prodPoly] at hn
    exact hn (hall n)
  · intro h1 p hp
    by_contra hall_not
    push Not at hall_not
    have hall : ∀ n : ℤ, (p : ℤ) ∣ (prodPoly F).eval n := fun n => by
      rw [eval_prodPoly]; exact hall_not n
    have hwin : ∀ j ∈ Finset.range ((prodPoly F).natDegree + 1),
        p ∣ ((prodPoly F).eval (a + (j : ℤ))).natAbs := fun j hj =>
      Int.ofNat_dvd_left.mp (hall (a + (j : ℤ)))
    have hdvd : p ∣ windowGcd F a := by
      unfold windowGcd
      exact (dvd_fold_gcd_iff _ _ p).mpr hwin
    rw [h1] at hdvd
    exact hp.not_dvd_one hdvd

/-! ## Sharp Lagrange Total-Degree Bound vs. Failure of `p ≤ |F|` Beyond Linear Tuples -/

/-- If every `f ∈ F` is primitive, then for **every** prime `p`, the local congruence root count
satisfies `localRootCount F p ≤ ∑ f ∈ F, f.natDegree`. -/
theorem localRootCount_le_sum_natDegree_of_isPrimitive {F : Finset ℤ[X]}
    (hprim : ∀ f ∈ F, f.IsPrimitive) {p : ℕ} (hp : Nat.Prime p) :
    localRootCount F p ≤ ∑ f ∈ F, f.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  have hP_prim : (prodPoly F).IsPrimitive := prodPoly_isPrimitive hprim
  have hf_ne : ∀ f ∈ F, f ≠ 0 := fun f hf => (hprim f hf).ne_zero
  let Q : (ZMod p)[X] := (prodPoly F).map (Int.castRingHom (ZMod p))
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hdvd_coeff : ∀ k : ℕ, (p : ℤ) ∣ (prodPoly F).coeff k := by
      intro k
      have hk : ((prodPoly F).coeff k : ZMod p) = 0 := by
        have := congr_arg (fun q : (ZMod p)[X] => q.coeff k) hQ0
        simpa [Q] using this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hk
    have hC_dvd : Polynomial.C (p : ℤ) ∣ prodPoly F := by
      refine ⟨∑ k ∈ Finset.range ((prodPoly F).natDegree + 1),
        C ((prodPoly F).coeff k / (p : ℤ)) * X ^ k, ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [(prodPoly F).as_sum_range_C_mul_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ← Polynomial.C_mul, Int.mul_ediv_cancel' (hdvd_coeff k)]
    have hunit : IsUnit (p : ℤ) :=
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP_prim) (p : ℤ) hC_dvd
    have : p = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    exact hp.ne_one this
  let S : Finset ℕ := (Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ (prodPoly F).eval (r : ℤ))
  let φ : ℕ → ZMod p := fun r => (r : ZMod p)
  have hinj : Set.InjOn φ (S : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < p := Finset.mem_range.mp (Finset.mem_of_mem_filter r₁ hr₁)
    have h2 : r₂ < p := Finset.mem_range.mp (Finset.mem_of_mem_filter r₂ hr₂)
    dsimp [φ] at heq
    rwa [ZMod.natCast_eq_natCast_iff' r₁ r₂ p, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
  have hsub : S.image φ ⊆ Q.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨r, hr, rfl⟩
    have hdvd : (p : ℤ) ∣ (prodPoly F).eval (r : ℤ) := (Finset.mem_filter.mp hr).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    have hcast : (φ r : ZMod p) = ((r : ℤ) : ZMod p) := by simp [φ]
    rw [hcast]
    exact (zmod_eval_map_eq_zero_iff (prodPoly F) (r : ℤ)).mpr hdvd
  calc localRootCount F p
    _ = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ (prodPoly F).natDegree := Polynomial.natDegree_map_le
    _ = ∑ f ∈ F, f.natDegree := prodPoly_natDegree_eq_sum hf_ne

/-- **Sharp Lagrange Prime-Bound Theorem**:
For any finite set `F ⊆ ℤ[X]` of primitive polynomials, Condition `(S)` holds if and only if
`localRootCount F p < p` for all primes `p ≤ ∑ f ∈ F, f.natDegree`. -/
theorem hasNoFixedPrimeDivisor_iff_primes_le_totalDegree {F : Finset ℤ[X]}
    (hprim : ∀ f ∈ F, f.IsPrimitive) :
    HasNoFixedPrimeDivisor F ↔
      ∀ p : ℕ, Nat.Prime p → p ≤ (∑ f ∈ F, f.natDegree) → localRootCount F p < p := by
  rw [hasNoFixedPrimeDivisor_iff_localRootCount_lt]
  refine ⟨fun h p hp _ => h p hp, fun h p hp => ?_⟩
  by_cases hle : p ≤ ∑ f ∈ F, f.natDegree
  · exact h p hp hle
  · push Not at hle
    exact lt_of_le_of_lt (localRootCount_le_sum_natDegree_of_isPrimitive hprim hp) hle

/-- **Dickson Linear Prime-Bound Corollary (`p ≤ |F|`)**:
For any finite family `F` of primitive linear polynomials (`∀ f ∈ F, f.natDegree = 1`),
`HasNoFixedPrimeDivisor F` depends only on primes `p ≤ F.card`. -/
theorem hasNoFixedPrimeDivisor_linear_iff_primes_le_card {F : Finset ℤ[X]}
    (hprim : ∀ f ∈ F, f.IsPrimitive) (hlin : ∀ f ∈ F, f.natDegree = 1) :
    HasNoFixedPrimeDivisor F ↔
      ∀ p : ℕ, Nat.Prime p → p ≤ F.card → localRootCount F p < p := by
  have hsum : (∑ f ∈ F, f.natDegree) = F.card := by
    calc (∑ f ∈ F, f.natDegree)
      _ = ∑ _f ∈ F, 1 := Finset.sum_congr rfl hlin
      _ = F.card := by simp
  rw [hasNoFixedPrimeDivisor_iff_primes_le_totalDegree hprim, hsum]

/-- Every monic quadratic integer polynomial `p ∈ ℤ[X]` that has no integer roots is irreducible in
`ℤ[X]`. -/
theorem monic_quadratic_irreducible_of_no_int_root {p : ℤ[X]}
    (hm : p.Monic) (hd : p.natDegree = 2) (hno : ∀ x : ℤ, p.eval x ≠ 0) :
    Irreducible p := by
  have hp_ne : p ≠ 0 := hm.ne_zero
  refine ⟨fun hu => ?_, ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hgh
    have hg_ne : g ≠ 0 := fun h0 => hp_ne (by rw [hgh, h0, zero_mul])
    have hh_ne : h ≠ 0 := fun h0 => hp_ne (by rw [hgh, h0, mul_zero])
    have hdeg_sum : g.natDegree + h.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hd]
    by_cases hg0 : g.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg0] at hgh ⊢
      have hdvd : C (g.coeff 0) ∣ p := ⟨h, hgh⟩
      exact Polynomial.isUnit_C.mpr ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hm.isPrimitive) _ hdvd)
    · by_cases hh0 : h.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hh0] at hgh ⊢
        have hdvd : C (h.coeff 0) ∣ p := ⟨g, by rw [hgh, mul_comm]⟩
        exact Polynomial.isUnit_C.mpr ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hm.isPrimitive) _ hdvd)
      · exfalso
        have hg1 : g.natDegree = 1 := by omega
        have hh1 : h.natDegree = 1 := by omega
        have hlc_prod : g.leadingCoeff * h.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hgh, hm.leadingCoeff]
        have hg_unit : IsUnit g.leadingCoeff := IsUnit.of_mul_eq_one h.leadingCoeff hlc_prod
        have hg_form : g = C g.leadingCoeff * X + C (g.coeff 0) := by
          conv_lhs => rw [g.as_sum_range_C_mul_X_pow, hg1]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, mul_one, pow_one, Polynomial.leadingCoeff, hg1]
          ring
        have hlc_pm : g.leadingCoeff = 1 ∨ g.leadingCoeff = -1 := Int.isUnit_iff.mp hg_unit
        rcases hlc_pm with h1 | hm1
        · let r : ℤ := -g.coeff 0
          have hg_r : g.eval r = 0 := by rw [hg_form, h1]; simp [r]
          exact hno r (by rw [hgh, Polynomial.eval_mul, hg_r, zero_mul])
        · let r : ℤ := g.coeff 0
          have hg_r : g.eval r = 0 := by rw [hg_form, hm1]; simp [r]
          exact hno r (by rw [hgh, Polynomial.eval_mul, hg_r, zero_mul])

/-- **Quadratic Separation Beyond Dickson's `p ≤ |F|` Threshold**:
The 2-element monic irreducible quadratic family `{X² + 2, X² + X + 3} ⊆ ℤ[X]` satisfies
`|F| = 2`, every `f ∈ F` is monic and irreducible in `ℤ[X]`, and `p = 2` is NOT a fixed divisor
(`f₁(1) · f₂(1) = 15`), yet `p = 3 > 2 = |F|` **is** a fixed prime divisor
(`3 ∣ (n² + 2)(n² + n + 3)` for every `n ∈ ℤ`), demonstrating that the total-degree threshold
`p ≤ ∑ deg(f) = 4` cannot be lowered to `p ≤ |F| = 2`. -/
theorem quadraticPair_blocked_by_three_gt_card :
    let f₁ : ℤ[X] := X ^ 2 + C 2
    let f₂ : ℤ[X] := X ^ 2 + X + C 3
    let F : Finset ℤ[X] := {f₁, f₂}
    F.card = 2 ∧
    (∀ f ∈ F, f.Monic ∧ f.natDegree = 2 ∧ Irreducible f) ∧
    localRootCount F 2 < 2 ∧
    (∀ n : ℤ, (3 : ℤ) ∣ ∏ f ∈ F, f.eval n) := by
  dsimp only
  let f₁ : ℤ[X] := X ^ 2 + C 2
  let f₂ : ℤ[X] := X ^ 2 + X + C 3
  have hne : f₁ ≠ f₂ := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    norm_num [f₁, f₂] at this
  have hmon1 : f₁.Monic := by
    simpa [f₁] using Polynomial.monic_X_pow_add_C (2 : ℤ) (by decide : 2 ≠ 0)
  have hdeg1 : f₁.natDegree = 2 := by
    simpa [f₁] using Polynomial.natDegree_X_pow_add_C (n := 2) (r := (2 : ℤ))
  have hirr1 : Irreducible f₁ :=
    monic_quadratic_irreducible_of_no_int_root hmon1 hdeg1 fun x => by
      have : 0 < f₁.eval x := by
        simp only [f₁, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        nlinarith [sq_nonneg x]
      exact this.ne'
  have hf2_eq : f₂ = X ^ 2 + (X + C 3) := by dsimp [f₂]; ring
  have hdeg_lt2 : (X + C 3 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
    rw [Polynomial.degree_X_add_C, Polynomial.degree_X_pow]
    decide
  have hmon2 : f₂.Monic := by
    rw [hf2_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt2
  have hdeg2 : f₂.natDegree = 2 := by
    rw [hf2_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt2, Polynomial.natDegree_X_pow]
  have hirr2 : Irreducible f₂ :=
    monic_quadratic_irreducible_of_no_int_root hmon2 hdeg2 fun x => by
      have : 0 < 4 * f₂.eval x := by
        simp only [f₂, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        nlinarith [sq_nonneg (2 * x + 1)]
      intro h0; rw [h0] at this; norm_num at this
  refine ⟨Finset.card_pair hne, ?_, ?_, ?_⟩
  · intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨hmon1, hdeg1, hirr1⟩
    · exact ⟨hmon2, hdeg2, hirr2⟩
  · unfold localRootCount prodPoly
    rw [Finset.prod_pair hne]
    have hnot1 : ¬ ((2 : ℤ) ∣ (f₁ * f₂).eval 1) := by
      simp [f₁, f₂]
    have hmem1 : (1 : ℕ) ∈ Finset.range 2 := by decide
    have hnot_mem : (1 : ℕ) ∉ (Finset.range 2).filter
        (fun r : ℕ => (2 : ℤ) ∣ (f₁ * f₂).eval (r : ℤ)) := by
      simp only [Finset.mem_filter, not_and]
      intro _; exact_mod_cast hnot1
    have hlt := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨1, hmem1, hnot_mem⟩)
    simpa using hlt
  · intro n
    rw [Finset.prod_pair hne]
    simp only [f₁, f₂, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    let q : ℤ := n / 3
    have hnq : n = 3 * q + n % 3 := (Int.mul_ediv_add_emod n 3).symm
    rcases hmod with h0 | h1 | h2
    · rw [h0] at hnq
      refine dvd_mul_of_dvd_right ⟨3 * q ^ 2 + q + 1, ?_⟩ _
      rw [hnq]; ring
    · rw [h1] at hnq
      refine dvd_mul_of_dvd_left ⟨3 * q ^ 2 + 2 * q + 1, ?_⟩ _
      rw [hnq]; ring
    · rw [h2] at hnq
      refine dvd_mul_of_dvd_left ⟨3 * q ^ 2 + 4 * q + 2, ?_⟩ _
      rw [hnq]; ring

end

end TruthMines.SchinzelHypothesisH
