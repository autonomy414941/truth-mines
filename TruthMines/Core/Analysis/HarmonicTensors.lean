module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Shared Integration-Free Spherical Harmonic Tensor Feature Maps (`k = 1, 2, 3, 4, 5`)

Constructs explicit symmetric traceless tensor feature maps `phi2`, `phi3`, `phi4`, and `phi5` over
`Fin d` whose finite Euclidean inner products reproduce the unnormalized spherical Gegenbauer
kernels on `S^(d-1)` for every `d ≥ 1` without Haar measure or spherical integration:

* `k = 1`: `⟨u, v⟩`
* `k = 2`: `⟨u, v⟩² - 1 / d`
* `k = 3`: `⟨u, v⟩³ - 3 / (d + 2) * ⟨u, v⟩`
* `k = 4`: `⟨u, v⟩⁴ - 6 / (d + 4) * ⟨u, v⟩² + 3 / ((d + 2) * (d + 4))`
* `k = 5`: `⟨u, v⟩⁵ - 10 / (d + 6) * ⟨u, v⟩³ + 15 / ((d + 4) * (d + 6)) * ⟨u, v⟩`

This provides a reusable foundation for Delsarte linear-programming and semidefinite bounds on
spherical codes, kissing configurations, and spherical designs in arbitrary dimension `d ≥ 1`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.Analysis

open scoped BigOperators Classical

/-- Standard Euclidean inner product on `Fin d → ℝ`. -/
def euclidDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- Kronecker delta on `Fin d`. -/
def kroneckerDelta {d : ℕ} (i j : Fin d) : ℝ :=
  if i = j then 1 else 0

lemma kroneckerDelta_comm {d : ℕ} (i j : Fin d) :
    kroneckerDelta i j = kroneckerDelta j i := by
  unfold kroneckerDelta
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

@[simp]
lemma kroneckerDelta_self {d : ℕ} (i : Fin d) : kroneckerDelta i i = 1 := by
  simp [kroneckerDelta]

@[simp]
lemma sum_kroneckerDelta_self (d : ℕ) :
    ∑ i : Fin d, kroneckerDelta i i = (d : ℝ) := by
  simp [kroneckerDelta]

@[simp]
lemma sum_kroneckerDelta_mul_left {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    ∑ j : Fin d, kroneckerDelta i j * f j = f i := by
  simp [kroneckerDelta]

@[simp]
lemma sum_kroneckerDelta_mul_right {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    ∑ j : Fin d, kroneckerDelta j i * f j = f i := by
  simp only [kroneckerDelta_comm _ i, sum_kroneckerDelta_mul_left]

@[simp]
lemma sum_mul_kroneckerDelta_left {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    ∑ j : Fin d, f j * kroneckerDelta i j = f i := by
  simp [kroneckerDelta]

@[simp]
lemma sum_mul_kroneckerDelta_right {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    ∑ j : Fin d, f j * kroneckerDelta j i = f i := by
  simp only [kroneckerDelta_comm _ i, sum_mul_kroneckerDelta_left]

/-- Polymorphic finite feature-map Gram identity: any finite-dimensional feature kernel is
positive semidefinite with explicit sum-of-squares value. -/
theorem weighted_sum_feature_sq_eq {ι α : Type*} [Fintype α] (S : Finset ι)
    (w : ι → ℝ) (Φ : ι → α → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * ∑ a : α, Φ i a * Φ j a) =
      ∑ a : α, (∑ i ∈ S, w i * Φ i a) ^ 2 := by
  symm
  calc
    (∑ a : α, (∑ i ∈ S, w i * Φ i a) ^ 2)
        = ∑ a : α, ∑ i ∈ S, ∑ j ∈ S, w i * w j * (Φ i a * Φ j a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i ∈ S, ∑ a : α, ∑ j ∈ S, w i * w j * (Φ i a * Φ j a) := Finset.sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ S, w i * w j * ∑ a : α, Φ i a * Φ j a := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

theorem weighted_sum_feature_nonneg {ι α : Type*} [Fintype α] (S : Finset ι)
    (w : ι → ℝ) (Φ : ι → α → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * ∑ a : α, Φ i a * Φ j a := by
  rw [weighted_sum_feature_sq_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### 1. Degree 1 and Degree 2 Harmonic Kernels -/

theorem weighted_sum_P1_nonneg {d : ℕ} {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (u : ι → Fin d → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * euclidDot (u i) (u j) :=
  weighted_sum_feature_nonneg S w u

/-- Traceless symmetric rank-2 harmonic feature map `u_a u_b - (1 / d) δ_{ab}`. -/
def phi2 (d : ℕ) (u : Fin d → ℝ) (p : Fin d × Fin d) : ℝ :=
  u p.1 * u p.2 - (1 / (d : ℝ)) * kroneckerDelta p.1 p.2

theorem inner_phi2_eq {d : ℕ} (hd : 1 ≤ d) {u v : Fin d → ℝ}
    (hu : euclidDot u u = 1) (hv : euclidDot v v = 1) :
    (∑ p : Fin d × Fin d, phi2 d u p * phi2 d v p) =
      (euclidDot u v) ^ 2 - 1 / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type]
  unfold phi2
  have hrow : ∀ a : Fin d,
      (∑ b : Fin d,
        (u a * u b - (1 / (d : ℝ)) * kroneckerDelta a b) *
          (v a * v b - (1 / (d : ℝ)) * kroneckerDelta a b)) =
        (u a * v a) * euclidDot u v - (1 / (d : ℝ)) * (u a * u a) -
          (1 / (d : ℝ)) * (v a * v a) + (1 / (d : ℝ)) ^ 2 * 1 := by
    intro a
    have hsplit : ∀ b : Fin d,
        (u a * u b - (1 / (d : ℝ)) * kroneckerDelta a b) *
          (v a * v b - (1 / (d : ℝ)) * kroneckerDelta a b) =
        (u a * v a) * (u b * v b) - (1 / (d : ℝ)) * u a * (kroneckerDelta a b * u b) -
          (1 / (d : ℝ)) * v a * (kroneckerDelta a b * v b) +
          (1 / (d : ℝ)) ^ 2 * (kroneckerDelta a b * kroneckerDelta a b) := fun b => by ring
    have hdel_sq : ∀ b : Fin d, kroneckerDelta a b * kroneckerDelta a b = kroneckerDelta a b := by
      intro b; unfold kroneckerDelta; split_ifs <;> ring
    simp_rw [hsplit, hdel_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_kroneckerDelta_mul_left]
    have hsum1 : ∑ b : Fin d, kroneckerDelta a b = 1 := by
      simpa using sum_kroneckerDelta_mul_left a (fun _ => (1 : ℝ))
    rw [hsum1]
    unfold euclidDot
    ring
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have hu' : ∑ a : Fin d, u a * u a = 1 := hu
  have hv' : ∑ a : Fin d, v a * v a = 1 := hv
  have huv : ∑ a : Fin d, u a * v a = euclidDot u v := rfl
  rw [hu', hv', huv]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_ne]
  ring

theorem weighted_sum_P2_eq_sq {d : ℕ} (hd : 1 ≤ d) {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (u : ι → Fin d → ℝ) (hu : ∀ i ∈ S, euclidDot (u i) (u i) = 1) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * ((euclidDot (u i) (u j)) ^ 2 - 1 / (d : ℝ))) =
      ∑ p : Fin d × Fin d, (∑ i ∈ S, w i * phi2 d (u i) p) ^ 2 := by
  calc
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * ((euclidDot (u i) (u j)) ^ 2 - 1 / (d : ℝ)))
        = ∑ i ∈ S, ∑ j ∈ S, w i * w j * ∑ p : Fin d × Fin d, phi2 d (u i) p * phi2 d (u j) p := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          rw [inner_phi2_eq hd (hu i hi) (hu j hj)]
    _ = ∑ p : Fin d × Fin d, (∑ i ∈ S, w i * phi2 d (u i) p) ^ 2 :=
          weighted_sum_feature_sq_eq S w (fun i => phi2 d (u i))

theorem weighted_sum_P2_nonneg {d : ℕ} (hd : 1 ≤ d) {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (u : ι → Fin d → ℝ) (hu : ∀ i ∈ S, euclidDot (u i) (u i) = 1) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * ((euclidDot (u i) (u j)) ^ 2 - 1 / (d : ℝ)) := by
  rw [weighted_sum_P2_eq_sq hd S w u hu]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### 2. Polymorphic Permutation & Contraction Helpers on `Fin k → Fin d` -/

private def consVec {d k : ℕ} (a : Fin d) (tail : Fin k → Fin d) : Fin (k + 1) → Fin d :=
  Fin.cons a tail

@[simp]
private lemma consVec_zero {d k : ℕ} (a : Fin d) (tail : Fin k → Fin d) :
    consVec a tail 0 = a := rfl

@[simp]
private lemma consVec_succ {d k : ℕ} (a : Fin d) (tail : Fin k → Fin d) (i : Fin k) :
    consVec a tail i.succ = tail i := rfl

def actPerm {d k : ℕ} (σ : Equiv.Perm (Fin k)) (p : Fin k → Fin d) : Fin k → Fin d :=
  fun i => p (σ i)

private lemma actPerm_mul {d k : ℕ} (σ τ : Equiv.Perm (Fin k)) (p : Fin k → Fin d) :
    actPerm (σ * τ) p = actPerm τ (actPerm σ p) := rfl

private lemma sum_fin_succ {d k : ℕ} (F : (Fin (k + 1) → Fin d) → ℝ) :
    (∑ p : Fin (k + 1) → Fin d, F p) =
      ∑ a : Fin d, ∑ tail : Fin k → Fin d, F (consVec a tail) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin d))
    (fun x : Fin d × (Fin k → Fin d) => F (consVec x.1 x.2)) F (fun _ => rfl)).symm

private lemma sum_prod_vec : ∀ {d k : ℕ} (u v : Fin d → ℝ),
    (∑ p : Fin k → Fin d, (∏ r : Fin k, u (p r)) * (∏ r : Fin k, v (p r))) =
      (euclidDot u v) ^ k
  | d, 0, u, v => by simp
  | d, k + 1, u, v => by
      rw [sum_fin_succ]
      have h1 : ∀ a : Fin d,
          (∑ tail : Fin k → Fin d,
            (∏ r : Fin (k + 1), u (consVec a tail r)) *
              (∏ r : Fin (k + 1), v (consVec a tail r))) =
          (u a * v a) *
            ∑ tail : Fin k → Fin d,
              (∏ r : Fin k, u (tail r)) * (∏ r : Fin k, v (tail r)) := by
        intro a
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tail _ => ?_
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [consVec_zero, consVec_succ]
        ring
      simp_rw [h1, sum_prod_vec u v, ← Finset.sum_mul]
      change euclidDot u v * (euclidDot u v) ^ k = (euclidDot u v) ^ (k + 1)
      ring

private lemma swap_eq_conj_zero {k : ℕ} (z x y : Fin k)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Equiv.swap x y = Equiv.swap z x * (Equiv.swap z y * Equiv.swap z x) := by
  ext i
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hix : i = x
  · subst hix
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hyz hxy.symm]
  · by_cases hiy : i = y
    · subst hiy
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyz hxy.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_left]
    · by_cases hiz : i = z
      · subst hiz
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hxz) (Ne.symm hyz),
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz hxy, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hix hiy,
          Equiv.swap_apply_of_ne_of_ne hiz hix,
          Equiv.swap_apply_of_ne_of_ne hiz hiy,
          Equiv.swap_apply_of_ne_of_ne hiz hix]

private lemma perm_invariance_of_swap_zero {d k : ℕ} {T : (Fin (k + 1) → Fin d) → ℝ}
    (hswap0 : ∀ (y : Fin (k + 1)) (p : Fin (k + 1) → Fin d),
      T (actPerm (Equiv.swap 0 y) p) = T p)
    (τ : Equiv.Perm (Fin (k + 1))) (p : Fin (k + 1) → Fin d) :
    T (actPerm τ p) = T p := by
  have hswap_all : ∀ (x y : Fin (k + 1)) (q : Fin (k + 1) → Fin d),
      x ≠ y → T (actPerm (Equiv.swap x y) q) = T q := by
    intro x y q hxy
    by_cases hx0 : x = 0
    · subst hx0; exact hswap0 y q
    · by_cases hy0 : y = 0
      · subst hy0; rw [Equiv.swap_comm]; exact hswap0 x q
      · rw [swap_eq_conj_zero 0 x y hxy hx0 hy0, actPerm_mul, actPerm_mul,
          hswap0 x, hswap0 y, hswap0 x]
  induction τ using Equiv.Perm.swap_induction_on generalizing p with
  | one => rfl
  | swap_mul f x y hxy ih =>
      rw [actPerm_mul, ih (actPerm (Equiv.swap x y) p), hswap_all x y p hxy]

private lemma sum_reindex_perm {d k : ℕ} (σ : Equiv.Perm (Fin k))
    (F : (Fin k → Fin d) → ℝ) :
    (∑ p : Fin k → Fin d, F (actPerm σ p)) = ∑ p : Fin k → Fin d, F p := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d)))
    (fun p => F (actPerm σ p)) F ?_
  intro p
  have heq : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) p = actPerm σ p := by
    ext i
    simp [Equiv.arrowCongr, actPerm]
  rw [heq]

private lemma prod_comp_perm {d k : ℕ} (v : Fin d → ℝ) (σ : Equiv.Perm (Fin k))
    (p : Fin k → Fin d) :
    (∏ r : Fin k, v (actPerm σ p r)) = ∏ r : Fin k, v (p r) :=
  Fintype.prod_equiv σ (fun r => v (actPerm σ p r)) (fun r => v (p r)) (fun _ => rfl)

private lemma sum_list_perm_zero {d k : ℕ} {T B : (Fin k → Fin d) → ℝ}
    (hT : ∀ (σ : Equiv.Perm (Fin k)) (p : Fin k → Fin d), T (actPerm σ p) = T p)
    (hB0 : (∑ p : Fin k → Fin d, T p * B p) = 0) :
    ∀ L : List (Equiv.Perm (Fin k)),
      (∑ p : Fin k → Fin d, T p * (L.map (fun σ => B (actPerm σ p))).sum) = 0
  | [] => by simp
  | σ :: rest => by
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      have hhead : (∑ p : Fin k → Fin d, T p * B (actPerm σ p)) = 0 := by
        have h1 : (∑ p : Fin k → Fin d, T p * B (actPerm σ p)) =
            ∑ p : Fin k → Fin d, T (actPerm σ p) * B (actPerm σ p) := by
          refine Finset.sum_congr rfl fun p _ => by rw [hT σ p]
        rw [h1, sum_reindex_perm σ (fun q => T q * B q), hB0]
      rw [hhead, zero_add, sum_list_perm_zero hT hB0 rest]

private lemma sum_list_perm_const {d k : ℕ} {B : (Fin k → Fin d) → ℝ}
    (v : Fin d → ℝ) {val : ℝ}
    (hB : (∑ p : Fin k → Fin d, B p * (∏ r : Fin k, v (p r))) = val) :
    ∀ L : List (Equiv.Perm (Fin k)),
      (∑ p : Fin k → Fin d,
        (L.map (fun σ => B (actPerm σ p))).sum * (∏ r : Fin k, v (p r))) =
        (L.length : ℝ) * val
  | [] => by simp
  | σ :: rest => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, Finset.sum_add_distrib]
      have hhead : (∑ p : Fin k → Fin d, B (actPerm σ p) * (∏ r : Fin k, v (p r))) = val := by
        have h1 : (∑ p : Fin k → Fin d, B (actPerm σ p) * (∏ r : Fin k, v (p r))) =
            ∑ p : Fin k → Fin d, B (actPerm σ p) * (∏ r : Fin k, v (actPerm σ p r)) := by
          refine Finset.sum_congr rfl fun p _ => by rw [prod_comp_perm v σ p]
        rw [h1, sum_reindex_perm σ (fun q => B q * (∏ r : Fin k, v (q r))), hB]
      rw [hhead, sum_list_perm_const v hB rest]
      ring

private lemma trace_cancel_head_two {d k : ℕ} {T : (Fin (k + 2) → Fin d) → ℝ}
    (htr : ∀ tail : Fin k → Fin d,
      (∑ a : Fin d, T (consVec a (consVec a tail))) = 0)
    (G : (Fin k → Fin d) → ℝ) :
    (∑ p : Fin (k + 2) → Fin d,
      T p * (kroneckerDelta (p 0) (p 1) * G (fun i : Fin k => p i.succ.succ))) = 0 := by
  rw [sum_fin_succ]
  have h1 : ∀ a : Fin d,
      (∑ tail1 : Fin (k + 1) → Fin d,
        T (consVec a tail1) *
          (kroneckerDelta (consVec a tail1 0) (consVec a tail1 1) *
            G (fun i : Fin k => consVec a tail1 i.succ.succ))) =
      ∑ tail : Fin k → Fin d, T (consVec a (consVec a tail)) * G tail := by
    intro a
    rw [sum_fin_succ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tail _ => ?_
    have h1eq : ∀ b : Fin d, (consVec a (consVec b tail)) 1 = b := fun _ => rfl
    have h2eq : ∀ b : Fin d, (fun i : Fin k => consVec a (consVec b tail) i.succ.succ) = tail :=
      fun _ => rfl
    have hb : ∀ b : Fin d,
        T (consVec a (consVec b tail)) *
          (kroneckerDelta (consVec a (consVec b tail) 0)
            (consVec a (consVec b tail) 1) *
            G (fun i : Fin k => consVec a (consVec b tail) i.succ.succ)) =
        kroneckerDelta a b * (T (consVec a (consVec b tail)) * G tail) := by
      intro b
      rw [consVec_zero, h1eq b, h2eq b]
      ring
    simp_rw [hb, sum_kroneckerDelta_mul_left]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ tail : Fin k → Fin d,
      (∑ a : Fin d, T (consVec a (consVec a tail)) * G tail) =
      (∑ a : Fin d, T (consVec a (consVec a tail))) * G tail :=
    fun tail => (Finset.sum_mul _ _ _).symm
  simp_rw [h2, htr, zero_mul, Finset.sum_const_zero]

private lemma contract_delta_head_two {d k : ℕ} {v : Fin d → ℝ} (hv : euclidDot v v = 1)
    (H : (Fin k → Fin d) → ℝ) :
    (∑ p : Fin (k + 2) → Fin d,
      (kroneckerDelta (p 0) (p 1) * H (fun i : Fin k => p i.succ.succ)) *
        (∏ r : Fin (k + 2), v (p r))) =
      ∑ tail : Fin k → Fin d, H tail * (∏ r : Fin k, v (tail r)) := by
  rw [sum_fin_succ]
  have h1 : ∀ a : Fin d,
      (∑ tail1 : Fin (k + 1) → Fin d,
        (kroneckerDelta (consVec a tail1 0) (consVec a tail1 1) *
          H (fun i : Fin k => consVec a tail1 i.succ.succ)) *
          (∏ r : Fin (k + 2), v (consVec a tail1 r))) =
      (v a * v a) * ∑ tail : Fin k → Fin d, H tail * (∏ r : Fin k, v (tail r)) := by
    intro a
    rw [sum_fin_succ]
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tail _ => ?_
    have hb : ∀ b : Fin d,
        (kroneckerDelta (consVec a (consVec b tail) 0) (consVec a (consVec b tail) 1) *
          H (fun i : Fin k => consVec a (consVec b tail) i.succ.succ)) *
          (∏ r : Fin (k + 2), v (consVec a (consVec b tail) r)) =
        kroneckerDelta a b *
          (v a * v b * (H tail * (∏ r : Fin k, v (tail r)))) := by
      intro b
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      change (kroneckerDelta a b * H tail) *
        (v a * (v b * ∏ r : Fin k, v (tail r))) = _
      ring
    simp_rw [hb, sum_kroneckerDelta_mul_left]
  simp_rw [h1, ← Finset.sum_mul]
  have hv' : ∑ a : Fin d, v a * v a = 1 := hv
  rw [hv', one_mul]

/-! ### 3. Degree 3 Harmonic Kernel (`Fin 3 → Fin d`) -/

def pairings3 : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 1 2, Equiv.swap 0 2]

def base3 {d : ℕ} (u : Fin d → ℝ) (p : Fin 3 → Fin d) : ℝ :=
  kroneckerDelta (p 0) (p 1) * u (p 2)

/-- Traceless symmetric rank-3 harmonic feature map on `Fin 3 → Fin d`. -/
def phi3 (d : ℕ) (u : Fin d → ℝ) (p : Fin 3 → Fin d) : ℝ :=
  (∏ r : Fin 3, u (p r)) -
    (1 / ((d : ℝ) + 2)) * (pairings3.map (fun σ => base3 u (actPerm σ p))).sum

private lemma phi3_perm {d : ℕ} (u : Fin d → ℝ) (τ : Equiv.Perm (Fin 3)) (p : Fin 3 → Fin d) :
    phi3 d u (actPerm τ p) = phi3 d u p := by
  refine perm_invariance_of_swap_zero ?_ τ p
  intro y q
  have hy : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp
  rcases hy with rfl | rfl | rfl <;> (
    dsimp only [phi3, pairings3, base3, actPerm, List.map, List.sum_cons, List.sum_nil]
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    simp (config := { decide := true }) only [Equiv.Perm.one_apply, Equiv.swap_apply_def,
      ite_true, ite_false]
    repeat' rw [kroneckerDelta_comm (q 1) (q 0)]
    repeat' rw [kroneckerDelta_comm (q 2) (q 0)]
    repeat' rw [kroneckerDelta_comm (q 2) (q 1)]
    try ring)

private lemma phi3_trace {d : ℕ} {u : Fin d → ℝ} (hu : euclidDot u u = 1)
    (tail : Fin 1 → Fin d) :
    (∑ a : Fin d, phi3 d u (consVec a (consVec a tail))) = 0 := by
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hexp : ∀ a : Fin d,
      phi3 d u (consVec a (consVec a tail)) =
      u (tail 0) * (u a * u a) -
        (1 / ((d : ℝ) + 2)) * (u (tail 0) * kroneckerDelta a a) -
        (2 / ((d : ℝ) + 2)) * (kroneckerDelta a (tail 0) * u a) := by
    intro a
    dsimp only [phi3, pairings3, base3, actPerm, List.map, List.sum_cons, List.sum_nil]
    rw [Fin.prod_univ_three]
    change u a * u a * u (tail 0) -
      1 / ((d : ℝ) + 2) * (kroneckerDelta a a * u (tail 0) +
        (kroneckerDelta a (tail 0) * u a + (kroneckerDelta (tail 0) a * u a + 0))) = _
    rw [kroneckerDelta_comm (tail 0) a]
    ring
  simp only [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_kroneckerDelta_self, sum_kroneckerDelta_mul_right]
  have hu' : ∑ a : Fin d, u a * u a = 1 := hu
  rw [hu']
  field_simp [hd2]
  ring

theorem inner_phi3_eq {d : ℕ} {u v : Fin d → ℝ}
    (hu : euclidDot u u = 1) (hv : euclidDot v v = 1) :
    (∑ p : Fin 3 → Fin d, phi3 d u p * phi3 d v p) =
      (euclidDot u v) ^ 3 - (3 / ((d : ℝ) + 2)) * euclidDot u v := by
  have hB0 : (∑ p : Fin 3 → Fin d, phi3 d u p * base3 v p) = 0 :=
    trace_cancel_head_two (phi3_trace hu) (fun tail : Fin 1 → Fin d => v (tail 0))
  have hlist0 := sum_list_perm_zero (phi3_perm u) hB0 pairings3
  have hsplit1 : ∀ p : Fin 3 → Fin d,
      phi3 d u p * phi3 d v p =
      phi3 d u p * (∏ r : Fin 3, v (p r)) -
        (1 / ((d : ℝ) + 2)) *
          (phi3 d u p * (pairings3.map (fun σ => base3 v (actPerm σ p))).sum) := by
    intro p; unfold phi3; ring
  simp_rw [hsplit1, Finset.sum_sub_distrib, ← Finset.mul_sum, hlist0, mul_zero, sub_zero]
  have hB_val : (∑ p : Fin 3 → Fin d, base3 u p * (∏ r : Fin 3, v (p r))) = euclidDot u v := by
    have hc := contract_delta_head_two (k := 1) hv (fun tail : Fin 1 → Fin d => u (tail 0))
    refine hc.trans ?_
    refine (Finset.sum_congr rfl fun tail _ => ?_).trans ((sum_prod_vec (k := 1) u v).trans (pow_one _))
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
  have hlist_val := sum_list_perm_const v hB_val pairings3
  have hsplit2 : ∀ p : Fin 3 → Fin d,
      phi3 d u p * (∏ r : Fin 3, v (p r)) =
      (∏ r : Fin 3, u (p r)) * (∏ r : Fin 3, v (p r)) -
        (1 / ((d : ℝ) + 2)) *
          ((pairings3.map (fun σ => base3 u (actPerm σ p))).sum * (∏ r : Fin 3, v (p r))) := by
    intro p; unfold phi3; ring
  simp_rw [hsplit2, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_prod_vec u v, hlist_val]
  simp only [pairings3, List.length_cons, List.length_nil]
  ring

theorem weighted_sum_P3_nonneg {d : ℕ} {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (u : ι → Fin d → ℝ) (hu : ∀ i ∈ S, euclidDot (u i) (u i) = 1) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j *
      ((euclidDot (u i) (u j)) ^ 3 - (3 / ((d : ℝ) + 2)) * euclidDot (u i) (u j)) := by
  have heq : (∑ i ∈ S, ∑ j ∈ S, w i * w j *
      ((euclidDot (u i) (u j)) ^ 3 - (3 / ((d : ℝ) + 2)) * euclidDot (u i) (u j))) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j *
        ∑ p : Fin 3 → Fin d, phi3 d (u i) p * phi3 d (u j) p := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [inner_phi3_eq (hu i hi) (hu j hj)]
  rw [heq]
  exact weighted_sum_feature_nonneg S w (fun i => phi3 d (u i))

/-! ### 4. Degree 4 Harmonic Kernel (`Fin 4 → Fin d`) -/

def pairings4 : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 0 2, Equiv.swap 0 3,
   Equiv.swap 0 2 * Equiv.swap 1 3]

def matchings4 : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 1 2, Equiv.swap 1 3]

def base4_2 {d : ℕ} (u : Fin d → ℝ) (p : Fin 4 → Fin d) : ℝ :=
  kroneckerDelta (p 0) (p 1) * (u (p 2) * u (p 3))

def base4_0 {d : ℕ} (p : Fin 4 → Fin d) : ℝ :=
  kroneckerDelta (p 0) (p 1) * kroneckerDelta (p 2) (p 3)

/-- Traceless symmetric rank-4 harmonic feature map on `Fin 4 → Fin d`. -/
def phi4 (d : ℕ) (u : Fin d → ℝ) (p : Fin 4 → Fin d) : ℝ :=
  (∏ r : Fin 4, u (p r)) -
    (1 / ((d : ℝ) + 4)) * (pairings4.map (fun σ => base4_2 u (actPerm σ p))).sum +
    (1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) *
      (matchings4.map (fun σ => base4_0 (actPerm σ p))).sum

private lemma phi4_perm {d : ℕ} (u : Fin d → ℝ) (τ : Equiv.Perm (Fin 4)) (p : Fin 4 → Fin d) :
    phi4 d u (actPerm τ p) = phi4 d u p := by
  refine perm_invariance_of_swap_zero ?_ τ p
  intro y q
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by fin_cases y <;> simp
  rcases hy with rfl | rfl | rfl | rfl <;> (
    dsimp only [phi4, pairings4, matchings4, base4_2, base4_0, actPerm,
      List.map, List.sum_cons, List.sum_nil]
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    simp (config := { decide := true }) only [Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, ite_true, ite_false]
    repeat' rw [kroneckerDelta_comm (q 1) (q 0)]
    repeat' rw [kroneckerDelta_comm (q 2) (q 0)]
    repeat' rw [kroneckerDelta_comm (q 3) (q 0)]
    repeat' rw [kroneckerDelta_comm (q 2) (q 1)]
    repeat' rw [kroneckerDelta_comm (q 3) (q 1)]
    repeat' rw [kroneckerDelta_comm (q 3) (q 2)]
    try ring)

private lemma phi4_trace {d : ℕ} {u : Fin d → ℝ} (hu : euclidDot u u = 1)
    (tail : Fin 2 → Fin d) :
    (∑ a : Fin d, phi4 d u (consVec a (consVec a tail))) = 0 := by
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  let t0 := tail 0; let t1 := tail 1
  have hexp : ∀ a : Fin d,
      phi4 d u (consVec a (consVec a tail)) =
      (u t0 * u t1) * (u a * u a) -
        (1 / ((d : ℝ) + 4)) * ((u t0 * u t1) * kroneckerDelta a a) -
        (2 / ((d : ℝ) + 4)) * (u t1 * (kroneckerDelta a t0 * u a)) -
        (2 / ((d : ℝ) + 4)) * (u t0 * (kroneckerDelta a t1 * u a)) -
        (1 / ((d : ℝ) + 4)) * (kroneckerDelta t0 t1 * (u a * u a)) +
        (1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) *
          (kroneckerDelta t0 t1 * kroneckerDelta a a) +
        (2 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) *
          (kroneckerDelta a t0 * kroneckerDelta a t1) := by
    intro a
    dsimp only [phi4, pairings4, matchings4, base4_2, base4_0, actPerm,
      List.map, List.sum_cons, List.sum_nil]
    rw [Fin.prod_univ_four]
    simp (config := { decide := true }) only [Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, ite_true, ite_false]
    have h0 : consVec a (consVec a tail) 0 = a := rfl
    have h1 : consVec a (consVec a tail) 1 = a := rfl
    have h2 : consVec a (consVec a tail) 2 = t0 := rfl
    have h3 : consVec a (consVec a tail) 3 = t1 := rfl
    rw [h0, h1, h2, h3]
    repeat' rw [kroneckerDelta_comm t0 a]
    repeat' rw [kroneckerDelta_comm t1 a]
    ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_kroneckerDelta_self, sum_kroneckerDelta_mul_right]
  have hu' : ∑ a : Fin d, u a * u a = 1 := hu
  rw [hu']
  field_simp [hd2, hd4]
  ring

theorem inner_phi4_eq {d : ℕ} {u v : Fin d → ℝ}
    (hu : euclidDot u u = 1) (hv : euclidDot v v = 1) :
    (∑ p : Fin 4 → Fin d, phi4 d u p * phi4 d v p) =
      (euclidDot u v) ^ 4 - (6 / ((d : ℝ) + 4)) * (euclidDot u v) ^ 2 +
        3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)) := by
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  have hB2_0 : (∑ p : Fin 4 → Fin d, phi4 d u p * base4_2 v p) = 0 :=
    trace_cancel_head_two (phi4_trace hu) (fun tail : Fin 2 → Fin d => v (tail 0) * v (tail 1))
  have hB0_0 : (∑ p : Fin 4 → Fin d, phi4 d u p * base4_0 p) = 0 :=
    trace_cancel_head_two (phi4_trace hu)
      (fun tail : Fin 2 → Fin d => kroneckerDelta (tail 0) (tail 1))
  have hlist2_0 := sum_list_perm_zero (phi4_perm u) hB2_0 pairings4
  have hlist0_0 := sum_list_perm_zero (phi4_perm u) hB0_0 matchings4
  have hsplit1 : ∀ p : Fin 4 → Fin d,
      phi4 d u p * phi4 d v p =
      phi4 d u p * (∏ r : Fin 4, v (p r)) -
        (1 / ((d : ℝ) + 4)) *
          (phi4 d u p * (pairings4.map (fun σ => base4_2 v (actPerm σ p))).sum) +
        (1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) *
          (phi4 d u p * (matchings4.map (fun σ => base4_0 (actPerm σ p))).sum) := by
    intro p; unfold phi4; ring
  simp_rw [hsplit1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hlist2_0, hlist0_0, mul_zero, sub_zero, add_zero]
  have hB2_val :
      (∑ p : Fin 4 → Fin d, base4_2 u p * (∏ r : Fin 4, v (p r))) = (euclidDot u v) ^ 2 := by
    have hc := contract_delta_head_two (k := 2) hv
      (fun tail : Fin 2 → Fin d => u (tail 0) * u (tail 1))
    refine hc.trans ?_
    refine (Finset.sum_congr rfl fun tail _ => ?_).trans (sum_prod_vec (k := 2) u v)
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
  have hB0_val : (∑ p : Fin 4 → Fin d, base4_0 p * (∏ r : Fin 4, v (p r))) = 1 := by
    have hc := contract_delta_head_two (k := 2) hv
      (fun tail : Fin 2 → Fin d => kroneckerDelta (tail 0) (tail 1))
    refine hc.trans ?_
    have hc2 := contract_delta_head_two (k := 0) hv (fun _ : Fin 0 → Fin d => (1 : ℝ))
    have hc2' :
        (∑ tail : Fin 2 → Fin d, kroneckerDelta (tail 0) (tail 1) * (∏ r : Fin 2, v (tail r))) =
        ∑ tail : Fin 0 → Fin d, (1 : ℝ) * (∏ r : Fin 0, v (tail r)) := by
      simpa using hc2
    exact hc2'.trans (by simp)
  have hlist2_val := sum_list_perm_const v hB2_val pairings4
  have hlist0_val := sum_list_perm_const v hB0_val matchings4
  have hsplit2 : ∀ p : Fin 4 → Fin d,
      phi4 d u p * (∏ r : Fin 4, v (p r)) =
      (∏ r : Fin 4, u (p r)) * (∏ r : Fin 4, v (p r)) -
        (1 / ((d : ℝ) + 4)) *
          ((pairings4.map (fun σ => base4_2 u (actPerm σ p))).sum * (∏ r : Fin 4, v (p r))) +
        (1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) *
          ((matchings4.map (fun σ => base4_0 (actPerm σ p))).sum * (∏ r : Fin 4, v (p r))) := by
    intro p; unfold phi4; ring
  simp_rw [hsplit2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_prod_vec u v, hlist2_val, hlist0_val]
  simp only [pairings4, matchings4, List.length_cons, List.length_nil]
  field_simp [hd2, hd4]
  ring

theorem weighted_sum_P4_eq_sq {d : ℕ} {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (u : ι → Fin d → ℝ) (hu : ∀ i ∈ S, euclidDot (u i) (u i) = 1) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j *
      ((euclidDot (u i) (u j)) ^ 4 - (6 / ((d : ℝ) + 4)) * (euclidDot (u i) (u j)) ^ 2 +
        3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)))) =
      ∑ p : Fin 4 → Fin d, (∑ i ∈ S, w i * phi4 d (u i) p) ^ 2 := by
  calc
    (∑ i ∈ S, ∑ j ∈ S, w i * w j *
        ((euclidDot (u i) (u j)) ^ 4 - (6 / ((d : ℝ) + 4)) * (euclidDot (u i) (u j)) ^ 2 +
          3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))))
        = ∑ i ∈ S, ∑ j ∈ S, w i * w j *
            ∑ p : Fin 4 → Fin d, phi4 d (u i) p * phi4 d (u j) p := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          rw [inner_phi4_eq (hu i hi) (hu j hj)]
    _ = ∑ p : Fin 4 → Fin d, (∑ i ∈ S, w i * phi4 d (u i) p) ^ 2 :=
          weighted_sum_feature_sq_eq S w (fun i => phi4 d (u i))

theorem weighted_sum_P4_nonneg {d : ℕ} {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (u : ι → Fin d → ℝ) (hu : ∀ i ∈ S, euclidDot (u i) (u i) = 1) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j *
      ((euclidDot (u i) (u j)) ^ 4 - (6 / ((d : ℝ) + 4)) * (euclidDot (u i) (u j)) ^ 2 +
        3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) := by
  rw [weighted_sum_P4_eq_sq S w u hu]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### 5. Degree 5 Harmonic Kernel (`Fin 5 → Fin d`) -/

def pairings5 : List (Equiv.Perm (Fin 5)) :=
  [1, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 1 4,
   Equiv.swap 0 2, Equiv.swap 0 3, Equiv.swap 0 4,
   Equiv.swap 0 2 * Equiv.swap 1 3,
   Equiv.swap 0 2 * Equiv.swap 1 4,
   Equiv.swap 0 3 * Equiv.swap 1 4]

def doublePairings5 : List (Equiv.Perm (Fin 5)) :=
  [Equiv.swap 0 4, Equiv.swap 0 4 * Equiv.swap 1 2, Equiv.swap 0 4 * Equiv.swap 1 3,
   Equiv.swap 1 4, Equiv.swap 1 4 * Equiv.swap 1 2, Equiv.swap 1 4 * Equiv.swap 1 3,
   Equiv.swap 2 4, Equiv.swap 2 4 * Equiv.swap 1 2, Equiv.swap 2 4 * Equiv.swap 1 3,
   Equiv.swap 3 4, Equiv.swap 3 4 * Equiv.swap 1 2, Equiv.swap 3 4 * Equiv.swap 1 3,
   1, Equiv.swap 1 2, Equiv.swap 1 3]

def base5_3 {d : ℕ} (u : Fin d → ℝ) (p : Fin 5 → Fin d) : ℝ :=
  kroneckerDelta (p 0) (p 1) * (u (p 2) * u (p 3) * u (p 4))

def base5_1 {d : ℕ} (u : Fin d → ℝ) (p : Fin 5 → Fin d) : ℝ :=
  kroneckerDelta (p 0) (p 1) * (kroneckerDelta (p 2) (p 3) * u (p 4))

/-- Traceless symmetric rank-5 harmonic feature map on `Fin 5 → Fin d`. -/
def phi5 (d : ℕ) (u : Fin d → ℝ) (p : Fin 5 → Fin d) : ℝ :=
  (∏ r : Fin 5, u (p r)) -
    (1 / ((d : ℝ) + 6)) * (pairings5.map (fun σ => base5_3 u (actPerm σ p))).sum +
    (1 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) *
      (doublePairings5.map (fun σ => base5_1 u (actPerm σ p))).sum

private lemma phi5_perm {d : ℕ} (u : Fin d → ℝ) (τ : Equiv.Perm (Fin 5)) (p : Fin 5 → Fin d) :
    phi5 d u (actPerm τ p) = phi5 d u p := by
  refine perm_invariance_of_swap_zero ?_ τ p
  intro y q
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by fin_cases y <;> simp
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> (
    dsimp only [phi5, pairings5, doublePairings5, base5_3, base5_1, actPerm,
      List.map, List.sum_cons, List.sum_nil]
    rw [Fin.prod_univ_five, Fin.prod_univ_five]
    simp (config := { decide := true }) only [Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, ite_true, ite_false]
    repeat' rw [kroneckerDelta_comm (q 1) (q 0)]
    repeat' rw [kroneckerDelta_comm (q 2) (q 0)]
    repeat' rw [kroneckerDelta_comm (q 3) (q 0)]
    repeat' rw [kroneckerDelta_comm (q 4) (q 0)]
    repeat' rw [kroneckerDelta_comm (q 2) (q 1)]
    repeat' rw [kroneckerDelta_comm (q 3) (q 1)]
    repeat' rw [kroneckerDelta_comm (q 4) (q 1)]
    repeat' rw [kroneckerDelta_comm (q 3) (q 2)]
    repeat' rw [kroneckerDelta_comm (q 4) (q 2)]
    repeat' rw [kroneckerDelta_comm (q 4) (q 3)]
    try ring)

private lemma phi5_trace {d : ℕ} {u : Fin d → ℝ} (hu : euclidDot u u = 1)
    (tail : Fin 3 → Fin d) :
    (∑ a : Fin d, phi5 d u (consVec a (consVec a tail))) = 0 := by
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  have hd6 : (d : ℝ) + 6 ≠ 0 := by positivity
  let t0 := tail 0; let t1 := tail 1; let t2 := tail 2
  have hexp : ∀ a : Fin d,
      phi5 d u (consVec a (consVec a tail)) =
      (u t0 * u t1 * u t2) * (u a * u a) -
        (1 / ((d : ℝ) + 6)) * ((u t0 * u t1 * u t2) * kroneckerDelta a a) -
        (2 / ((d : ℝ) + 6)) * ((u t1 * u t2) * (kroneckerDelta a t0 * u a)) -
        (2 / ((d : ℝ) + 6)) * ((u t0 * u t2) * (kroneckerDelta a t1 * u a)) -
        (2 / ((d : ℝ) + 6)) * ((u t0 * u t1) * (kroneckerDelta a t2 * u a)) -
        (1 / ((d : ℝ) + 6)) * ((kroneckerDelta t0 t1 * u t2) * (u a * u a)) -
        (1 / ((d : ℝ) + 6)) * ((kroneckerDelta t0 t2 * u t1) * (u a * u a)) -
        (1 / ((d : ℝ) + 6)) * ((kroneckerDelta t1 t2 * u t0) * (u a * u a)) +
        (1 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) *
          ((kroneckerDelta t0 t1 * u t2 + kroneckerDelta t0 t2 * u t1 +
            kroneckerDelta t1 t2 * u t0) * kroneckerDelta a a) +
        (2 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) *
          (u t2 * (kroneckerDelta a t0 * kroneckerDelta a t1) +
           u t1 * (kroneckerDelta a t0 * kroneckerDelta a t2) +
           u t0 * (kroneckerDelta a t1 * kroneckerDelta a t2)) +
        (2 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) *
          (kroneckerDelta t0 t1 * (kroneckerDelta a t2 * u a) +
           kroneckerDelta t0 t2 * (kroneckerDelta a t1 * u a) +
           kroneckerDelta t1 t2 * (kroneckerDelta a t0 * u a)) := by
    intro a
    dsimp only [phi5, pairings5, doublePairings5, base5_3, base5_1, actPerm,
      List.map, List.sum_cons, List.sum_nil]
    rw [Fin.prod_univ_five]
    simp (config := { decide := true }) only [Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, ite_true, ite_false]
    have h0 : consVec a (consVec a tail) 0 = a := rfl
    have h1 : consVec a (consVec a tail) 1 = a := rfl
    have h2 : consVec a (consVec a tail) 2 = t0 := rfl
    have h3 : consVec a (consVec a tail) 3 = t1 := rfl
    have h4 : consVec a (consVec a tail) 4 = t2 := rfl
    rw [h0, h1, h2, h3, h4]
    repeat' rw [kroneckerDelta_comm t0 a]
    repeat' rw [kroneckerDelta_comm t1 a]
    repeat' rw [kroneckerDelta_comm t2 a]
    repeat' rw [kroneckerDelta_comm t2 t0]
    repeat' rw [kroneckerDelta_comm t2 t1]
    ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_kroneckerDelta_self, sum_kroneckerDelta_mul_right]
  have hu' : ∑ a : Fin d, u a * u a = 1 := hu
  rw [hu']
  field_simp [hd4, hd6]
  ring

theorem inner_phi5_eq {d : ℕ} {u v : Fin d → ℝ}
    (hu : euclidDot u u = 1) (hv : euclidDot v v = 1) :
    (∑ p : Fin 5 → Fin d, phi5 d u p * phi5 d v p) =
      (euclidDot u v) ^ 5 - (10 / ((d : ℝ) + 6)) * (euclidDot u v) ^ 3 +
        (15 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) * euclidDot u v := by
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  have hd6 : (d : ℝ) + 6 ≠ 0 := by positivity
  have hB3_0 : (∑ p : Fin 5 → Fin d, phi5 d u p * base5_3 v p) = 0 :=
    trace_cancel_head_two (phi5_trace hu)
      (fun tail : Fin 3 → Fin d => v (tail 0) * v (tail 1) * v (tail 2))
  have hB1_0 : (∑ p : Fin 5 → Fin d, phi5 d u p * base5_1 v p) = 0 :=
    trace_cancel_head_two (phi5_trace hu)
      (fun tail : Fin 3 → Fin d => kroneckerDelta (tail 0) (tail 1) * v (tail 2))
  have hlist3_0 := sum_list_perm_zero (phi5_perm u) hB3_0 pairings5
  have hlist1_0 := sum_list_perm_zero (phi5_perm u) hB1_0 doublePairings5
  have hsplit1 : ∀ p : Fin 5 → Fin d,
      phi5 d u p * phi5 d v p =
      phi5 d u p * (∏ r : Fin 5, v (p r)) -
        (1 / ((d : ℝ) + 6)) *
          (phi5 d u p * (pairings5.map (fun σ => base5_3 v (actPerm σ p))).sum) +
        (1 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) *
          (phi5 d u p * (doublePairings5.map (fun σ => base5_1 v (actPerm σ p))).sum) := by
    intro p; unfold phi5; ring
  simp_rw [hsplit1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hlist3_0, hlist1_0, mul_zero, sub_zero, add_zero]
  have hB3_val :
      (∑ p : Fin 5 → Fin d, base5_3 u p * (∏ r : Fin 5, v (p r))) = (euclidDot u v) ^ 3 := by
    have hc := contract_delta_head_two (k := 3) hv
      (fun tail : Fin 3 → Fin d => u (tail 0) * u (tail 1) * u (tail 2))
    refine hc.trans ?_
    refine (Finset.sum_congr rfl fun tail _ => ?_).trans (sum_prod_vec (k := 3) u v)
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have hB1_val :
      (∑ p : Fin 5 → Fin d, base5_1 u p * (∏ r : Fin 5, v (p r))) = euclidDot u v := by
    have hc := contract_delta_head_two (k := 3) hv
      (fun tail : Fin 3 → Fin d => kroneckerDelta (tail 0) (tail 1) * u (tail 2))
    refine hc.trans ?_
    have hc2 := contract_delta_head_two (k := 1) hv (fun tail : Fin 1 → Fin d => u (tail 0))
    have hc2' :
        (∑ tail : Fin 3 → Fin d,
          (kroneckerDelta (tail 0) (tail 1) * u (tail 2)) * (∏ r : Fin 3, v (tail r))) =
        ∑ tail : Fin 1 → Fin d, u (tail 0) * (∏ r : Fin 1, v (tail r)) := by
      simpa using hc2
    refine hc2'.trans ?_
    refine (Finset.sum_congr rfl fun tail _ => ?_).trans ((sum_prod_vec (k := 1) u v).trans (pow_one _))
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
  have hlist3_val := sum_list_perm_const v hB3_val pairings5
  have hlist1_val := sum_list_perm_const v hB1_val doublePairings5
  have hsplit2 : ∀ p : Fin 5 → Fin d,
      phi5 d u p * (∏ r : Fin 5, v (p r)) =
      (∏ r : Fin 5, u (p r)) * (∏ r : Fin 5, v (p r)) -
        (1 / ((d : ℝ) + 6)) *
          ((pairings5.map (fun σ => base5_3 u (actPerm σ p))).sum * (∏ r : Fin 5, v (p r))) +
        (1 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) *
          ((doublePairings5.map (fun σ => base5_1 u (actPerm σ p))).sum * (∏ r : Fin 5, v (p r))) := by
    intro p; unfold phi5; ring
  simp_rw [hsplit2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_prod_vec u v, hlist3_val, hlist1_val]
  simp only [pairings5, doublePairings5, List.length_cons, List.length_nil]
  field_simp [hd4, hd6]
  ring

theorem weighted_sum_P5_nonneg {d : ℕ} {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (u : ι → Fin d → ℝ) (hu : ∀ i ∈ S, euclidDot (u i) (u i) = 1) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j *
      ((euclidDot (u i) (u j)) ^ 5 - (10 / ((d : ℝ) + 6)) * (euclidDot (u i) (u j)) ^ 3 +
        (15 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) * euclidDot (u i) (u j)) := by
  have heq : (∑ i ∈ S, ∑ j ∈ S, w i * w j *
      ((euclidDot (u i) (u j)) ^ 5 - (10 / ((d : ℝ) + 6)) * (euclidDot (u i) (u j)) ^ 3 +
        (15 / (((d : ℝ) + 4) * ((d : ℝ) + 6))) * euclidDot (u i) (u j))) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j *
        ∑ p : Fin 5 → Fin d, phi5 d (u i) p * phi5 d (u j) p := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [inner_phi5_eq (hu i hi) (hu j hj)]
  rw [heq]
  exact weighted_sum_feature_nonneg S w (fun i => phi5 d (u i))

end TruthMines.Core.Analysis

end
