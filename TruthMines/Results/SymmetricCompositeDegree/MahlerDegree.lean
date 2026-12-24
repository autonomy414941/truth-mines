module

public import TruthMines.Results.SymmetricCompositeDegree.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

/-!
# Symmetric Weight Profiles, Iterated Forward Differences, and Mahler Truncation

Connects polynomial representations `P : MvPolynomial (Fin n) (ZMod m)` of symmetric Boolean
functions `f : (Fin n → Bool) → Bool` to their univariate Hamming-weight profile
`weightProfile f : ℕ → Bool`, proving:

* existence of a degree-minimal polynomial over `ℤ/mℤ` attaining `moduloDegree m f` and reduction to
  prime divisors `p ∣ m`;
* permutation reduction `f x = weightProfile f (hammingWeight x)` for symmetric `f`;
* vanishing of `(Δ^k (boolVal r ∘ weightProfile f))(s)` whenever `P.totalDegree < k` and
  `s + k ≤ n`, via an alternating hypercube subcube sum and variable-omission involution;
* Newton–Mahler discrete Taylor expansion `G x = ∑_{i ≤ D} (Δ^i G)(0) * x.choose i` on `{0, …, n}`
  whenever `(Δ^k G)(0) = 0` for all `D < k ≤ n`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SymmetricCompositeDegree

open Finset MvPolynomial

/-! ### Iterated forward differences and Newton–Mahler expansion -/

/-- Iterated forward difference `(Δ^k G)(x)` of a sequence `G : ℕ → R`. -/
def fwdDiff {R : Type*} [CommRing R] : ℕ → (ℕ → R) → ℕ → R
  | 0, G, x => G x
  | k + 1, G, x => fwdDiff k G (x + 1) - fwdDiff k G x

lemma fwdDiff_shift_step {R : Type*} [CommRing R] (k : ℕ) (G : ℕ → R) (x : ℕ) :
    fwdDiff k (fun y => G (y + 1) - G y) x = fwdDiff (k + 1) G x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff]
    rw [ih (x + 1), ih x]
    rfl

lemma newton_mahler_exact {R : Type*} [CommRing R] (x : ℕ) :
    ∀ G : ℕ → R, G x = ∑ i ∈ range (x + 1), fwdDiff i G 0 * (x.choose i : R) := by
  induction x with
  | zero =>
    intro G
    simp [fwdDiff]
  | succ x ih =>
    intro G
    have hsplit : G (x + 1) = G x + (G (x + 1) - G x) := by ring
    have h1 : G x = ∑ i ∈ range (x + 1), fwdDiff i G 0 * (x.choose i : R) := ih G
    have h2 :
        G (x + 1) - G x =
          ∑ i ∈ range (x + 1), fwdDiff (i + 1) G 0 * (x.choose i : R) := by
      rw [ih (fun y => G (y + 1) - G y)]
      refine sum_congr rfl fun i _ => ?_
      rw [fwdDiff_shift_step]
    rw [hsplit, h2, h1]
    rw [sum_range_succ' (fun i => fwdDiff i G 0 * ((x + 1).choose i : R)) (x + 1)]
    have hfirst :
        (∑ i ∈ range (x + 1), fwdDiff i G 0 * (x.choose i : R)) =
          fwdDiff 0 G 0 * 1 + ∑ i ∈ range x, fwdDiff (i + 1) G 0 * (x.choose (i + 1) : R) := by
      rw [sum_range_succ' (fun i => fwdDiff i G 0 * (x.choose i : R)) x]
      simp [add_comm]
    have hsecond :
        (∑ i ∈ range (x + 1), fwdDiff (i + 1) G 0 * (x.choose i : R)) =
          (∑ i ∈ range x, fwdDiff (i + 1) G 0 * (x.choose i : R)) +
            fwdDiff (x + 1) G 0 * (x.choose x : R) :=
      sum_range_succ (fun i => fwdDiff (i + 1) G 0 * (x.choose i : R)) x
    have hrhs :
        (∑ i ∈ range (x + 1), fwdDiff (i + 1) G 0 * ((x + 1).choose (i + 1) : R)) +
            fwdDiff 0 G 0 * ((x + 1).choose 0 : R) =
          fwdDiff 0 G 0 * 1 +
            ((∑ i ∈ range x, fwdDiff (i + 1) G 0 * ((x + 1).choose (i + 1) : R)) +
              fwdDiff (x + 1) G 0 * ((x + 1).choose (x + 1) : R)) := by
      rw [sum_range_succ (fun i => fwdDiff (i + 1) G 0 * ((x + 1).choose (i + 1) : R)) x]
      simp [add_comm]
    rw [hfirst, hsecond, hrhs]
    simp only [Nat.choose_self, Nat.cast_one]
    have hcomb :
        (∑ i ∈ range x, fwdDiff (i + 1) G 0 * (x.choose (i + 1) : R)) +
          (∑ i ∈ range x, fwdDiff (i + 1) G 0 * (x.choose i : R)) =
          ∑ i ∈ range x, fwdDiff (i + 1) G 0 * ((x + 1).choose (i + 1) : R) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [← hcomb]
    ring

/-- Truncated Mahler polynomial evaluation `∑_{i = 0}^D (Δ^i G)(0) * x.choose i`. -/
def mahlerEval {R : Type*} [CommRing R] (G : ℕ → R) (D x : ℕ) : R :=
  ∑ i ∈ range (D + 1), fwdDiff i G 0 * (x.choose i : R)

/-- If `(Δ^k G)(0) = 0` for all `D < k ≤ n`, then `G x = mahlerEval G D x` for every `x ≤ n`. -/
lemma eq_mahlerEval_of_fwdDiff_zero {R : Type*} [CommRing R] {G : ℕ → R} {D n x : ℕ}
    (hx : x ≤ n) (hzero : ∀ k : ℕ, D < k → k ≤ n → fwdDiff k G 0 = 0) :
    G x = mahlerEval G D x := by
  rw [newton_mahler_exact x G]
  dsimp [mahlerEval]
  rcases le_or_gt x D with hxD | hDx
  · refine sum_subset (Finset.range_mono (Nat.succ_le_succ hxD)) ?_
    intro i hiD hix
    rw [mem_range] at hiD hix
    have hgt : x < i := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  · symm
    refine sum_subset (Finset.range_mono (Nat.succ_le_succ (le_of_lt hDx))) ?_
    intro i hix hiD
    rw [mem_range] at hix hiD
    have hgt : D < i := by omega
    have hin : i ≤ n := by omega
    rw [hzero i hgt hin, zero_mul]

/-- Closed alternating binomial formula for `(Δ^k G)(s)`. -/
lemma fwdDiff_eq_alternating_sum {R : Type*} [CommRing R] (k : ℕ) (G : ℕ → R) (s : ℕ) :
    fwdDiff k G s =
      ∑ j ∈ range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + j) := by
  induction k generalizing s with
  | zero =>
    simp [fwdDiff]
  | succ k ih =>
    simp only [fwdDiff]
    rw [ih (s + 1), ih s]
    have h1 :
        (∑ j ∈ range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + 1 + j)) =
          (∑ j ∈ range k, (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + (j + 1))) +
            G (s + (k + 1)) := by
      rw [sum_range_succ]
      have hEq :
          (∑ j ∈ range k, (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + 1 + j)) =
            ∑ j ∈ range k, (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + (j + 1)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [Nat.add_assoc, Nat.add_comm 1 j]
      rw [hEq, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
        Nat.add_assoc, Nat.add_comm 1 k]
    have h2 :
        (∑ j ∈ range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + j)) =
          (-1 : R) ^ k * G s +
            ∑ j ∈ range k, (-1 : R) ^ (k - (j + 1)) * (k.choose (j + 1) : R) * G (s + (j + 1)) := by
      rw [sum_range_succ' (fun j => (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + j)) k]
      simp [add_comm]
    have hrhs :
        (∑ j ∈ range (k + 2), (-1 : R) ^ (k + 1 - j) * ((k + 1).choose j : R) * G (s + j)) =
          (-1 : R) ^ (k + 1) * G s +
            (∑ j ∈ range k,
              (-1 : R) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : R) * G (s + (j + 1))) +
            G (s + (k + 1)) := by
      rw [sum_range_succ'
        (fun j => (-1 : R) ^ (k + 1 - j) * ((k + 1).choose j : R) * G (s + j)) (k + 1)]
      rw [sum_range_succ
        (fun j => (-1 : R) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : R) * G (s + (j + 1))) k]
      simp [add_comm, add_left_comm]
    rw [h1, h2, hrhs]
    have hmid :
        (∑ j ∈ range k, (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + (j + 1))) -
          (∑ j ∈ range k, (-1 : R) ^ (k - (j + 1)) * (k.choose (j + 1) : R) * G (s + (j + 1))) =
          ∑ j ∈ range k,
            (-1 : R) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : R) * G (s + (j + 1)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have hpow : (-1 : R) ^ (k - j) = -((-1 : R) ^ (k - (j + 1))) := by
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have hsub2 : k + 1 - (j + 1) = k - j := by omega
      rw [hsub2, hpow, Nat.choose_succ_succ, Nat.cast_add]
      ring
    have h0 : -((-1 : R) ^ k * G s) = (-1 : R) ^ (k + 1) * G s := by
      rw [pow_succ]
      ring
    calc
      ((∑ j ∈ range k, (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + (j + 1))) +
          G (s + (k + 1))) -
        ((-1 : R) ^ k * G s +
          ∑ j ∈ range k, (-1 : R) ^ (k - (j + 1)) * (k.choose (j + 1) : R) * G (s + (j + 1)))
        = -((-1 : R) ^ k * G s) +
            ((∑ j ∈ range k, (-1 : R) ^ (k - j) * (k.choose j : R) * G (s + (j + 1))) -
              ∑ j ∈ range k,
                (-1 : R) ^ (k - (j + 1)) * (k.choose (j + 1) : R) * G (s + (j + 1))) +
            G (s + (k + 1)) := by ring
      _ = (-1 : R) ^ (k + 1) * G s +
            (∑ j ∈ range k,
              (-1 : R) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : R) * G (s + (j + 1))) +
            G (s + (k + 1)) := by rw [h0, hmid]

/-! ### Symmetric Boolean weight profile -/

/-- Hamming weight (number of `true` coordinates) of `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (univ.filter fun i : Fin n => x i = true).card

lemma hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using card_filter_le (univ : Finset (Fin n)) (fun i => x i = true)

/-- Canonical Boolean vector in `{0, 1}ⁿ` whose first `min k n` coordinates are `true`. -/
def canonicalVec (n k : ℕ) : Fin n → Bool :=
  fun i => decide (i.1 < k)

/-- Univariate Hamming-weight profile `F : ℕ → Bool` of a Boolean function `f : {0, 1}ⁿ → {0, 1}`. -/
def weightProfile {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : Bool :=
  f (canonicalVec n k)

/-- Every symmetric Boolean function `f : {0, 1}ⁿ → {0, 1}` depends only on `hammingWeight x`. -/
lemma apply_eq_weightProfile {n : ℕ} {f : (Fin n → Bool) → Bool} (hsym : IsSymmetricBoolean f)
    (x : Fin n → Bool) :
    f x = weightProfile f (hammingWeight x) := by
  classical
  let k := hammingWeight x
  have hk : k ≤ n := hammingWeight_le x
  let S : Finset (Fin n) := univ.filter fun i : Fin n => x i = true
  let T : Finset (Fin n) := univ.filter fun i : Fin n => canonicalVec n k i = true
  have hScard : S.card = k := rfl
  have hTcard : T.card = k := by
    have hbij : T = Finset.map ⟨fun j : Fin k => ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩,
        fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩ univ := by
      ext i
      simp only [T, canonicalVec, mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_map]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.2
    rw [hbij, card_map, card_fin]
  have hcard_true : Fintype.card {i : Fin n // i ∈ T} = Fintype.card {i : Fin n // i ∈ S} := by
    simp [hTcard, hScard]
  have hcard_false :
      Fintype.card {i : Fin n // i ∉ T} = Fintype.card {i : Fin n // i ∉ S} := by
    have h1 : Fintype.card {i : Fin n // i ∉ T} = n - T.card := by simp
    have h2 : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by simp
    rw [h1, h2, hTcard, hScard]
  let eTrue : {i : Fin n // i ∈ T} ≃ {i : Fin n // i ∈ S} := Fintype.equivOfCardEq hcard_true
  let eFalse : {i : Fin n // i ∉ T} ≃ {i : Fin n // i ∉ S} := Fintype.equivOfCardEq hcard_false
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl (T : Set (Fin n))).symm.trans
      ((Equiv.sumCongr eTrue eFalse).trans (Equiv.Set.sumCompl (S : Set (Fin n))))
  have hxσ : x ∘ σ = canonicalVec n k := by
    funext i
    by_cases hi : i ∈ T
    · have hiSet : i ∈ (T : Set (Fin n)) := Finset.mem_coe.mpr hi
      have hσi : σ i ∈ S := by
        dsimp [σ]
        rw [Equiv.Set.sumCompl_symm_apply_of_mem hiSet]
        exact (eTrue ⟨i, hiSet⟩).2
      have hxi : x (σ i) = true := (mem_filter.mp hσi).2
      have hci : canonicalVec n k i = true := (mem_filter.mp hi).2
      simp [Function.comp, hxi, hci]
    · have hiSet : i ∉ (T : Set (Fin n)) := fun h => hi (Finset.mem_coe.mp h)
      have hσi : σ i ∉ S := by
        dsimp [σ]
        rw [Equiv.Set.sumCompl_symm_apply_of_notMem hiSet]
        exact (eFalse ⟨i, hiSet⟩).2
      have hxi : x (σ i) = false := by
        cases hval : x (σ i) with
        | false => rfl
        | true => exact False.elim (hσi (mem_filter.mpr ⟨mem_univ _, hval⟩))
      have hci : canonicalVec n k i = false := by
        cases hval : canonicalVec n k i with
        | false => rfl
        | true => exact False.elim (hi (mem_filter.mpr ⟨mem_univ _, hval⟩))
      simp [Function.comp, hxi, hci]
  dsimp [weightProfile]
  rw [← hxσ]
  exact (hsym σ x).symm

/-- Non-constancy of a symmetric Boolean function `f` transfers to `weightProfile f` on `{0, …, n}`. -/
lemma exists_weightProfile_ne {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hsym : IsSymmetricBoolean f) (hnc : IsNonConstantBoolean f) :
    1 ≤ n ∧ ∃ a ≤ n, ∃ b ≤ n, weightProfile f a ≠ weightProfile f b := by
  rcases hnc with ⟨x, y, hxy⟩
  rw [apply_eq_weightProfile hsym x, apply_eq_weightProfile hsym y] at hxy
  have ha : hammingWeight x ≤ n := hammingWeight_le x
  have hb : hammingWeight y ≤ n := hammingWeight_le y
  have hn : 1 ≤ n := by
    by_contra! hn0
    have hw : hammingWeight x = hammingWeight y := by omega
    exact hxy (congrArg (weightProfile f) hw)
  exact ⟨hn, hammingWeight x, ha, hammingWeight y, hb, hxy⟩

/-! ### Existence of `moduloDegree`-attaining polynomials and prime reduction -/

/-- Every Boolean function `f : {0, 1}ⁿ → {0, 1}` is represented over `ℤ/mℤ` by a polynomial whose
total degree equals `moduloDegree m f`. -/
lemma exists_representing_moduloDegree (m : ℕ) {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ P : MvPolynomial (Fin n) (ZMod m),
      RepresentsBoolean m f P ∧ P.totalDegree = moduloDegree m f := by
  classical
  let ind (z : Fin n → Bool) : MvPolynomial (Fin n) (ZMod m) :=
    ∏ i : Fin n, if z i then X i else (1 - X i)
  let Plag : MvPolynomial (Fin n) (ZMod m) :=
    ∑ z : Fin n → Bool, C (boolVal m (f z)) * ind z
  have hind_eval : ∀ (z x : Fin n → Bool),
      eval (boolPoint m x) (ind z) = if x = z then 1 else 0 := by
    intro z x
    simp only [ind, map_prod]
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      refine prod_eq_one fun i _ => ?_
      cases hxi : x i <;> simp [boolPoint, hxi]
    · simp only [hxz, ↓reduceIte]
      have hdiff : ∃ i : Fin n, x i ≠ z i := by
        by_contra! hall
        exact hxz (funext hall)
      rcases hdiff with ⟨i₀, hi₀⟩
      refine prod_eq_zero (mem_univ i₀) ?_
      cases hxi : x i₀ <;> cases hzi : z i₀
      · exact False.elim (hi₀ (hxi.trans hzi.symm))
      · simp [boolPoint, hxi]
      · simp [boolPoint, hxi]
      · exact False.elim (hi₀ (hxi.trans hzi.symm))
  have hPlag : RepresentsBoolean m f Plag := by
    intro x
    simp only [Plag, map_sum, map_mul, eval_C, hind_eval]
    simp
  have hne :
      {d : ℕ |
        ∃ P : MvPolynomial (Fin n) (ZMod m),
          RepresentsBoolean m f P ∧ P.totalDegree = d}.Nonempty :=
    ⟨Plag.totalDegree, Plag, hPlag, rfl⟩
  exact Nat.sInf_mem hne

/-- Reducing a representing polynomial modulo a divisor `r ∣ m` preserves Boolean representation
and does not increase total degree. -/
lemma exists_divisor_representing_le {m r n : ℕ} (hrm : r ∣ m) {f : (Fin n → Bool) → Bool}
    {P : MvPolynomial (Fin n) (ZMod m)} (hP : RepresentsBoolean m f P) :
    ∃ Q : MvPolynomial (Fin n) (ZMod r),
      RepresentsBoolean r f Q ∧ Q.totalDegree ≤ P.totalDegree := by
  let φ : ZMod m →+* ZMod r := ZMod.castHom hrm (ZMod r)
  have hdeg : (MvPolynomial.map φ P).totalDegree ≤ P.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset φ P)
  refine ⟨MvPolynomial.map φ P, ?_, hdeg⟩
  intro x
  have hpt : ∀ i : Fin n, φ (boolPoint m x i) = boolPoint r x i := by
    intro i
    dsimp [boolPoint]
    split_ifs <;> simp
  have hval : φ (boolVal m (f x)) = boolVal r (f x) := by
    dsimp [boolVal]
    split_ifs <;> simp
  rw [← hval, ← hP x, MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  rw [sum_subset (MvPolynomial.support_map_subset φ P)]
  · rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_map, map_mul, map_prod]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow, hpt i]
  · intro e _ hnot
    have hc : (MvPolynomial.map φ P).coeff e = 0 := MvPolynomial.notMem_support_iff.mp hnot
    rw [hc, zero_mul]

/-! ### Vanishing of higher forward differences from low-degree representation -/

/-- If `P : MvPolynomial (Fin n) (ZMod r)` represents a symmetric Boolean function `f`, then for
every `k > P.totalDegree` and `s` with `s + k ≤ n`, `(Δ^k (boolVal r ∘ weightProfile f))(s) = 0`. -/
lemma fwdDiff_weightProfile_eq_zero {r n : ℕ} {f : (Fin n → Bool) → Bool}
    (hsym : IsSymmetricBoolean f) {P : MvPolynomial (Fin n) (ZMod r)}
    (hP : RepresentsBoolean r f P) {k s : ℕ} (hk : P.totalDegree < k) (hsk : s + k ≤ n) :
    fwdDiff k (fun u => boolVal r (weightProfile f u)) s = 0 := by
  classical
  let T : Finset (Fin n) := univ.filter fun i : Fin n => i.1 < s
  let S : Finset (Fin n) := univ.filter fun i : Fin n => s ≤ i.1 ∧ i.1 < s + k
  have hTcard : T.card = s := by
    have hs : s ≤ n := by omega
    have hbij : T = Finset.map ⟨fun j : Fin s => ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩,
        fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩ univ := by
      ext i
      simp only [T, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.2
    rw [hbij, card_map, card_fin]
  have hScard : S.card = k := by
    let embFn : Fin k → Fin n := fun j => ⟨s + j.1, by omega⟩
    have hemb : Function.Injective embFn := by
      intro a b hab
      have h : s + a.1 = s + b.1 := by simpa [embFn] using congrArg Fin.val hab
      exact Fin.ext (by omega)
    have hbij : S = Finset.map ⟨embFn, hemb⟩ univ := by
      ext i
      simp only [S, embFn, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨i.1 - s, by omega⟩, ?_⟩
        ext
        dsimp
        omega
      · rintro ⟨j, rfl⟩
        exact ⟨Nat.le_add_right s j.1, Nat.add_lt_add_left j.2 s⟩
    rw [hbij, card_map, card_fin]
  have hdisjTS : Disjoint T S := by
    rw [disjoint_left]
    intro i hiT hiS
    have h1 := (mem_filter.mp hiT).2
    have h2 := (mem_filter.mp hiS).2.1
    omega
  let vecOf (y : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ T ∪ y)
  have hweight_vecOf : ∀ {y : Finset (Fin n)}, y ⊆ S → hammingWeight (vecOf y) = s + y.card := by
    intro y hyS
    have hfilt : (univ.filter fun i : Fin n => vecOf y i = true) = T ∪ y := by
      ext i
      simp [vecOf]
    dsimp [hammingWeight]
    rw [hfilt, card_union_of_disjoint (hdisjTS.mono_right hyS), hTcard]
  let G : ℕ → ZMod r := fun u => boolVal r (weightProfile f u)
  have hcube_eq_fwd :
      (∑ y ∈ S.powerset, (-1 : ZMod r) ^ (k - y.card) * boolVal r (f (vecOf y))) =
        fwdDiff k G s := by
    have hval :
        (∑ y ∈ S.powerset, (-1 : ZMod r) ^ (k - y.card) * boolVal r (f (vecOf y))) =
          ∑ y ∈ S.powerset, (-1 : ZMod r) ^ (k - y.card) * G (s + y.card) := by
      refine sum_congr rfl fun y hy => ?_
      rw [apply_eq_weightProfile hsym (vecOf y), hweight_vecOf (mem_powerset.mp hy)]
    have hpw :
        (↑(range (S.card + 1)) : Set ℕ).PairwiseDisjoint (fun j => powersetCard j S) := by
      intro i _ j _ hij
      exact disjoint_left.mpr fun y hyi hyj =>
        hij ((mem_powersetCard.mp hyi).2.symm.trans (mem_powersetCard.mp hyj).2)
    rw [hval, powerset_card_biUnion, sum_biUnion hpw, fwdDiff_eq_alternating_sum, hScard]
    refine sum_congr rfl fun j _ => ?_
    have hinner :
        (∑ y ∈ powersetCard j S, (-1 : ZMod r) ^ (k - y.card) * G (s + y.card)) =
          ∑ _y ∈ powersetCard j S, ((-1 : ZMod r) ^ (k - j) * G (s + j)) := by
      refine sum_congr rfl fun y hy => ?_
      rw [(mem_powersetCard.mp hy).2]
    rw [hinner, sum_const, card_powersetCard, hScard, nsmul_eq_mul]
    ring
  rw [← hcube_eq_fwd]
  have heval_expand :
      (∑ y ∈ S.powerset, (-1 : ZMod r) ^ (k - y.card) * boolVal r (f (vecOf y))) =
        ∑ e ∈ P.support, P.coeff e *
          ∑ y ∈ S.powerset, (-1 : ZMod r) ^ (k - y.card) *
            ∏ i : Fin n, (boolPoint r (vecOf y) i) ^ (e i) := by
    calc
      (∑ y ∈ S.powerset, (-1 : ZMod r) ^ (k - y.card) * boolVal r (f (vecOf y)))
        = ∑ y ∈ S.powerset, (-1 : ZMod r) ^ (k - y.card) *
            (∑ e ∈ P.support, P.coeff e * ∏ i : Fin n, (boolPoint r (vecOf y) i) ^ (e i)) := by
          refine sum_congr rfl fun y _ => ?_
          rw [← hP (vecOf y), MvPolynomial.eval_eq']
      _ = ∑ y ∈ S.powerset, ∑ e ∈ P.support,
            P.coeff e * ((-1 : ZMod r) ^ (k - y.card) *
              ∏ i : Fin n, (boolPoint r (vecOf y) i) ^ (e i)) := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun e _ => ?_
          ring
      _ = ∑ e ∈ P.support, ∑ y ∈ S.powerset,
            P.coeff e * ((-1 : ZMod r) ^ (k - y.card) *
              ∏ i : Fin n, (boolPoint r (vecOf y) i) ^ (e i)) := sum_comm
      _ = ∑ e ∈ P.support, P.coeff e *
            ∑ y ∈ S.powerset, (-1 : ZMod r) ^ (k - y.card) *
              ∏ i : Fin n, (boolPoint r (vecOf y) i) ^ (e i) := by
          refine sum_congr rfl fun e _ => ?_
          rw [← mul_sum]
  rw [heval_expand]
  refine sum_eq_zero fun e he => ?_
  suffices hzero :
      (∑ y ∈ S.powerset, (-1 : ZMod r) ^ (k - y.card) *
        ∏ i : Fin n, (boolPoint r (vecOf y) i) ^ (e i)) = 0 by
    rw [hzero, mul_zero]
  have hcard_supp : e.support.card < S.card := by
    have h1 : e.support.card ≤ e.sum (fun _ a => a) := by
      rw [Finsupp.sum]
      calc
        e.support.card = ∑ _i ∈ e.support, 1 := by simp
        _ ≤ ∑ i ∈ e.support, e i := by
          refine sum_le_sum fun i hi => ?_
          have hne : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
          omega
    have h2 : e.sum (fun _ a => a) ≤ P.totalDegree := MvPolynomial.le_totalDegree he
    omega
  have hex_omit : ∃ i₀ ∈ S, e i₀ = 0 := by
    by_contra! hall
    have hsub : S ⊆ e.support := fun i hi => Finsupp.mem_support_iff.mpr (hall i hi)
    exact Nat.not_le_of_gt hcard_supp (card_le_card hsub)
  rcases hex_omit with ⟨i₀, hi₀S, hei₀⟩
  let A : Finset (Fin n) := S.erase i₀
  have hi₀A : i₀ ∉ A := notMem_erase i₀ S
  have hAcard : A.card + 1 = k := by
    rw [card_erase_add_one hi₀S, hScard]
  have hSpow : S.powerset = A.powerset ∪ A.powerset.image (insert i₀) := by
    conv_lhs => rw [← insert_erase hi₀S]
    exact powerset_insert A i₀
  have hdisjPow : Disjoint A.powerset (A.powerset.image (insert i₀)) := by
    rw [disjoint_left]
    intro y hyA hyImg
    rcases mem_image.mp hyImg with ⟨z, _, rfl⟩
    exact hi₀A ((mem_powerset.mp hyA) (mem_insert_self i₀ z))
  have hinj : ∀ y₁ ∈ A.powerset, ∀ y₂ ∈ A.powerset, insert i₀ y₁ = insert i₀ y₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h1 : i₀ ∉ y₁ := fun h => hi₀A ((mem_powerset.mp hy₁) h)
    have h2 : i₀ ∉ y₂ := fun h => hi₀A ((mem_powerset.mp hy₂) h)
    simpa [erase_insert h1, erase_insert h2] using congrArg (fun u => erase u i₀) hEq
  rw [hSpow, sum_union hdisjPow, sum_image hinj, ← sum_add_distrib]
  refine sum_eq_zero fun y hyA => ?_
  have hi₀y : i₀ ∉ y := fun h => hi₀A ((mem_powerset.mp hyA) h)
  have hyk : y.card + 1 ≤ k := by
    have hle : y.card ≤ A.card := card_le_card (mem_powerset.mp hyA)
    omega
  have hprod_eq :
      (∏ i : Fin n, (boolPoint r (vecOf (insert i₀ y)) i) ^ (e i)) =
        ∏ i : Fin n, (boolPoint r (vecOf y) i) ^ (e i) := by
    refine prod_congr rfl fun i _ => ?_
    by_cases hii₀ : i = i₀
    · subst hii₀
      simp [hei₀]
    · have hvec : vecOf (insert i₀ y) i = vecOf y i := by
        simp [vecOf, hii₀]
      dsimp only [boolPoint]
      rw [hvec]
  rw [hprod_eq, card_insert_of_notMem hi₀y]
  have hsub : k - y.card = (k - (y.card + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

end TruthMines.Results.SymmetricCompositeDegree
