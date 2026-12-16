import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieve

/-!
# Chebyshev Polynomial Tube Algebra and Symmetric Coordinate-Polynomial Profiles

Provides the certified real-analytic Chebyshev polynomial algebra on `[0, α]` (`chebT`, exact
product `chebMulZ`, exact antiderivative, 2D triangle Fubini identity, 3-term algebraic
convolution, and Young `L¹ × L^∞ → L^∞` tube propagation) together with `IsCoordPolynomial` and
`IsPermSymmetric` closure for symmetric Chebyshev sieve profiles used in `DyadicIntervalEnclosure`
and `UnconditionalPrimeGap242`.
-/

set_option autoImplicit false

open scoped BigOperators Interval
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Chebyshev Polynomials `T_k(z)` on `ℝ` and `[-1, 1]` Bounds -/

/-- Chebyshev polynomial of the first kind `T_k(z)` defined by the standard 3-term recurrence. -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => z
  | k + 2, z => 2 * z * chebT (k + 1) z - chebT k z

@[simp] lemma chebT_zero (z : ℝ) : chebT 0 z = 1 := rfl
@[simp] lemma chebT_one_idx (z : ℝ) : chebT 1 z = z := rfl
lemma chebT_add_two (k : ℕ) (z : ℝ) :
    chebT (k + 2) z = 2 * z * chebT (k + 1) z - chebT k z := rfl

lemma continuous_chebT : ∀ k : ℕ, Continuous (chebT k)
  | 0 => continuous_const
  | 1 => continuous_id
  | k + 2 => ((continuous_const.mul continuous_id).mul (continuous_chebT (k + 1))).sub
      (continuous_chebT k)

/-- Shifted Chebyshev polynomial of the second kind (`V_0 = 0, V_1 = 1`) for the Pell identity. -/
def chebV : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, z => 2 * z * chebV (k + 1) z - chebV k z

private lemma cheb_pell_invariant (k : ℕ) (z : ℝ) :
    chebT k z ^ 2 + (1 - z ^ 2) * chebV k z ^ 2 = 1 ∧
      chebT (k + 1) z ^ 2 + (1 - z ^ 2) * chebV (k + 1) z ^ 2 = 1 ∧
      chebT k z * chebT (k + 1) z + (1 - z ^ 2) * (chebV k z * chebV (k + 1) z) = z := by
  induction k with
  | zero =>
    simp only [chebT, chebV]
    refine ⟨by ring, by ring, by ring⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1, hcross⟩
    refine ⟨h1, ?_, ?_⟩
    · show (2 * z * chebT (k + 1) z - chebT k z) ^ 2 +
        (1 - z ^ 2) * (2 * z * chebV (k + 1) z - chebV k z) ^ 2 = 1
      linear_combination 4 * z ^ 2 * h1 - 4 * z * hcross + h0
    · show chebT (k + 1) z * (2 * z * chebT (k + 1) z - chebT k z) +
        (1 - z ^ 2) * (chebV (k + 1) z * (2 * z * chebV (k + 1) z - chebV k z)) = z
      linear_combination 2 * z * h1 - hcross

lemma abs_chebT_le_one {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) (k : ℕ) :
    |chebT k z| ≤ 1 := by
  have hpell : chebT k z ^ 2 + (1 - z ^ 2) * chebV k z ^ 2 = 1 :=
    (cheb_pell_invariant k z).1
  have hz_sq : 0 ≤ 1 - z ^ 2 := by nlinarith
  have hv_sq : 0 ≤ (1 - z ^ 2) * chebV k z ^ 2 := mul_nonneg hz_sq (sq_nonneg _)
  have hsq : chebT k z ^ 2 ≤ 1 := by linarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma chebT_at_one_pair (k : ℕ) : chebT k 1 = 1 ∧ chebT (k + 1) 1 = 1 := by
  induction k with
  | zero => simp [chebT]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [chebT_add_two, ih.1, ih.2]; ring

lemma chebT_at_one (k : ℕ) : chebT k 1 = 1 := (chebT_at_one_pair k).1

private lemma chebT_at_neg_one_pair (k : ℕ) :
    chebT k (-1) = (-1 : ℝ) ^ k ∧ chebT (k + 1) (-1) = (-1 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => simp [chebT]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [chebT_add_two, ih.1, ih.2, pow_succ, pow_succ]
    ring

lemma chebT_at_neg_one (k : ℕ) : chebT k (-1) = (-1 : ℝ) ^ k :=
  (chebT_at_neg_one_pair k).1

lemma z_mul_chebT_succ (n : ℕ) (z : ℝ) :
    2 * z * chebT (n + 1) z = chebT (n + 2) z + chebT n z := by
  rw [chebT_add_two]; ring

/-- Absolute difference `|m - n|` on `ℕ`. -/
def natDist (m n : ℕ) : ℕ := (m - n) + (n - m)

/-- Exact Chebyshev product identity `2 * T_m(z) * T_n(z) = T_{m+n}(z) + T_{|m-n|}(z)` for all `z : ℝ`. -/
theorem two_mul_chebT_mul (m : ℕ) :
    ∀ n : ℕ, ∀ z : ℝ, 2 * (chebT m z * chebT n z) = chebT (m + n) z + chebT (natDist m n) z := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n z
    rcases m with _ | _ | m
    · have hd : natDist 0 n = n := by simp [natDist]
      rw [hd, zero_add, chebT_zero]
      ring
    · rcases n with _ | n
      · have hd : natDist 1 0 = 1 := rfl
        rw [hd, add_zero, chebT_zero, chebT_one_idx]
        ring
      · have hd : natDist 1 (n + 1) = n := by unfold natDist; omega
        have ha : 1 + (n + 1) = n + 2 := by omega
        rw [hd, ha, chebT_one_idx, ← z_mul_chebT_succ]
        ring
    · have ih1 := ih (m + 1) (by omega) n z
      have ih0 := ih m (by omega) n z
      rw [chebT_add_two]
      have hexp : 2 * ((2 * z * chebT (m + 1) z - chebT m z) * chebT n z) =
          2 * z * (2 * (chebT (m + 1) z * chebT n z)) - 2 * (chebT m z * chebT n z) := by ring
      rw [hexp, ih1, ih0]
      have hsum_step : 2 * z * chebT (m + 1 + n) z =
          chebT (m + 2 + n) z + chebT (m + n) z := by
        have h1 : m + 1 + n = (m + n) + 1 := by omega
        have h2 : m + 2 + n = (m + n) + 2 := by omega
        rw [h1, h2, z_mul_chebT_succ]
      have hsplit : 2 * z * (chebT (m + 1 + n) z + chebT (natDist (m + 1) n) z) =
          2 * z * chebT (m + 1 + n) z + 2 * z * chebT (natDist (m + 1) n) z := by ring
      rw [hsplit, hsum_step]
      rcases lt_trichotomy (m + 1) n with hlt | rfl | hgt
      · have d1 : natDist (m + 1) n = (n - m - 2) + 1 := by unfold natDist; omega
        have d0 : natDist m n = (n - m - 2) + 2 := by unfold natDist; omega
        have d2 : natDist (m + 2) n = n - m - 2 := by unfold natDist; omega
        rw [d1, d0, d2, z_mul_chebT_succ]; ring
      · have d1 : natDist (m + 1) (m + 1) = 0 := by unfold natDist; omega
        have d0 : natDist m (m + 1) = 1 := by unfold natDist; omega
        have d2 : natDist (m + 2) (m + 1) = 1 := by unfold natDist; omega
        rw [d1, d0, d2, chebT_zero, chebT_one_idx]; ring
      · have d1 : natDist (m + 1) n = (m - n) + 1 := by unfold natDist; omega
        have d0 : natDist m n = m - n := by unfold natDist; omega
        have d2 : natDist (m + 2) n = (m - n) + 2 := by unfold natDist; omega
        rw [d1, d0, d2, z_mul_chebT_succ]; ring

lemma chebT_mul (m n : ℕ) (z : ℝ) :
    chebT m z * chebT n z = (chebT (m + n) z + chebT (natDist m n) z) / 2 := by
  have h := two_mul_chebT_mul m n z
  linarith

/-! ## Section 2: `IsCoordPolynomial` and `IsPermSymmetric` Closure for Chebyshev Profiles -/

lemma IsCoordPolynomial.const {n : ℕ} (c : ℝ) :
    IsCoordPolynomial n (fun _ => c) :=
  ⟨MvPolynomial.C c, fun _ => by simp⟩

lemma IsCoordPolynomial.coord {n : ℕ} (i : Fin n) :
    IsCoordPolynomial n (fun t => t i) :=
  ⟨MvPolynomial.X i, fun _ => by simp⟩

lemma IsCoordPolynomial.sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℝ) → ℝ}
    (hF : ∀ i ∈ s, IsCoordPolynomial n (F i)) :
    IsCoordPolynomial n (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCoordPolynomial.const 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

lemma IsCoordPolynomial.prod {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℝ) → ℝ}
    (hF : ∀ i ∈ s, IsCoordPolynomial n (F i)) :
    IsCoordPolynomial n (fun t => ∏ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCoordPolynomial.const 1
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

private lemma isCoordPolynomial_chebT_pair {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) (k : ℕ) :
    IsCoordPolynomial n (fun t => chebT k (G t)) ∧
      IsCoordPolynomial n (fun t => chebT (k + 1) (G t)) := by
  induction k with
  | zero =>
    exact ⟨IsCoordPolynomial.const 1, hG⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp_rw [chebT_add_two]
    exact (((IsCoordPolynomial.const 2).mul hG).mul ih.2).sub ih.1

lemma IsCoordPolynomial.chebT_comp {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) (k : ℕ) :
    IsCoordPolynomial n (fun t => chebT k (G t)) :=
  (isCoordPolynomial_chebT_pair hG k).1

/-- Tail-indexed Chebyshev linear combination `∑_{i} c_i T_{k + i}(z)`. -/
def evalChebAux : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | k, c :: cs, z => (c : ℝ) * chebT k z + evalChebAux (k + 1) cs z

/-- Integer Chebyshev series evaluation `∑_{k=0}^{L-1} c_k T_k(z)`. -/
def evalChebZ (cs : List ℤ) (z : ℝ) : ℝ :=
  evalChebAux 0 cs z

/-- Dyadic Chebyshev polynomial on `[0, γ]` mapped via `z = 2 * (x / γ) - 1`:
`2^{-S} * ∑_k c_k T_k(2 x / γ - 1)`. -/
noncomputable def evalChebScaled (S : ℕ) (γ : ℝ) (cs : List ℤ) (x : ℝ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ S) * evalChebZ cs (2 * (x / γ) - 1)

lemma continuous_evalChebAux : ∀ (k : ℕ) (cs : List ℤ), Continuous (evalChebAux k cs)
  | _, [] => continuous_const
  | k, _ :: cs => (continuous_const.mul (continuous_chebT k)).add (continuous_evalChebAux (k + 1) cs)

lemma continuous_evalChebZ (cs : List ℤ) : Continuous (evalChebZ cs) :=
  continuous_evalChebAux 0 cs

lemma continuous_evalChebScaled (S : ℕ) (γ : ℝ) (cs : List ℤ) :
    Continuous (evalChebScaled S γ cs) :=
  continuous_const.mul ((continuous_evalChebZ cs).comp
    ((continuous_const.mul (continuous_id.div_const γ)).sub continuous_const))

private lemma isCoordPolynomial_evalChebAux {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) :
    ∀ (k : ℕ) (cs : List ℤ), IsCoordPolynomial n (fun t => evalChebAux k cs (G t))
  | _, [] => IsCoordPolynomial.const 0
  | k, c :: cs =>
      ((IsCoordPolynomial.const (c : ℝ)).mul (hG.chebT_comp k)).add
        (isCoordPolynomial_evalChebAux hG (k + 1) cs)

lemma IsCoordPolynomial.evalChebScaled_comp {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) (S : ℕ) (γ : ℝ) (cs : List ℤ) :
    IsCoordPolynomial n (fun t => evalChebScaled S γ cs (G t)) := by
  unfold evalChebScaled evalChebZ
  have hlin : IsCoordPolynomial n (fun t => 2 * (G t / γ) - 1) := by
    simp_rw [div_eq_mul_inv]
    exact ((IsCoordPolynomial.const 2).mul (hG.mul (IsCoordPolynomial.const γ⁻¹))).sub
      (IsCoordPolynomial.const 1)
  exact (IsCoordPolynomial.const ((2 : ℝ)⁻¹ ^ S)).mul
    (isCoordPolynomial_evalChebAux hlin 0 cs)

/-- Coordinate-symmetric tagged Chebyshev profile on `ℝ^n`:
`(∏_l g(t_l)) * (H_0(∑_l t_l) + (1 / n) ∑_{a < T_extra} H_{a+1}(∑_l t_l) * (∑_l φ_a(t_l)))`. -/
noncomputable def symChebProfile (n T_extra S : ℕ) (α γ : ℝ)
    (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) (t : Fin n → ℝ) : ℝ :=
  (∏ l : Fin n, evalChebScaled S α cg (t l)) *
    (evalChebScaled S γ cH0 (∑ l : Fin n, t l) +
      ((n : ℝ)⁻¹) * ∑ a : Fin T_extra,
        evalChebScaled S γ (cH a) (∑ l : Fin n, t l) *
          (∑ l : Fin n, evalChebScaled S α (cphis a) (t l)))

theorem isCoordPolynomial_symChebProfile (n T_extra S : ℕ) (α γ : ℝ)
    (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) :
    IsCoordPolynomial n (symChebProfile n T_extra S α γ cg cphis cH0 cH) := by
  have hsum : IsCoordPolynomial n (fun t : Fin n → ℝ => ∑ l : Fin n, t l) :=
    IsCoordPolynomial.sum Finset.univ (fun l _ => IsCoordPolynomial.coord l)
  have hprod : IsCoordPolynomial n (fun t : Fin n → ℝ =>
      ∏ l : Fin n, evalChebScaled S α cg (t l)) :=
    IsCoordPolynomial.prod Finset.univ
      (fun l _ => (IsCoordPolynomial.coord l).evalChebScaled_comp S α cg)
  have hH0 : IsCoordPolynomial n (fun t => evalChebScaled S γ cH0 (∑ l : Fin n, t l)) :=
    hsum.evalChebScaled_comp S γ cH0
  have hextra : IsCoordPolynomial n (fun t =>
      ∑ a : Fin T_extra,
        evalChebScaled S γ (cH a) (∑ l : Fin n, t l) *
          (∑ l : Fin n, evalChebScaled S α (cphis a) (t l))) :=
    IsCoordPolynomial.sum Finset.univ (fun a _ =>
      (hsum.evalChebScaled_comp S γ (cH a)).mul
        (IsCoordPolynomial.sum Finset.univ
          (fun l _ => (IsCoordPolynomial.coord l).evalChebScaled_comp S α (cphis a))))
  exact hprod.mul (hH0.add ((IsCoordPolynomial.const (n : ℝ)⁻¹).mul hextra))

theorem isPermSymmetric_symChebProfile (n T_extra S : ℕ) (α γ : ℝ)
    (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) :
    IsPermSymmetric n (symChebProfile n T_extra S α γ cg cphis cH0 cH) := by
  intro σ x
  unfold symChebProfile
  have hsum : (∑ l : Fin n, (x ∘ σ) l) = ∑ l : Fin n, x l := Equiv.sum_comp σ x
  have hprod : (∏ l : Fin n, evalChebScaled S α cg ((x ∘ σ) l)) =
      ∏ l : Fin n, evalChebScaled S α cg (x l) :=
    Equiv.prod_comp σ (fun l => evalChebScaled S α cg (x l))
  have hphi : ∀ a : Fin T_extra,
      (∑ l : Fin n, evalChebScaled S α (cphis a) ((x ∘ σ) l)) =
        ∑ l : Fin n, evalChebScaled S α (cphis a) (x l) :=
    fun a => Equiv.sum_comp σ (fun l => evalChebScaled S α (cphis a) (x l))
  simp_rw [hsum, hprod, hphi]

/-! ## Section 3: Exact Integer Chebyshev Vector Operations and `L^∞` Residual Bounds -/

@[simp] lemma evalChebAux_nil (k : ℕ) (z : ℝ) : evalChebAux k [] z = 0 := rfl
@[simp] lemma evalChebAux_cons (k : ℕ) (c : ℤ) (cs : List ℤ) (z : ℝ) :
    evalChebAux k (c :: cs) z = (c : ℝ) * chebT k z + evalChebAux (k + 1) cs z := rfl

/-- Pointwise addition of integer Chebyshev coefficient lists. -/
def chebAddZ : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: chebAddZ as bs

/-- Scalar multiplication of an integer Chebyshev coefficient list. -/
def chebScaleZ (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (c * a) :: chebScaleZ c as

/-- Pointwise subtraction of integer Chebyshev coefficient lists. -/
def chebSubZ (as bs : List ℤ) : List ℤ :=
  chebAddZ as (chebScaleZ (-1) bs)

private lemma evalChebAux_chebAddZ :
    ∀ (as bs : List ℤ) (k : ℕ) (z : ℝ),
      evalChebAux k (chebAddZ as bs) z = evalChebAux k as z + evalChebAux k bs z
  | [], bs, k, z => by simp [chebAddZ]
  | a :: as, [], k, z => by simp [chebAddZ]
  | a :: as, b :: bs, k, z => by
      simp only [chebAddZ, evalChebAux_cons, Int.cast_add,
        evalChebAux_chebAddZ as bs (k + 1) z]
      ring

lemma evalChebZ_chebAddZ (as bs : List ℤ) (z : ℝ) :
    evalChebZ (chebAddZ as bs) z = evalChebZ as z + evalChebZ bs z :=
  evalChebAux_chebAddZ as bs 0 z

private lemma evalChebAux_chebScaleZ (c : ℤ) :
    ∀ (as : List ℤ) (k : ℕ) (z : ℝ),
      evalChebAux k (chebScaleZ c as) z = (c : ℝ) * evalChebAux k as z
  | [], _, _ => by simp [chebScaleZ]
  | a :: as, k, z => by
      simp only [chebScaleZ, evalChebAux_cons, Int.cast_mul,
        evalChebAux_chebScaleZ c as (k + 1) z]
      ring

lemma evalChebZ_chebScaleZ (c : ℤ) (as : List ℤ) (z : ℝ) :
    evalChebZ (chebScaleZ c as) z = (c : ℝ) * evalChebZ as z :=
  evalChebAux_chebScaleZ c as 0 z

lemma evalChebZ_chebSubZ (as bs : List ℤ) (z : ℝ) :
    evalChebZ (chebSubZ as bs) z = evalChebZ as z - evalChebZ bs z := by
  unfold chebSubZ
  rw [evalChebZ_chebAddZ, evalChebZ_chebScaleZ]
  push_cast; ring

/-- Add integer `v` at Chebyshev index `idx`, zero-padding as needed. -/
def chebAddAtZ : ℕ → ℤ → List ℤ → List ℤ
  | 0, v, [] => [v]
  | 0, v, a :: as => (a + v) :: as
  | n + 1, v, [] => 0 :: chebAddAtZ n v []
  | n + 1, v, a :: as => a :: chebAddAtZ n v as

private lemma evalChebAux_chebAddAtZ :
    ∀ (idx : ℕ) (v : ℤ) (cs : List ℤ) (k : ℕ) (z : ℝ),
      evalChebAux k (chebAddAtZ idx v cs) z =
        evalChebAux k cs z + (v : ℝ) * chebT (k + idx) z
  | 0, v, [], k, z => by simp [chebAddAtZ]
  | 0, v, a :: as, k, z => by
      simp only [chebAddAtZ, evalChebAux_cons, Int.cast_add, Nat.add_zero]
      ring
  | n + 1, v, [], k, z => by
      simp only [chebAddAtZ, evalChebAux_cons, Int.cast_zero, zero_mul, zero_add,
        evalChebAux_nil, evalChebAux_chebAddAtZ n v [] (k + 1) z]
      have hk : k + 1 + n = k + (n + 1) := by omega
      rw [hk]
  | n + 1, v, a :: as, k, z => by
      simp only [chebAddAtZ, evalChebAux_cons,
        evalChebAux_chebAddAtZ n v as (k + 1) z]
      have hk : k + 1 + n = k + (n + 1) := by omega
      rw [hk]; ring

lemma evalChebZ_chebAddAtZ (idx : ℕ) (v : ℤ) (cs : List ℤ) (z : ℝ) :
    evalChebZ (chebAddAtZ idx v cs) z = evalChebZ cs z + (v : ℝ) * chebT idx z := by
  simpa [evalChebZ] using evalChebAux_chebAddAtZ idx v cs 0 z

/-- Accumulate `2 * (a * T_m) * (∑_{j} b_j T_{n + j})` into `acc`. -/
def chebMulRowZ (m : ℕ) (a : ℤ) : ℕ → List ℤ → List ℤ → List ℤ
  | _, [], acc => acc
  | n, b :: bs, acc =>
      let p := a * b
      let acc1 := chebAddAtZ (m + n) p (chebAddAtZ (natDist m n) p acc)
      chebMulRowZ m a (n + 1) bs acc1

private lemma evalChebZ_chebMulRowZ (m : ℕ) (a : ℤ) :
    ∀ (bs : List ℤ) (n : ℕ) (acc : List ℤ) (z : ℝ),
      evalChebZ (chebMulRowZ m a n bs acc) z =
        evalChebZ acc z + 2 * ((a : ℝ) * chebT m z * evalChebAux n bs z)
  | [], _, acc, _ => by simp [chebMulRowZ]
  | b :: bs, n, acc, z => by
      simp only [chebMulRowZ, evalChebZ_chebMulRowZ m a bs (n + 1) _ z,
        evalChebZ_chebAddAtZ, evalChebAux_cons, Int.cast_mul]
      have hmul := two_mul_chebT_mul m n z
      linear_combination (a : ℝ) * (b : ℝ) * hmul.symm

/-- Accumulate `2 * (∑_{i} a_i T_{m + i}) * B` into `acc`. -/
def chebMulAuxZ (bs : List ℤ) : ℕ → List ℤ → List ℤ → List ℤ
  | _, [], acc => acc
  | m, a :: as, acc =>
      chebMulAuxZ bs (m + 1) as (chebMulRowZ m a 0 bs acc)

private lemma evalChebZ_chebMulAuxZ (bs : List ℤ) :
    ∀ (as : List ℤ) (m : ℕ) (acc : List ℤ) (z : ℝ),
      evalChebZ (chebMulAuxZ bs m as acc) z =
        evalChebZ acc z + 2 * (evalChebAux m as z * evalChebZ bs z)
  | [], _, acc, _ => by simp [chebMulAuxZ]
  | a :: as, m, acc, z => by
      simp only [chebMulAuxZ, evalChebZ_chebMulAuxZ bs as (m + 1) _ z,
        evalChebZ_chebMulRowZ, evalChebAux_cons]
      unfold evalChebZ
      ring

/-- Exact integer Chebyshev product list representing `2 * A(z) * B(z)`. -/
def chebMulZ (as bs : List ℤ) : List ℤ :=
  chebMulAuxZ bs 0 as []

theorem evalChebZ_chebMulZ (as bs : List ℤ) (z : ℝ) :
    evalChebZ (chebMulZ as bs) z = 2 * (evalChebZ as z * evalChebZ bs z) := by
  unfold chebMulZ
  rw [evalChebZ_chebMulAuxZ]
  simp [evalChebZ]

/-- Exact `ℓ¹` coefficient sum `∑ |c_k|` as a natural number. -/
def chebL1Nat : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + chebL1Nat cs

private lemma abs_evalChebAux_le_l1 {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    ∀ (cs : List ℤ) (k : ℕ), |evalChebAux k cs z| ≤ (chebL1Nat cs : ℝ)
  | [], _ => by simp [chebL1Nat]
  | c :: cs, k => by
      simp only [evalChebAux_cons, chebL1Nat, Nat.cast_add]
      have h1 : |(c : ℝ) * chebT k z| ≤ (c.natAbs : ℝ) := by
        rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hc : (0 : ℝ) ≤ (c.natAbs : ℝ) := Nat.cast_nonneg _
        calc (c.natAbs : ℝ) * |chebT k z|
            ≤ (c.natAbs : ℝ) * 1 := mul_le_mul_of_nonneg_left (abs_chebT_le_one hz1 hz2 k) hc
          _ = (c.natAbs : ℝ) := mul_one _
      exact (abs_add_le _ _).trans (add_le_add h1 (abs_evalChebAux_le_l1 hz1 hz2 cs (k + 1)))

/-- Uniform `L^∞[-1, 1]` bound on `evalChebZ cs` via the `ℓ¹` sum of integer coefficients. -/
theorem abs_evalChebZ_le_l1 {cs : List ℤ} {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    |evalChebZ cs z| ≤ (chebL1Nat cs : ℝ) :=
  abs_evalChebAux_le_l1 hz1 hz2 cs 0

/-- Certified scale-change & rounding/truncation bound on `[0, γ]` (`0 < γ`):
for any `P_hi` at scale `S + sh` and any `P_lo` at scale `S`, their uniform difference on `[0, γ]`
is at most `chebL1Nat (chebSubZ P_hi (chebScaleZ (2 ^ sh) P_lo)) * 2^{-(S + sh)}`. -/
theorem abs_evalChebScaled_sub_le {γ : ℝ} (hγ : 0 < γ) (S sh : ℕ)
    (P_hi P_lo : List ℤ) {x : ℝ} (hx0 : 0 ≤ x) (hxγ : x ≤ γ) :
    |evalChebScaled (S + sh) γ P_hi x - evalChebScaled S γ P_lo x| ≤
      (chebL1Nat (chebSubZ P_hi (chebScaleZ ((2 : ℤ) ^ sh) P_lo)) : ℝ) *
        ((2 : ℝ)⁻¹ ^ (S + sh)) := by
  set z := 2 * (x / γ) - 1
  have hz1 : -1 ≤ z := by
    have : 0 ≤ x / γ := div_nonneg hx0 hγ.le
    linarith
  have hz2 : z ≤ 1 := by
    have : x / γ ≤ 1 := (div_le_one hγ).mpr hxγ
    linarith
  unfold evalChebScaled
  have hrew : ((2 : ℝ)⁻¹ ^ (S + sh)) * evalChebZ P_hi z -
      ((2 : ℝ)⁻¹ ^ S) * evalChebZ P_lo z =
      ((2 : ℝ)⁻¹ ^ (S + sh)) *
        evalChebZ (chebSubZ P_hi (chebScaleZ ((2 : ℤ) ^ sh) P_lo)) z := by
    rw [evalChebZ_chebSubZ, evalChebZ_chebScaleZ, pow_add]
    push_cast
    have h2 : ((2 : ℝ)⁻¹ ^ sh) * ((2 : ℝ) ^ sh) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    calc ((2 : ℝ)⁻¹ ^ S * (2 : ℝ)⁻¹ ^ sh) * evalChebZ P_hi z -
          (2 : ℝ)⁻¹ ^ S * evalChebZ P_lo z
        = ((2 : ℝ)⁻¹ ^ S * (2 : ℝ)⁻¹ ^ sh) * evalChebZ P_hi z -
          (2 : ℝ)⁻¹ ^ S * (((2 : ℝ)⁻¹ ^ sh * (2 : ℝ) ^ sh) * evalChebZ P_lo z) := by
            rw [h2, one_mul]
      _ = ((2 : ℝ)⁻¹ ^ S * (2 : ℝ)⁻¹ ^ sh) *
          (evalChebZ P_hi z - (2 : ℝ) ^ sh * evalChebZ P_lo z) := by ring
  rw [hrew, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_evalChebZ_le_l1 hz1 hz2)
    (pow_nonneg (by positivity) _)

/-! ## Section 4: Exact Chebyshev Derivative and Antiderivative Calculus -/

lemma continuous_chebV : ∀ k : ℕ, Continuous (chebV k)
  | 0 => continuous_const
  | 1 => continuous_const
  | k + 2 => ((continuous_const.mul continuous_id).mul (continuous_chebV (k + 1))).sub
      (continuous_chebV k)

private lemma two_mul_chebT_succ_eq_chebV_sub_pair (k : ℕ) (z : ℝ) :
    2 * chebT (k + 1) z = chebV (k + 2) z - chebV k z ∧
      2 * chebT (k + 2) z = chebV (k + 3) z - chebV (k + 1) z := by
  induction k with
  | zero =>
    simp only [chebT, chebV]
    constructor <;> ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hT : chebT (k + 3) z = 2 * z * chebT (k + 2) z - chebT (k + 1) z := rfl
    have hV4 : chebV (k + 4) z = 2 * z * chebV (k + 3) z - chebV (k + 2) z := rfl
    have hV2 : chebV (k + 2) z = 2 * z * chebV (k + 1) z - chebV k z := rfl
    linear_combination 2 * hT + 2 * z * ih.2 - ih.1 - hV4 + hV2

lemma two_mul_chebT_succ_eq_chebV_sub (k : ℕ) (z : ℝ) :
    2 * chebT (k + 1) z = chebV (k + 2) z - chebV k z :=
  (two_mul_chebT_succ_eq_chebV_sub_pair k z).1

private lemma hasDerivAt_chebT_pair (k : ℕ) (z : ℝ) :
    HasDerivAt (chebT k) ((k : ℝ) * chebV k z) z ∧
      HasDerivAt (chebT (k + 1)) (((k + 1 : ℕ) : ℝ) * chebV (k + 1) z) z := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa [chebT, chebV] using hasDerivAt_const z (1 : ℝ)
    · simpa [chebT, chebV] using hasDerivAt_id' z
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : HasDerivAt (fun w => 2 * w) 2 z := by
      simpa using (hasDerivAt_id' z).const_mul (2 : ℝ)
    have hmul : HasDerivAt (fun w => (2 * w) * chebT (k + 1) w)
        (2 * chebT (k + 1) z + (2 * z) * (((k + 1 : ℕ) : ℝ) * chebV (k + 1) z)) z :=
      h1.mul ih.2
    have hsub : HasDerivAt (fun w => 2 * w * chebT (k + 1) w - chebT k w)
        (2 * chebT (k + 1) z + (2 * z) * (((k + 1 : ℕ) : ℝ) * chebV (k + 1) z) -
          (k : ℝ) * chebV k z) z := hmul.sub ih.1
    have hfun : (fun w => 2 * w * chebT (k + 1) w - chebT k w) = chebT (k + 2) := by
      ext w; rfl
    rw [hfun] at hsub
    convert hsub using 1
    have hrel : 2 * chebT (k + 1) z = chebV (k + 1 + 1) z - chebV k z :=
      two_mul_chebT_succ_eq_chebV_sub k z
    have hV : chebV (k + 1 + 1) z = 2 * z * chebV (k + 1) z - chebV k z := rfl
    push_cast
    linear_combination ((k : ℝ) + 1) * hV - hrel

theorem hasDerivAt_chebT (k : ℕ) (z : ℝ) :
    HasDerivAt (chebT k) ((k : ℝ) * chebV k z) z :=
  (hasDerivAt_chebT_pair k z).1

/-- Exact polynomial antiderivative `∫_{-1}^z T_k(w) dw` vanishing at `z = -1`. -/
noncomputable def chebTAntideriv : ℕ → ℝ → ℝ
  | 0, z => chebT 1 z + chebT 0 z
  | 1, z => (chebT 2 z - chebT 0 z) / 4
  | k + 2, z =>
      chebT (k + 3) z / (2 * ((k + 3 : ℕ) : ℝ)) -
        chebT (k + 1) z / (2 * ((k + 1 : ℕ) : ℝ)) -
        ((-1 : ℝ) ^ (k + 2) / (((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) * chebT 0 z

lemma chebTAntideriv_at_neg_one : ∀ k : ℕ, chebTAntideriv k (-1) = 0
  | 0 => by simp [chebTAntideriv]
  | 1 => by simp [chebTAntideriv, chebT_add_two]; norm_num
  | k + 2 => by
      dsimp [chebTAntideriv]
      rw [chebT_at_neg_one (k + 3), chebT_at_neg_one (k + 1)]
      have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hk3 : (((k + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hp3 : (-1 : ℝ) ^ (k + 3) = -((-1 : ℝ) ^ (k + 2)) := by rw [pow_succ]; ring
      have hp2 : (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) := by
        have : k + 2 = (k + 1) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hp3, hp2]
      field_simp [hk1, hk3]
      push_cast; ring

theorem hasDerivAt_chebTAntideriv : ∀ (k : ℕ) (z : ℝ),
    HasDerivAt (chebTAntideriv k) (chebT k z) z
  | 0, z => by
      unfold chebTAntideriv
      have h := (hasDerivAt_chebT 1 z).add (hasDerivAt_chebT 0 z)
      convert h using 1
      simp [chebT, chebV]
  | 1, z => by
      unfold chebTAntideriv
      have h := ((hasDerivAt_chebT 2 z).sub (hasDerivAt_chebT 0 z)).div_const 4
      convert h using 1
      simp [chebT, chebV]; ring
  | k + 2, z => by
      unfold chebTAntideriv
      have h1 := (hasDerivAt_chebT (k + 3) z).div_const (2 * ((k + 3 : ℕ) : ℝ))
      have h2 := (hasDerivAt_chebT (k + 1) z).div_const (2 * ((k + 1 : ℕ) : ℝ))
      have h3 := (hasDerivAt_chebT 0 z).const_mul
        ((-1 : ℝ) ^ (k + 2) / (((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)))
      have h := (h1.sub h2).sub h3
      convert h using 1
      have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hk3 : (((k + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hrel := two_mul_chebT_succ_eq_chebV_sub (k + 1) z
      rw [chebV]
      field_simp [hk1, hk3]
      linear_combination ((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * hrel

lemma integral_chebT_from_neg_one (k : ℕ) (z : ℝ) :
    ∫ w in (-1 : ℝ)..z, chebT k w = chebTAntideriv k z := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => hasDerivAt_chebTAntideriv k w)
    ((continuous_chebT k).intervalIntegrable (-1) z)
  rw [hFTC, chebTAntideriv_at_neg_one, sub_zero]

lemma integral_chebT_scaled {α : ℝ} (hα : 0 < α) (k : ℕ) (τ : ℝ) :
    ∫ x in (0 : ℝ)..τ, chebT k (2 * (x / α) - 1) =
      (α / 2) * chebTAntideriv k (2 * (τ / α) - 1) := by
  let F : ℝ → ℝ := fun x => (α / 2) * chebTAntideriv k (2 * (x / α) - 1)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) τ, HasDerivAt F (chebT k (2 * (x / α) - 1)) x := by
    intro x _
    have hlin : HasDerivAt (fun w : ℝ => 2 * (w / α) - 1) (2 / α) x := by
      have h1 : HasDerivAt (fun w : ℝ => 2 * (w / α)) (2 * (1 / α)) x :=
        ((hasDerivAt_id' x).div_const α).const_mul 2
      simpa [div_eq_mul_inv, mul_comm] using h1.sub_const (1 : ℝ)
    have hcomp := (hasDerivAt_chebTAntideriv k (2 * (x / α) - 1)).comp x hlin
    have hmul : HasDerivAt F ((α / 2) * (chebT k (2 * (x / α) - 1) * (2 / α))) x :=
      hcomp.const_mul (α / 2)
    have hval : (α / 2) * (chebT k (2 * (x / α) - 1) * (2 / α)) =
        chebT k (2 * (x / α) - 1) := by
      field_simp [hα.ne']
    rwa [hval] at hmul
  have hcont : Continuous (fun x : ℝ => chebT k (2 * (x / α) - 1)) :=
    (continuous_chebT k).comp ((continuous_const.mul (continuous_id.div_const α)).sub continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 τ)]
  dsimp [F]
  simp [chebTAntideriv_at_neg_one]

/-! ## Section 5: 1D Triangle Fubini, 3-Term Chebyshev Convolution, and Young `L¹ × L^∞` Tubes -/

/-- Real half-line convolution `(f ⋆₀ g)(τ) = ∫_0^τ f(x) g(τ - x) dx`. -/
noncomputable def conv0 (f g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..τ, f x * g (τ - x)

lemma conv0_comm (f g : ℝ → ℝ) (τ : ℝ) : conv0 f g τ = conv0 g f τ := by
  unfold conv0
  have h : (∫ x in (0 : ℝ)..τ, g (τ - x) * f (τ - (τ - x))) =
      ∫ x in (τ - τ)..(τ - (0 : ℝ)), g x * f (τ - x) :=
    intervalIntegral.integral_comp_sub_left (fun x => g x * f (τ - x)) τ
  simpa [sub_self, sub_zero, mul_comm] using h

lemma conv0_add_left {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) (τ : ℝ) :
    conv0 (fun x => f₁ x + f₂ x) g τ = conv0 f₁ g τ + conv0 f₂ g τ := by
  unfold conv0
  have h1 : IntervalIntegrable (fun x => f₁ x * g (τ - x)) volume 0 τ :=
    (hf₁.mul (hg.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 τ
  have h2 : IntervalIntegrable (fun x => f₂ x * g (τ - x)) volume 0 τ :=
    (hf₂.mul (hg.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 τ
  simp_rw [add_mul]
  exact intervalIntegral.integral_add h1 h2

lemma conv0_add_right {f g₁ g₂ : ℝ → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (τ : ℝ) :
    conv0 f (fun x => g₁ x + g₂ x) τ = conv0 f g₁ τ + conv0 f g₂ τ := by
  rw [conv0_comm, conv0_add_left hg₁ hg₂ hf, conv0_comm g₁ f, conv0_comm g₂ f]

lemma conv0_sub_right {f g₁ g₂ : ℝ → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (τ : ℝ) :
    conv0 f (fun x => g₁ x - g₂ x) τ = conv0 f g₁ τ - conv0 f g₂ τ := by
  unfold conv0
  have h1 : IntervalIntegrable (fun x => f x * g₁ (τ - x)) volume 0 τ :=
    (hf.mul (hg₁.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 τ
  have h2 : IntervalIntegrable (fun x => f x * g₂ (τ - x)) volume 0 τ :=
    (hf.mul (hg₂.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 τ
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub h1 h2

lemma conv0_const_mul_right (c : ℝ) (f g : ℝ → ℝ) (τ : ℝ) :
    conv0 f (fun x => c * g x) τ = c * conv0 f g τ := by
  unfold conv0
  have heq : (fun x => f x * (c * g (τ - x))) = fun x => c * (f x * g (τ - x)) := by
    ext x; ring
  rw [heq, intervalIntegral.integral_const_mul]

private lemma intervalIntegral_eq_whole_ite {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, F x) = ∫ x : ℝ, if a ≤ x ∧ x ≤ b then F x else 0 := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Set.indicator_apply, Set.mem_Icc]

/-- 2D triangle Fubini identity: `∫_0^τ (f ⋆₀ g)(s) ds = (f ⋆₀ (∫_0^· g))(τ)` for `0 ≤ τ`. -/
theorem integral_conv0_eq_conv0_integral {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ s in (0 : ℝ)..τ, conv0 f g s = conv0 f (fun u => ∫ w in (0 : ℝ)..u, g w) τ := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ τ}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ici.preimage measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_Iic.preimage measurable_snd))
  let F0 : ℝ × ℝ → ℝ := fun p => f p.1 * g (p.2 - p.1)
  have hF0_cont : Continuous F0 :=
    (hf.comp continuous_fst).mul (hg.comp (continuous_snd.sub continuous_fst))
  have hS_sub : S ⊆ Icc 0 τ ×ˢ Icc 0 τ := by
    rintro ⟨x, s⟩ ⟨hx0, hxs, hsτ⟩
    exact ⟨⟨hx0, hxs.trans hsτ⟩, ⟨hx0.trans hxs, hsτ⟩⟩
  have hInt : Integrable (S.indicator F0) (volume.prod volume) :=
    ((hF0_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hS_sub).integrable_indicator hS_meas
  have hfub : (∫ s : ℝ, ∫ x : ℝ, S.indicator F0 (x, s)) =
      ∫ x : ℝ, ∫ s : ℝ, S.indicator F0 (x, s) := by
    rw [← integral_prod_symm _ hInt, integral_prod _ hInt]
  have hL : (∫ s in (0 : ℝ)..τ, conv0 f g s) =
      ∫ s : ℝ, ∫ x : ℝ, S.indicator F0 (x, s) := by
    rw [intervalIntegral_eq_whole_ite hτ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    by_cases hs : 0 ≤ s ∧ s ≤ τ
    · rw [ite_eq_left hs]
      unfold conv0
      rw [intervalIntegral_eq_whole_ite hs.1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp [S, F0, Set.indicator_apply]
      by_cases hx : 0 ≤ x ∧ x ≤ s
      · have hmem : 0 ≤ x ∧ x ≤ s ∧ s ≤ τ := ⟨hx.1, hx.2, hs.2⟩
        simp [hx, hmem]
      · have hnmem : ¬ (0 ≤ x ∧ x ≤ s ∧ s ≤ τ) := fun h => hx ⟨h.1, h.2.1⟩
        simp [hx, hnmem]
    · rw [ite_eq_right hs]
      symm
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp [S, F0, Set.indicator_apply]
      have hnmem : ¬ (0 ≤ x ∧ x ≤ s ∧ s ≤ τ) := fun h => hs ⟨h.1.trans h.2.1, h.2.2⟩
      simp [hnmem]
  have hR : conv0 f (fun u => ∫ w in (0 : ℝ)..u, g w) τ =
      ∫ x : ℝ, ∫ s : ℝ, S.indicator F0 (x, s) := by
    unfold conv0
    rw [intervalIntegral_eq_whole_ite hτ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : 0 ≤ x ∧ x ≤ τ
    · rw [ite_eq_left hx]
      have hsub : (∫ w in (0 : ℝ)..(τ - x), g w) = ∫ s in x..τ, g (s - x) := by
        have h1 : (∫ s in x..τ, g (s - x)) = ∫ w in (x - x)..(τ - x), g w :=
          intervalIntegral.integral_comp_sub_right g x
        rw [h1, sub_self]
      rw [hsub, ← intervalIntegral.integral_const_mul, intervalIntegral_eq_whole_ite hx.2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      dsimp [S, F0, Set.indicator_apply]
      by_cases hs : x ≤ s ∧ s ≤ τ
      · have hmem : 0 ≤ x ∧ x ≤ s ∧ s ≤ τ := ⟨hx.1, hs.1, hs.2⟩
        simp [hs, hmem]
      · simp [hs]
    · rw [ite_eq_right hx]
      symm
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
      dsimp [S, F0, Set.indicator_apply]
      have hnmem : ¬ (0 ≤ x ∧ x ≤ s ∧ s ≤ τ) := fun h => hx ⟨h.1, h.2.1.trans h.2.2⟩
      simp [hnmem]
  rw [hL, hfub, ← hR]

/-- Scaled Chebyshev basis function `T_j(2 x / α - 1)` on `[0, α]`. -/
noncomputable def chebScaledBasis (α : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  chebT j (2 * (x / α) - 1)

lemma continuous_chebScaledBasis (α : ℝ) (j : ℕ) : Continuous (chebScaledBasis α j) :=
  (continuous_chebT j).comp ((continuous_const.mul (continuous_id.div_const α)).sub continuous_const)

lemma conv0_chebScaledBasis_zero (f : ℝ → ℝ) (α τ : ℝ) :
    conv0 f (chebScaledBasis α 0) τ = ∫ x in (0 : ℝ)..τ, f x := by
  simp [conv0, chebScaledBasis]

theorem conv0_chebScaledBasis_one {f : ℝ → ℝ} (hf : Continuous f)
    {α : ℝ} (hα : 0 < α) {τ : ℝ} (hτ : 0 ≤ τ) :
    conv0 f (chebScaledBasis α 1) τ =
      -conv0 f (chebScaledBasis α 0) τ +
        (2 / α) * ∫ s in (0 : ℝ)..τ, conv0 f (chebScaledBasis α 0) s := by
  rw [integral_conv0_eq_conv0_integral hf (continuous_chebScaledBasis α 0) hτ]
  have hint : (fun u => ∫ w in (0 : ℝ)..u, chebScaledBasis α 0 w) =
      fun u => (α / 2) * (chebScaledBasis α 1 u + chebScaledBasis α 0 u) := by
    ext u
    unfold chebScaledBasis
    rw [integral_chebT_scaled hα 0 u]
    unfold chebTAntideriv
    rfl
  rw [hint, conv0_const_mul_right, conv0_add_right hf
    (continuous_chebScaledBasis α 1) (continuous_chebScaledBasis α 0)]
  field_simp [hα.ne']
  ring

theorem conv0_chebScaledBasis_two {f : ℝ → ℝ} (hf : Continuous f)
    {α : ℝ} (hα : 0 < α) {τ : ℝ} (hτ : 0 ≤ τ) :
    conv0 f (chebScaledBasis α 2) τ =
      conv0 f (chebScaledBasis α 0) τ +
        (8 / α) * ∫ s in (0 : ℝ)..τ, conv0 f (chebScaledBasis α 1) s := by
  rw [integral_conv0_eq_conv0_integral hf (continuous_chebScaledBasis α 1) hτ]
  have hint : (fun u => ∫ w in (0 : ℝ)..u, chebScaledBasis α 1 w) =
      fun u => (α / 8) * (chebScaledBasis α 2 u - chebScaledBasis α 0 u) := by
    ext u
    unfold chebScaledBasis
    rw [integral_chebT_scaled hα 1 u]
    unfold chebTAntideriv
    ring
  rw [hint, conv0_const_mul_right, conv0_sub_right hf
    (continuous_chebScaledBasis α 2) (continuous_chebScaledBasis α 0)]
  field_simp [hα.ne']
  ring

theorem conv0_chebScaledBasis_add_three {f : ℝ → ℝ} (hf : Continuous f)
    {α : ℝ} (hα : 0 < α) (k : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    conv0 f (chebScaledBasis α (k + 3)) τ =
      (((k + 3 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * conv0 f (chebScaledBasis α (k + 1)) τ +
        (-1 : ℝ) ^ (k + 2) * (2 / ((k + 1 : ℕ) : ℝ)) * conv0 f (chebScaledBasis α 0) τ +
        (4 * ((k + 3 : ℕ) : ℝ) / α) *
          ∫ s in (0 : ℝ)..τ, conv0 f (chebScaledBasis α (k + 2)) s := by
  rw [integral_conv0_eq_conv0_integral hf (continuous_chebScaledBasis α (k + 2)) hτ]
  have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hk3 : (((k + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
  let c3 : ℝ := 1 / (2 * ((k + 3 : ℕ) : ℝ))
  let c1 : ℝ := 1 / (2 * ((k + 1 : ℕ) : ℝ))
  let c0 : ℝ := (-1 : ℝ) ^ (k + 2) / (((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))
  have hint : (fun u => ∫ w in (0 : ℝ)..u, chebScaledBasis α (k + 2) w) =
      fun u => (α / 2) *
        ((c3 * chebScaledBasis α (k + 3) u - c1 * chebScaledBasis α (k + 1) u) -
          c0 * chebScaledBasis α 0 u) := by
    ext u
    dsimp only [c3, c1, c0]
    unfold chebScaledBasis
    rw [integral_chebT_scaled hα (k + 2) u]
    unfold chebTAntideriv
    ring
  rw [hint, conv0_const_mul_right,
    conv0_sub_right
      (g₁ := fun u => c3 * chebScaledBasis α (k + 3) u - c1 * chebScaledBasis α (k + 1) u)
      (g₂ := fun u => c0 * chebScaledBasis α 0 u) hf
      ((continuous_const.mul (continuous_chebScaledBasis α (k + 3))).sub
        (continuous_const.mul (continuous_chebScaledBasis α (k + 1))))
      (continuous_const.mul (continuous_chebScaledBasis α 0)),
    conv0_sub_right
      (g₁ := fun u => c3 * chebScaledBasis α (k + 3) u)
      (g₂ := fun u => c1 * chebScaledBasis α (k + 1) u) hf
      (continuous_const.mul (continuous_chebScaledBasis α (k + 3)))
      (continuous_const.mul (continuous_chebScaledBasis α (k + 1))),
    conv0_const_mul_right, conv0_const_mul_right, conv0_const_mul_right]
  dsimp [c3, c1, c0]
  field_simp [hα.ne', hk1, hk3]
  ring

/-- Young's `L^∞ × L¹ → L^∞` convolution bound on `[0, α]`. -/
theorem abs_conv0_le_sup_mul_l1 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {α M : ℝ} (hM : 0 ≤ M) (hsup : ∀ x ∈ Icc 0 α, |f x| ≤ M)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτα : τ ≤ α) :
    |conv0 f g τ| ≤ M * ∫ u in (0 : ℝ)..α, |g u| := by
  rw [conv0_comm]
  unfold conv0
  have h1 : |∫ x in (0 : ℝ)..τ, g x * f (τ - x)| ≤
      ∫ x in (0 : ℝ)..τ, |g x * f (τ - x)| :=
    intervalIntegral.abs_integral_le_integral_abs hτ0
  have hint_prod : IntervalIntegrable (fun x => |g x * f (τ - x)|) volume 0 τ :=
    ((hg.mul (hf.comp (continuous_const.sub continuous_id))).abs).intervalIntegrable 0 τ
  have hint_g : IntervalIntegrable (fun x => M * |g x|) volume 0 τ :=
    (continuous_const.mul hg.abs).intervalIntegrable 0 τ
  have h2 : (∫ x in (0 : ℝ)..τ, |g x * f (τ - x)|) ≤
      ∫ x in (0 : ℝ)..τ, M * |g x| := by
    refine intervalIntegral.integral_mono_on hτ0 hint_prod hint_g (fun x hx => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hsup (τ - x) ⟨by linarith [hx.2], by linarith [hx.1, hτα]⟩) (abs_nonneg _)
  have h3 : (∫ x in (0 : ℝ)..τ, M * |g x|) ≤ M * ∫ u in (0 : ℝ)..α, |g u| := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hM
    exact intervalIntegral.integral_mono_interval le_rfl hτ0 hτα
      (Filter.Eventually.of_forall fun x => abs_nonneg (g x))
      (hg.abs.intervalIntegrable 0 α)
  exact h1.trans (h2.trans h3)

/-- AM-GM `L¹[0, α]` bound on tagged site kernels `g(x)^2 * φ₁(x) * φ₂(x)`. -/
theorem l1_tagged_site_am_gm {g φ₁ φ₂ : ℝ → ℝ}
    (hg : Continuous g) (h1 : Continuous φ₁) (h2 : Continuous φ₂)
    {α : ℝ} (hα : 0 ≤ α) :
    (∫ x in (0 : ℝ)..α, |g x ^ 2 * φ₁ x * φ₂ x|) ≤
      ((∫ x in (0 : ℝ)..α, (g x * φ₁ x) ^ 2) +
        (∫ x in (0 : ℝ)..α, (g x * φ₂ x) ^ 2)) / 2 := by
  have hintL : IntervalIntegrable (fun x => |g x ^ 2 * φ₁ x * φ₂ x|) volume 0 α :=
    ((((hg.pow 2).mul h1).mul h2).abs).intervalIntegrable 0 α
  have hint1 : IntervalIntegrable (fun x => (g x * φ₁ x) ^ 2) volume 0 α :=
    ((hg.mul h1).pow 2).intervalIntegrable 0 α
  have hint2 : IntervalIntegrable (fun x => (g x * φ₂ x) ^ 2) volume 0 α :=
    ((hg.mul h2).pow 2).intervalIntegrable 0 α
  have hintR : IntervalIntegrable
      (fun x => ((g x * φ₁ x) ^ 2 + (g x * φ₂ x) ^ 2) / 2) volume 0 α :=
    (hint1.add hint2).div_const 2
  have hmono : (∫ x in (0 : ℝ)..α, |g x ^ 2 * φ₁ x * φ₂ x|) ≤
      ∫ x in (0 : ℝ)..α, ((g x * φ₁ x) ^ 2 + (g x * φ₂ x) ^ 2) / 2 := by
    refine intervalIntegral.integral_mono_on hα hintL hintR (fun x _ => ?_)
    have hpt : |g x ^ 2 * φ₁ x * φ₂ x| = |g x * φ₁ x| * |g x * φ₂ x| := by
      have heq : g x ^ 2 * φ₁ x * φ₂ x = (g x * φ₁ x) * (g x * φ₂ x) := by ring
      rw [heq, abs_mul]
    rw [hpt]
    have hsq1 : |g x * φ₁ x| ^ 2 = (g x * φ₁ x) ^ 2 := sq_abs _
    have hsq2 : |g x * φ₂ x| ^ 2 = (g x * φ₂ x) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|g x * φ₁ x| - |g x * φ₂ x|), hsq1, hsq2]
  have hlin : (∫ x in (0 : ℝ)..α, ((g x * φ₁ x) ^ 2 + (g x * φ₂ x) ^ 2) / 2) =
      ((∫ x in (0 : ℝ)..α, (g x * φ₁ x) ^ 2) +
        (∫ x in (0 : ℝ)..α, (g x * φ₂ x) ^ 2)) / 2 := by
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2]
  exact hmono.trans_eq hlin

/-- Certified uniform Chebyshev polynomial tube of radius `eps * 2^{-S}` on `[0, α]`. -/
def InChebTube (S : ℕ) (α : ℝ) (cs : List ℤ) (eps : ℕ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧
    ∀ x ∈ Icc 0 α, |f x - evalChebScaled S α cs x| ≤ (eps : ℝ) * ((2 : ℝ)⁻¹ ^ S)

end TruthMines.UnconditionalPrimeGaps
