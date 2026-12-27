module

public import TruthMines.Core.NumberTheory.Transcendence.Hermite
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Tactic.Ring

/-! Exact recovery from Taylor (Hasse) jets at distinct nodes. Unlike
ordinary derivative interpolation in characteristic zero, this recovery
also works over the finite fields used for small-modulus computation.
The inverse series is truncated at the requested order, and Mathlib's
coefficient recurrence gives the explicit arithmetic implementation. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial
open Finset Polynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem dvd_of_taylor_coeff_zero {p : Polynomial K} {x : K} {J : ℕ}
    (h : ∀ n < J, (Polynomial.taylor x p).coeff n = 0) :
    (X - C x) ^ J ∣ p := by
  obtain ⟨q, hq⟩ := Polynomial.X_pow_dvd_iff.mpr h
  refine ⟨Polynomial.taylor (-x) q, ?_⟩
  have hh := congrArg (Polynomial.taylor (-x)) hq
  simpa [Polynomial.taylor_taylor, Polynomial.taylor_mul,
    Polynomial.taylor_X_pow, sub_eq_add_neg] using hh

private theorem taylor_coeff_zero_of_dvd {p : Polynomial K} {x : K} {J : ℕ}
    (h : (X - C x) ^ J ∣ p) {n : ℕ} (hn : n < J) :
    (Polynomial.taylor x p).coeff n = 0 := by
  obtain ⟨q, hq⟩ := h
  apply Polynomial.X_pow_dvd_iff.mp _ n hn
  rw [hq, Polynomial.taylor_mul, Polynomial.taylor_pow]
  simp [Polynomial.taylor_X, Polynomial.taylor_C]

omit [DecidableEq ι] in
/-- Uniqueness of a polynomial of degree less than the total jet length,
in arbitrary characteristic. The existing root-multiplicity bound
applies without any restriction on the characteristic. -/
theorem eq_zero_of_hasse_jets (x : ι → K) (hx : Function.Injective x) (J : ℕ)
    (p : Polynomial K) (hd : p.natDegree < Fintype.card ι * J)
    (h : ∀ i n, n < J → (Polynomial.taylor (x i) p).coeff n = 0) :
    p = 0 := by
  by_contra hp
  have hm := TruthMines.Core.NumberTheory.Transcendence.Hermite.sum_multiplicity_le p hx
  have hh : ∑ _ : ι, J ≤ ∑ i, p.rootMultiplicity (x i) := Finset.sum_le_sum fun i _ =>
    (Polynomial.le_rootMultiplicity_iff hp).mpr (dvd_of_taylor_coeff_zero (h i))
  simp at hh
  omega

/-- The polynomial specified by its first J coefficients; it has no
unrepresented higher terms. -/
noncomputable def jetPolynomial (J : ℕ) (d : Fin J → K) : Polynomial K :=
  ∑ j : Fin J, C (d j) * X ^ j.val

lemma jetPolynomial_coeff {J : ℕ} (d : Fin J → K) (j : Fin J) :
    (jetPolynomial J d).coeff j.val = d j := by
  classical
  simp only [jetPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Fin.val_inj]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · simp

/-- Product of all the other nodes' vanishing factors. -/
noncomputable def otherNodes (x : ι → K) (J : ℕ) (i : ι) : Polynomial K :=
  ∏ j ∈ univ.erase i, (X - C (x j)) ^ J

lemma otherNodes_eval_nonzero (x : ι → K) (hx : Function.Injective x) (J : ℕ) (i : ι) :
    (otherNodes x J i).eval (x i) ≠ 0 := by
  classical
  rw [otherNodes, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => (ne_of_mem_erase hj) (hx h.symm)))

lemma otherNodes_natDegree (x : ι → K) (J : ℕ) (i : ι) :
    (otherNodes x J i).natDegree ≤ (Fintype.card ι - 1) * J := by
  unfold otherNodes
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ univ.erase i, J := by
      apply sum_le_sum
      intro j hj
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    _ = _ := by simp

/-- Polynomial piece supported on the jet conditions at exactly one
node. Its Taylor coefficients at that node are obtained by the
truncated inverse series of the other nodes' product. -/
noncomputable def nodePiece (x : ι → K) (J : ℕ) (i : ι) (d : Fin J → K) :
    Polynomial K :=
  otherNodes x J i *
    Polynomial.taylor (-x i) (PowerSeries.trunc J
      (((Polynomial.taylor (x i) (otherNodes x J i) : Polynomial K) : PowerSeries K)⁻¹ *
        (jetPolynomial J d : PowerSeries K)))

theorem nodePiece_jet_self (x : ι → K) (hx : Function.Injective x) {J : ℕ}
    (i : ι) (d : Fin J → K) (j : Fin J) :
    (Polynomial.taylor (x i) (nodePiece x J i d)).coeff j.val = d j := by
  let P := Polynomial.taylor (x i) (otherNodes x J i)
  let G : PowerSeries K := (P : PowerSeries K)⁻¹ * (jetPolynomial J d : PowerSeries K)
  have hh : PowerSeries.constantCoeff (P : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.taylor_coeff_zero]
    exact otherNodes_eval_nonzero x hx J i
  unfold nodePiece
  rw [Polynomial.taylor_mul, Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero]
  change (P * PowerSeries.trunc J G).coeff j.val = _
  have he := congrArg (fun p : Polynomial K => p.coeff j.val)
    (PowerSeries.trunc_mul_trunc (n := J) (P : PowerSeries K) G)
  simp only [PowerSeries.coeff_trunc, ite_eq_left j.isLt] at he
  rw [← Polynomial.coeff_coe, Polynomial.coe_mul, he]
  change PowerSeries.coeff j.val ((P : PowerSeries K) *
      ((P : PowerSeries K)⁻¹ * (jetPolynomial J d : PowerSeries K))) = _
  rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hh, one_mul, Polynomial.coeff_coe,
    jetPolynomial_coeff]

theorem nodePiece_jet_other (x : ι → K) {J : ℕ} (i k : ι) (hik : i ≠ k)
    (d : Fin J → K) (j : Fin J) :
    (Polynomial.taylor (x k) (nodePiece x J i d)).coeff j.val = 0 := by
  apply taylor_coeff_zero_of_dvd _ j.isLt
  unfold nodePiece
  apply dvd_mul_of_dvd_left
  exact Finset.dvd_prod_of_mem _ (mem_erase.mpr ⟨hik.symm, mem_univ _⟩)

lemma nodePiece_natDegree (x : ι → K) {J : ℕ} (hJ : 0 < J) (i : ι) (d : Fin J → K) :
    (nodePiece x J i d).natDegree < Fintype.card ι * J := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  unfold nodePiece
  have h := Polynomial.natDegree_mul_le (p := otherNodes x J i)
    (q := Polynomial.taylor (-x i) (PowerSeries.trunc J
      (((Polynomial.taylor (x i) (otherNodes x J i) : Polynomial K) : PowerSeries K)⁻¹ *
        (jetPolynomial J d : PowerSeries K))))
  rw [Polynomial.natDegree_taylor] at h
  have ht := PowerSeries.natDegree_trunc_lt
    (((Polynomial.taylor (x i) (otherNodes x J i) : Polynomial K) : PowerSeries K)⁻¹ *
        (jetPolynomial J d : PowerSeries K)) (J - 1)
  rw [show J - 1 + 1 = J by omega] at ht
  have hp := otherNodes_natDegree x J i
  have hdecomp : Fintype.card ι * J = (Fintype.card ι - 1) * J + J := by
    calc
      _ = (Fintype.card ι - 1 + 1) * J := congrArg (fun n : ℕ => n * J) (by omega)
      _ = _ := by rw [Nat.add_mul, one_mul]
  omega

/-- Reconstruct the unique polynomial directly from the truncated
Taylor jets. -/
noncomputable def hasseInterpolate (x : ι → K) (J : ℕ) (d : ι → Fin J → K) :
    Polynomial K := ∑ i, nodePiece x J i (d i)

theorem hasseInterpolate_jet (x : ι → K) (hx : Function.Injective x) {J : ℕ}
    (d : ι → Fin J → K) (i : ι) (j : Fin J) :
    (Polynomial.taylor (x i) (hasseInterpolate x J d)).coeff j.val = d i j := by
  classical
  simp only [hasseInterpolate, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · exact nodePiece_jet_self x hx i (d i) j
  · intro k hk hne
    exact nodePiece_jet_other x k i hne (d k) j
  · simp

theorem hasseInterpolate_eq (x : ι → K) (hx : Function.Injective x) {J : ℕ} (hJ : 0 < J)
    (p : Polynomial K) (hp : p.natDegree < Fintype.card ι * J) :
    hasseInterpolate x J (fun i j => (Polynomial.taylor (x i) p).coeff j.val) = p := by
  apply sub_eq_zero.mp
  refine eq_zero_of_hasse_jets x hx J _ ?_ ?_
  · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ hp)
    unfold hasseInterpolate
    apply (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_).trans_lt (show
      Fintype.card ι * J - 1 < Fintype.card ι * J by omega)
    intro i hi
    exact Nat.le_sub_one_of_lt (nodePiece_natDegree x hJ i _)
  · intro i n hn
    rw [map_sub, Polynomial.coeff_sub, hasseInterpolate_jet x hx
      (fun i j => (Polynomial.taylor (x i) p).coeff j.val) i ⟨n, hn⟩]
    simp

end TruthMines.Core.Complexity.SubexponentialSAT
