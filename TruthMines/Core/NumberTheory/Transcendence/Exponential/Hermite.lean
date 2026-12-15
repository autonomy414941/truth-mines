-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), Transcendence/Exponential/ME/Lindemann.
-- Isolated the Hermite interpolation argument and adapted the imports for Lean 4.35.
module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.GaloisOrbit
public import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Analysis.Complex.CauchyIntegral
import all Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart

/-! # Hermite argument and Lindemann–Weierstrass

An integral exponential linear form and all its conjugate linear forms
cannot simultaneously be too small.

Use Hermite–Padé approximants to exp obtained from polynomials vanishing
to high order at the exponent nodes. Allowing the polynomial extra degree
less than the number of nodes gives a simple rank property. This avoids
any need for primes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Exponential.Hermite

open Polynomial Finset Module
open scoped Nat

variable (S : Finset qbar) (D L : ℕ)

def basePoly : qbar[X] := ∏ a ∈ S, (C (D:qbar) * (X - C a)) ^ L

def auxPoly (r : ℕ) : qbar[X] := basePoly S D L * (C (D:qbar) * X) ^ r

variable {S D L}

lemma basePoly_ne (hd : 0 < D) : basePoly S D L ≠ 0 :=
  prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (mul_ne_zero
    (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')) (X_sub_C_ne_zero a))

lemma basePoly_degree : (basePoly S D L).natDegree ≤ S.card * L := by
  unfold basePoly
  apply (natDegree_prod_le _ _).trans
  apply le_trans _ (show ∑ _a ∈ S, L ≤ S.card * L from by simp)
  refine sum_le_sum fun a _ => ?_
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left L (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X_sub_C, mul_one]

lemma basePoly_dvd {a : qbar} (ha : a ∈ S) :
    (X - C a)^L ∣ basePoly S D L := by
  unfold basePoly
  apply dvd_trans _ (dvd_prod_of_mem _ ha)
  rw [mul_pow]
  exact dvd_mul_left _ _

lemma rank_bound {P : qbar[X]} (hp : P ≠ 0)
    (hm : ∀ a ∈ S, (X - C a)^L ∣ P)
    (hz : ∀ a ∈ S, (sumIDeriv P).eval a = 0) :
    S.card * (L+1) ≤ P.natDegree := by
  classical
  let U := sumIDeriv P
  have e : derivative U = U - P := by
    exact eq_sub_of_add_eq' (sumIDeriv_eq_self_add P).symm
  have hu : U ≠ 0 := by
    intro h
    rw [h, map_zero, zero_sub] at e
    exact hp (neg_eq_zero.mp e.symm)
  calc
    _ = ∑ _a ∈ S, (L+1) := by simp
    _ ≤ ∑ a ∈ S, U.roots.count a := by
      refine sum_le_sum fun a ha => ?_
      rw [count_roots]
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative hu
      intro n hn
      induction n with
      | zero => exact hz a ha
      | succ n ih =>
        rw [Function.iterate_succ_apply, e, iterate_derivative_sub, IsRoot, eval_sub]
        exact sub_eq_zero.mpr ((ih (Nat.le_of_succ_le hn)).trans
          (isRoot_iterate_derivative_of_lt_rootMultiplicity
            (Nat.lt_of_lt_of_le hn ((le_rootMultiplicity_iff hp).mpr (hm a ha)))).symm)
    _ ≤ U.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq]
      apply sum_le_sum_of_subset
      intro a ha
      exact Multiset.mem_toFinset.mpr ((mem_roots hu).mpr (hz a ha))
    _ ≤ U.natDegree := card_roots' _
    _ ≤ _ := by
      unfold U
      rw [sumIDeriv_apply]
      exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _)

lemma reach (hd : 0 < D) (v : S → qbar) (L : ℕ) :
    ∃ Q : degreeLT qbar S.card,
      ∀ a : S, (sumIDeriv (basePoly S D L * Q.val)).eval a.val = v a := by
  let f : (degreeLT qbar S.card) →ₗ[qbar] S → qbar :=
    { toFun := fun Q a => (sumIDeriv (basePoly S D L * Q.val)).eval a.val
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp }
  suffices Function.Surjective f by
    obtain ⟨Q,h⟩ := this v
    exact ⟨Q, congrFun h⟩
  let e := degreeLTEquiv qbar S.card
  let : FiniteDimensional qbar (degreeLT qbar S.card) :=
    FiniteDimensional.of_injective e.toLinearMap (fun x y h => e.injective h)
  have hdim : finrank qbar (degreeLT qbar S.card) = finrank qbar (S → qbar) := by
    rw [e.finrank_eq, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_coe]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    apply Subtype.ext
    change Q.val = 0
    by_contra ne
    have a := rank_bound (mul_ne_zero (basePoly_ne hd (L := L)) ne)
      (fun a ha => dvd_mul_of_dvd_left (basePoly_dvd ha) _)
      (S := S) (L := L) (fun a ha => congrFun hQ ⟨a,ha⟩)
    have deg : Q.val.natDegree < S.card := by
      have := mem_degreeLT.mp Q.2
      rwa [degree_eq_natDegree ne, Nat.cast_lt] at this
    rw [mul_add, mul_one] at a
    exact (add_lt_add_of_le_of_lt basePoly_degree deg).not_ge (a.trans natDegree_mul_le)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := qbar) (V := degreeLT qbar S.card) (V₂ := S → qbar) hdim (f := f)).mp hinj

variable {J : Type} [Fintype J]

lemma nonvanish {μ t : J → qbar} (hs : ∀ j, μ j ∈ S)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (hd : 0 < D) (L : ℕ) :
    ∃ r < S.card, ∑ j, t j * (sumIDeriv (auxPoly S D L r)).eval (μ j) ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨j,hj,uniq⟩ := uniq
  obtain ⟨Q,hQ⟩ := reach hd (fun a : S => if a.val = μ j then 1 else 0) L
  have ne : ∑ k, t k * (sumIDeriv (basePoly S D L * Q.val)).eval (μ k) ≠ 0 := by
    rw [sum_eq_single j]
    · rw [hQ ⟨_, hs j⟩]
      simpa
    · intro k _ hk
      rw [hQ ⟨_, hs k⟩]
      by_cases h : t k = 0
      · rw [h, zero_mul]
      · rw [ite_eq_right (mt (uniq k h) hk), mul_zero]
    · simp
  apply ne
  by_cases qz : Q.val = 0
  · simp [qz]
  have deg := mem_degreeLT.mp Q.2
  rw [degree_eq_natDegree qz, Nat.cast_lt] at deg
  rw [Q.val.as_sum_range_C_mul_X_pow' deg, Finset.mul_sum, map_sum]
  simp_rw [eval_finsetSum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  let c := Q.val.coeff r / D^r
  have e : basePoly S D L * (C (Q.val.coeff r) * X^r) = c • auxPoly S D L r := by
    rw [auxPoly, ← mul_smul_comm, smul_eq_C_mul, mul_pow,
      ← mul_assoc (C c), ← map_pow, ← map_mul, div_mul_cancel₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  rw [e, map_smul]
  simp_rw [eval_smul, smul_eq_mul, mul_left_comm (t _) c]
  rw [← Finset.mul_sum, hall r (mem_range.mp hr), mul_zero]

lemma integral_coeff (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r n : ℕ) :
    IsIntegral ℤ ((taylor a (auxPoly S D L r)).coeff n) := by
  let f := (integralClosure ℤ qbar).val.toRingHom
  suffices taylorAlgHom a (auxPoly S D L r) ∈ lifts f by
    obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp this n
    change x.val = (taylor a _).coeff n at hx
    rw [← hx]
    exact x.property
  have int {x : qbar} (hx : IsIntegral ℤ x) : C x ∈ lifts f :=
    C'_mem_lifts ⟨⟨x,hx⟩,rfl⟩
  have intx : C (D:qbar) * X ∈ lifts f :=
    mul_mem (int (isIntegral_natCast D)) (X_mem_lifts f)
  rw [auxPoly, basePoly, map_mul, map_pow, map_prod]
  apply mul_mem
  · refine prod_mem fun b hb => ?_
    rw [map_pow]
    apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, map_sub, taylor_X, taylor_C, add_sub_assoc,
      mul_add, mul_sub, ← map_mul, ← map_mul, ← map_sub]
    exact add_mem intx (int ((h _ ha).sub (h _ hb)))
  · apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, taylor_X, mul_add, ← map_mul]
    exact add_mem intx (int (h _ ha))

lemma integral_entry (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r : ℕ) :
    IsIntegral ℤ ((sumIDeriv (auxPoly S D L r)).eval a / L !) := by
  by_cases hz : auxPoly S D L r = 0
  · rw [hz, map_zero, eval_zero, zero_div]
    exact isIntegral_zero
  rw [sumIDeriv_apply, eval_finsetSum, Finset.sum_div]
  apply IsIntegral.sum
  intro n _
  rcases lt_or_ge n L with hn|hn
  · have hmul : L ≤ rootMultiplicity a (auxPoly S D L r) :=
      (le_rootMultiplicity_iff hz).mpr (dvd_mul_of_dvd_left (basePoly_dvd ha) _)
    have := isRoot_iterate_derivative_of_lt_rootMultiplicity (hn.trans_le hmul)
    unfold IsRoot at this
    rw [this, zero_div]
    exact isIntegral_zero
  · obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial hn
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, ← taylor_coeff,
      nsmul_eq_mul, hm, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))]
    exact (isIntegral_natCast _).mul (integral_coeff h ha L r n)

lemma norm_at_zero {P : ℂ[X]} {R H : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) :
    ‖(sumIDeriv P).eval 0‖ ≤ M * ((M:ℝ)^M * H) := by
  rw [sumIDeriv_apply_of_lt hM, eval_finsetSum]
  apply le_trans (norm_sum_le_of_le _ (n := fun _ => (M:ℝ)^M * H) _) (by simp)
  intro n hn
  have e (k : ℕ) : iteratedDeriv k (fun z => P.eval z) =
      fun z => (derivative^[k] P).eval z := by
    induction k with
    | zero => rw [iteratedDeriv_zero, Function.iterate_zero_apply]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      exact (Polynomial.hasDerivAt _ _).deriv
  rw [← congrFun (e n)]
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos
    (f := fun z => P.eval z) P.differentiable.diffContOnCl
    (fun z hz => hp z ((show ‖z‖ = 1 from by simpa using hz).le.trans hr))).trans
  rw [one_pow, div_one]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (Nat.factorial_le (mem_range.mp hn).le).trans (Nat.factorial_le_pow M))
    ((norm_nonneg _).trans (hp 0 (by rw [norm_zero]; exact zero_le_one.trans hr)))

lemma err_at {P : ℂ[X]} {R H : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(sumIDeriv P).eval z - Complex.exp z * (sumIDeriv P).eval 0‖ ≤
      Real.exp R * R * (Real.exp R * H) := by
  have e : Complex.exp z * (sumIDeriv P).eval 0 - (sumIDeriv P).eval z =
      Complex.exp z * z *
        ∫ x in 0..1, Complex.exp (-(x • z)) * P.eval (x • z) := by
    rw [mul_assoc, _root_.LindemannWeierstrass.integral_exp_mul_eval,
      mul_add, mul_neg, ← mul_assoc, ← Complex.exp_add]
    simp [sub_eq_add_neg, add_comm]
  rw [norm_sub_rev, e, norm_mul, norm_mul, Complex.norm_exp]
  have : 0 ≤ R := (norm_nonneg _).trans hz
  gcongr
  · exact (Complex.re_le_norm _).trans hz
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp R * H) _) (by simp)
  intro x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have h : ‖x • z‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg hx.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hz
  rw [norm_mul, Complex.norm_exp]
  gcongr
  · exact (Complex.re_le_norm _).trans (by rwa [norm_neg])
  · exact hp _ h

/-- Combined size bound for the weighted sum of approximants. -/
def cost (j M : ℕ) (H R T tiny : ℝ) : ℝ :=
  tiny * (M * ((M:ℝ)^M * H)) +
    j * (T * (Real.exp R * R * (Real.exp R * H)))

lemma weighted {P : ℂ[X]} {R H T tiny : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) {z t : J → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ R) (ht : ∀ j, ‖t j‖ ≤ T)
    (bad : ‖∑ j, t j * Complex.exp (z j)‖ ≤ tiny) :
    ‖∑ j, t j * (sumIDeriv P).eval (z j)‖ ≤ cost (Fintype.card J) M H R T tiny := by
  apply le_trans (norm_le_insert' _ ((∑ j, t j * Complex.exp (z j)) * (sumIDeriv P).eval 0))
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul bad (norm_at_zero hr hp hM) (norm_nonneg _) ((norm_nonneg _).trans bad)
  · rw [Finset.sum_mul, ← sum_sub_distrib, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [mul_assoc, ← mul_sub, norm_mul]
    exact mul_le_mul (ht j) (err_at hp (hz j)) (norm_nonneg _) ((norm_nonneg _).trans (ht j))

lemma auxPoly_norm {R : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (f : qbar →+* ℂ) (h : ∀ a ∈ S, ‖f a‖ ≤ R)
    {r M : ℕ} (hm : S.card * L + r ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖((auxPoly S D L r).map f).eval z‖ ≤ (D * (2*R)) ^ M := by
  apply le_trans _ (pow_le_pow_right₀ (by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd)
      (by linarith)) hm)
  rw [pow_add, mul_comm S.card, pow_mul, ← prod_const]
  unfold auxPoly basePoly
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, map_C,
    Polynomial.map_sub, map_X, eval_mul, eval_prod, eval_pow, eval_C, eval_sub, eval_X,
    norm_mul, norm_prod, norm_pow]
  simp only [map_natCast, Complex.norm_natCast]
  gcongr with a ha
  · exact (norm_sub_le _ _).trans (by linarith [h a ha])
  · linarith

lemma auxPoly_degree (r : ℕ) :
    (auxPoly S D L r).natDegree ≤ S.card * L + r := by
  apply natDegree_mul_le.trans
  apply add_le_add basePoly_degree
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left r (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X, mul_one]

def Small (j D L : ℕ) (R T tiny : ℝ) : Prop :=
  let M := (j+1)*(L+1)
  cost j M ((D * (2*R))^M) R T tiny < L !

/-- All-conjugates lower bound. -/
lemma absurd_small {R T tiny : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (small : Small (Fintype.card J) D L R T tiny)
    (μ t : J → qbar)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (intμ : ∀ j, IsIntegral ℤ ((D:qbar) * μ j))
    (intt : ∀ j, IsIntegral ℤ (t j))
    (refμ : ∀ σ : GQ, ∀ j, ‖σ (μ j)‖ ≤ R)
    (reft : ∀ σ : GQ, ∀ j, ‖σ (t j)‖ ≤ T)
    (bad : ∀ σ : GQ, ‖∑ j, (σ (t j) : ℂ) * Complex.exp (σ (μ j))‖ ≤ tiny) :
    False := by
  classical
  let S := univ.image μ
  have mem j : μ j ∈ S := mem_image_of_mem _ (mem_univ j)
  have hs : S.card ≤ Fintype.card J := card_image_le.trans card_univ.le
  obtain ⟨r,hrr,ne⟩ := nonvanish mem uniq hd L
  apply div_ne_zero ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))
  apply Shared.zero_of_conjugates_small
  · rw [Finset.sum_div]
    apply IsIntegral.sum
    intro j _
    rw [mul_div_assoc]
    apply (intt j).mul
    refine integral_entry ?_ (mem j) _ _
    simpa [S] using intμ
  intro σ
  let f := qbar.val.toRingHom.comp σ.toAlgHom.toRingHom
  have hm : S.card * L + r < (Fintype.card J + 1) * (L+1) := by
    rw [mul_add, mul_one]
    exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hs))
      (hrr.trans_le (Nat.le_succ_of_le hs))
  change ‖f _‖ < 1
  rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast, div_lt_one
    (Nat.cast_pos.mpr (Nat.factorial_pos L)), map_sum]
  simp_rw [map_mul, ← eval_map_apply, ← sumIDeriv_map]
  refine lt_of_le_of_lt (weighted hr (auxPoly_norm hr hd f ?_ hm.le)
    (lt_of_le_of_lt (natDegree_map_le.trans (auxPoly_degree r)) hm)
    (refμ σ) (reft σ) (bad σ)) small
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact refμ σ j

end TruthMines.Core.NumberTheory.Transcendence.Exponential.Hermite
