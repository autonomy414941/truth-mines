module

public import TruthMines.Results.SparseLehmer.Orbit
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Product bounds on the orbit

This is the arithmetic part of the Dobrowolski argument. We take products of
differences directly in the ring of algebraic integers. The same proof works
for divided differences, including the diagonal.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Polynomial Finset Real

variable {s : Finset O} {p : ℕ}

private lemma div_aeval_pow (P : ℤ[X]) {x : O} (hx : aeval x P = 0)
    (hp : p.Prime) : (p : O) ∣ aeval (x ^ p) P := by
  let I := Ideal.span {(p : O)}
  let r := (Ideal.Quotient.mk I).toIntAlgHom
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change r (aeval (x ^ p) P) = 0
  rcases subsingleton_or_nontrivial (O ⧸ I) with h | h
  · exact Subsingleton.elim _ _
  have : Fact p.Prime := ⟨hp⟩
  have hc : CharP (O ⧸ I) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [← aeval_algHom_apply, map_pow]
  change aeval ((frobenius (O ⧸ I) p).toIntAlgHom (r x)) P = _
  rw [aeval_algHom_apply, aeval_algHom_apply, hx, map_zero, map_zero]

lemma orbit_eval_div (P : ℤ[X]) (h : P.map (algebraMap ℤ O) = poly s)
    (hp : p.Prime) (x : O) (hx : x ∈ s) :
    (p : O) ∣ ∏ y ∈ s, (x ^ p - y) := by
  rw [← poly_aeval h]
  apply div_aeval_pow _ _ hp
  rw [poly_aeval h, prod_eq_zero hx (sub_self x)]

/-- A nonzero algebraic integer fixed by the full Galois group has
absolute value at least one at every embedding. -/
private lemma one_le_fixed (φ : O →+* ℂ) {x : O} (hx : x ≠ 0)
    (he : ∀ σ : G, act σ x = x) : 1 ≤ ‖φ x‖ := by
  obtain ⟨n, rfl⟩ := integer_of_fixed x he
  have hn : n ≠ 0 := fun h ↦ hx (by simp [h])
  rw [map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

theorem orbit_log_prod (hs : Orbit s) (φ : O →+* ℂ) :
    0 ≤ ∑ x ∈ s, log ‖φ x‖ := by
  have he (σ : G) : act σ (∏ x ∈ s, x) = ∏ x ∈ s, x := by
    rw [map_prod]
    exact hs.prod_act σ id
  have h := one_le_fixed φ (prod_ne_zero_iff.mpr (fun x hx ↦ hs.ne_zero hx)) he
  rw [map_prod, norm_prod] at h
  rw [← Real.log_prod (fun x hx ↦ norm_ne_zero_iff.mpr ((hs.unit x hx).map φ).ne_zero)]
  exact Real.log_nonneg h

/-- Each row carries the indicated integer divisor. Equivariance ensures
that their product after division is an ordinary nonzero rational integer. -/
theorem double_log_lower (hs : Orbit s) (φ : O →+* ℂ) (F : O → O → O)
    (he : ∀ (σ : G) x y, act σ (F x y) = F (act σ x) (act σ y))
    (hne : ∀ x ∈ s, ∀ y ∈ s, φ (F x y) ≠ 0)
    {n : ℕ} (hn : 0 < n) (hd : ∀ x ∈ s, (n : O) ∣ ∏ y ∈ s, F x y) :
    (#s : ℝ) * log n ≤ ∑ x ∈ s, ∑ y ∈ s, log ‖φ (F x y)‖ := by
  have hd' := prod_dvd_prod_of_dvd _ _ hd
  rw [prod_const] at hd'
  obtain ⟨q, hq⟩ := hd'
  have heq (σ : G) : act σ q = q := by
    apply mul_left_cancel₀ (pow_ne_zero #s (Nat.cast_ne_zero (R := O) |>.mpr hn.ne'))
    calc
      _ = act σ ((n : O) ^ #s * q) := by rw [map_mul, map_pow, map_natCast]
      _ = _ := by
        rw [← hq, map_prod]
        simp only [map_prod, he]
        calc
          _ = ∏ x ∈ s, ∏ y ∈ s, F (act σ x) y :=
            prod_congr rfl fun x _ ↦ hs.prod_act σ (F (act σ x))
          _ = _ := hs.prod_act σ (fun x ↦ ∏ y ∈ s, F x y)
  have hnz : ∀ x ∈ s, ∀ y ∈ s, ‖φ (F x y)‖ ≠ 0 :=
    fun x hx y hy ↦ norm_ne_zero_iff.mpr (hne x hx y hy)
  have hb : ∀ x ∈ s, ∏ y ∈ s, ‖φ (F x y)‖ ≠ 0 :=
    fun x hx ↦ prod_ne_zero_iff.mpr (hnz x hx)
  have heval : ∏ x ∈ s, ∏ y ∈ s, ‖φ (F x y)‖ = (n : ℝ) ^ #s * ‖φ q‖ := by
    have := congrArg (fun z ↦ ‖φ z‖) hq
    simpa only [map_prod, map_mul, map_pow, map_natCast, norm_prod, norm_mul, norm_pow,
      Complex.norm_natCast] using this
  have hq0 : q ≠ 0 := by
    intro hq0
    exact (prod_ne_zero_iff.mpr hb) (heval.trans (by simp [hq0]))
  have hq1 := one_le_fixed φ hq0 heq
  have hle : (n : ℝ) ^ #s ≤ ∏ x ∈ s, ∏ y ∈ s, ‖φ (F x y)‖ := by
    rw [heval]
    exact le_mul_of_one_le_right (by positivity) hq1
  have h := Real.log_le_log (by positivity) hle
  rw [Real.log_pow, Real.log_prod hb] at h
  exact h.trans_eq (sum_congr rfl fun x hx ↦ Real.log_prod (hnz x hx))

/-- The factor left after dividing the `n`-th power difference by the
original difference, defined also when the arguments agree. -/
def divided {R : Type*} [CommRing R] (n : ℕ) (x y : R) : R :=
  ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)

lemma map_divided {R S : Type*} [CommRing R] [CommRing S] {H : Type*}
    [FunLike H R S] [RingHomClass H R S] (f : H) (n : ℕ) (x y : R) :
    f (divided n x y) = divided n (f x) (f y) := by
  simp [divided, map_sum]

lemma divided_mul {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    divided n x y * (x - y) = x ^ n - y ^ n := geom_sum₂_mul _ _ _

lemma divided_self {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    divided n x x = n * x ^ (n - 1) := by
  unfold divided
  calc
    _ = ∑ _ ∈ range n, x ^ (n - 1) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.mp hi))]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma divided_nonzero (hs : Orbit s) (φ : O →+* ℂ) (hφ : Function.Injective φ)
    {n : ℕ} (hn : 0 < n) (hinj : Set.InjOn (fun a : O ↦ a ^ n) ↑s)
    (x : O) (hx : x ∈ s) (y : O) (hy : y ∈ s) :
    φ (divided n x y) ≠ 0 := by
  apply (map_ne_zero_iff _ hφ).mpr
  by_cases h : x = y
  · rw [h, divided_self]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ (hs.ne_zero hy))
  intro hz
  have he := divided_mul n x y
  rw [hz, zero_mul] at he
  exact h (hinj hx hy (sub_eq_zero.mp he.symm))

/-- If one conjugate is outside the unit circle, two different powers
of the orbit have no point in common. -/
lemma different_powers (hs : Orbit s) (φ : O →+* ℂ) (hφ : Function.Injective φ)
    (hbig : ∃ t ∈ s, 1 < ‖φ t‖) {a b : ℕ} (hab : a ≠ b)
    (x : O) (hx : x ∈ s) (y : O) (hy : y ∈ s) : φ (x ^ a - y ^ b) ≠ 0 := by
  obtain ⟨t, ht, htmax⟩ := exists_max_image s (fun t ↦ ‖φ t‖) hs.inhabited
  obtain ⟨u, hu, hub⟩ := hbig
  have ht1 := hub.trans_le (htmax u hu)
  have hlt : ∀ i j : ℕ, j < i → ∀ v ∈ s, ∀ w ∈ s, v ^ i ≠ w ^ j := by
    intro i j hji v hv w hw he
    obtain ⟨σ, hσ⟩ := hs.transitive v hv t ht
    have he' := congrArg (fun r ↦ ‖φ (act σ r)‖) he
    simp only [map_pow, norm_pow, hσ] at he'
    exact (pow_lt_pow_right₀ ht1 hji).not_ge (he'.le.trans
      (pow_le_pow_left₀ (norm_nonneg _) (htmax _ (hs.stable σ w hw)) _))
  rw [map_ne_zero_iff φ hφ, sub_ne_zero]
  rcases lt_or_gt_of_ne hab with h | h
  · exact (hlt b a h y hy x hx).symm
  · exact hlt a b h x hx y hy

end TruthMines.Results.SparseLehmer
