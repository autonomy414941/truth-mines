-- SPDX-License-Identifier: Apache-2.0
/-
Copyright 2026 Truth Mines Contributors.

# Uniform `(1, 2)`-weighted plane-curve and vertical-fibre bounds on degree-one del Pezzo surfaces

To execute the multi-prime sheared-Jacobian sieve on a smooth degree-`1` del Pezzo surface
`X : y² = x³ + g(u, v) x + h(u, v) ⊂ ℙ(1, 1, 2, 3)` projected to the affine `(1, 2)`-weighted
plane `𝔸²` via `proj (toSievePoint p) = ![u / v, x / v²]`, we establish a uniform upper bound
`#(locus proj s p) ≤ X ^ (K + 4)` across **all** prime curves `p ∈ ℚ[U, V]` of total degree `≤ d`:

1. **Height-bounded integer associate (`prime_curve_int_coeffs`)**: Whenever
   `#(locus proj s p) > (2 d + 1)²`, division-free elimination (`lift_relation`) and planar
   Bézout (`plane_bezout`) replace `p` by an associate `G = P_int.map ℚ` with integer
   coefficients bounded by `X ^ liftCost (2 * K) d` and identical zero locus.
2. **`(1, 2)`-weighted degree `w ≤ 1` (`vertical_fibre_dp1_bound`, `curve_wdeg_one_bound`)**:
   Every prime curve of `(1, 2)`-weight `≤ 1` has `w = 1` and defines a vertical line
   `u / v = u₀ / v₀`. By `OffAccumulatingDP1`, the Weierstrass fibre
   `Y² = X³ + g(u₀, v₀) X + h(u₀, v₀)` is smooth; `vertical_fibre_dp1_bound` applies
   `weierstrass_uniform_rational_points_le` at exponent `ε / 3` on projective height
   `H([x : y : 1]) ≤ c_{g, h} B³` in `ℙ²(ℚ)` to yield `O_{g, h, ε}(B^ε)` points per fibre, and
   `curve_wdeg_one_bound` instantiates `vertical_fibre_dp1_bound` at exponent `ε = 1` on
   `B = X ^ K` to obtain `≤ C_fib * X ^ K ≤ X ^ (K + 4)` for `X ≥ ⌈C_fib⌉₊ + 1`.
3. **`(1, 2)`-weighted degree `w ∈ {2, 3}` (`curve_wdeg_two_three_bound`)**: Writing
   `P_int = L(U) V - M(U)` (`deg L ≤ 1`, `deg M ≤ 3`) substitutes `x / v² = M(a) / L(a)` into the
   surface equation to yield `w_y² = H(a)` (`deg H ≤ 10`), where `H` is non-square in `ℚ[T]`
   (by `OffAccumulatingDP1` when `w = 2`, and unconditionally when `w = 3` by odd degree `9` or
   coprime simple root of `L`). Newton–Hensel square-root lifting in `(ℤ / q^L ℤ)[T]` and
   monomial determinants at primes `q ∈ (X ^ (K + 2), X ^ (K + 3)]` give `# ≤ X ^ (K + 4)`.
4. **`(1, 2)`-weighted degree `w ≥ 4` (`curve_wdeg_ge_four_bound`)**: Newton–Hensel implicit
   lifting of `P_int(a, b) = 0` in `(ℤ / q^L ℤ)[T]` combined with the `(1, 2)`-weighted L-shaped
   monomial basis avoiding the leading monomial of `P_int` produces a non-multiple auxiliary
   polynomial `R` of bounded degree on each mod-`q` residue class, and `plane_bezout` gives
   `# ≤ X ^ (K + 4)` (also bounding the `y = 0` branch locus `branch_locus_dp1_bound`).
-/

import TruthMines.DelPezzoDegreeOne.Model
import TruthMines.DelPezzoDegreeOne.WeierstrassFibre.UniformWeierstrassPoints
import TruthMines.Core.NumberTheory.SurfaceSieve.ShearedJacobian
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

open Real Finset Filter MvPolynomial NumberField
  TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical BigOperators
noncomputable section

namespace TruthMines.DelPezzoDegreeOne

/-! ## Squared-scale chart wrapper and separating linear label -/

/-- Squared-scale wrapper matching `SieveBatch` at sieve exponent `2 * K` (`Nat.sqrt (X ^ (2 * K)) = X ^ K`). -/
def ChartDP1Sq (g h : BinaryForm) (B₂ : ℕ) (pt : Point) : Prop :=
  ChartDP1 g h (Nat.sqrt B₂) pt

lemma chartDP1Sq_pow_two_mul (g h : BinaryForm) (X K : ℕ) (pt : Point) :
    ChartDP1Sq g h (X ^ (2 * K)) pt ↔ ChartDP1 g h (X ^ K) pt := by
  rw [ChartDP1Sq, mul_comm 2 K, pow_mul, sq, Nat.sqrt_eq]

abbrev labelDP1 (X K : ℕ) (pt : Point) : Label :=
  slopeLabel (fun z => z 2) X (2 * K) pt

def labelCostDP1 (K : ℕ) (g h : BinaryForm) : ℕ :=
  max (5 * K + dp1SumCoeff g h) (8 * K + 3)

lemma zeroTwoSieve_small_pow {X K : ℕ} {p : DP1Point} (h : WeightedSmallDP1 (X ^ K) p) :
    Small (X ^ (2 * K)) (zeroTwoSieve (toSievePoint p)) := by
  have hs := zeroTwoSieve_small h
  rwa [← pow_mul, mul_comm K 2] at hs

lemma labelDP1_good {g h : BinaryForm} (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {X K : ℕ} (hX : 3 ≤ X) {s : Finset Point}
    (hs : ∀ pt ∈ s, ChartDP1 g h (X ^ K) pt) (hi : Set.InjOn proj s) :
    Good X (labelCostDP1 K g h) (labelDP1 X K) s := by
  have hpos : 0 < X := by omega
  have hdet_eq (x y : Point) :
      (labelDP1 X K x).det (labelDP1 X K y) =
        cross (zeroTwoSieve x) (zeroTwoSieve y) 0 +
          slope X (2 * K) * cross (zeroTwoSieve x) (zeroTwoSieve y) 1 := by
    rw [slopeLabel_det]
    simp [cross, zeroTwoSieve]
  constructor
  · intro x hx
    obtain ⟨p, rfl, hv, hy, hsm, hon, _, _⟩ := hs x hx
    have hv2_ne : (toSievePoint p) 3 ≠ 0 := by
      change (p 1) ^ 2 ≠ 0
      exact pow_ne_zero 2 (by omega)
    have hy_ne : (toSievePoint p) 2 ≠ 0 := hy
    refine ⟨mul_ne_zero hv2_ne hy_ne, ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right hpos (le_max_left _ _))
    rw [show (labelDP1 X K (toSievePoint p)).guard = (p 1) ^ 2 * (p 3) by
      simp [labelDP1, slopeLabel, Label.guard, toSievePoint], Int.natAbs_mul, Int.natAbs_pow]
    have hv2_le : (p 1).natAbs ^ 2 ≤ X ^ (2 * K) := by
      calc (p 1).natAbs ^ 2 ≤ (X ^ K) ^ 2 := Nat.pow_le_pow_left hsm.2.1 2
        _ = X ^ (2 * K) := by rw [← pow_mul]; ring_nf
    have hy_le : (p 3).natAbs ≤ dp1SumCoeff g h * (X ^ K) ^ 3 :=
      y_dp1_natAbs_le hg hh hsm hon
    have hc_pow : dp1SumCoeff g h ≤ X ^ dp1SumCoeff g h :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ X) _)
    calc
      (p 1).natAbs ^ 2 * (p 3).natAbs
          ≤ X ^ (2 * K) * (dp1SumCoeff g h * (X ^ K) ^ 3) := Nat.mul_le_mul hv2_le hy_le
      _ ≤ X ^ (2 * K) * (X ^ dp1SumCoeff g h * (X ^ K) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc_pow)
      _ = X ^ (5 * K + dp1SumCoeff g h) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
  · intro x hx y hy hn
    obtain ⟨px, rfl, hvx, _, hsmx, _, _, _⟩ := hs x hx
    obtain ⟨py, rfl, hvy, _, hsmy, _, _, _⟩ := hs y hy
    rw [hdet_eq]
    have hz3x : (zeroTwoSieve (toSievePoint px)) 3 ≠ 0 := by
      change (px 1) ^ 2 ≠ 0; exact pow_ne_zero 2 (by omega)
    have hz3y : (zeroTwoSieve (toSievePoint py)) 3 ≠ 0 := by
      change (py 1) ^ 2 ≠ 0; exact pow_ne_zero 2 (by omega)
    have hproj_ne : proj (zeroTwoSieve (toSievePoint px)) ≠
        proj (zeroTwoSieve (toSievePoint py)) := by
      rw [zeroTwoSieve_proj, zeroTwoSieve_proj]
      exact fun e => hn (hi hx hy e)
    have hsm_zx := zeroTwoSieve_small_pow hsmx
    have hsm_zy := zeroTwoSieve_small_pow hsmy
    refine ⟨slope_cross_ne hX hsm_zx hsm_zy hz3x hz3y hproj_ne, ?_⟩
    refine (slope_cross_natAbs_le (by omega) hsm_zx hsm_zy).trans ?_
    rw [show 4 * (2 * K) + 3 = 8 * K + 3 by ring]
    exact Nat.pow_le_pow_right hpos (le_max_right _ _)

/-! ## Prime covers, `ℤ / q^L ℤ` polynomial determinant vanishing, and Hensel lifting -/

private lemma cover_sharp {X K k : ℕ} (hX : 2 ≤ X) (hk : k + 1 ≤ X)
    (hh : 4 * X ^ (K + 2) ≤ (X ^ (K + 3)).primeCounting) :
    ∃ t : Finset ℕ, #t = k + 1 ∧
      (∀ q ∈ t, q.Prime ∧ X ^ (K + 2) < q ∧ q ≤ X ^ (K + 3)) ∧
      ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ X ^ k → ∃ q ∈ t, ¬ (q : ℤ) ∣ z := by
  obtain ⟨u, hu, hu'⟩ := fresh_primes hh ∅ (by simp)
  have he : X ≤ X ^ (K + 2) := Nat.le_self_pow (by omega) _
  obtain ⟨t, ht, ht'⟩ := exists_subset_card_eq ((hk.trans he).trans hu.ge)
  refine ⟨t, ht', fun q hq => ?_, fun z hz hb => ?_⟩
  · obtain ⟨hp, hl, hb, _⟩ := hu' q (ht hq)
    exact ⟨hp, hl, hb⟩
  · by_contra! h
    have hc := large_divisors hX hz hb t (fun q hq =>
      ⟨(hu' q (ht hq)).1, he.trans (hu' q (ht hq)).2.1.le, h q hq⟩)
    omega

private lemma zmod_inv_of_not_dvd {q : ℕ} (hq : q.Prime) (L : ℕ) {z : ℤ}
    (hnd : ¬ (q : ℤ) ∣ z) :
    ∃ w : ZMod (q ^ L), (z : ZMod (q ^ L)) * w = 1 := by
  have hco : IsCoprime (q : ℤ) z :=
    (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr hnd
  obtain ⟨a, b, hab⟩ := (hco.pow_left : IsCoprime ((q : ℤ) ^ L) z)
  refine ⟨(b : ZMod (q ^ L)), ?_⟩
  have hcast := congrArg (Int.castRingHom (ZMod (q ^ L))) hab
  have hqL : (((q : ℤ) ^ L : ℤ) : ZMod (q ^ L)) = 0 := by
    have h0 : ((q ^ L : ℕ) : ZMod (q ^ L)) = 0 := ZMod.natCast_self (q ^ L)
    exact_mod_cast h0
  simp only [map_add, map_mul, map_one, Int.coe_castRingHom] at hcast
  rw [hqL, mul_zero, zero_add, mul_comm] at hcast
  exact hcast

private lemma finset_sum_ge_binom :
    ∀ (n : ℕ) (s : Finset ℕ), #s = n → n * (n - 1) ≤ 2 * ∑ a ∈ s, a
  | 0, _, _ => by simp
  | n + 1, s, hs => by
    have hs_ne : s.Nonempty := card_pos.mp (by omega)
    let m := s.max' hs_ne
    have hm : m ∈ s := max'_mem s hs_ne
    let s' := s.erase m
    have hs'_card : #s' = n := by
      dsimp [s']
      rw [card_erase_of_mem hm, hs]
      rfl
    have hsub : s' ⊆ range m := by
      intro a ha
      obtain ⟨hne, has⟩ := mem_erase.mp ha
      exact mem_range.mpr (lt_of_le_of_ne (le_max' s a has) hne)
    have hn_le_m : n ≤ m := by
      simpa [hs'_card] using card_le_card hsub
    have hih := finset_sum_ge_binom n s' hs'_card
    have hsum : ∑ a ∈ s, a = m + ∑ a ∈ s', a := (add_sum_erase s id hm).symm
    rw [hsum]
    have hstep : (n + 1) * n ≤ 2 * n + n * (n - 1) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring_nf
        omega
    calc
      (n + 1) * (n + 1 - 1) = (n + 1) * n := by simp
      _ ≤ 2 * n + n * (n - 1) := hstep
      _ ≤ 2 * m + 2 * ∑ a ∈ s', a := Nat.add_le_add (Nat.mul_le_mul_left 2 hn_le_m) hih
      _ = 2 * (m + ∑ a ∈ s', a) := (mul_add 2 m _).symm

private lemma det_natAbs_le {N B : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (hM : ∀ i j, (M i j).natAbs ≤ B) :
    (M.det).natAbs ≤ N.factorial * B ^ N := by
  have hprod_abs : ∀ (s : Finset (Fin N)) (f : Fin N → ℤ),
      (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs :=
    fun s f => Finset.cons_induction (by simp) (fun a t hat ih => by
      rw [prod_cons hat, prod_cons hat, Int.natAbs_mul, ih]) s
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hterm (σ : Equiv.Perm (Fin N)) (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin N)))) :
      (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs ≤ B ^ N := by
    have h1 : (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs =
        ∏ i : Fin N, (M (σ i) i).natAbs := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [Units.smul_def, hs, hprod_abs]
    rw [h1]
    calc
      ∏ i : Fin N, (M (σ i) i).natAbs ≤ ∏ _i : Fin N, B := by
        gcongr with i _
        exact hM (σ i) i
      _ = B ^ N := by simp
  calc
    ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin N))),
        (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs
        ≤ ∑ _σ ∈ (univ : Finset (Equiv.Perm (Fin N))), B ^ N := sum_le_sum hterm
    _ = N.factorial * B ^ N := by simp [Fintype.card_perm]

private lemma zmod_poly_det_vanish {q N : ℕ}
    (_u₀ : ZMod (q ^ (N * (N - 1) / 2)))
    (ξ : Fin N → ZMod (q ^ (N * (N - 1) / 2)))
    (Q : Fin N → Polynomial (ZMod (q ^ (N * (N - 1) / 2)))) :
    let L := N * (N - 1) / 2
    let R := ZMod (q ^ L)
    (Matrix.of (fun i j : Fin N => (Q j).eval ((q : R) * ξ i))).det = 0 := by
  dsimp only
  by_cases hN : N ≤ 1
  · have hL0 : N * (N - 1) / 2 = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl <;> decide
    have : Subsingleton (ZMod (q ^ (N * (N - 1) / 2))) := by
      rw [hL0, pow_zero]
      infer_instance
    exact Subsingleton.elim _ _
  let L := N * (N - 1) / 2
  let R := ZMod (q ^ L)
  have hqL_zero : (q : R) ^ L = 0 := by
    have h0 : ((q ^ L : ℕ) : R) = 0 := ZMod.natCast_self (q ^ L)
    rwa [Nat.cast_pow] at h0
  let δ (i : Fin N) : R := (q : R) * ξ i
  have hδ_pow_zero (i : Fin N) (k : ℕ) (hk : L ≤ k) : δ i ^ k = 0 := by
    dsimp [δ]
    rw [mul_pow, show k = L + (k - L) by omega, pow_add (q : R) L (k - L), hqL_zero]
    simp
  have heval_trunc (i j : Fin N) :
      (Q j).eval (δ i) = ∑ k : Fin L, (Q j).coeff k.val * δ i ^ k.val := by
    rw [Polynomial.eval_eq_sum_range]
    let B := max L ((Q j).natDegree + 1)
    have h1 : ∑ k ∈ range ((Q j).natDegree + 1), (Q j).coeff k * δ i ^ k =
        ∑ k ∈ range B, (Q j).coeff k * δ i ^ k := by
      refine sum_subset (range_mono (le_max_right _ _)) fun k _ hnot => ?_
      rw [mem_range, not_lt] at hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    have h2 : ∑ k ∈ range L, (Q j).coeff k * δ i ^ k =
        ∑ k ∈ range B, (Q j).coeff k * δ i ^ k := by
      refine sum_subset (range_mono (le_max_left _ _)) fun k _ hnot => ?_
      rw [mem_range, not_lt] at hnot
      rw [hδ_pow_zero i k hnot, mul_zero]
    rw [h1, ← h2, ← Fin.sum_univ_eq_sum_range]
  let c (k : Fin L) : Fin N → R := fun j => (Q j).coeff k.val
  let M : Matrix (Fin N) (Fin N) R := Matrix.of (fun i j => (Q j).eval (δ i))
  have hrow : (M : Fin N → Fin N → R) =
      fun i => ∑ k ∈ (univ : Finset (Fin L)), (δ i ^ k.val) • c k := by
    ext i j
    simp only [M, c, Matrix.of_apply, heval_trunc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun k _ => mul_comm _ _
  change (Matrix.detRowAlternating : AlternatingMap R (Fin N → R) R (Fin N)) M = 0
  rw [hrow]
  change (Matrix.detRowAlternating : AlternatingMap R (Fin N → R) R (Fin N)).toMultilinearMap
    (fun i => ∑ k ∈ (univ : Finset (Fin L)), (δ i ^ k.val) • c k) = 0
  rw [MultilinearMap.map_sum_finset]
  refine sum_eq_zero fun κ _ => ?_
  have hsmul :
      (Matrix.detRowAlternating : AlternatingMap R (Fin N → R) R (Fin N)).toMultilinearMap
        (fun i => (δ i ^ (κ i).val) • c (κ i)) =
      (∏ i : Fin N, δ i ^ (κ i).val) *
        Matrix.detRowAlternating (fun i => c (κ i)) := by
    simpa using
      (Matrix.detRowAlternating : AlternatingMap R (Fin N → R) R (Fin N)).toMultilinearMap.map_smul_univ
        (fun i => δ i ^ (κ i).val) (fun i => c (κ i))
  rw [hsmul]
  by_cases hinj : Function.Injective κ
  · have hinj_val : Function.Injective (fun i : Fin N => (κ i).val) :=
      Fin.val_injective.comp hinj
    have hcard : #((univ : Finset (Fin N)).image (fun i : Fin N => (κ i).val)) = N := by
      rw [card_image_of_injective _ hinj_val, card_univ, Fintype.card_fin]
    have hsum_ge : L ≤ ∑ i : Fin N, (κ i).val := by
      have hb := finset_sum_ge_binom N _ hcard
      rw [sum_image (fun x _ y _ h => hinj_val h)] at hb
      dsimp [L]
      omega
    have hprod_zero : (∏ i : Fin N, δ i ^ (κ i).val) = 0 := by
      calc
        ∏ i : Fin N, δ i ^ (κ i).val
            = ∏ i : Fin N, ((q : R) ^ (κ i).val * ξ i ^ (κ i).val) := by
                refine prod_congr rfl fun i _ => ?_
                dsimp [δ]
                rw [mul_pow]
        _ = ((q : R) ^ ∑ i : Fin N, (κ i).val) * ∏ i : Fin N, ξ i ^ (κ i).val := by
                rw [prod_mul_distrib, prod_pow_eq_pow_sum]
        _ = 0 := by
                rw [show (∑ i : Fin N, (κ i).val) = L + ((∑ i : Fin N, (κ i).val) - L) by omega,
                  pow_add, hqL_zero, zero_mul, zero_mul]
    rw [hprod_zero, zero_mul]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i₁, i₂, hκ_eq, hne⟩ := hinj
    have halt0 : Matrix.detRowAlternating (fun i => c (κ i)) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq (fun i => c (κ i))
        (by simp [hκ_eq]) hne
    rw [halt0, mul_zero]

private lemma hensel_sqrt_poly {R : Type} [CommRing R]
    (H : Polynomial R) (y₀ u_inv qR : R) (hu : 2 * y₀ * u_inv = 1)
    (L : ℕ) :
    ∃ P : Polynomial R,
      ∀ (ξ y ζ : R), y - y₀ = qR * ζ → y ^ 2 = H.eval (qR * ξ) →
        (∃ α : R, P.eval (qR * ξ) - y₀ = qR * α) ∧
        (∃ β : R, y ^ 2 - (P.eval (qR * ξ)) ^ 2 = qR ^ (L + 1) * β) := by
  induction L with
  | zero =>
    refine ⟨Polynomial.C y₀, fun ξ y ζ hy _ => ⟨⟨0, by simp⟩, ?_⟩⟩
    refine ⟨ζ * (y + y₀), ?_⟩
    simp only [Polynomial.eval_C]
    have hy' : y = y₀ + qR * ζ := by linear_combination hy
    rw [hy']
    ring
  | succ m ih =>
    obtain ⟨Pm, hPm⟩ := ih
    let Pnext : Polynomial R := Pm + Polynomial.C u_inv * (H - Pm ^ 2)
    refine ⟨Pnext, fun ξ y ζ hy hH => ?_⟩
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := hPm ξ y ζ hy hH
    let pm := Pm.eval (qR * ξ)
    have hpn_val : Pnext.eval (qR * ξ) = pm + u_inv * (y ^ 2 - pm ^ 2) := by
      simp [Pnext, pm, hH]
    refine ⟨⟨α + u_inv * qR ^ m * β, ?_⟩, ⟨β * (-2 * u_inv * α - u_inv ^ 2 * qR ^ m * β), ?_⟩⟩
    · rw [hpn_val]
      calc
        pm + u_inv * (y ^ 2 - pm ^ 2) - y₀
            = (pm - y₀) + u_inv * (y ^ 2 - pm ^ 2) := by ring
        _ = qR * α + u_inv * (qR ^ (m + 1) * β) := by rw [hα, hβ]
        _ = qR * (α + u_inv * qR ^ m * β) := by rw [pow_succ']; ring
    · rw [hpn_val]
      have hdiff : y ^ 2 - (pm + u_inv * (y ^ 2 - pm ^ 2)) ^ 2 =
          (y ^ 2 - pm ^ 2) *
            ((1 - 2 * y₀ * u_inv) - 2 * u_inv * (pm - y₀) - u_inv ^ 2 * (y ^ 2 - pm ^ 2)) := by
        ring
      rw [hdiff, hu, sub_self, zero_sub, hα, hβ]
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ qR (m + 1)]
      ring

private lemma poly_taylor_second {R : Type} [CommRing R] (Ψ : Polynomial R) (x δ : R) :
    ∃ rem : R, Ψ.eval (x + δ) = Ψ.eval x + Ψ.derivative.eval x * δ + δ ^ 2 * rem := by
  induction Ψ using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨rp, hrp⟩ := hp
    obtain ⟨rq, hrq⟩ := hq
    refine ⟨rp + rq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hrp, hrq]
    ring
  | monomial n c =>
    have hpow : ∀ k : ℕ, ∃ r : R, (x + δ) ^ k = x ^ k + (k : R) * x ^ (k - 1) * δ + δ ^ 2 * r := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨rk, hrk⟩ := ih
        cases k with
        | zero => exact ⟨0, by simp⟩
        | succ m =>
          refine ⟨((m + 1 : ℕ) : R) * x ^ m + (x + δ) * rk, ?_⟩
          rw [pow_succ (x + δ) (m + 1), hrk]
          simp only [Nat.add_sub_cancel]
          push_cast
          rw [pow_succ x m]
          ring
    obtain ⟨rn, hrn⟩ := hpow n
    refine ⟨c * rn, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, hrn]
    ring

private def evalBivPoly {R : Type} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (P₀ P₁ : Polynomial R) : Polynomial R :=
  eval₂ Polynomial.C ![P₀, P₁] F

private lemma evalBivPoly_eval {R : Type} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (P₀ P₁ : Polynomial R) (t : R) :
    (evalBivPoly F P₀ P₁).eval t = eval ![P₀.eval t, P₁.eval t] F := by
  unfold evalBivPoly
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [eval₂_mul, Polynomial.eval_mul, map_mul, hp, eval₂_X, eval_X]
    fin_cases j <;> rfl

private lemma derivative_evalBivPoly_C_X {R : Type} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (a : R) :
    (evalBivPoly F (Polynomial.C a) Polynomial.X).derivative =
      evalBivPoly (pderiv 1 F) (Polynomial.C a) Polynomial.X := by
  unfold evalBivPoly
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [eval₂_mul, pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, Polynomial.derivative_mul, hp,
      eval₂_X]
    fin_cases j <;> simp [pderiv_X]

private lemma mv_eval_mod_q {R : Type} [CommRing R]
    (P : MvPolynomial (Fin 2) R) {a₁ a₂ b₁ b₂ qR u₁ u₂ : R}
    (ha : a₁ - a₂ = qR * u₁) (hb : b₁ - b₂ = qR * u₂) :
    ∃ γ : R, eval ![a₁, b₁] P - eval ![a₂, b₂] P = qR * γ := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨γ₁, hγ₁⟩ := hp
    obtain ⟨γ₂, hγ₂⟩ := hq
    exact ⟨γ₁ + γ₂, by simp only [map_add]; linear_combination hγ₁ + hγ₂⟩
  | mul_X p j hp =>
    obtain ⟨γ, hγ⟩ := hp
    fin_cases j
    · refine ⟨γ * a₁ + eval ![a₂, b₂] p * u₁, ?_⟩
      rw [map_mul, map_mul, eval_X, eval_X]
      change eval ![a₁, b₁] p * a₁ - eval ![a₂, b₂] p * a₂ = _
      linear_combination a₁ * hγ + eval ![a₂, b₂] p * ha
    · refine ⟨γ * b₁ + eval ![a₂, b₂] p * u₂, ?_⟩
      rw [map_mul, map_mul, eval_X, eval_X]
      change eval ![a₁, b₁] p * b₁ - eval ![a₂, b₂] p * b₂ = _
      linear_combination b₁ * hγ + eval ![a₂, b₂] p * hb

private lemma hensel_implicit_poly {R : Type} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (a₀ b₀ u_inv qR : R)
    (hu : eval ![a₀, b₀] (pderiv 1 F) * u_inv = 1) (L : ℕ) :
    ∃ Q : Polynomial R,
      ∀ (ξ b ζ : R), b - b₀ = qR * ζ → eval ![a₀ + qR * ξ, b] F = 0 →
        (∃ α : R, Q.eval (qR * ξ) - b₀ = qR * α) ∧
        (∃ β : R, b - Q.eval (qR * ξ) = qR ^ (L + 1) * β) := by
  induction L with
  | zero =>
    refine ⟨Polynomial.C b₀, fun ξ b ζ hb _ => ⟨⟨0, by simp⟩, ⟨ζ, ?_⟩⟩⟩
    simpa using hb
  | succ m ih =>
    obtain ⟨Qm, hQm⟩ := ih
    let Qnext : Polynomial R :=
      Qm - Polynomial.C u_inv * evalBivPoly F (Polynomial.C a₀ + Polynomial.X) Qm
    refine ⟨Qnext, fun ξ b ζ hb hF0 => ?_⟩
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := hQm ξ b ζ hb hF0
    let a := a₀ + qR * ξ
    let qm := Qm.eval (qR * ξ)
    let Δ := b - qm
    have hqn_val : Qnext.eval (qR * ξ) = qm - u_inv * eval ![a, qm] F := by
      dsimp [Qnext, qm, a]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, evalBivPoly_eval]
      simp
    let Ψ : Polynomial R := evalBivPoly F (Polynomial.C a) Polynomial.X
    obtain ⟨rem, hrem⟩ := poly_taylor_second Ψ qm Δ
    have hΨ_b : Ψ.eval (qm + Δ) = 0 := by
      have hqmΔ : qm + Δ = b := by dsimp [Δ]; ring
      rw [hqmΔ]
      dsimp [Ψ]
      rw [evalBivPoly_eval]
      simpa [a] using hF0
    have hΨ_qm : Ψ.eval qm = eval ![a, qm] F := by
      dsimp [Ψ]; rw [evalBivPoly_eval]; simp
    have hΨ'_qm : Ψ.derivative.eval qm = eval ![a, qm] (pderiv 1 F) := by
      dsimp [Ψ]
      rw [derivative_evalBivPoly_C_X, evalBivPoly_eval]
      simp
    rw [hΨ_b, hΨ_qm, hΨ'_qm] at hrem
    have hF_qm : eval ![a, qm] F = -(eval ![a, qm] (pderiv 1 F) * Δ + Δ ^ 2 * rem) := by
      linear_combination -hrem
    obtain ⟨γ, hγ⟩ := mv_eval_mod_q (pderiv 1 F) (a₁ := a) (a₂ := a₀) (b₁ := qm) (b₂ := b₀)
      (u₁ := ξ) (u₂ := α) (by dsimp [a]; ring) hα
    have hderiv_qm : eval ![a, qm] (pderiv 1 F) = eval ![a₀, b₀] (pderiv 1 F) + qR * γ := by
      linear_combination hγ
    refine ⟨⟨α + u_inv * (eval ![a, qm] (pderiv 1 F) * (qR ^ m * β) +
      qR ^ (2 * m + 1) * β ^ 2 * rem), ?_⟩,
      ⟨β * (-γ * u_inv - u_inv * qR ^ m * β * rem), ?_⟩⟩
    · rw [hqn_val, hF_qm]
      have hΔ : Δ = qR ^ (m + 1) * β := hβ
      calc qm - u_inv * -(eval ![a, qm] (pderiv 1 F) * Δ + Δ ^ 2 * rem) - b₀
          = (qm - b₀) + u_inv * (eval ![a, qm] (pderiv 1 F) * Δ + Δ ^ 2 * rem) := by ring
        _ = qR * α + u_inv * (eval ![a, qm] (pderiv 1 F) * (qR ^ (m + 1) * β) +
              (qR ^ (m + 1) * β) ^ 2 * rem) := by rw [hα, hΔ]
        _ = qR * (α + u_inv * (eval ![a, qm] (pderiv 1 F) * (qR ^ m * β) +
              qR ^ (2 * m + 1) * β ^ 2 * rem)) := by
              have hpow2 : (qR ^ (m + 1)) ^ 2 = qR * qR ^ (2 * m + 1) := by
                rw [← pow_mul, show (m + 1) * 2 = 1 + (2 * m + 1) by ring, pow_add, pow_one]
              rw [mul_pow, hpow2, pow_succ' qR m]
              ring
    · rw [hqn_val, hF_qm]
      have hstep : b - (qm - u_inv * -(eval ![a, qm] (pderiv 1 F) * Δ + Δ ^ 2 * rem)) =
          Δ * ((1 - eval ![a, qm] (pderiv 1 F) * u_inv) - u_inv * Δ * rem) := by
        dsimp [Δ]; ring
      rw [hstep, hderiv_qm]
      have h1 : 1 - (eval ![a₀, b₀] (pderiv 1 F) + qR * γ) * u_inv = -qR * (γ * u_inv) := by
        linear_combination -hu
      rw [h1]
      have hΔ : Δ = qR ^ (m + 1) * β := hβ
      rw [hΔ, show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ qR (m + 1), pow_succ' qR m]
      ring

private lemma kernel_from_vanishing_dets {α : Type} {N : ℕ} (S : Finset α)
    (ψ : α → Fin N → ℚ)
    (hdet : ∀ x : Fin N → α, (∀ i, x i ∈ S) →
      (Matrix.of (fun i j => ψ (x i) j)).det = 0) :
    ∃ c : Fin N → ℚ, c ≠ 0 ∧ ∀ x ∈ S, ∑ j : Fin N, c j * ψ x j = 0 := by
  let Im : Set (Fin N → ℚ) := ψ '' (S : Set α)
  have hIm_fin : Im.Finite := S.finite_toSet.image ψ
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent ℚ Im
  have hB_fin : B.Finite := hIm_fin.subset hB_sub
  let _ : Fintype B := hB_fin.fintype
  have hB_le : Fintype.card B ≤ N := by
    simpa [Module.finrank_pi] using hB_li.fintype_card_le_finrank
  have hB_lt : Fintype.card B < N := by
    refine lt_of_le_of_ne hB_le fun hcard => ?_
    let e : Fin N ≃ B := (Fintype.equivFinOfCardEq hcard).symm
    have hmem (i : Fin N) : (e i).val ∈ Im := hB_sub (e i).property
    choose x hxS hxψ using hmem
    let A : Matrix (Fin N) (Fin N) ℚ := Matrix.of (fun i j => ψ (x i) j)
    have hA_det : A.det = 0 := hdet x hxS
    have hAT_det : A.transpose.det = 0 := by rw [Matrix.det_transpose, hA_det]
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAT_det
    have hli_fin : LinearIndependent ℚ (fun i : Fin N => ψ (x i)) := by
      have hc := hB_li.comp e e.injective
      convert hc using 1
      ext i j
      exact hxψ i ▸ rfl
    have hcomb : ∑ i : Fin N, w i • ψ (x i) = 0 := by
      ext j
      have hj := congrFun hw0 j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
        Pi.zero_apply] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    exact hw_ne (funext (Fintype.linearIndependent_iff.mp hli_fin w hcomb))
  let eB : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let Mpad : Matrix (Fin N) (Fin N) ℚ :=
    Matrix.of fun i j =>
      if hi : i.val < Fintype.card B then (eB ⟨i.val, hi⟩).val j else 0
  have hMpad_det : Mpad.det = 0 := by
    let iLast : Fin N := ⟨Fintype.card B, hB_lt⟩
    exact Matrix.det_eq_zero_of_row_eq_zero iLast fun j => by
      simp [Mpad, iLast]
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMpad_det
  refine ⟨c, hc_ne, fun x hx => ?_⟩
  let φ : (Fin N → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ j : Fin N, c j * v j
      map_add' := fun v₁ v₂ => by simp [mul_add, sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        refine sum_congr rfl fun j _ => by ring }
  have hB_ker : B ⊆ (LinearMap.ker φ : Set (Fin N → ℚ)) := by
    intro v hv
    have hrow0 := congrFun hc0
      ⟨(eB.symm ⟨v, hv⟩).val, (eB.symm ⟨v, hv⟩).isLt.trans hB_lt⟩
    simp only [Matrix.mulVec, dotProduct, Mpad, Matrix.of_apply,
      (eB.symm ⟨v, hv⟩).isLt, dite_true, Fin.eta, Equiv.apply_symm_apply,
      Pi.zero_apply] at hrow0
    change ∑ j : Fin N, c j * v j = 0
    simpa only [mul_comm] using hrow0
  have hspan_ker : Submodule.span ℚ Im ≤ LinearMap.ker φ := by
    rw [← hB_span]
    exact Submodule.span_le.mpr hB_ker
  have hx_mem : ψ x ∈ Submodule.span ℚ Im :=
    Submodule.subset_span ⟨x, hx, rfl⟩
  exact hspan_ker hx_mem

private lemma poly_nonsquare_rel_ne_zero {g A B : Polynomial ℚ}
    (hg : ∀ Q : Polynomial ℚ, g ≠ Q ^ 2) (hAB : A ≠ 0 ∨ B ≠ 0) :
    A ^ 2 - g * B ^ 2 ≠ 0 := by
  intro hzero
  have heq : A ^ 2 = g * B ^ 2 := sub_eq_zero.mp hzero
  by_cases hB0 : B = 0
  · rw [hB0, zero_pow (by decide), mul_zero] at heq
    have hA0 : A = 0 := sq_eq_zero_iff.mp heq
    rcases hAB with hA | hB
    · exact hA hA0
    · exact hB hB0
  · let D := EuclideanDomain.gcd A B
    have hD_ne : D ≠ 0 := fun hD =>
      hB0 ((EuclideanDomain.gcd_eq_zero_iff.mp hD).2)
    obtain ⟨A₁, hA₁⟩ := EuclideanDomain.gcd_dvd_left A B
    obtain ⟨B₁, hB₁⟩ := EuclideanDomain.gcd_dvd_right A B
    have hbez : D * 1 = D * (EuclideanDomain.gcdA A B * A₁ + EuclideanDomain.gcdB A B * B₁) := by
      calc
        D * 1 = D := mul_one D
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
            EuclideanDomain.gcd_eq_gcd_ab A B
        _ = (D * A₁) * EuclideanDomain.gcdA A B + (D * B₁) * EuclideanDomain.gcdB A B := by
            rw [← hA₁, ← hB₁]
        _ = D * (EuclideanDomain.gcdA A B * A₁ + EuclideanDomain.gcdB A B * B₁) := by ring
    have hcop : IsCoprime A₁ B₁ :=
      ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B,
        (mul_left_cancel₀ hD_ne hbez).symm⟩
    have heq₁ : A₁ ^ 2 = g * B₁ ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hD_ne)
      calc
        D ^ 2 * A₁ ^ 2 = (D * A₁) ^ 2 := by ring
        _ = A ^ 2 := by rw [← hA₁]
        _ = g * B ^ 2 := heq
        _ = g * (D * B₁) ^ 2 := by rw [← hB₁]
        _ = D ^ 2 * (g * B₁ ^ 2) := by ring
    obtain ⟨u, v, huv⟩ := hcop.pow (m := 2) (n := 2)
    have hunit_B₁ : IsUnit B₁ := by
      refine isUnit_iff_exists_inv.mpr ⟨B₁ * (u * g + v), ?_⟩
      calc
        B₁ * (B₁ * (u * g + v)) = u * (g * B₁ ^ 2) + v * B₁ ^ 2 := by ring
        _ = u * A₁ ^ 2 + v * B₁ ^ 2 := by rw [← heq₁]
        _ = 1 := huv
    obtain ⟨r, hr_unit, hr_eq⟩ := Polynomial.isUnit_iff.mp hunit_B₁
    have hr_ne : r ≠ 0 := hr_unit.ne_zero
    apply hg (Polynomial.C r⁻¹ * A₁)
    have hCr : Polynomial.C r * Polynomial.C r⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hr_ne, Polynomial.C_1]
    calc
      g = g * 1 := (mul_one g).symm
      _ = g * (Polynomial.C r * Polynomial.C r⁻¹) ^ 2 := by rw [hCr, one_pow]
      _ = (g * (Polynomial.C r) ^ 2) * (Polynomial.C r⁻¹) ^ 2 := by ring
      _ = (g * B₁ ^ 2) * (Polynomial.C r⁻¹) ^ 2 := by rw [hr_eq]
      _ = A₁ ^ 2 * (Polynomial.C r⁻¹) ^ 2 := by rw [← heq₁]
      _ = (Polynomial.C r⁻¹ * A₁) ^ 2 := by ring

/-- `(1, 2)`-weighted degree of a bivariate polynomial `P(U, V)` (`deg U = 1`, `deg V = 2`). -/
def wdeg12 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) R) : ℕ :=
  P.support.sup fun m => m 0 + 2 * m 1

private lemma support_deg_any {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R}
    {m : Power} (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  rw [← degree_two]
  exact le_totalDegree hm

private lemma mv_coeff_add {R : Type} [CommRing R] (q₁ q₂ : MvPolynomial (Fin 2) R)
    (k : Power) : AddMonoidAlgebra.coeff (q₁ + q₂) k =
      AddMonoidAlgebra.coeff q₁ k + AddMonoidAlgebra.coeff q₂ k := rfl

private lemma mv_coeff_sub {R : Type} [CommRing R] (q₁ q₂ : MvPolynomial (Fin 2) R)
    (k : Power) : AddMonoidAlgebra.coeff (q₁ - q₂) k =
      AddMonoidAlgebra.coeff q₁ k - AddMonoidAlgebra.coeff q₂ k := rfl

private lemma mv_coeff_zero {R : Type} [CommRing R] (k : Power) :
    AddMonoidAlgebra.coeff (0 : MvPolynomial (Fin 2) R) k = 0 := rfl

private lemma support_map_int_rat (P : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.map (Int.castRingHom ℚ) P).support = P.support := by
  ext m
  simp only [mem_support_iff, coeff_map, Int.coe_castRingHom]
  exact Int.cast_ne_zero

private lemma wdeg12_map_int_rat (P : MvPolynomial (Fin 2) ℤ) :
    wdeg12 (MvPolynomial.map (Int.castRingHom ℚ) P) = wdeg12 P := by
  simp [wdeg12, support_map_int_rat]

private lemma totalDegree_map_int_rat (P : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.map (Int.castRingHom ℚ) P).totalDegree = P.totalDegree := by
  simp [totalDegree, support_map_int_rat]

private lemma totalDegree_unit_curve_eq_zero {u : Curve} (hu : IsUnit u) :
    u.totalDegree = 0 := by
  obtain ⟨v, rfl⟩ := hu
  have h1 : (↑v : Curve) ≠ 0 := v.ne_zero
  have h2 : (↑v⁻¹ : Curve) ≠ 0 := (v⁻¹).ne_zero
  have hm := totalDegree_mul_of_isDomain h1 h2
  rw [Units.mul_inv, totalDegree_one] at hm
  omega

private lemma prime_curve_int_coeffs {X K d : ℕ} (hX : 2 ≤ X) (hx : (d + 1) ^ 2 ≤ X)
    {s : Finset Point}
    (hs : ∀ pt ∈ s, Small (X ^ (2 * K)) (zeroTwoSieve pt) ∧ pt 3 ≠ 0)
    (hi : Set.InjOn proj s)
    {p : Curve} (hp : Prime p) (hd : p.totalDegree ≤ d)
    (hcard : (2 * d + 1) ^ 2 < #(locus proj s p)) :
    ∃ P_int : MvPolynomial (Fin 2) ℤ,
      Prime (MvPolynomial.map (Int.castRingHom ℚ) P_int) ∧
        P_int.totalDegree ≤ d ∧
        locus proj s (MvPolynomial.map (Int.castRingHom ℚ) P_int) = locus proj s p ∧
        (∀ m : Power, (coeff m P_int).natAbs ≤ X ^ liftCost (2 * K) d) := by
  let r := locus proj s p
  have hsub : r ⊆ s := locus_sub _ _ _
  let r0 : Finset Point := r.image zeroTwoSieve
  obtain ⟨v, hv, hv', hz⟩ := lift_relation (K := 2 * K) hp.ne_zero hX hx hd (s := r0)
    (fun z hzr => by
      obtain ⟨pt, hptr, rfl⟩ := mem_image.mp hzr
      obtain ⟨hsm, h3⟩ := hs pt (hsub hptr)
      have hz3 : (zeroTwoSieve pt) 3 ≠ 0 := h3
      exact ⟨hsm, hz3, by rw [zeroTwoSieve_proj]; exact (mem_filter.mp hptr).2⟩)
  let P_int : MvPolynomial (Fin 2) ℤ := ∑ m ∈ p.support, monomial m (v m)
  let G : Curve := MvPolynomial.map (Int.castRingHom ℚ) P_int
  have hG_shadow : G = shadow p.totalDegree p.support v := by
    dsimp [G, P_int, shadow]
    rw [cone_slice, map_sum]
    refine sum_congr rfl fun m _ => ?_
    simp
  have hG_ne : G ≠ 0 := by
    rw [hG_shadow]
    exact cone_nonzero p.totalDegree p.support v hv
  have hG_deg_p : G.totalDegree ≤ p.totalDegree := by
    rw [hG_shadow]
    exact cone_degree (fun _ hm => support_deg hm) v (0 : ℚ)
  have hG_eval (pt : Point) (hptr : pt ∈ r) : eval (proj pt) G = 0 := by
    rw [hG_shadow, ← zeroTwoSieve_proj pt]
    have hz3 : (zeroTwoSieve pt) 3 ≠ 0 := (hs pt (hsub hptr)).2
    exact shadow_value (p := p) (x := zeroTwoSieve pt) hz3
      (hz (zeroTwoSieve pt) (mem_image_of_mem _ hptr))
  have hp_dvd_G : p ∣ G := by
    by_contra hndvd
    have hinj_r : Set.InjOn proj (r : Set Point) := hi.mono hsub
    have hbez : #(r.image proj) ≤ (2 * d + 1) ^ 2 := by
      refine plane_bezout hp hndvd hd (hG_deg_p.trans hd) _ fun z hz_im => ?_
      obtain ⟨pt, hptr, rfl⟩ := mem_image.mp hz_im
      exact ⟨(mem_filter.mp hptr).2, hG_eval pt hptr⟩
    rw [card_image_of_injOn hinj_r] at hbez
    dsimp [r] at hbez
    omega
  obtain ⟨u, hu_eq⟩ := hp_dvd_G
  have hu_ne : u ≠ 0 := fun h0 => hG_ne (by rw [hu_eq, h0, mul_zero])
  have hu_deg0 : u.totalDegree = 0 := by
    have hmul := totalDegree_mul_of_isDomain hp.ne_zero hu_ne
    rw [← hu_eq] at hmul
    omega
  let c₀ : ℚ := coeff 0 u
  have hu_const : u = C c₀ := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp [c₀]
    · simp only [coeff_C, Ne.symm hm0, ↓reduceIte]
      by_contra hne
      have hle : m.degree ≤ 0 := (le_totalDegree (mem_support_iff.mpr hne)).trans hu_deg0.le
      have hm_z : m = 0 := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hle
        ext j; fin_cases j <;> simp <;> omega
      exact hm0 hm_z
  have hc0_ne : c₀ ≠ 0 := fun h0 => hu_ne (by rw [hu_const, h0, map_zero])
  let u_unit : Curveˣ := Units.map C.toMonoidHom (Units.mk0 c₀ hc0_ne)
  have hassoc : Associated p G :=
    ⟨u_unit, by change p * C c₀ = G; rw [← hu_const, ← hu_eq]⟩
  refine ⟨P_int, hassoc.prime hp, ?_, ?_, ?_⟩
  · rw [← totalDegree_map_int_rat]
    exact hG_deg_p.trans hd
  · ext pt
    simp only [locus, mem_filter]
    refine and_congr_right fun _ => ?_
    change eval (proj pt) G = 0 ↔ eval (proj pt) p = 0
    rw [hu_eq, hu_const, map_mul, eval_C, mul_eq_zero, or_iff_left hc0_ne]
  · intro m
    change (AddMonoidAlgebra.coeff P_int m).natAbs ≤ _
    dsimp only [P_int]
    rw [coeff_sum]
    by_cases hm : m ∈ p.support
    · rw [sum_eq_single m (fun m' _ hne => by simp [coeff_monomial, hne])
        (fun hnot => (hnot hm).elim)]
      simpa [coeff_monomial] using hv' m hm
    · rw [sum_eq_zero fun m' hm' => by
        have hne : m' ≠ m := fun e => hm (e ▸ hm')
        simp [coeff_monomial, hne]]
      simp

/-! ## Case 1 (`w = 1`): Smooth vertical Weierstrass elliptic fibres -/

private lemma mulHeight_int_vec3_le {z : Fin 3 → ℤ} {M : ℕ}
    (hz2 : z 2 ≠ 0) (hb : ∀ i : Fin 3, (z i).natAbs ≤ M) :
    Height.mulHeight (fun i : Fin 3 => (z i : ℚ)) ≤ (M : ℝ) := by
  let g_nat : ℕ := Finset.univ.gcd (fun i : Fin 3 => (z i).natAbs)
  have hg_ne : g_nat ≠ 0 := by
    intro hg0
    have hdvd : g_nat ∣ (z 2).natAbs := Finset.gcd_dvd (Finset.mem_univ 2)
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact hz2 hdvd
  have hg_pos : 0 < g_nat := Nat.pos_of_ne_zero hg_ne
  let g : ℤ := (g_nat : ℤ)
  have hg_dvd (i : Fin 3) : g ∣ z i :=
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let w : Fin 3 → ℤ := fun i => z i / g
  have hzw (i : Fin 3) : z i = g * w i := (Int.mul_ediv_cancel' (hg_dvd i)).symm
  have hw_gcd : Finset.univ.gcd w = 1 := by
    let h_nat : ℕ := (Finset.univ.gcd w).natAbs
    have hgh_dvd : g_nat * h_nat ∣ g_nat := by
      refine Finset.dvd_gcd fun i _ => ?_
      have hw_dvd : h_nat ∣ (w i).natAbs :=
        Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i))
      have hz_abs : (z i).natAbs = g_nat * (w i).natAbs := by
        rw [hzw i, Int.natAbs_mul, Int.natAbs_natCast]
      rw [hz_abs]
      exact Nat.mul_dvd_mul_left g_nat hw_dvd
    have hh_le1 : h_nat ≤ 1 := by
      have hle := Nat.le_of_dvd hg_pos hgh_dvd
      nlinarith
    have hh_ne0 : h_nat ≠ 0 := by
      intro hh0
      have hgcd0 : Finset.univ.gcd w = 0 := Int.natAbs_eq_zero.mp hh0
      have hdvd0 : Finset.univ.gcd w ∣ w 2 := Finset.gcd_dvd (Finset.mem_univ 2)
      rw [hgcd0, zero_dvd_iff] at hdvd0
      exact hz2 (by rw [hzw 2, hdvd0, mul_zero])
    have hu_unit : IsUnit (Finset.univ.gcd w) := Int.isUnit_iff_natAbs_eq.mpr (by omega)
    rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu_unit]
  have hsmul : (fun i : Fin 3 => (z i : ℚ)) = (g : ℚ) • (fun i : Fin 3 => (w i : ℚ)) := by
    ext i; simp [hzw i]
  have hgQ_ne : (g : ℚ) ≠ 0 := by positivity
  rw [hsmul, Height.mulHeight_smul_eq_mulHeight _ hgQ_ne]
  have hH_eq : Height.mulHeight (fun i : Fin 3 => (w i : ℚ)) = ((⨆ i : Fin 3, |w i| : ℤ) : ℝ) := by
    simpa [Function.comp_def] using Rat.mulHeight_eq_max_abs_of_gcd_eq_one hw_gcd
  rw [hH_eq]
  have hsup_le : (⨆ i : Fin 3, |w i|) ≤ (M : ℤ) := by
    refine ciSup_le fun i => ?_
    have hw_le_z : (w i).natAbs ≤ (z i).natAbs := by
      have hz_abs : (z i).natAbs = g_nat * (w i).natAbs := by
        rw [hzw i, Int.natAbs_mul, Int.natAbs_natCast]
      rw [hz_abs]
      exact Nat.le_mul_of_pos_left _ hg_pos
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr (hw_le_z.trans (hb i))
  exact_mod_cast hsup_le

private lemma shortWeierstrass_nonsingular_of_eq {A B : ℤ} (hΔ : WeierstrassFibre.negCubicDiscr A B ≠ 0)
    {x y : ℚ} (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ)) :
    (WeierstrassFibre.shortWeierstrass A B).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.Nonsingular, WeierstrassCurve.Affine.equation_iff,
    WeierstrassCurve.Affine.evalEval_polynomialX, WeierstrassCurve.Affine.evalEval_polynomialY]
  refine ⟨?_, ?_⟩
  · dsimp [WeierstrassFibre.shortWeierstrass]
    linarith
  · by_contra! hboth
    obtain ⟨hpx, hpy⟩ := hboth
    dsimp [WeierstrassFibre.shortWeierstrass] at hpx hpy
    have hy0 : y = 0 := by linarith
    have hA : (A : ℚ) = -3 * x ^ 2 := by linarith
    have hB : (B : ℚ) = 2 * x ^ 3 := by
      rw [hy0, hA] at heq
      nlinarith
    apply hΔ
    suffices (WeierstrassFibre.negCubicDiscr A B : ℚ) = 0 by exact_mod_cast this
    simp only [WeierstrassFibre.negCubicDiscr, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, hA, hB]
    ring

/-- Uniform point-count bound `O_{g, h, ε}(B^ε)` on every smooth vertical Weierstrass fibre
`u / v = u₀ / v₀` (`v₀ > 0`, `IsCoprime u₀ v₀`, `fibreDiscr g h u₀ v₀ ≠ 0`) of `X`. -/
lemma vertical_fibre_dp1_bound {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 0 < B → ∀ (u₀ v₀ : ℤ),
      0 < v₀ → IsCoprime u₀ v₀ → fibreDiscr g h u₀ v₀ ≠ 0 →
      ∀ s : Finset DP1Point,
        (∀ p ∈ s, 0 < p 1 ∧ p 0 * v₀ = u₀ * p 1 ∧
          WeightedSmallDP1 B p ∧ OnDP1 g h p ∧ IsPrimitiveDP1 p) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ ε := by
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨C_W, hCW_pos, hW_bound⟩ := WeierstrassFibre.weierstrass_uniform_rational_points_le hε3
  let cSum : ℕ := dp1SumCoeff g h
  have hcSum_pos : 1 ≤ cSum := dp1SumCoeff_pos g h
  let C : ℝ := C_W * (cSum : ℝ) ^ (ε / 3)
  have hC_pos : 0 < C := mul_pos hCW_pos (rpow_pos_of_pos (by positivity) _)
  refine ⟨C, hC_pos, fun B hB u₀ v₀ hv₀ hcop hdiscr s hs => ?_⟩
  let A_W : ℤ := eval ![u₀, v₀] g
  let B_W : ℤ := eval ![u₀, v₀] h
  have hΔ_W : WeierstrassFibre.negCubicDiscr A_W B_W ≠ 0 := hdiscr
  let W := WeierstrassFibre.shortWeierstrass A_W B_W
  have _ : W.IsElliptic := WeierstrassFibre.shortWeierstrass_isElliptic hΔ_W
  have hk_ex (p : DP1Point) (hp : p ∈ s) :
      ∃ k : ℤ, 0 < k ∧ k ≤ B ∧ p 0 = k * u₀ ∧ p 1 = k * v₀ := by
    obtain ⟨hp1_pos, hcross, hsm, _, _⟩ := hs p hp
    have hv₀_dvd : v₀ ∣ p 1 :=
      hcop.symm.dvd_of_dvd_mul_left ⟨p 0, by linear_combination -hcross⟩
    obtain ⟨k, hk1⟩ := hv₀_dvd
    rw [mul_comm] at hk1
    have hk_pos : 0 < k := by nlinarith
    have hk0 : p 0 = k * u₀ := by
      apply mul_right_cancel₀ (by omega : v₀ ≠ 0)
      rw [hcross, hk1]
      ring
    have hk_le : k ≤ B := by
      have hp1_le : p 1 ≤ B := by
        have := hsm.2.1
        omega
      nlinarith
    exact ⟨k, hk_pos, hk_le, hk0, hk1⟩
  let toW (p : DP1Point) : W.toAffine.Point :=
    if hp : p ∈ s then
      let k : ℤ := (hk_ex p hp).choose
      let xW : ℚ := (p 2 : ℚ) / ((k : ℚ) ^ 2)
      let yW : ℚ := (p 3 : ℚ) / ((k : ℚ) ^ 3)
      have hspec := (hk_ex p hp).choose_spec
      have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hspec.1.ne'
      have heqW : yW ^ 2 = xW ^ 3 + (A_W : ℚ) * xW + (B_W : ℚ) := by
        have hsurf := (onDP1_iff g h p).mp (hs p hp).2.2.2.1
        have hvec_p : ![p 0, p 1] = fun i : Fin 2 => k * (![u₀, v₀] i) := by
          ext i; fin_cases i
          · exact hspec.2.2.1
          · exact hspec.2.2.2
        have hg_sc : eval ![p 0, p 1] g = k ^ 4 * A_W := by
          rw [hvec_p, scale_eval hg]
        have hh_sc : eval ![p 0, p 1] h = k ^ 6 * B_W := by
          rw [hvec_p, scale_eval hh]
        rw [hg_sc, hh_sc] at hsurf
        have hsurfQ : (p 3 : ℚ) ^ 2 =
            (p 2 : ℚ) ^ 3 + (k : ℚ) ^ 4 * (A_W : ℚ) * (p 2 : ℚ) +
              (k : ℚ) ^ 6 * (B_W : ℚ) := by exact_mod_cast hsurf
        dsimp [xW, yW]
        field_simp [hkQ]
        linear_combination hsurfQ
      WeierstrassCurve.Affine.Point.some xW yW (shortWeierstrass_nonsingular_of_eq hΔ_W heqW)
    else
      0
  have hinj_toW : Set.InjOn toW (s : Set DP1Point) := by
    intro p₁ hp₁ p₂ hp₂ he
    have hp₁' : p₁ ∈ s := hp₁
    have hp₂' : p₂ ∈ s := hp₂
    simp only [toW, hp₁', hp₂', ↓reduceDIte] at he
    injection he with hx_eq hy_eq
    let k₁ := (hk_ex p₁ hp₁').choose
    let k₂ := (hk_ex p₂ hp₂').choose
    have hs₁ := (hk_ex p₁ hp₁').choose_spec
    have hs₂ := (hk_ex p₂ hp₂').choose_spec
    have hk₁Q : (k₁ : ℚ) ≠ 0 := by exact_mod_cast hs₁.1.ne'
    have hk₂Q : (k₂ : ℚ) ≠ 0 := by exact_mod_cast hs₂.1.ne'
    have hv₀Q : (v₀ : ℚ) ≠ 0 := by exact_mod_cast hv₀.ne'
    have hp₁0 : p₁ 0 = k₁ * u₀ := hs₁.2.2.1
    have hp₁1 : p₁ 1 = k₁ * v₀ := hs₁.2.2.2
    have hp₂0 : p₂ 0 = k₂ * u₀ := hs₂.2.2.1
    have hp₂1 : p₂ 1 = k₂ * v₀ := hs₂.2.2.2
    have hproj_eq : proj (toSievePoint p₁) = proj (toSievePoint p₂) := by
      rw [proj_toSievePoint (hs p₁ hp₁').1.ne', proj_toSievePoint (hs p₂ hp₂').1.ne']
      ext j; fin_cases j
      · change (p₁ 0 : ℚ) / (p₁ 1 : ℚ) = (p₂ 0 : ℚ) / (p₂ 1 : ℚ)
        rw [hp₁0, hp₁1, hp₂0, hp₂1]
        push_cast
        field_simp [hk₁Q, hk₂Q, hv₀Q]
      · change (p₁ 2 : ℚ) / ((p₁ 1 : ℚ) ^ 2) = (p₂ 2 : ℚ) / ((p₂ 1 : ℚ) ^ 2)
        rw [hp₁1, hp₂1]
        push_cast
        have h1 : (p₁ 2 : ℚ) / (((k₁ : ℚ) * (v₀ : ℚ)) ^ 2) =
            ((p₁ 2 : ℚ) / ((k₁ : ℚ) ^ 2)) / ((v₀ : ℚ) ^ 2) := by ring
        have h2 : (p₂ 2 : ℚ) / (((k₂ : ℚ) * (v₀ : ℚ)) ^ 2) =
            ((p₂ 2 : ℚ) / ((k₂ : ℚ) ^ 2)) / ((v₀ : ℚ) ^ 2) := by ring
        rw [h1, h2, hx_eq]
    obtain ⟨h0, h1, h2⟩ := primitive_pos_v_eq_base_of_proj_eq
      (hs p₁ hp₁').1 (hs p₂ hp₂').1 (hs p₁ hp₁').2.2.2.2 (hs p₂ hp₂').2.2.2.2 hproj_eq
    have hk_eq : k₁ = k₂ := by
      apply mul_right_cancel₀ hv₀.ne'
      rw [← hs₁.2.2.2, ← hs₂.2.2.2, h1]
    have h3 : p₁ 3 = p₂ 3 := by
      have hyQ : (p₁ 3 : ℚ) = (p₂ 3 : ℚ) := by
        have hdiv : (p₁ 3 : ℚ) / ((k₁ : ℚ) ^ 3) = (p₂ 3 : ℚ) / ((k₂ : ℚ) ^ 3) := hy_eq
        rw [hk_eq] at hdiv hk₁Q
        exact (div_left_inj' (pow_ne_zero 3 hk₂Q)).mp hdiv
      exact_mod_cast hyQ
    ext i; fin_cases i <;> assumption
  let M_B : ℕ := cSum * B ^ 3
  have hMB_ge1 : (1 : ℝ) ≤ (M_B : ℝ) := by
    have : 1 ≤ M_B := Nat.mul_pos hcSum_pos (pow_pos hB 3)
    exact_mod_cast this
  have hheight_le (Q : W.toAffine.Point) (hQ : Q ∈ s.image toW) :
      WeierstrassFibre.weierstrassProjectiveHeight Q ≤ (M_B : ℝ) := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
    simp only [toW, hp, ↓reduceDIte]
    dsimp [WeierstrassFibre.weierstrassProjectiveHeight]
    let k := (hk_ex p hp).choose
    have hspec := (hk_ex p hp).choose_spec
    have hk_pos : 0 < k := hspec.1
    have hk_nat : k.natAbs ≤ B := by omega
    have hkQ3 : ((k : ℚ) ^ 3) ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hk_pos.ne')
    let zVec : Fin 3 → ℤ := ![k * p 2, p 3, k ^ 3]
    have hsmul_vec : ((k : ℚ) ^ 3) •
        ![(p 2 : ℚ) / ((k : ℚ) ^ 2), (p 3 : ℚ) / ((k : ℚ) ^ 3), (1 : ℚ)] =
        (fun i : Fin 3 => (zVec i : ℚ)) := by
      ext i; fin_cases i <;> simp [zVec] <;> field_simp [show (k : ℚ) ≠ 0 by exact_mod_cast hk_pos.ne']
    rw [← Height.mulHeight_smul_eq_mulHeight _ hkQ3, hsmul_vec]
    refine mulHeight_int_vec3_le (by dsimp [zVec]; exact pow_ne_zero 3 hk_pos.ne') fun i => ?_
    have hsm := (hs p hp).2.2.1
    have hon := (hs p hp).2.2.2.1
    fin_cases i
    · change (k * p 2).natAbs ≤ cSum * B ^ 3
      rw [Int.natAbs_mul]
      calc k.natAbs * (p 2).natAbs ≤ B * B ^ 2 := Nat.mul_le_mul hk_nat hsm.2.2
        _ = 1 * B ^ 3 := by ring
        _ ≤ cSum * B ^ 3 := Nat.mul_le_mul_right _ hcSum_pos
    · change (p 3).natAbs ≤ cSum * B ^ 3
      exact y_dp1_natAbs_le hg hh hsm hon
    · change (k ^ 3).natAbs ≤ cSum * B ^ 3
      rw [Int.natAbs_pow]
      calc k.natAbs ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hk_nat 3
        _ = 1 * B ^ 3 := (one_mul _).symm
        _ ≤ cSum * B ^ 3 := Nat.mul_le_mul_right _ hcSum_pos
  have hcard_im : #(s.image toW) = #s := card_image_of_injOn hinj_toW
  have hwb := hW_bound W (M_B : ℝ) hMB_ge1 (s.image toW) hheight_le
  rw [hcard_im] at hwb
  have hMB_rpow : ((M_B : ℝ)) ^ (ε / 3) = (cSum : ℝ) ^ (ε / 3) * (B : ℝ) ^ ε := by
    have hMB_cast : (M_B : ℝ) = (cSum : ℝ) * ((B : ℝ) ^ 3) := by dsimp [M_B]; push_cast; rfl
    rw [hMB_cast, mul_rpow (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 3),
      ← rpow_natCast_mul (Nat.cast_nonneg B)]
    congr 2
    ring
  calc (#s : ℝ) ≤ C_W * (M_B : ℝ) ^ (ε / 3) := hwb
    _ = C * (B : ℝ) ^ ε := by rw [hMB_rpow]; dsimp [C]; ring

private lemma curve_wdeg_one_bound {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      (∀ pt ∈ s, ChartDP1 g h (X ^ K) pt) →
      Set.InjOn proj s →
      ∀ P_int : MvPolynomial (Fin 2) ℤ,
        Prime (MvPolynomial.map (Int.castRingHom ℚ) P_int) → wdeg12 P_int ≤ 1 →
          #(locus proj s (MvPolynomial.map (Int.castRingHom ℚ) P_int)) ≤ X ^ (K + 4) := by
  obtain ⟨C_fib, hCf_pos, hfib⟩ := vertical_fibre_dp1_bound hg hh (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (⌈C_fib⌉₊ + 1)]
    with X_sz hX hX_fib s hs hi P_int hG_pr hw1
  let G : Curve := MvPolynomial.map (Int.castRingHom ℚ) P_int
  let r := locus proj s G
  obtain hr_emp | ⟨pt₀, hpt₀⟩ := r.eq_empty_or_nonempty
  · change #r ≤ _; simp [hr_emp]
  have hr_sub : r ⊆ s := locus_sub _ _ _
  have hP_decomp : P_int = C (coeff 0 P_int) + C (coeff (Finsupp.single 0 1) P_int) * X 0 := by
    ext m
    rw [mv_coeff_add, coeff_C, coeff_C_mul, coeff_X]
    by_cases hm : m ∈ P_int.support
    · have hle1 : m 0 + 2 * m 1 ≤ 1 := (Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hm).trans hw1
      have hm1 : m 1 = 0 := by omega
      rcases (by omega : m 0 = 0 ∨ m 0 = 1) with hm0 | hm0
      · have hm_eq : m = 0 := by ext j; fin_cases j <;> simp [hm0, hm1]
        subst hm_eq
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
          intro h; have := Finsupp.ext_iff.mp h 0; simp at this
        simp [hne]
      · have hm_eq : m = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp [hm0, hm1]
        subst hm_eq
        have hne : (0 : Power) ≠ Finsupp.single (0 : Fin 2) 1 := by
          intro h; have := Finsupp.ext_iff.mp h 0; simp at this
        simp [hne]
    · have h0 : AddMonoidAlgebra.coeff P_int m = 0 := notMem_support_iff.mp hm
      dsimp only [MvPolynomial.coeff]
      rw [h0]
      by_cases he0 : 0 = m
      · subst he0; simp [h0]
      · by_cases he1 : Finsupp.single (0 : Fin 2) 1 = m
        · subst he1; simp [h0, he0]
        · simp [he0, he1]
  let c₀ : ℤ := coeff 0 P_int
  let c₁ : ℤ := coeff (Finsupp.single 0 1) P_int
  have hc₁_ne : (c₁ : ℚ) ≠ 0 := by
    intro hc1_0
    have hc1Z : c₁ = 0 := by exact_mod_cast hc1_0
    have hG_C : G = C (c₀ : ℚ) := by
      dsimp [G]; rw [hP_decomp]; simp [c₀, c₁, hc1Z]
    have hev0 : eval (proj pt₀) G = 0 := (mem_filter.mp hpt₀).2
    rw [hG_C, eval_C] at hev0
    exact hG_pr.ne_zero (hG_C.trans (by rw [hev0, map_zero]))
  have hproj0_eq (pt : Point) (hptr : pt ∈ r) : proj pt 0 = -(c₀ : ℚ) / (c₁ : ℚ) := by
    have hev : eval (proj pt) G = 0 := (mem_filter.mp hptr).2
    dsimp [G] at hev
    rw [hP_decomp] at hev
    simp only [map_add, map_mul, map_C, map_X, eval_C, eval_X, Int.coe_castRingHom] at hev
    change (c₀ : ℚ) + (c₁ : ℚ) * proj pt 0 = 0 at hev
    field_simp [hc₁_ne]
    linarith
  choose p_of hp_eq hp_v hp_y hp_sm hp_on hp_off hp_prim using fun pt : r =>
    hs pt.val (hr_sub pt.property)
  let p₀ := p_of ⟨pt₀, hpt₀⟩
  have hp₀_v : 0 < p₀ 1 := hp_v ⟨pt₀, hpt₀⟩
  let g₀ : ℕ := Nat.gcd (p₀ 0).natAbs (p₀ 1).natAbs
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hp₀_v.ne')
  let u₀ : ℤ := p₀ 0 / (g₀ : ℤ)
  let v₀ : ℤ := p₀ 1 / (g₀ : ℤ)
  have hu₀_mul : p₀ 0 = (g₀ : ℤ) * u₀ :=
    (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))).symm
  have hv₀_mul : p₀ 1 = (g₀ : ℤ) * v₀ :=
    (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))).symm
  have hv₀_pos : 0 < v₀ := by
    have : (0 : ℤ) < (g₀ : ℤ) := by positivity
    nlinarith
  have hcop_uv : IsCoprime u₀ v₀ := by
    rw [Int.isCoprime_iff_nat_coprime]
    have hu_abs : u₀.natAbs = (p₀ 0).natAbs / g₀ := by
      have : (p₀ 0).natAbs = g₀ * u₀.natAbs := by
        have := congrArg Int.natAbs hu₀_mul
        simpa [Int.natAbs_mul] using this
      rw [this, Nat.mul_div_cancel_left _ hg₀_pos]
    have hv_abs : v₀.natAbs = (p₀ 1).natAbs / g₀ := by
      have : (p₀ 1).natAbs = g₀ * v₀.natAbs := by
        have := congrArg Int.natAbs hv₀_mul
        simpa [Int.natAbs_mul] using this
      rw [this, Nat.mul_div_cancel_left _ hg₀_pos]
    rw [hu_abs, hv_abs]
    exact Nat.coprime_div_gcd_div_gcd hg₀_pos
  have hdiscr_uv : fibreDiscr g h u₀ v₀ ≠ 0 := by
    intro hd0
    apply (hp_off ⟨pt₀, hpt₀⟩).2 (Or.inr hp₀_v.ne')
    have hvec : ![p₀ 0, p₀ 1] = fun i : Fin 2 => (g₀ : ℤ) * (![u₀, v₀] i) := by
      ext i; fin_cases i
      · exact hu₀_mul
      · exact hv₀_mul
    change fibreDiscr g h (p₀ 0) (p₀ 1) = 0
    simp only [fibreDiscr, hvec, scale_eval hg, scale_eval hh]
    have : 4 * ((g₀ : ℤ) ^ 4 * eval ![u₀, v₀] g) ^ 3 +
        27 * ((g₀ : ℤ) ^ 6 * eval ![u₀, v₀] h) ^ 2 =
        (g₀ : ℤ) ^ 12 * fibreDiscr g h u₀ v₀ := by
      dsimp [fibreDiscr]; ring
    rw [this, hd0, mul_zero]
  let s_dp : Finset DP1Point := univ.image p_of
  have hinj_pof : Function.Injective p_of := by
    intro a b he
    apply Subtype.ext
    rw [hp_eq a, hp_eq b, he]
  have hcard_sdp : #s_dp = #r := by
    dsimp [s_dp]
    rw [card_image_of_injective _ hinj_pof]
    exact Finset.card_attach
  have hs_dp_props : ∀ p ∈ s_dp,
      0 < p 1 ∧ p 0 * v₀ = u₀ * p 1 ∧
        WeightedSmallDP1 (X_sz ^ K) p ∧ OnDP1 g h p ∧ IsPrimitiveDP1 p := by
    intro p hp
    obtain ⟨pt_sub, _, rfl⟩ := mem_image.mp hp
    refine ⟨hp_v pt_sub, ?_, hp_sm pt_sub, hp_on pt_sub, hp_prim pt_sub⟩
    have heq_rat : proj pt_sub.val 0 = proj pt₀ 0 :=
      (hproj0_eq pt_sub.val pt_sub.property).trans (hproj0_eq pt₀ hpt₀).symm
    rw [hp_eq pt_sub, proj_toSievePoint (hp_v pt_sub).ne',
      show pt₀ = toSievePoint p₀ from hp_eq ⟨pt₀, hpt₀⟩,
      proj_toSievePoint hp₀_v.ne'] at heq_rat
    simp only [Matrix.cons_val_zero] at heq_rat
    have hv1Q : (p_of pt_sub 1 : ℚ) ≠ 0 := by exact_mod_cast (hp_v pt_sub).ne'
    have hg0Q : (g₀ : ℚ) ≠ 0 := by positivity
    have hv0Q : (v₀ : ℚ) ≠ 0 := by exact_mod_cast hv₀_pos.ne'
    have hp0_div : (p₀ 0 : ℚ) / (p₀ 1 : ℚ) = (u₀ : ℚ) / (v₀ : ℚ) := by
      rw [hu₀_mul, hv₀_mul]; push_cast; field_simp [hg0Q, hv0Q]
    rw [hp0_div] at heq_rat
    exact_mod_cast (div_eq_div_iff hv1Q hv0Q).mp heq_rat
  have hB_pos : 0 < X_sz ^ K := pow_pos (by omega) K
  have hboundR := hfib (X_sz ^ K) hB_pos u₀ v₀ hv₀_pos hcop_uv hdiscr_uv s_dp hs_dp_props
  rw [hcard_sdp, rpow_one] at hboundR
  have hCf_le_X : C_fib ≤ (X_sz : ℝ) :=
    (Nat.le_ceil C_fib).trans (by exact_mod_cast (Nat.le_of_succ_le hX_fib))
  have hR_le : (#r : ℝ) ≤ ((X_sz ^ (K + 4) : ℕ) : ℝ) := by
    calc (#r : ℝ) ≤ C_fib * ((X_sz ^ K : ℕ) : ℝ) := hboundR
      _ ≤ (X_sz : ℝ) * (X_sz : ℝ) ^ K := by
          push_cast
          exact mul_le_mul_of_nonneg_right hCf_le_X (by positivity)
      _ = (X_sz : ℝ) ^ (K + 1) := (pow_succ' (X_sz : ℝ) K).symm
      _ ≤ (X_sz : ℝ) ^ (K + 4) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X_sz)) (by omega)
      _ = ((X_sz ^ (K + 4) : ℕ) : ℝ) := by push_cast; rfl
  exact_mod_cast hR_le

/-! ## Dehomogenization at `V = 1` and homogeneity reconstruction -/

def dehomogBinary {R : Type} [CommRing R] : MvPolynomial (Fin 2) R →+* Polynomial R :=
  eval₂Hom Polynomial.C ![Polynomial.X, 1]

lemma dehomogBinary_eval {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) R) (t : R) :
    (dehomogBinary P).eval t = eval ![t, 1] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogBinary]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp]
    fin_cases j <;> simp [dehomogBinary]

lemma dehomogBinary_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin 2) R) :
    (dehomogBinary P).map f = dehomogBinary (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogBinary]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.map_mul, hp, map_mul, map_X]
    fin_cases j <;> simp [dehomogBinary]

lemma dehomogBinary_natDegree_le {R : Type} [CommRing R] {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) :
    (dehomogBinary P).natDegree ≤ n := by
  rw [show dehomogBinary P = dehomogBinary (∑ m ∈ P.support, monomial m (coeff m P)) by
    rw [← P.as_sum]]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hdeg : m 0 + m 1 = n := by
    have hd := hP.degree_eq_sum_deg_support hm
    rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_two] at hd
    exact hd.symm
  rw [dehomogBinary, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  have hxpow : (Polynomial.X ^ m 0 : Polynomial R).natDegree ≤ m 0 :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m 0) Polynomial.natDegree_X_le)
  omega

lemma eq_zero_of_isHomogeneous_of_dehomogBinary_eq_zero {R : Type} [CommRing R]
    {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hz : dehomogBinary P = 0) : P = 0 := by
  ext m
  rw [mv_coeff_zero]
  by_cases hm : m ∈ P.support
  · have hdeg : m 0 + m 1 = n := by
      have hd := hP.degree_eq_sum_deg_support hm
      rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_two] at hd
      exact hd.symm
    have hc0 : (dehomogBinary (∑ m' ∈ P.support, monomial m' (coeff m' P))).coeff (m 0) = 0 := by
      rw [← P.as_sum, hz]; simp
    rw [map_sum, Polynomial.finsetSum_coeff] at hc0
    rw [sum_eq_single m] at hc0
    · rw [dehomogBinary, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two] at hc0
      simpa using hc0
    · intro m' hm' hne
      have hdeg' : m' 0 + m' 1 = n := by
        have hd := hP.degree_eq_sum_deg_support hm'
        rw [sum_subset (subset_univ m'.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
          Fin.sum_univ_two] at hd
        exact hd.symm
      have h0_ne : m 0 ≠ m' 0 := by
        intro he0
        apply hne
        ext j; fin_cases j <;> simp <;> omega
      rw [dehomogBinary, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, h0_ne]
    · intro hnot; exact (hnot hm).elim
  · exact notMem_support_iff.mp hm

def homogUni (n : ℕ) (Q : Polynomial ℚ) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ range (n + 1), C (Q.coeff i) * X 0 ^ i * X 1 ^ (n - i)

lemma homogUni_isHomogeneous (n : ℕ) (Q : Polynomial ℚ) :
    (homogUni n Q).IsHomogeneous n := by
  unfold homogUni
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h01 := ((isHomogeneous_X ℚ (0 : Fin 2)).pow i).mul
    ((isHomogeneous_X ℚ (1 : Fin 2)).pow (n - i))
  rw [one_mul, one_mul, Nat.add_sub_of_le hle] at h01
  simpa [mul_assoc] using h01.C_mul (Q.coeff i)

lemma dehomogBinary_homogUni {n : ℕ} {Q : Polynomial ℚ} (hQ : Q.natDegree ≤ n) :
    dehomogBinary (homogUni n Q) = Q := by
  unfold homogUni
  rw [map_sum]
  simp only [dehomogBinary, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, mul_one]
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ n
  · rw [sum_eq_single k (fun i _ hne => by simp [Polynomial.coeff_X_pow, hne.symm])
      (fun hnot => (hnot (mem_range.mpr (Nat.lt_succ_of_le hk))).elim)]
    simp
  · rw [sum_eq_zero fun i hi => by
      have hne : k ≠ i := by have := mem_range.mp hi; omega
      simp [Polynomial.coeff_X_pow, hne]]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma eval_homogUni {n : ℕ} {Q : Polynomial ℚ} (hQ : Q.natDegree ≤ n)
    {u v : ℚ} (hv : v ≠ 0) :
    eval ![u, v] (homogUni n Q) = v ^ n * Q.eval (u / v) := by
  have hvec : ![u, v] = fun i : Fin 2 => v * (![u / v, 1] i) := by
    ext i; fin_cases i
    · simp [mul_div_cancel₀ _ hv]
    · simp
  rw [hvec, scale_eval (homogUni_isHomogeneous n Q), ← dehomogBinary_eval,
    dehomogBinary_homogUni hQ]

/-! ## Case 2 (`w ∈ {2, 3}`): Hyperelliptic graph double-cover determinant bound -/

private def hyperMonomial (d : ℕ) (j : Fin (10 * d - 3)) (u v wNum : ℤ) : ℤ :=
  if j.val < 5 * d + 1 then
    u ^ j.val * v ^ (5 * d - j.val)
  else
    let b := j.val - (5 * d + 1)
    wNum * u ^ b * v ^ (5 * d - 5 - b)

set_option maxHeartbeats 400000 in
private lemma curve_wdeg_two_three_bound {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) (K _d hC : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      (∀ pt ∈ s, ChartDP1 g h (X ^ K) pt) →
      Set.InjOn proj s →
      ∀ P_int : MvPolynomial (Fin 2) ℤ,
        Prime (MvPolynomial.map (Int.castRingHom ℚ) P_int) → 2 ≤ wdeg12 P_int → wdeg12 P_int ≤ 3 →
          (∀ m : Power, (coeff m P_int).natAbs ≤ X ^ hC) →
          #(locus proj s (MvPolynomial.map (Int.castRingHom ℚ) P_int)) ≤ X ^ (K + 4) := by
  let d_det : ℕ := K + hC + 2
  let N : ℕ := 10 * d_det - 3
  let L : ℕ := N * (N - 1) / 2
  let kGuard : ℕ := 6 * K + 2 * hC + dp1SumCoeff g h + 6
  let detConst : ℕ := N.factorial * (4 * dp1SumCoeff g h) ^ N + 1
  filter_upwards [eventually_ge_atTop 2,
    eventually_ge_atTop (kGuard + 1),
    prime_supply (K + 2),
    eventually_ge_atTop detConst,
    eventually_ge_atTop ((kGuard + 1) * (2 * (10 * d_det)) + 1)]
      with X_sz hX hkGuard hpr hdetC hbig s hs hi P_int hG_pr hw_lo hw_hi hP_coeff
  let G : Curve := MvPolynomial.map (Int.castRingHom ℚ) P_int
  let r := locus proj s G
  obtain hr_emp | ⟨pt₀, hpt₀⟩ := r.eq_empty_or_nonempty
  · change #r ≤ _; simp [hr_emp]
  have hr_sub : r ⊆ s := locus_sub _ _ _
  let l₀ : ℤ := coeff (Finsupp.single 1 1) P_int
  let l₁ : ℤ := coeff (Finsupp.single 0 1 + Finsupp.single 1 1) P_int
  let mc (j : Fin 4) : ℤ := -coeff (Finsupp.single 0 j.val) P_int
  have hP_decomp : P_int =
      (C l₀ + C l₁ * X 0) * X 1 -
        (C (mc 0) + C (mc 1) * X 0 + C (mc 2) * X 0 ^ 2 + C (mc 3) * X 0 ^ 3) := by
    ext m
    have hrhs_c :
        AddMonoidAlgebra.coeff ((C l₀ + C l₁ * (X 0 : MvPolynomial (Fin 2) ℤ)) * X 1 -
          (C (mc 0) + C (mc 1) * X 0 + C (mc 2) * X 0 ^ 2 + C (mc 3) * X 0 ^ 3)) m =
        (if m 0 = 0 ∧ m 1 = 1 then l₀ else 0) +
        (if m 0 = 1 ∧ m 1 = 1 then l₁ else 0) -
        ((if m 0 = 0 ∧ m 1 = 0 then mc 0 else 0) +
         (if m 0 = 1 ∧ m 1 = 0 then mc 1 else 0) +
         (if m 0 = 2 ∧ m 1 = 0 then mc 2 else 0) +
         (if m 0 = 3 ∧ m 1 = 0 then mc 3 else 0)) := by
      have hpr2 (s : Power) :
          s.prod (fun i k => (X i : MvPolynomial (Fin 2) ℤ) ^ k) = (X 0) ^ (s 0) * (X 1) ^ (s 1) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      rw [show (C l₀ + C l₁ * (X 0 : MvPolynomial (Fin 2) ℤ)) * X 1 -
          (C (mc 0) + C (mc 1) * X 0 + C (mc 2) * X 0 ^ 2 + C (mc 3) * X 0 ^ 3) =
        monomial (Finsupp.single 1 1) l₀ +
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) l₁ -
        (monomial (Finsupp.single 0 0) (mc 0) +
         monomial (Finsupp.single 0 1) (mc 1) +
         monomial (Finsupp.single 0 2) (mc 2) +
         monomial (Finsupp.single 0 3) (mc 3)) by
          simp only [monomial_eq, hpr2]; simp; ring]
      simp only [mv_coeff_sub, mv_coeff_add, coeff_monomial]
      have hiff (a b : ℕ) : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = m) ↔
          (m 0 = a ∧ m 1 = b) := by
        constructor
        · intro he; rw [← he]; simp
        · rintro ⟨h0, h1⟩; ext j; fin_cases j <;> simp [h0, h1]
      have hiff0 (a : ℕ) : (Finsupp.single (0 : Fin 2) a = m) ↔ (m 0 = a ∧ m 1 = 0) := by
        simpa using hiff a 0
      have hiff1 : (Finsupp.single (1 : Fin 2) 1 = m) ↔ (m 0 = 0 ∧ m 1 = 1) := by
        simpa using hiff 0 1
      simp only [hiff 1 1, hiff0 0, hiff0 1, hiff0 2, hiff0 3, hiff1]
    rw [hrhs_c]
    by_cases hw_m : m 0 + 2 * m 1 ≤ 3
    · rcases (by omega : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 2 ∧ m 1 = 0) ∨
          (m 0 = 3 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) ∨ (m 0 = 1 ∧ m 1 = 1)) with
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hm_eq : m = Finsupp.single 0 0 := by ext j; fin_cases j <;> simp [h0, h1]
        subst hm_eq; simp [mc]
      · have hm_eq : m = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp [h0, h1]
        subst hm_eq; simp [mc]
      · have hm_eq : m = Finsupp.single 0 2 := by ext j; fin_cases j <;> simp [h0, h1]
        subst hm_eq; simp [mc]
      · have hm_eq : m = Finsupp.single 0 3 := by ext j; fin_cases j <;> simp [h0, h1]
        subst hm_eq; simp [mc]
      · have hm_eq : m = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp [h0, h1]
        subst hm_eq; simp [l₀]
      · have hm_eq : m = Finsupp.single 0 1 + Finsupp.single 1 1 := by
          ext j; fin_cases j <;> simp [h0, h1]
        subst hm_eq; simp [l₁]
    · have hm_not : m ∉ P_int.support := fun hm =>
        hw_m ((Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hm).trans hw_hi)
      rw [notMem_support_iff.mp hm_not]
      have h1 : ¬(m 0 = 0 ∧ m 1 = 1) := by omega
      have h2 : ¬(m 0 = 1 ∧ m 1 = 1) := by omega
      have h3 : ¬(m 0 = 0 ∧ m 1 = 0) := by omega
      have h4 : ¬(m 0 = 1 ∧ m 1 = 0) := by omega
      have h5 : ¬(m 0 = 2 ∧ m 1 = 0) := by omega
      have h6 : ¬(m 0 = 3 ∧ m 1 = 0) := by omega
      simp [h1, h2, h3, h4, h5, h6]
  let L_int : Polynomial ℤ := Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X
  let M_int : Polynomial ℤ :=
    Polynomial.C (mc 0) + Polynomial.C (mc 1) * Polynomial.X +
      Polynomial.C (mc 2) * Polynomial.X ^ 2 + Polynomial.C (mc 3) * Polynomial.X ^ 3
  let L_rat : Polynomial ℚ := L_int.map (Int.castRingHom ℚ)
  let M_rat : Polynomial ℚ := M_int.map (Int.castRingHom ℚ)
  let ιX0 : Polynomial ℚ →+* Curve := (Polynomial.aeval (X 0 : Curve)).toRingHom
  have hιX0_eval (Q : Polynomial ℚ) (z : Plane) : eval z (ιX0 Q) = Q.eval (z 0) := by
    dsimp [ιX0]
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c => simp
  have hιX0_deg (Q : Polynomial ℚ) : (ιX0 Q).totalDegree = Q.natDegree := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    have hQ_sum : ιX0 Q = ∑ i ∈ range (Q.natDegree + 1),
        ιX0 (Polynomial.monomial i (Q.coeff i)) := by
      conv_lhs => arg 2; rw [Q.as_sum_range]
      rw [map_sum]
    apply le_antisymm
    · rw [hQ_sum]
      refine totalDegree_finsetSum_le fun k _ => ?_
      change (Polynomial.aeval (X 0 : Curve) (Polynomial.monomial k (Q.coeff k))).totalDegree ≤
        Q.natDegree
      rw [Polynomial.aeval_monomial]
      by_cases hck : Q.coeff k = 0
      · simp [hck]
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_eq_C_mul]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_pow _ _).trans ?_
      rw [totalDegree_X, mul_one]
      exact Polynomial.le_natDegree_of_ne_zero hck
    · have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      have hmem : Finsupp.single (0 : Fin 2) Q.natDegree ∈ (ιX0 Q).support := by
        rw [mem_support_iff, hQ_sum, coeff_sum]
        rw [sum_eq_single Q.natDegree]
        · change AddMonoidAlgebra.coeff
            (Polynomial.aeval (X 0 : Curve) (Polynomial.monomial Q.natDegree (Q.coeff Q.natDegree)))
            (Finsupp.single 0 Q.natDegree) ≠ 0
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul, smul_eq_C_mul, coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
          simpa using hlc
        · intro k _ hne
          change AddMonoidAlgebra.coeff
            (Polynomial.aeval (X 0 : Curve) (Polynomial.monomial k (Q.coeff k)))
            (Finsupp.single 0 Q.natDegree) = 0
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul, smul_eq_C_mul, coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
          have hne_fs : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single 0 Q.natDegree := by
            intro h; exact hne (by simpa using Finsupp.ext_iff.mp h 0)
          simp [hne_fs]
        · intro hnot
          exact (hnot (mem_range.mpr (Nat.lt_succ_self _))).elim
      simpa using le_totalDegree hmem
  have hG_form : G = ιX0 L_rat * X 1 - ιX0 M_rat := by
    dsimp [G, L_rat, M_rat, L_int, M_int, ιX0]
    conv_lhs => arg 2; rw [hP_decomp]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hL_ne : L_rat ≠ 0 := by
    intro hL0
    have hl₀0 : l₀ = 0 := by
      have h := congrArg (fun Q => Q.coeff 0) hL0
      simp only [L_rat, L_int, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_zero, Int.coe_castRingHom] at h
      exact_mod_cast (by simpa using h : (l₀ : ℚ) = 0)
    have hl₁0 : l₁ = 0 := by
      have h := congrArg (fun Q => Q.coeff 1) hL0
      simp only [L_rat, L_int, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_zero, Int.coe_castRingHom] at h
      exact_mod_cast (by simpa using h : (l₁ : ℚ) = 0)
    have hG_M : G = -ιX0 M_rat := by rw [hG_form, hL0, map_zero, zero_mul, zero_sub]
    have hM_root : M_rat.eval (proj pt₀ 0) = 0 := by
      have hev : eval (proj pt₀) G = 0 := (mem_filter.mp hpt₀).2
      rw [hG_M, map_neg, neg_eq_zero, hιX0_eval] at hev
      exact hev
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hM_root
    have hG_fac : G = (X 0 - C (proj pt₀ 0)) * (-ιX0 Q₁) := by
      rw [hG_M, hQ₁, map_mul]
      have hlin : ιX0 (Polynomial.X - Polynomial.C (proj pt₀ 0)) = X 0 - C (proj pt₀ 0) := by
        simp [ιX0]
      rw [hlin]; ring
    rcases hG_pr.irreducible.isUnit_or_isUnit hG_fac with hu1 | hu2
    · have hd0 := totalDegree_unit_curve_eq_zero hu1
      have hne01 : (0 : Power) ≠ Finsupp.single (0 : Fin 2) 1 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      have h1 : AddMonoidAlgebra.coeff (X 0 - C (proj pt₀ 0) : Curve) (Finsupp.single 0 1) = 1 := by
        rw [mv_coeff_sub, coeff_X, coeff_C]; simp [hne01]
      have hmem : Finsupp.single (0 : Fin 2) 1 ∈ (X 0 - C (proj pt₀ 0) : Curve).support := by
        rw [mem_support_iff, h1]; exact one_ne_zero
      have := le_totalDegree hmem
      simp at this; omega
    · have hd0 := totalDegree_unit_curve_eq_zero hu2
      have hG_deg1 : G.totalDegree ≤ 1 := by
        rw [hG_fac]
        refine (totalDegree_mul _ _).trans ?_
        rw [hd0, add_zero]
        simpa using totalDegree_sub_C_le (X 0 : Curve) (proj pt₀ 0)
      have hw_le1 : wdeg12 P_int ≤ 1 := by
        unfold wdeg12
        refine Finset.sup_le fun m hm => ?_
        have hm1_0 : m 1 = 0 := by
          by_contra hm1_ne
          have hle3 : m 0 + 2 * m 1 ≤ 3 :=
            (Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hm).trans hw_hi
          have hm1_1 : m 1 = 1 := by omega
          rcases (by omega : m 0 = 0 ∨ m 0 = 1) with hm0 | hm0
          · have hm_eq : m = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp [hm0, hm1_1]
            exact mem_support_iff.mp hm (hm_eq ▸ hl₀0)
          · have hm_eq : m = Finsupp.single 0 1 + Finsupp.single 1 1 := by
              ext j; fin_cases j <;> simp [hm0, hm1_1]
            exact mem_support_iff.mp hm (hm_eq ▸ hl₁0)
        have htot : m 0 + m 1 ≤ G.totalDegree :=
          support_deg_any (by rwa [support_map_int_rat])
        omega
      omega
  have hpderiv1_ιX0 (Q : Polynomial ℚ) : pderiv 1 (ιX0 Q) = 0 := by
    dsimp [ιX0]
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, smul_eq_C_mul, pderiv_C_mul]
      have hpow0 : ∀ k : ℕ, pderiv (1 : Fin 2) ((X 0 : Curve) ^ k) = 0 := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pderiv_mul, ih]; simp [pderiv_X]
      rw [hpow0, mul_zero]
  have hιX0_inj : Function.Injective ιX0 := by
    intro Q₁ Q₂ he
    apply Polynomial.funext
    intro t
    have := congrArg (eval ![t, 0]) he
    simpa [hιX0_eval] using this
  have hcop_LM : IsCoprime L_rat M_rat := by
    let D := EuclideanDomain.gcd L_rat M_rat
    have hD_ne : D ≠ 0 := fun hD => hL_ne (EuclideanDomain.gcd_eq_zero_iff.mp hD).1
    obtain ⟨L₁, hL₁⟩ := EuclideanDomain.gcd_dvd_left L_rat M_rat
    obtain ⟨M₁, hM₁⟩ := EuclideanDomain.gcd_dvd_right L_rat M_rat
    have hL₁_ne : L₁ ≠ 0 := fun h0 => hL_ne (by rw [hL₁, h0, mul_zero])
    have hG_fac : G = ιX0 D * (ιX0 L₁ * X 1 - ιX0 M₁) := by
      have hL₁' : L_rat = D * L₁ := hL₁
      have hM₁' : M_rat = D * M₁ := hM₁
      rw [hG_form, hL₁', hM₁', map_mul, map_mul]; ring
    have hfac2_not_unit : ¬IsUnit (ιX0 L₁ * X 1 - ιX0 M₁) := by
      intro hu
      have hd0 := totalDegree_unit_curve_eq_zero hu
      have hC_eq := totalDegree_eq_zero_iff_eq_C.mp hd0
      have hpd := congrArg (pderiv (1 : Fin 2)) hC_eq
      simp only [map_sub, pderiv_mul, hpderiv1_ιX0, zero_mul, zero_add, sub_zero,
        pderiv_C] at hpd
      have hX1 : pderiv (1 : Fin 2) (X 1 : Curve) = 1 := by simp [pderiv_X]
      rw [hX1, mul_one] at hpd
      exact hL₁_ne (hιX0_inj (hpd.trans (map_zero ιX0).symm))
    have huD : IsUnit (ιX0 D) :=
      (hG_pr.irreducible.isUnit_or_isUnit hG_fac).resolve_right hfac2_not_unit
    have hD_deg0 : D.natDegree = 0 := by
      rw [← hιX0_deg]; exact totalDegree_unit_curve_eq_zero huD
    have hDC : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hD_deg0
    have hc0_ne : D.coeff 0 ≠ 0 := fun h0 => hD_ne (hDC.trans (by rw [h0, map_zero]))
    refine ⟨Polynomial.C (D.coeff 0)⁻¹ * EuclideanDomain.gcdA L_rat M_rat,
      Polynomial.C (D.coeff 0)⁻¹ * EuclideanDomain.gcdB L_rat M_rat, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab L_rat M_rat
    change D = _ at hbez
    calc Polynomial.C (D.coeff 0)⁻¹ * EuclideanDomain.gcdA L_rat M_rat * L_rat +
          Polynomial.C (D.coeff 0)⁻¹ * EuclideanDomain.gcdB L_rat M_rat * M_rat
        = Polynomial.C (D.coeff 0)⁻¹ *
            (L_rat * EuclideanDomain.gcdA L_rat M_rat + M_rat * EuclideanDomain.gcdB L_rat M_rat) := by
            ring
      _ = Polynomial.C (D.coeff 0)⁻¹ * Polynomial.C (D.coeff 0) := by rw [← hbez, ← hDC]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hc0_ne, Polynomial.C_1]
  let H_int : Polynomial ℤ :=
    L_int * M_int ^ 3 + dehomogBinary g * M_int * L_int ^ 3 + dehomogBinary h * L_int ^ 4
  let H_rat : Polynomial ℚ := H_int.map (Int.castRingHom ℚ)
  have hL_deg : L_rat.natDegree ≤ 1 := by
    dsimp [L_rat, L_int]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hM_deg : M_rat.natDegree ≤ 3 := by
    dsimp [M_rat, M_int]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp)
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hg_udeg : ((dehomogBinary g).map (Int.castRingHom ℚ)).natDegree ≤ 4 := by
    rw [dehomogBinary_map]
    exact dehomogBinary_natDegree_le (hg.map _)
  have hh_udeg : ((dehomogBinary h).map (Int.castRingHom ℚ)).natDegree ≤ 6 := by
    rw [dehomogBinary_map]
    exact dehomogBinary_natDegree_le (hh.map _)
  have hH_rat_eq : H_rat =
      L_rat * M_rat ^ 3 + (dehomogBinary g).map (Int.castRingHom ℚ) * M_rat * L_rat ^ 3 +
        (dehomogBinary h).map (Int.castRingHom ℚ) * L_rat ^ 4 := by
    dsimp [H_rat, H_int, L_rat, M_rat]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hH_deg : H_rat.natDegree ≤ 10 := by
    rw [hH_rat_eq]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hM3 : (M_rat ^ 3).natDegree ≤ 9 :=
          Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 3 hM_deg)
        omega
      · refine Polynomial.natDegree_mul_le.trans ?_
        have h1 : ((dehomogBinary g).map (Int.castRingHom ℚ) * M_rat).natDegree ≤ 7 :=
          Polynomial.natDegree_mul_le.trans (Nat.add_le_add hg_udeg hM_deg)
        have h2 : (L_rat ^ 3).natDegree ≤ 3 :=
          Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 3 hL_deg)
        omega
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h2 : (L_rat ^ 4).natDegree ≤ 4 :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 4 hL_deg)
      omega
  have hH_nonsq : ∀ Q : Polynomial ℚ, H_rat ≠ Q ^ 2 := by
    intro Q hQ
    by_cases hl₁_ne : l₁ ≠ 0
    · have hl₁Q : (l₁ : ℚ) ≠ 0 := by exact_mod_cast hl₁_ne
      let ρ : ℚ := -(l₀ : ℚ) / (l₁ : ℚ)
      have hL_lin : L_rat = Polynomial.C (l₁ : ℚ) * (Polynomial.X - Polynomial.C ρ) := by
        apply Polynomial.funext; intro t
        simp [L_rat, L_int, ρ]; field_simp [hl₁Q]; ring
      have hL_ρ : L_rat.eval ρ = 0 := by rw [hL_lin]; simp
      have hQ_ρ : Q.eval ρ = 0 := by
        have hsq : (Q.eval ρ) ^ 2 = 0 := by
          rw [← Polynomial.eval_pow, ← hQ, hH_rat_eq]
          simp [hL_ρ]
        exact sq_eq_zero_iff.mp hsq
      obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_ρ
      have hXρ_ne : Polynomial.X - Polynomial.C ρ ≠ 0 := Polynomial.X_sub_C_ne_zero ρ
      have hdiv_step : Polynomial.C (l₁ : ℚ) * M_rat ^ 3 +
          (Polynomial.X - Polynomial.C ρ) *
            ((dehomogBinary g).map (Int.castRingHom ℚ) * M_rat *
              (Polynomial.C (l₁ : ℚ) ^ 3 * (Polynomial.X - Polynomial.C ρ)) +
             (dehomogBinary h).map (Int.castRingHom ℚ) *
              (Polynomial.C (l₁ : ℚ) ^ 4 * (Polynomial.X - Polynomial.C ρ) ^ 2)) =
          (Polynomial.X - Polynomial.C ρ) * Q₁ ^ 2 := by
        apply mul_left_cancel₀ hXρ_ne
        have hH_Q := hQ
        rw [hH_rat_eq, hL_lin, hQ₁] at hH_Q
        linear_combination hH_Q
      have hev_ρ := congrArg (Polynomial.eval ρ) hdiv_step
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_mul, add_zero] at hev_ρ
      have hM_ρ : M_rat.eval ρ = 0 := by
        have h30 : M_rat.eval ρ ^ 3 = 0 := (mul_eq_zero.mp hev_ρ).resolve_left hl₁Q
        by_contra hne
        exact pow_ne_zero 3 hne h30
      obtain ⟨U, V, hUV⟩ := hcop_LM
      have h1 := congrArg (Polynomial.eval ρ) hUV
      simp [hL_ρ, hM_ρ] at h1
    · push Not at hl₁_ne
      have hl₀_ne : l₀ ≠ 0 := fun hl₀0 => hL_ne (by simp [L_rat, L_int, hl₀0, hl₁_ne])
      have hl₀Q : (l₀ : ℚ) ≠ 0 := by exact_mod_cast hl₀_ne
      have hL_const : L_rat = Polynomial.C (l₀ : ℚ) := by simp [L_rat, L_int, hl₁_ne]
      by_cases hmc3_ne : mc 3 ≠ 0
      · have hmc3Q : (mc 3 : ℚ) ≠ 0 := by exact_mod_cast hmc3_ne
        have hM_coeff3 : M_rat.coeff 3 = (mc 3 : ℚ) := by
          simp only [M_rat, M_int, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_C, Polynomial.map_X, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow, Int.coe_castRingHom]
          norm_num
        have hM_deg3 : M_rat.natDegree = 3 :=
          Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hM_deg (hM_coeff3 ▸ hmc3Q)
        have hM_lc : M_rat.leadingCoeff = (mc 3 : ℚ) := by
          rw [Polynomial.leadingCoeff, hM_deg3, hM_coeff3]
        have hM3_deg9 : (M_rat ^ 3).natDegree = 9 := by
          rw [Polynomial.natDegree_pow, hM_deg3]
        have hM3_c9 : (M_rat ^ 3).coeff 9 = (mc 3 : ℚ) ^ 3 := by
          rw [← hM3_deg9, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow, hM_lc]
        have ht2_deg : ((dehomogBinary g).map (Int.castRingHom ℚ) * M_rat * L_rat ^ 3).natDegree ≤ 7 := by
          rw [hL_const]
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 : ((dehomogBinary g).map (Int.castRingHom ℚ) * M_rat).natDegree ≤ 7 :=
            Polynomial.natDegree_mul_le.trans (Nat.add_le_add hg_udeg hM_deg)
          have h2 : (Polynomial.C (l₀ : ℚ) ^ 3).natDegree = 0 := by
            rw [← Polynomial.C_pow, Polynomial.natDegree_C]
          omega
        have ht3_deg : ((dehomogBinary h).map (Int.castRingHom ℚ) * L_rat ^ 4).natDegree ≤ 6 := by
          rw [hL_const, ← Polynomial.C_pow]
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_C, add_zero]
          exact hh_udeg
        have hH_c9 : H_rat.coeff 9 = (l₀ : ℚ) * (mc 3 : ℚ) ^ 3 := by
          rw [hH_rat_eq, Polynomial.coeff_add, Polynomial.coeff_add,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
              ((dehomogBinary g).map (Int.castRingHom ℚ) * M_rat * L_rat ^ 3).natDegree < 9),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
              ((dehomogBinary h).map (Int.castRingHom ℚ) * L_rat ^ 4).natDegree < 9),
            add_zero, add_zero, hL_const, Polynomial.coeff_C_mul, hM3_c9]
        have hH_deg_le9 : H_rat.natDegree ≤ 9 := by
          rw [hH_rat_eq]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
          rw [hL_const]
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_C, zero_add, hM3_deg9]
        have hH_deg9 : H_rat.natDegree = 9 :=
          Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hH_deg_le9
            (hH_c9 ▸ mul_ne_zero hl₀Q (pow_ne_zero 3 hmc3Q))
        rw [hQ, Polynomial.natDegree_pow] at hH_deg9
        omega
      · push Not at hmc3_ne
        let A_uni : Polynomial ℚ := Polynomial.C (l₀ : ℚ)⁻¹ * M_rat
        have hM_deg2 : M_rat.natDegree ≤ 2 := by
          dsimp [M_rat, M_int]
          simp only [hmc3_ne, map_zero, zero_mul, add_zero,
            Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_C, Polynomial.map_X]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact Polynomial.natDegree_mul_le.trans (by simp)
          · exact Polynomial.natDegree_mul_le.trans (by simp)
        have hA_deg2 : A_uni.natDegree ≤ 2 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, zero_add]; exact hM_deg2)
        let B_uni : Polynomial ℚ := Polynomial.C ((l₀ : ℚ)⁻¹ ^ 2) * Q
        have hB_sq : B_uni ^ 2 =
            A_uni ^ 3 + dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) g) * A_uni +
              dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) h) := by
          rw [← dehomogBinary_map, ← dehomogBinary_map]
          have hM_eq : M_rat = Polynomial.C (l₀ : ℚ) * A_uni := by
            dsimp [A_uni]
            rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hl₀Q, Polynomial.C_1, one_mul]
          have hH_Q := hQ
          rw [hH_rat_eq, hL_const, hM_eq] at hH_Q
          apply Polynomial.funext; intro t
          have ht := congrArg (Polynomial.eval t) hH_Q
          simp only [B_uni, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C] at ht ⊢
          field_simp [hl₀Q]
          rw [← ht]
          ring
        have hB_deg3 : B_uni.natDegree ≤ 3 := by
          have hrhs_deg : (A_uni ^ 3 +
              dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) g) * A_uni +
              dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) h)).natDegree ≤ 6 := by
            rw [← dehomogBinary_map, ← dehomogBinary_map]
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hh_udeg)
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 3 hA_deg2)
            · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hg_udeg hA_deg2)
          rw [← hB_sq, Polynomial.natDegree_pow] at hrhs_deg
          omega
        let A₂ := homogUni 2 A_uni
        let B₃ := homogUni 3 B_uni
        have hAB_hom_id : B₃ ^ 2 =
            A₂ ^ 3 + MvPolynomial.map (Int.castRingHom ℚ) g * A₂ +
              MvPolynomial.map (Int.castRingHom ℚ) h := by
          apply sub_eq_zero.mp
          apply eq_zero_of_isHomogeneous_of_dehomogBinary_eq_zero (n := 6)
          · refine IsHomogeneous.sub ((homogUni_isHomogeneous 3 B_uni).pow 2) ?_
            refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) (hh.map _)
            · exact (homogUni_isHomogeneous 2 A_uni).pow 3
            · exact (hg.map _).mul (homogUni_isHomogeneous 2 A_uni)
          · simp only [map_sub, map_add, map_mul, map_pow]
            rw [dehomogBinary_homogUni hB_deg3, dehomogBinary_homogUni hA_deg2, hB_sq, sub_self]
        obtain ⟨p₀, hp₀_eq, hv₀, _, _, hon₀, hoff₀, _⟩ := hs pt₀ (hr_sub hpt₀)
        have hv₀Q : (p₀ 1 : ℚ) ≠ 0 := by exact_mod_cast hv₀.ne'
        have hx₀_A₂ : (p₀ 2 : ℚ) = eval ![(p₀ 0 : ℚ), (p₀ 1 : ℚ)] A₂ := by
          have hevG : eval (proj pt₀) G = 0 := (mem_filter.mp hpt₀).2
          rw [hp₀_eq, proj_toSievePoint hv₀.ne', hG_form] at hevG
          simp only [map_sub, map_mul, eval_X, hιX0_eval, hL_const, Polynomial.eval_C] at hevG
          change (l₀ : ℚ) * ((p₀ 2 : ℚ) / (p₀ 1 : ℚ) ^ 2) - M_rat.eval ((p₀ 0 : ℚ) / (p₀ 1 : ℚ)) = 0 at hevG
          have hb_eq : (p₀ 2 : ℚ) / ((p₀ 1 : ℚ) ^ 2) = A_uni.eval ((p₀ 0 : ℚ) / (p₀ 1 : ℚ)) := by
            dsimp [A_uni]
            rw [Polynomial.eval_mul, Polynomial.eval_C]
            field_simp [hl₀Q, hv₀Q] at hevG ⊢
            linarith
          rw [show A₂ = homogUni 2 A_uni from rfl, eval_homogUni hA_deg2 hv₀Q, ← hb_eq]
          field_simp [hv₀Q]
        have hy₀_sq : (p₀ 3 : ℚ) ^ 2 = (eval ![(p₀ 0 : ℚ), (p₀ 1 : ℚ)] B₃) ^ 2 := by
          have hsurf := (onDP1_iff g h p₀).mp hon₀
          have hsurfQ : (p₀ 3 : ℚ) ^ 2 =
              (p₀ 2 : ℚ) ^ 3 + (eval ![p₀ 0, p₀ 1] g : ℚ) * (p₀ 2 : ℚ) +
                (eval ![p₀ 0, p₀ 1] h : ℚ) := by exact_mod_cast hsurf
          have hbinQ (P : BinaryForm) :
              (eval ![p₀ 0, p₀ 1] P : ℚ) =
                eval ![(p₀ 0 : ℚ), (p₀ 1 : ℚ)] (MvPolynomial.map (Int.castRingHom ℚ) P) := by
            have hfn : (Int.castRingHom ℚ ∘ ![p₀ 0, p₀ 1]) = ![(p₀ 0 : ℚ), (p₀ 1 : ℚ)] := by
              ext i; fin_cases i <;> rfl
            rw [← hfn]
            exact map_eval (Int.castRingHom ℚ) ![p₀ 0, p₀ 1] P
          have hev_id := congrArg (eval ![(p₀ 0 : ℚ), (p₀ 1 : ℚ)]) hAB_hom_id
          simp only [map_pow, map_add, map_mul, ← hx₀_A₂, ← hbinQ g, ← hbinQ h] at hev_id
          exact hsurfQ.trans hev_id.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy₀_sq with hy_pos | hy_neg
        · exact hoff₀.1 ⟨A₂, B₃, homogUni_isHomogeneous 2 A_uni,
            homogUni_isHomogeneous 3 B_uni, hAB_hom_id, hx₀_A₂, hy_pos⟩
        · exact hoff₀.1 ⟨A₂, -B₃, homogUni_isHomogeneous 2 A_uni,
            (homogUni_isHomogeneous 3 B_uni).neg, by rw [neg_sq]; exact hAB_hom_id,
            hx₀_A₂, by rw [map_neg]; exact hy_neg⟩
  -- Choose underlying primitive `v > 0` points `p_of pt` for each `pt ∈ r`.
  have hpt_ex (pt : Point) :
      (pt ∈ r → ∃ p : DP1Point, pt = toSievePoint p ∧ 0 < p 1 ∧ p 3 ≠ 0 ∧
        WeightedSmallDP1 (X_sz ^ K) p ∧ OnDP1 g h p ∧ OffAccumulatingDP1 g h p ∧ IsPrimitiveDP1 p) :=
    fun hptr => hs pt (hr_sub hptr)
  let p_of (pt : Point) : DP1Point :=
    if hptr : pt ∈ r then (hpt_ex pt hptr).choose else 0
  have hp_of_spec (pt : Point) (hptr : pt ∈ r) :
      pt = toSievePoint (p_of pt) ∧ 0 < p_of pt 1 ∧ p_of pt 3 ≠ 0 ∧
        WeightedSmallDP1 (X_sz ^ K) (p_of pt) ∧ OnDP1 g h (p_of pt) := by
    simp only [p_of, hptr, ↓reduceDIte]
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := (hpt_ex pt hptr).choose_spec
    exact ⟨h1, h2, h3, h4, h5⟩
  let Lhom (p : DP1Point) : ℤ := l₀ * p 1 + l₁ * p 0
  let Mhom (p : DP1Point) : ℤ :=
    mc 0 * (p 1) ^ 3 + mc 1 * (p 0) * (p 1) ^ 2 + mc 2 * (p 0) ^ 2 * (p 1) + mc 3 * (p 0) ^ 3
  let wNum (p : DP1Point) : ℤ := p 3 * (Lhom p) ^ 2
  have hLM_int (pt : Point) (hptr : pt ∈ r) :
      Lhom (p_of pt) * (p_of pt 2) = Mhom (p_of pt) := by
    obtain ⟨hpt_eq, hv_pos, _, _, _⟩ := hp_of_spec pt hptr
    have hvQ : (p_of pt 1 : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have hev : eval (proj pt) G = 0 := (mem_filter.mp hptr).2
    rw [hpt_eq, proj_toSievePoint hv_pos.ne', hG_form] at hev
    simp only [map_sub, map_mul, eval_X, hιX0_eval, L_rat, M_rat, L_int, M_int,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Int.coe_castRingHom] at hev
    change ((l₀ : ℚ) + (l₁ : ℚ) * ((p_of pt 0 : ℚ) / (p_of pt 1 : ℚ))) *
        ((p_of pt 2 : ℚ) / (p_of pt 1 : ℚ) ^ 2) -
      ((mc 0 : ℚ) + (mc 1 : ℚ) * ((p_of pt 0 : ℚ) / (p_of pt 1 : ℚ)) +
        (mc 2 : ℚ) * ((p_of pt 0 : ℚ) / (p_of pt 1 : ℚ)) ^ 2 +
        (mc 3 : ℚ) * ((p_of pt 0 : ℚ) / (p_of pt 1 : ℚ)) ^ 3) = 0 at hev
    suffices ((Lhom (p_of pt) * (p_of pt 2) : ℤ) : ℚ) = (Mhom (p_of pt) : ℚ) by
      exact_mod_cast this
    dsimp [Lhom, Mhom]
    push_cast
    field_simp [hvQ] at hev
    linear_combination hev
  have hLhom_ne (pt : Point) (hptr : pt ∈ r) : Lhom (p_of pt) ≠ 0 := by
    intro hL0
    obtain ⟨_, hv_pos, _, _, _⟩ := hp_of_spec pt hptr
    have hvQ : (p_of pt 1 : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    let a : ℚ := (p_of pt 0 : ℚ) / (p_of pt 1 : ℚ)
    have hM0 : Mhom (p_of pt) = 0 := by
      have := hLM_int pt hptr
      rw [hL0, zero_mul] at this
      exact this.symm
    have hLa : L_rat.eval a = 0 := by
      have h0Q : (Lhom (p_of pt) : ℚ) = 0 := by exact_mod_cast hL0
      dsimp [L_rat, L_int, a]; dsimp [Lhom] at h0Q
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Int.coe_castRingHom]
      field_simp [hvQ]
      push_cast at h0Q
      linarith
    have hMa : M_rat.eval a = 0 := by
      have h0Q : (Mhom (p_of pt) : ℚ) = 0 := by exact_mod_cast hM0
      dsimp [M_rat, M_int, a]; dsimp [Mhom] at h0Q
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Int.coe_castRingHom]
      field_simp [hvQ]
      push_cast at h0Q
      linarith
    obtain ⟨U, V, hUV⟩ := hcop_LM
    have h1 := congrArg (Polynomial.eval a) hUV
    simp [hLa, hMa] at h1
  have hwNum_sq_ring (pt : Point) (hptr : pt ∈ r) {R : Type} [CommRing R]
      (invV : R) (hinvV : (p_of pt 1 : R) * invV = 1) :
      ((wNum (p_of pt) : R) * invV ^ 5) ^ 2 =
        (H_int.map (Int.castRingHom R)).eval ((p_of pt 0 : R) * invV) := by
    obtain ⟨_, _, _, _, hon⟩ := hp_of_spec pt hptr
    let p := p_of pt
    have hsurf := (onDP1_iff g h p).mp hon
    have hlm := hLM_int pt hptr
    have hbin_hom (P : BinaryForm) (n : ℕ) (hP : P.IsHomogeneous n) :
        (eval ![p 0, p 1] P : R) * invV ^ n =
          ((dehomogBinary P).map (Int.castRingHom R)).eval ((p 0 : R) * invV) := by
      rw [dehomogBinary_map, dehomogBinary_eval]
      have hcast : (eval ![p 0, p 1] P : R) =
          eval ![(p 0 : R), (p 1 : R)] (MvPolynomial.map (Int.castRingHom R) P) := by
        have hfn : (Int.castRingHom R ∘ ![p 0, p 1]) = ![(p 0 : R), (p 1 : R)] := by
          ext i; fin_cases i <;> rfl
        rw [← hfn]; exact map_eval (Int.castRingHom R) ![p 0, p 1] P
      have hvec : ![(p 0 : R) * invV, (1 : R)] =
          fun i : Fin 2 => invV * (![(p 0 : R), (p 1 : R)] i) := by
        ext i; fin_cases i
        · change (p 0 : R) * invV = invV * (p 0 : R); ring
        · change (1 : R) = invV * (p_of pt 1 : R); rw [mul_comm, hinvV]
      rw [hvec, scale_eval (hP.map _), hcast, mul_comm]
    have hg_R := hbin_hom g 4 hg
    have hh_R := hbin_hom h 6 hh
    have hL_R : (Lhom p : R) * invV =
        (L_int.map (Int.castRingHom R)).eval ((p 0 : R) * invV) := by
      dsimp [Lhom, L_int]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Int.coe_castRingHom]
      push_cast
      calc ((l₀ : R) * (p 1 : R) + (l₁ : R) * (p 0 : R)) * invV
          = (l₀ : R) * ((p 1 : R) * invV) + (l₁ : R) * ((p 0 : R) * invV) := by ring
        _ = (l₀ : R) + (l₁ : R) * ((p 0 : R) * invV) := by rw [hinvV, mul_one]
    have hM_R : (Mhom p : R) * invV ^ 3 =
        (M_int.map (Int.castRingHom R)).eval ((p 0 : R) * invV) := by
      dsimp [Mhom, M_int]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Int.coe_castRingHom]
      push_cast
      have h1 : (p 1 : R) ^ 3 * invV ^ 3 = 1 := by rw [← mul_pow, hinvV, one_pow]
      have h2 : (p 1 : R) ^ 2 * invV ^ 2 = 1 := by rw [← mul_pow, hinvV, one_pow]
      calc ((mc 0 : R) * (p 1 : R) ^ 3 + (mc 1 : R) * (p 0 : R) * (p 1 : R) ^ 2 +
            (mc 2 : R) * (p 0 : R) ^ 2 * (p 1 : R) + (mc 3 : R) * (p 0 : R) ^ 3) * invV ^ 3
          = (mc 0 : R) * ((p 1 : R) ^ 3 * invV ^ 3) +
            (mc 1 : R) * ((p 0 : R) * invV) * ((p 1 : R) ^ 2 * invV ^ 2) +
            (mc 2 : R) * ((p 0 : R) * invV) ^ 2 * ((p 1 : R) * invV) +
            (mc 3 : R) * ((p 0 : R) * invV) ^ 3 := by ring
        _ = _ := by rw [h1, h2, hinvV]; ring
    have hsurf_L : (wNum p) ^ 2 =
        Lhom p * (Mhom p) ^ 3 + eval ![p 0, p 1] g * Mhom p * (Lhom p) ^ 3 +
          eval ![p 0, p 1] h * (Lhom p) ^ 4 := by
      dsimp [wNum]
      calc (p 3 * (Lhom p) ^ 2) ^ 2
          = (p 3) ^ 2 * (Lhom p) ^ 4 := by ring
        _ = ((p 2) ^ 3 + eval ![p 0, p 1] g * (p 2) + eval ![p 0, p 1] h) * (Lhom p) ^ 4 := by
              rw [hsurf]
        _ = Lhom p * (Lhom p * p 2) ^ 3 +
              eval ![p 0, p 1] g * (Lhom p * p 2) * (Lhom p) ^ 3 +
              eval ![p 0, p 1] h * (Lhom p) ^ 4 := by ring
        _ = _ := by rw [hlm]
    have hsurf_LR := congrArg (Int.castRingHom R) hsurf_L
    simp only [map_pow, map_add, map_mul, Int.coe_castRingHom] at hsurf_LR
    dsimp only [H_int]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    dsimp only [p] at hg_R hh_R hL_R hM_R hsurf_LR ⊢
    rw [← hL_R, ← hM_R, ← hg_R, ← hh_R]
    calc ((wNum (p_of pt) : R) * invV ^ 5) ^ 2
        = (wNum (p_of pt) : R) ^ 2 * invV ^ 10 := by ring
      _ = _ := by rw [hsurf_LR]; ring
  let aCoord (pt : Point) : ℚ := ((p_of pt) 0 : ℚ) / ((p_of pt) 1 : ℚ)
  let wCoord (pt : Point) : ℚ := ((wNum (p_of pt)) : ℚ) / (((p_of pt) 1 : ℚ) ^ 5)
  have haCoord_inj : Set.InjOn aCoord r := by
    intro pt₁ h₁ pt₂ h₂ ha_eq
    obtain ⟨heq₁, hv₁, _, _, _⟩ := hp_of_spec pt₁ h₁
    obtain ⟨heq₂, hv₂, _, _, _⟩ := hp_of_spec pt₂ h₂
    apply hi (hr_sub h₁) (hr_sub h₂)
    have h0_eq : proj pt₁ 0 = proj pt₂ 0 := by
      rw [heq₁, heq₂, proj_toSievePoint hv₁.ne', proj_toSievePoint hv₂.ne']
      exact ha_eq
    have h1_eq : proj pt₁ 1 = proj pt₂ 1 := by
      have hL1 : (Lhom (p_of pt₁) : ℚ) ≠ 0 := by exact_mod_cast hLhom_ne pt₁ h₁
      have hL2 : (Lhom (p_of pt₂) : ℚ) ≠ 0 := by exact_mod_cast hLhom_ne pt₂ h₂
      have hv1Q : (p_of pt₁ 1 : ℚ) ≠ 0 := by exact_mod_cast hv₁.ne'
      have hv2Q : (p_of pt₂ 1 : ℚ) ≠ 0 := by exact_mod_cast hv₂.ne'
      have hb_form (pt : Point) (hptr : pt ∈ r) :
          proj pt 1 = M_rat.eval (aCoord pt) / L_rat.eval (aCoord pt) := by
        obtain ⟨heq, hv, _, _, _⟩ := hp_of_spec pt hptr
        have hvQ : (p_of pt 1 : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
        have hLa_ne : L_rat.eval (aCoord pt) ≠ 0 := by
          have hL_neQ : (Lhom (p_of pt) : ℚ) ≠ 0 := by exact_mod_cast hLhom_ne pt hptr
          have hLa_eq : L_rat.eval (aCoord pt) = (Lhom (p_of pt) : ℚ) / (p_of pt 1 : ℚ) := by
            dsimp [L_rat, L_int, Lhom, aCoord]
            simp [Polynomial.map_add, Polynomial.map_mul]; field_simp [hvQ]
          rw [hLa_eq]; exact div_ne_zero hL_neQ hvQ
        have hev : eval (proj pt) G = 0 := (mem_filter.mp hptr).2
        have hp0 : proj pt 0 = aCoord pt := by
          conv_lhs => rw [heq, proj_toSievePoint hv.ne']
          rfl
        rw [hG_form] at hev
        simp only [map_sub, map_mul, eval_X, hιX0_eval, hp0] at hev
        change L_rat.eval (aCoord pt) * proj pt 1 - M_rat.eval (aCoord pt) = 0 at hev
        exact eq_div_iff hLa_ne |>.mpr (by linarith)
      rw [hb_form pt₁ h₁, hb_form pt₂ h₂, ha_eq]
    ext j; fin_cases j
    · exact h0_eq
    · exact h1_eq
  have hwNum_bound (pt : Point) (hptr : pt ∈ r) :
      (wNum (p_of pt)).natAbs ≤ 4 * dp1SumCoeff g h * X_sz ^ (5 * K + 2 * hC) := by
    obtain ⟨_, _, _, hsm, hon⟩ := hp_of_spec pt hptr
    have hL_le : (Lhom (p_of pt)).natAbs ≤ 2 * X_sz ^ (K + hC) := by
      dsimp [Lhom]
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, pow_add, mul_comm (X_sz ^ K) (X_sz ^ hC), two_mul]
      exact Nat.add_le_add
        (Nat.mul_le_mul (hP_coeff _) hsm.2.1)
        (Nat.mul_le_mul (hP_coeff _) hsm.1)
    have hy_le : (p_of pt 3).natAbs ≤ dp1SumCoeff g h * (X_sz ^ K) ^ 3 :=
      y_dp1_natAbs_le hg hh hsm hon
    dsimp [wNum]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    calc (p_of pt 3).natAbs * (Lhom (p_of pt)).natAbs ^ 2
        ≤ (dp1SumCoeff g h * (X_sz ^ K) ^ 3) * (2 * X_sz ^ (K + hC)) ^ 2 :=
          Nat.mul_le_mul hy_le (Nat.pow_le_pow_left hL_le 2)
      _ = 4 * dp1SumCoeff g h * ((X_sz ^ K) ^ 3 * (X_sz ^ (K + hC)) ^ 2) := by ring
      _ = 4 * dp1SumCoeff g h * X_sz ^ (5 * K + 2 * hC) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 2; ring
  obtain ⟨tPrimes, ht_card, hq_info, hcov_primes⟩ :=
    cover_sharp (K := K) (k := kGuard) hX hkGuard hpr
  let f_q (q : ℕ) := r.filter fun pt => ¬(q : ℤ) ∣ 2 * (p_of pt 1) * wNum (p_of pt)
  have hr_cover : r ⊆ tPrimes.biUnion f_q := by
    intro pt hptr
    obtain ⟨_, hv_pos, hy_ne, hsm, _⟩ := hp_of_spec pt hptr
    have hw_ne : wNum (p_of pt) ≠ 0 :=
      mul_ne_zero hy_ne (pow_ne_zero 2 (hLhom_ne pt hptr))
    have hnz : 2 * (p_of pt 1) * wNum (p_of pt) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by decide) hv_pos.ne') hw_ne
    have habs : (2 * (p_of pt 1) * wNum (p_of pt)).natAbs ≤ X_sz ^ kGuard := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have h8_le : 8 ≤ X_sz ^ 3 := Nat.pow_le_pow_left hX 3
      have hc_pow : dp1SumCoeff g h ≤ X_sz ^ dp1SumCoeff g h :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX _)
      calc (2 : ℤ).natAbs * (p_of pt 1).natAbs * (wNum (p_of pt)).natAbs
          ≤ 2 * X_sz ^ K * (4 * dp1SumCoeff g h * X_sz ^ (5 * K + 2 * hC)) :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl hsm.2.1) (hwNum_bound pt hptr)
        _ = 8 * dp1SumCoeff g h * X_sz ^ (6 * K + 2 * hC) := by
            rw [show 6 * K + 2 * hC = K + (5 * K + 2 * hC) by ring, pow_add]; ring
        _ ≤ X_sz ^ 3 * X_sz ^ dp1SumCoeff g h * X_sz ^ (6 * K + 2 * hC) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h8_le hc_pow)
        _ ≤ X_sz ^ kGuard := by
            rw [← pow_add, ← pow_add]
            exact Nat.pow_le_pow_right (by omega) (by dsimp [kGuard]; omega)
    obtain ⟨q, hqt, hnd⟩ := hcov_primes _ hnz habs
    exact mem_biUnion.mpr ⟨q, hqt, mem_filter.mpr ⟨hptr, hnd⟩⟩
  have bound_at_prime (q : ℕ) (hqt : q ∈ tPrimes) : #(f_q q) ≤ 2 * (10 * d_det) * q := by
    obtain ⟨hq_pr, hq_lo, _⟩ := hq_info q hqt
    let _ : Fact q.Prime := ⟨hq_pr⟩
    let resPair (pt : Point) : ZMod q × ZMod q :=
      ((p_of pt 0 : ZMod q) / (p_of pt 1 : ZMod q),
       (wNum (p_of pt) : ZMod q) / ((p_of pt 1 : ZMod q) ^ 5))
    have hparts_q (pt : Point) (hxf : pt ∈ f_q q) :
        ¬(q : ℤ) ∣ (2 : ℤ) ∧ ¬(q : ℤ) ∣ p_of pt 1 ∧ ¬(q : ℤ) ∣ wNum (p_of pt) := by
      have hnd := (mem_filter.mp hxf).2
      exact ⟨fun h1 => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _),
        fun h2 => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _),
        fun h3 => hnd (dvd_mul_of_dvd_right h3 _)⟩
    have himg_classes : #((f_q q).image resPair) ≤ 2 * q := by
      have hmap_fst : #((f_q q).image resPair) ≤
          2 * #(((f_q q).image resPair).image Prod.fst) := by
        apply card_le_mul_card_image
        intro a0 _
        let fib := ((f_q q).image resPair).filter fun pr => pr.1 = a0
        let Psq : Polynomial (ZMod q) :=
          Polynomial.X ^ 2 - Polynomial.C ((H_int.map (Int.castRingHom (ZMod q))).eval a0)
        have hPsq_deg : Psq.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
        have hPsq_ne : Psq ≠ 0 := by
          intro hz; rw [hz, Polynomial.natDegree_zero] at hPsq_deg; omega
        have hinj_snd : Set.InjOn Prod.snd (fib : Set (ZMod q × ZMod q)) := by
          intro a₁ ha₁ a₂ ha₂ he
          exact Prod.ext ((mem_filter.mp ha₁).2.trans (mem_filter.mp ha₂).2.symm) he
        rw [← card_image_of_injOn hinj_snd]
        refine (Polynomial.card_le_degree_of_subset_roots (p := Psq) fun w0 hw0 => ?_).trans
          hPsq_deg.le
        obtain ⟨pr, hpr_fib, rfl⟩ := mem_image.mp hw0
        obtain ⟨hpr_im, hpr_fst⟩ := mem_filter.mp hpr_fib
        obtain ⟨pt_y, hpty_f, rfl⟩ := mem_image.mp hpr_im
        have hv_zq : (p_of pt_y 1 : ZMod q) ≠ 0 := fun hz =>
          (hparts_q pt_y hpty_f).2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
        have hsq_z := hwNum_sq_ring pt_y (mem_filter.mp hpty_f).1
          ((p_of pt_y 1 : ZMod q)⁻¹) (mul_inv_cancel₀ hv_zq)
        rw [Polynomial.mem_roots hPsq_ne, Polynomial.IsRoot]
        dsimp [Psq, resPair] at hpr_fst ⊢
        rw [← hpr_fst]
        simp only [div_eq_mul_inv, inv_pow] at hsq_z ⊢
        simp [hsq_z]
      refine hmap_fst.trans (Nat.mul_le_mul_left 2 ?_)
      exact (card_le_univ _).trans (by simp [ZMod.card])
    rw [show 2 * (10 * d_det) * q = (10 * d_det) * (2 * q) by ring]
    refine le_trans ?_ (Nat.mul_le_mul_left (10 * d_det) himg_classes)
    apply card_le_mul_card_image
    intro cls _
    let S := (f_q q).filter fun pt => resPair pt = cls
    change #S ≤ 10 * d_det
    by_cases hS_empty : S = ∅
    · simp [hS_empty]
    obtain ⟨xb, hxb⟩ := nonempty_iff_ne_empty.mpr hS_empty
    have hS_sub_f : S ⊆ f_q q := filter_subset _ _
    have hS_sub_r : S ⊆ r := fun pt hpt => (mem_filter.mp (hS_sub_f hpt)).1
    let R := ZMod (q ^ L)
    obtain ⟨inv2, hinv2⟩ := zmod_inv_of_not_dvd hq_pr L (hparts_q xb (hS_sub_f hxb)).1
    have hinvV_ex (pt : Point) (hxS : pt ∈ S) : ∃ w : R, (p_of pt 1 : R) * w = 1 :=
      zmod_inv_of_not_dvd hq_pr L (hparts_q pt (hS_sub_f hxS)).2.1
    choose invV hinvV using hinvV_ex
    obtain ⟨invWb, hinvWb⟩ := zmod_inv_of_not_dvd hq_pr L (hparts_q xb (hS_sub_f hxb)).2.2
    let aR (pt : Point) (hxS : pt ∈ S) : R := (p_of pt 0 : R) * invV pt hxS
    let wR (pt : Point) (hxS : pt ∈ S) : R := (wNum (p_of pt) : R) * (invV pt hxS) ^ 5
    let a₀R : R := aR xb hxb
    let w₀R : R := wR xb hxb
    let u_invR : R := inv2 * invWb * (p_of xb 1 : R) ^ 5
    have hu_invR : 2 * w₀R * u_invR = 1 := by
      dsimp [w₀R, wR, u_invR]
      calc 2 * ((wNum (p_of xb) : R) * invV xb hxb ^ 5) * (inv2 * invWb * (p_of xb 1 : R) ^ 5)
          = ((2 : ℤ) : R) * inv2 * ((wNum (p_of xb) : R) * invWb) *
              ((p_of xb 1 : R) * invV xb hxb) ^ 5 := by simp; ring
        _ = 1 := by rw [hinv2, hinvWb, hinvV xb hxb]; ring
    let HR : Polynomial R :=
      (H_int.map (Int.castRingHom R)).comp (Polynomial.C a₀R + Polynomial.X)
    have hwR_sq (pt : Point) (hxS : pt ∈ S) :
        (wR pt hxS) ^ 2 = HR.eval (aR pt hxS - a₀R) := by
      dsimp [HR, wR, aR]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        add_sub_cancel]
      exact hwNum_sq_ring pt (hS_sub_r hxS) (invV pt hxS) (hinvV pt hxS)
    obtain ⟨PHensel, hPHensel⟩ := hensel_sqrt_poly HR w₀R u_invR (q : R) hu_invR L
    have hwR_poly (pt : Point) (hxS : pt ∈ S) :
        ∃ ξ : R, aR pt hxS - a₀R = (q : R) * ξ ∧ wR pt hxS = PHensel.eval ((q : R) * ξ) := by
      have hres_eq : resPair pt = resPair xb :=
        (mem_filter.mp hxS).2.trans (mem_filter.mp hxb).2.symm
      have hv1_zq : (p_of pt 1 : ZMod q) ≠ 0 := fun hz =>
        (hparts_q pt (hS_sub_f hxS)).2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      have hvb_zq : (p_of xb 1 : ZMod q) ≠ 0 := fun hz =>
        (hparts_q xb (hS_sub_f hxb)).2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      have ha_dvd : (q : ℤ) ∣ p_of pt 0 * p_of xb 1 - p_of xb 0 * p_of pt 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
          sub_eq_zero]
        exact (div_eq_div_iff hv1_zq hvb_zq).mp (congrArg Prod.fst hres_eq)
      have hw_dvd : (q : ℤ) ∣ wNum (p_of pt) * (p_of xb 1) ^ 5 -
          wNum (p_of xb) * (p_of pt 1) ^ 5 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, sub_eq_zero]
        exact (div_eq_div_iff (pow_ne_zero 5 hv1_zq) (pow_ne_zero 5 hvb_zq)).mp
          (congrArg Prod.snd hres_eq)
      obtain ⟨k_a, hk_a⟩ := ha_dvd
      obtain ⟨k_w, hk_w⟩ := hw_dvd
      let ξ : R := (k_a : R) * invV pt hxS * invV xb hxb
      let ζ : R := (k_w : R) * (invV pt hxS) ^ 5 * (invV xb hxb) ^ 5
      have hξ_eq : aR pt hxS - a₀R = (q : R) * ξ := by
        have hk_aR := congrArg (Int.castRingHom R) hk_a
        simp only [map_sub, map_mul, Int.coe_castRingHom, Int.cast_natCast] at hk_aR
        dsimp [aR, a₀R, ξ]
        calc (p_of pt 0 : R) * invV pt hxS - (p_of xb 0 : R) * invV xb hxb
            = ((p_of pt 0 : R) * ((p_of xb 1 : R) * invV xb hxb)) * invV pt hxS -
                ((p_of xb 0 : R) * ((p_of pt 1 : R) * invV pt hxS)) * invV xb hxb := by
                rw [hinvV xb hxb, hinvV pt hxS, mul_one, mul_one]
          _ = ((p_of pt 0 : R) * (p_of xb 1 : R) - (p_of xb 0 : R) * (p_of pt 1 : R)) *
                invV pt hxS * invV xb hxb := by ring
          _ = (q : R) * ((k_a : R) * invV pt hxS * invV xb hxb) := by rw [hk_aR]; ring
      have hζ_eq : wR pt hxS - w₀R = (q : R) * ζ := by
        have hk_wR := congrArg (Int.castRingHom R) hk_w
        simp only [map_sub, map_mul, map_pow, Int.coe_castRingHom, Int.cast_natCast] at hk_wR
        dsimp [wR, w₀R, ζ]
        calc (wNum (p_of pt) : R) * invV pt hxS ^ 5 - (wNum (p_of xb) : R) * invV xb hxb ^ 5
            = ((wNum (p_of pt) : R) * ((p_of xb 1 : R) * invV xb hxb) ^ 5) * invV pt hxS ^ 5 -
                ((wNum (p_of xb) : R) * ((p_of pt 1 : R) * invV pt hxS) ^ 5) * invV xb hxb ^ 5 := by
                rw [hinvV xb hxb, hinvV pt hxS, one_pow, mul_one, mul_one]
          _ = ((wNum (p_of pt) : R) * (p_of xb 1 : R) ^ 5 -
                (wNum (p_of xb) : R) * (p_of pt 1 : R) ^ 5) *
                invV pt hxS ^ 5 * invV xb hxb ^ 5 := by ring
          _ = (q : R) * ((k_w : R) * invV pt hxS ^ 5 * invV xb hxb ^ 5) := by rw [hk_wR]; ring
      obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := hPHensel ξ (wR pt hxS) ζ hζ_eq
        (by rw [← hξ_eq]; exact hwR_sq pt hxS)
      have hqL0 : (q : R) ^ L = 0 := by
        have h0 : ((q ^ L : ℕ) : R) = 0 := ZMod.natCast_self (q ^ L)
        rwa [Nat.cast_pow] at h0
      have hsq_eq : (wR pt hxS) ^ 2 - (PHensel.eval ((q : R) * ξ)) ^ 2 = 0 := by
        rw [hβ, pow_succ, hqL0, zero_mul, zero_mul]
      have hfac : (wR pt hxS - PHensel.eval ((q : R) * ξ)) *
          (wR pt hxS + PHensel.eval ((q : R) * ξ)) = 0 := by
        linear_combination hsq_eq
      let η : R := u_invR * (ζ + α)
      have hsum_form : (wR pt hxS + PHensel.eval ((q : R) * ξ)) * u_invR =
          1 + (q : R) * η := by
        have hw' : wR pt hxS = w₀R + (q : R) * ζ := by linear_combination hζ_eq
        have hp' : PHensel.eval ((q : R) * ξ) = w₀R + (q : R) * α := by linear_combination hα
        rw [hw', hp']
        dsimp [η]
        calc (w₀R + (q : R) * ζ + (w₀R + (q : R) * α)) * u_invR
            = 2 * w₀R * u_invR + (q : R) * (u_invR * (ζ + α)) := by ring
          _ = 1 + (q : R) * (u_invR * (ζ + α)) := by rw [hu_invR]
      let geom : R := ∑ m ∈ range L, (-(q : R) * η) ^ m
      have hgeom : (1 + (q : R) * η) * geom = 1 := by
        have h1 : (1 + (q : R) * η) * geom = 1 - (-(q : R) * η) ^ L := by
          have hg0 := geom_sum_mul (-(q : R) * η) L
          linear_combination -hg0
        have hnil : (-(q : R) * η) ^ L = 0 := by
          rw [mul_pow, neg_pow, hqL0, mul_zero, zero_mul]
        rw [h1, hnil, sub_zero]
      have hdiff0 : wR pt hxS - PHensel.eval ((q : R) * ξ) = 0 := by
        calc wR pt hxS - PHensel.eval ((q : R) * ξ)
            = (wR pt hxS - PHensel.eval ((q : R) * ξ)) *
                (((wR pt hxS + PHensel.eval ((q : R) * ξ)) * u_invR) * geom) := by
                rw [hsum_form, hgeom, mul_one]
          _ = 0 := by rw [← mul_assoc, ← mul_assoc, hfac, zero_mul, zero_mul]
      exact ⟨ξ, hξ_eq, sub_eq_zero.mp hdiff0⟩
    choose ξ_of hξ_a hξ_w using hwR_poly
    let ψ (pt : Point) : Fin N → ℚ := fun j =>
      (hyperMonomial d_det j (p_of pt 0) (p_of pt 1) (wNum (p_of pt)) : ℚ) /
        ((p_of pt 1 : ℚ) ^ (5 * d_det))
    have hdet_zero : ∀ pts : Fin N → Point, (∀ i, pts i ∈ S) →
        (Matrix.of (fun i j => ψ (pts i) j)).det = 0 := by
      intro pts hpts
      let Mint : Matrix (Fin N) (Fin N) ℤ :=
        Matrix.of (fun i j => hyperMonomial d_det j (p_of (pts i) 0) (p_of (pts i) 1)
          (wNum (p_of (pts i))))
      have hMint_qL : (Mint.det : R) = 0 := by
        let Qcol (j : Fin N) : Polynomial R :=
          if j.val < 5 * d_det + 1 then
            (Polynomial.C a₀R + Polynomial.X) ^ j.val
          else
            PHensel * (Polynomial.C a₀R + Polynomial.X) ^ (j.val - (5 * d_det + 1))
        have hentry (i j : Fin N) :
            (Mint i j : R) = ((p_of (pts i) 1 : R) ^ (5 * d_det)) *
              (Qcol j).eval ((q : R) * ξ_of (pts i) (hpts i)) := by
          have hv_i := hinvV (pts i) (hpts i)
          have ha_i : a₀R + (q : R) * ξ_of (pts i) (hpts i) = aR (pts i) (hpts i) := by
            linear_combination -(hξ_a (pts i) (hpts i))
          have hw_i := (hξ_w (pts i) (hpts i)).symm
          simp only [Mint, Matrix.of_apply, hyperMonomial, Qcol]
          by_cases hj : j.val < 5 * d_det + 1
          · simp only [hj, ite_true, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X, ha_i]
            dsimp only [R, aR]
            rw [Int.cast_mul, Int.cast_pow, Int.cast_pow]
            calc (p_of (pts i) 0 : R) ^ j.val * (p_of (pts i) 1 : R) ^ (5 * d_det - j.val)
                = (p_of (pts i) 0 : R) ^ j.val * (p_of (pts i) 1 : R) ^ (5 * d_det - j.val) *
                    ((p_of (pts i) 1 : R) * invV (pts i) (hpts i)) ^ j.val := by
                    rw [hv_i, one_pow, mul_one]
              _ = ((p_of (pts i) 1 : R) ^ (5 * d_det - j.val) * (p_of (pts i) 1 : R) ^ j.val) *
                    ((p_of (pts i) 0 : R) * invV (pts i) (hpts i)) ^ j.val := by
                    rw [mul_pow]; ring
              _ = (p_of (pts i) 1 : R) ^ (5 * d_det) *
                    ((p_of (pts i) 0 : R) * invV (pts i) (hpts i)) ^ j.val := by
                    rw [← pow_add, Nat.sub_add_cancel (by omega)]
          · have hb_le : j.val - (5 * d_det + 1) ≤ 5 * d_det - 5 := by
              have := j.isLt; dsimp only [N, d_det] at this ⊢; omega
            simp only [hj, ite_false, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, ha_i, hw_i]
            dsimp only [R, aR, wR]
            rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow]
            let b := j.val - (5 * d_det + 1)
            calc (wNum (p_of (pts i)) : R) * (p_of (pts i) 0 : R) ^ b *
                  (p_of (pts i) 1 : R) ^ (5 * d_det - 5 - b)
                = (wNum (p_of (pts i)) : R) * (p_of (pts i) 0 : R) ^ b *
                  (p_of (pts i) 1 : R) ^ (5 * d_det - 5 - b) *
                  ((p_of (pts i) 1 : R) * invV (pts i) (hpts i)) ^ (b + 5) := by
                  rw [hv_i, one_pow, mul_one]
              _ = ((p_of (pts i) 1 : R) ^ (5 * d_det - 5 - b) * (p_of (pts i) 1 : R) ^ (b + 5)) *
                    ((wNum (p_of (pts i)) : R) * invV (pts i) (hpts i) ^ 5 *
                      ((p_of (pts i) 0 : R) * invV (pts i) (hpts i)) ^ b) := by
                  rw [pow_add, mul_pow, mul_pow]; ring
              _ = (p_of (pts i) 1 : R) ^ (5 * d_det) *
                    ((wNum (p_of (pts i)) : R) * invV (pts i) (hpts i) ^ 5 *
                      ((p_of (pts i) 0 : R) * invV (pts i) (hpts i)) ^ b) := by
                  have hsum_exp : (5 * d_det - 5 - b) + (b + 5) = 5 * d_det := by
                    have : 2 ≤ d_det := by dsimp [d_det]; omega
                    omega
                  rw [← pow_add, hsum_exp]
        let MR : Matrix (Fin N) (Fin N) R := Mint.map (Int.castRingHom R)
        have hMR_det : (Mint.det : R) = MR.det := by
          simpa [MR] using (RingHom.map_det (Int.castRingHom R) Mint)
        rw [hMR_det]
        have hMR_eq : MR = Matrix.diagonal (fun i => (p_of (pts i) 1 : R) ^ (5 * d_det)) *
            Matrix.of (fun i j => (Qcol j).eval ((q : R) * ξ_of (pts i) (hpts i))) := by
          ext i j; simp [MR, Matrix.diagonal_mul, hentry i j]
        rw [hMR_eq, Matrix.det_mul,
          zmod_poly_det_vanish a₀R (fun i => ξ_of (pts i) (hpts i)) Qcol, mul_zero]
      have hqL_dvd : ((q ^ L : ℕ) : ℤ) ∣ Mint.det :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd Mint.det (q ^ L)).mp hMint_qL
      let E_row : ℕ := 5 * K * d_det + 2 * hC
      have hMint_entry (i j : Fin N) :
          (Mint i j).natAbs ≤ (4 * dp1SumCoeff g h) * X_sz ^ E_row := by
        obtain ⟨_, _, _, hsmi, _⟩ := hp_of_spec (pts i) (hS_sub_r (hpts i))
        have hw_i := hwNum_bound (pts i) (hS_sub_r (hpts i))
        dsimp only [Mint, hyperMonomial, Matrix.of_apply]
        by_cases hj : j.val < 5 * d_det + 1
        · simp only [hj, ite_true, Int.natAbs_mul, Int.natAbs_pow]
          calc (p_of (pts i) 0).natAbs ^ j.val * (p_of (pts i) 1).natAbs ^ (5 * d_det - j.val)
              ≤ (X_sz ^ K) ^ j.val * (X_sz ^ K) ^ (5 * d_det - j.val) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hsmi.1 _) (Nat.pow_le_pow_left hsmi.2.1 _)
            _ = 1 * X_sz ^ (5 * K * d_det) := by
                rw [one_mul, ← pow_add, Nat.add_sub_cancel' (by omega), ← pow_mul]; ring_nf
            _ ≤ (4 * dp1SumCoeff g h) * X_sz ^ E_row :=
                Nat.mul_le_mul (by have := dp1SumCoeff_pos g h; omega)
                  (Nat.pow_le_pow_right (by omega) (by dsimp only [E_row]; omega))
        · have hb_le : j.val - (5 * d_det + 1) ≤ 5 * d_det - 5 := by
            have := j.isLt; dsimp only [N, d_det] at this ⊢; omega
          simp only [hj, ite_false, Int.natAbs_mul, Int.natAbs_pow]
          let b := j.val - (5 * d_det + 1)
          calc (wNum (p_of (pts i))).natAbs * (p_of (pts i) 0).natAbs ^ b *
                (p_of (pts i) 1).natAbs ^ (5 * d_det - 5 - b)
              ≤ (4 * dp1SumCoeff g h * X_sz ^ (5 * K + 2 * hC)) *
                (X_sz ^ K) ^ b * (X_sz ^ K) ^ (5 * d_det - 5 - b) :=
                Nat.mul_le_mul (Nat.mul_le_mul hw_i (Nat.pow_le_pow_left hsmi.1 _))
                  (Nat.pow_le_pow_left hsmi.2.1 _)
            _ = 4 * dp1SumCoeff g h *
                  (X_sz ^ (5 * K + 2 * hC) * ((X_sz ^ K) ^ b * (X_sz ^ K) ^ (5 * d_det - 5 - b))) := by ring
            _ = 4 * dp1SumCoeff g h * X_sz ^ E_row := by
                rw [← pow_add (X_sz ^ K), show b + (5 * d_det - 5 - b) = 5 * d_det - 5 by omega,
                  ← pow_mul, ← pow_add]
                congr 2; dsimp only [E_row, d_det]
                have hsub5 : 5 * (K + hC + 2) - 5 = 5 * K + 5 * hC + 5 := by omega
                rw [hsub5]; ring
      have hMint_bound : (Mint.det).natAbs < q ^ L := by
        have hle := det_natAbs_le Mint hMint_entry
        rw [mul_pow, ← mul_assoc, ← pow_mul] at hle
        have hL_val : L = N * (5 * d_det - 2) := by
          dsimp only [L, N]
          have hd_ge2 : 2 ≤ d_det := by dsimp only [d_det]; omega
          have hsub : 10 * d_det - 3 - 1 = 2 * (5 * d_det - 2) := by omega
          rw [hsub, ← mul_assoc, mul_comm _ 2, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2),
            mul_comm]
        have hL_pos : 0 < L := by
          rw [hL_val]
          exact Nat.mul_pos (by dsimp only [N, d_det]; omega) (by dsimp only [d_det]; omega)
        have hexp_spare : E_row * N + 1 ≤ (K + 2) * L := by
          rw [hL_val]
          have hN_ge : 1 ≤ N := by dsimp only [N, d_det]; omega
          have hrow_le : E_row + 1 ≤ (K + 2) * (5 * d_det - 2) := by
            dsimp only [E_row, d_det]
            have hsub2 : 5 * (K + hC + 2) - 2 = 5 * K + 5 * hC + 8 := by omega
            rw [hsub2]
            nlinarith
          calc E_row * N + 1 ≤ E_row * N + N := Nat.add_le_add_left hN_ge _
            _ = (E_row + 1) * N := by ring
            _ ≤ ((K + 2) * (5 * d_det - 2)) * N := Nat.mul_le_mul_right N hrow_le
            _ = (K + 2) * (N * (5 * d_det - 2)) := by ring
        calc (Mint.det).natAbs
            ≤ N.factorial * (4 * dp1SumCoeff g h) ^ N * X_sz ^ (E_row * N) := hle
          _ < X_sz * X_sz ^ (E_row * N) :=
              Nat.mul_lt_mul_of_pos_right (by dsimp only [detConst] at hdetC; omega) (by positivity)
          _ = X_sz ^ (E_row * N + 1) := (pow_succ' X_sz _).symm
          _ ≤ X_sz ^ ((K + 2) * L) := Nat.pow_le_pow_right (by omega) hexp_spare
          _ = (X_sz ^ (K + 2)) ^ L := pow_mul X_sz (K + 2) L
          _ < q ^ L := Nat.pow_lt_pow_left hq_lo hL_pos.ne'
      have hMint_zero : Mint.det = 0 := by
        by_contra hne
        have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
          (Int.natAbs_dvd_natAbs.mpr hqL_dvd)
        simp only [Int.natAbs_natCast] at hlo
        exact not_lt_of_ge hlo hMint_bound
      have hMrat : Matrix.of (fun i j => ψ (pts i) j) =
          Matrix.diagonal (fun i => ((p_of (pts i) 1 : ℚ) ^ (5 * d_det))⁻¹) *
            Mint.map (Int.castRingHom ℚ) := by
        ext i j; simp [ψ, Mint, Matrix.diagonal_mul, div_eq_inv_mul]
      have hdet_q : (Mint.map (Int.castRingHom ℚ)).det = (Mint.det : ℚ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℚ) Mint).symm
      rw [hMrat, Matrix.det_mul, hdet_q, hMint_zero, Int.cast_zero, mul_zero]
    obtain ⟨cVec, hc_ne, hc_rel⟩ := kernel_from_vanishing_dets S ψ hdet_zero
    let Apoly : Polynomial ℚ :=
      ∑ a : Fin (5 * d_det + 1), Polynomial.C (cVec ⟨a.val, by dsimp only [N, d_det]; omega⟩) *
        Polynomial.X ^ a.val
    let Bpoly : Polynomial ℚ :=
      ∑ b : Fin (5 * d_det - 4),
        Polynomial.C (cVec ⟨5 * d_det + 1 + b.val, by dsimp only [N, d_det]; omega⟩) *
          Polynomial.X ^ b.val
    have hAB_ne : Apoly ≠ 0 ∨ Bpoly ≠ 0 := by
      by_contra! hh
      apply hc_ne
      ext j
      by_cases hj : j.val < 5 * d_det + 1
      · have hcoeff := congrArg (fun P => P.coeff j.val) hh.1
        simp only [Apoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hcoeff
        rw [sum_eq_single ⟨j.val, hj⟩] at hcoeff
        · simpa using hcoeff
        · intro a _ ha
          have hne_val : j.val ≠ a.val := fun e => ha (Fin.ext e.symm)
          simp [hne_val]
        · simp
      · have hb_lt : j.val - (5 * d_det + 1) < 5 * d_det - 4 := by
          have := j.isLt; dsimp only [N, d_det] at this ⊢; omega
        have hcoeff := congrArg (fun P => P.coeff (j.val - (5 * d_det + 1))) hh.2
        simp only [Bpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hcoeff
        rw [sum_eq_single ⟨j.val - (5 * d_det + 1), hb_lt⟩] at hcoeff
        · have hj_eq :
              (⟨5 * d_det + 1 + (j.val - (5 * d_det + 1)), by dsimp only [N, d_det]; omega⟩ : Fin N) =
                j := by ext; dsimp only; omega
          simpa [hj_eq] using hcoeff
        · intro b _ hb
          have hne_val : j.val - (5 * d_det + 1) ≠ b.val := fun e => hb (Fin.ext e.symm)
          simp [hne_val]
        · simp
    have hA_deg : Apoly.natDegree ≤ 5 * d_det := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]; omega
    have hB_deg : Bpoly.natDegree ≤ 5 * d_det - 5 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      have := b.isLt; omega
    let Rpoly : Polynomial ℚ := Apoly ^ 2 - H_rat * Bpoly ^ 2
    have hR_ne : Rpoly ≠ 0 := poly_nonsquare_rel_ne_zero hH_nonsq hAB_ne
    have hR_deg : Rpoly.natDegree ≤ 10 * d_det := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_pow_le.trans (by omega)
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hB2 : (Bpoly ^ 2).natDegree ≤ 2 * (5 * d_det - 5) :=
          Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hB_deg)
        have hd_ge2 : 2 ≤ d_det := by dsimp only [d_det]; omega
        have := Nat.add_le_add hH_deg hB2
        omega
    have hR_eval_zero (pt : Point) (hxS : pt ∈ S) : Rpoly.eval (aCoord pt) = 0 := by
      obtain ⟨_, hv_pos, _, _, _⟩ := hp_of_spec pt (hS_sub_r hxS)
      have hvQ : (p_of pt 1 : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
      have hpsi_val (j : Fin N) :
          ψ pt j = if j.val < 5 * d_det + 1 then (aCoord pt) ^ j.val
                   else wCoord pt * (aCoord pt) ^ (j.val - (5 * d_det + 1)) := by
        dsimp only [ψ, hyperMonomial, aCoord, wCoord]
        by_cases hj : j.val < 5 * d_det + 1
        · simp only [hj, ite_true, Int.cast_mul, Int.cast_pow, div_pow]
          have hexp : (p_of pt 1 : ℚ) ^ (5 * d_det) =
              (p_of pt 1 : ℚ) ^ j.val * (p_of pt 1 : ℚ) ^ (5 * d_det - j.val) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hexp]; field_simp [hvQ]
        · have hb_le : j.val - (5 * d_det + 1) ≤ 5 * d_det - 5 := by
            have := j.isLt; dsimp only [N, d_det] at this ⊢; omega
          have hd_ge2 : 2 ≤ d_det := by dsimp only [d_det]; omega
          simp only [hj, ite_false, Int.cast_mul, Int.cast_pow, div_pow]
          let b := j.val - (5 * d_det + 1)
          have hexp : (p_of pt 1 : ℚ) ^ (5 * d_det) =
              (p_of pt 1 : ℚ) ^ 5 * (p_of pt 1 : ℚ) ^ b *
                (p_of pt 1 : ℚ) ^ (5 * d_det - 5 - b) := by
            rw [← pow_add, ← pow_add, show 5 + b + (5 * d_det - 5 - b) = 5 * d_det by omega]
          rw [hexp]; field_simp [hvQ]; dsimp only [b]; ring
      have hrel0 := hc_rel pt hxS
      have hsplit : ∑ j : Fin N, cVec j * ψ pt j =
          Apoly.eval (aCoord pt) + wCoord pt * Bpoly.eval (aCoord pt) := by
        have hN_eq : N = (5 * d_det + 1) + (5 * d_det - 4) := by dsimp only [N, d_det]; omega
        let eSplit : Fin (5 * d_det + 1) ⊕ Fin (5 * d_det - 4) ≃ Fin N :=
          finSumFinEquiv.trans (finCongr hN_eq.symm)
        rw [← eSplit.sum_comp, Fintype.sum_sum_type]
        simp only [Apoly, Bpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_sum]
        congr 1
        · refine sum_congr rfl fun a _ => ?_
          have h1 : (eSplit (Sum.inl a)).val = a.val := rfl
          rw [hpsi_val (eSplit (Sum.inl a))]; simp only [h1, a.isLt, ite_true]; rfl
        · refine sum_congr rfl fun b _ => ?_
          have h1 : (eSplit (Sum.inr b)).val = 5 * d_det + 1 + b.val := rfl
          have hb_nlt : ¬(5 * d_det + 1 + b.val < 5 * d_det + 1) := by omega
          rw [hpsi_val (eSplit (Sum.inr b))]
          simp only [h1, hb_nlt, ite_false, Nat.add_sub_cancel_left]
          change cVec ⟨5 * d_det + 1 + b.val, _⟩ * (wCoord pt * aCoord pt ^ b.val) =
            wCoord pt * (cVec ⟨5 * d_det + 1 + b.val, _⟩ * aCoord pt ^ b.val)
          ring
      rw [hsplit] at hrel0
      have hA_eq : Apoly.eval (aCoord pt) = -(wCoord pt * Bpoly.eval (aCoord pt)) :=
        eq_neg_of_add_eq_zero_left hrel0
      have hw_sq_rat : (wCoord pt) ^ 2 = H_rat.eval (aCoord pt) := by
        simpa [wCoord, aCoord, div_eq_mul_inv, inv_pow] using
          hwNum_sq_ring pt (hS_sub_r hxS) ((p_of pt 1 : ℚ)⁻¹) (mul_inv_cancel₀ hvQ)
      simp only [Rpoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        ← hw_sq_rat, hA_eq]
      ring
    have hinj_S : Set.InjOn aCoord S := haCoord_inj.mono hS_sub_r
    rw [← card_image_of_injOn hinj_S]
    refine (Polynomial.card_le_degree_of_subset_roots fun τ hτ => ?_).trans hR_deg
    obtain ⟨pt, hxS, rfl⟩ := mem_image.mp hτ
    exact (Polynomial.mem_roots hR_ne).mpr (hR_eval_zero pt hxS)
  change #r ≤ X_sz ^ (K + 4)
  calc #r ≤ #(tPrimes.biUnion f_q) := card_le_card hr_cover
    _ ≤ #tPrimes * (2 * (10 * d_det) * X_sz ^ (K + 3)) := by
        refine card_biUnion_le_card_mul tPrimes f_q _ fun q hqt => ?_
        exact (bound_at_prime q hqt).trans
          (Nat.mul_le_mul_left (2 * (10 * d_det)) (hq_info q hqt).2.2)
    _ = ((kGuard + 1) * (2 * (10 * d_det))) * X_sz ^ (K + 3) := by rw [ht_card]; ring
    _ ≤ X_sz * X_sz ^ (K + 3) := Nat.mul_le_mul_right _ (Nat.le_of_succ_le hbig)
    _ = X_sz ^ (K + 4) := (pow_succ' X_sz (K + 3)).symm

/-! ## Case 3 (`w ≥ 4`): `(1, 2)`-weighted leading monomials, implicit Hensel determinant, and `y = 0` branch locus -/

/-- Base affine chart points (`v > 0`, bounded `(1, 1, 2)`-height, no `y ≠ 0` requirement). -/
def BaseChartDP1 (B : ℕ) (pt : Point) : Prop :=
  ∃ p : DP1Point, pt = toSievePoint p ∧ 0 < p 1 ∧ WeightedSmallDP1 B p

lemma ChartDP1.toBase {g h : BinaryForm} {B : ℕ} {pt : Point}
    (hc : ChartDP1 g h B pt) : BaseChartDP1 B pt := by
  obtain ⟨p, rfl, hv, _, hsm, _, _, _⟩ := hc
  exact ⟨p, rfl, hv, hsm⟩

private lemma exists_lead12 {P : Curve} (hP : P ≠ 0) :
    ∃ m₀ ∈ P.support, m₀ 0 + 2 * m₀ 1 = wdeg12 P ∧
      ∀ m ∈ P.support, m 0 + 2 * m 1 = wdeg12 P → m 1 ≤ m₀ 1 := by
  have hne : P.support.Nonempty := support_nonempty.mpr hP
  obtain ⟨m_top, hm_top, htop_eq⟩ :=
    Finset.exists_mem_eq_sup P.support hne (fun m : Power => m 0 + 2 * m 1)
  let S_top := P.support.filter fun m => m 0 + 2 * m 1 = wdeg12 P
  have hStop_ne : S_top.Nonempty := ⟨m_top, mem_filter.mpr ⟨hm_top, htop_eq.symm⟩⟩
  obtain ⟨m₀, hm₀_S, hm₀_max⟩ := exists_max_image S_top (fun m : Power => m 1) hStop_ne
  obtain ⟨hm₀_sup, hm₀_w⟩ := mem_filter.mp hm₀_S
  exact ⟨m₀, hm₀_sup, hm₀_w, fun m hm hw => hm₀_max m (mem_filter.mpr ⟨hm, hw⟩)⟩

private def lead12 (P : Curve) (hP : P ≠ 0) : Power :=
  (exists_lead12 hP).choose

private lemma lead12_mem {P : Curve} (hP : P ≠ 0) : lead12 P hP ∈ P.support :=
  (exists_lead12 hP).choose_spec.1

private lemma lead12_wdeg {P : Curve} (hP : P ≠ 0) :
    (lead12 P hP) 0 + 2 * (lead12 P hP) 1 = wdeg12 P :=
  (exists_lead12 hP).choose_spec.2.1

private lemma lead12_max {P : Curve} (hP : P ≠ 0) {m : Power}
    (hm : m ∈ P.support) (hw : m 0 + 2 * m 1 = wdeg12 P) :
    m 1 ≤ (lead12 P hP) 1 :=
  (exists_lead12 hP).choose_spec.2.2 m hm hw

private lemma lead12_eq_of_wdeg_of_ge {P : Curve} (hP : P ≠ 0) {m : Power}
    (hm : m ∈ P.support) (hw : m 0 + 2 * m 1 = wdeg12 P) (hj : (lead12 P hP) 1 ≤ m 1) :
    m = lead12 P hP := by
  have hj_eq : m 1 = (lead12 P hP) 1 := le_antisymm (lead12_max hP hm hw) hj
  have hw₀ := lead12_wdeg hP
  ext k; fin_cases k <;> simp <;> omega

private lemma lead12_mul {P Q : Curve} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    wdeg12 (P * Q) = wdeg12 P + wdeg12 Q ∧
      lead12 (P * Q) (mul_ne_zero hP hQ) = lead12 P hP + lead12 Q hQ := by
  let mP := lead12 P hP
  let mQ := lead12 Q hQ
  have hmP_sup : mP ∈ P.support := lead12_mem hP
  have hmQ_sup : mQ ∈ Q.support := lead12_mem hQ
  have hmP_w : mP 0 + 2 * mP 1 = wdeg12 P := lead12_wdeg hP
  have hmQ_w : mQ 0 + 2 * mQ 1 = wdeg12 Q := lead12_wdeg hQ
  have hcoeff_sum : AddMonoidAlgebra.coeff (P * Q) (mP + mQ) =
      AddMonoidAlgebra.coeff P mP * AddMonoidAlgebra.coeff Q mQ := by
    rw [coeff_mul]
    rw [sum_eq_single (mP, mQ)]
    · rintro ⟨a, b⟩ hab hne
      have hab_eq : a + b = mP + mQ := Finset.mem_antidiagonal.mp hab
      by_cases ha : a ∈ P.support
      · by_cases hb : b ∈ Q.support
        · exfalso; apply hne
          have ha_w : a 0 + 2 * a 1 ≤ wdeg12 P :=
            Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) ha
          have hb_w : b 0 + 2 * b 1 ≤ wdeg12 Q :=
            Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hb
          have hsum0 : a 0 + b 0 = mP 0 + mQ 0 := by
            simpa using Finsupp.ext_iff.mp hab_eq 0
          have hsum1 : a 1 + b 1 = mP 1 + mQ 1 := by
            simpa using Finsupp.ext_iff.mp hab_eq 1
          have ha_weq : a 0 + 2 * a 1 = wdeg12 P := by omega
          have hb_weq : b 0 + 2 * b 1 = wdeg12 Q := by omega
          have ha_j : a 1 ≤ mP 1 := lead12_max hP ha ha_weq
          have hb_j : b 1 ≤ mQ 1 := lead12_max hQ hb hb_weq
          have ha_eq : a = mP := lead12_eq_of_wdeg_of_ge hP ha ha_weq (by dsimp only [mP] at hsum1 hb_j ⊢; omega)
          have hb_eq : b = mQ := lead12_eq_of_wdeg_of_ge hQ hb hb_weq (by dsimp only [mQ] at hsum1 ha_j ⊢; omega)
          exact Prod.ext ha_eq hb_eq
        · rw [notMem_support_iff.mp hb, mul_zero]
      · rw [notMem_support_iff.mp ha, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  have hmem_sum : mP + mQ ∈ (P * Q).support := by
    rw [mem_support_iff, hcoeff_sum]
    exact mul_ne_zero (mem_support_iff.mp hmP_sup) (mem_support_iff.mp hmQ_sup)
  have hw_le : wdeg12 (P * Q) ≤ wdeg12 P + wdeg12 Q := by
    rw [wdeg12]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
    have ha_w : a 0 + 2 * a 1 ≤ wdeg12 P :=
      Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) ha
    have hb_w : b 0 + 2 * b 1 ≤ wdeg12 Q :=
      Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hb
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  have hw_ge : wdeg12 P + wdeg12 Q ≤ wdeg12 (P * Q) := by
    have h1 : (mP + mQ) 0 + 2 * (mP + mQ) 1 ≤ wdeg12 (P * Q) :=
      Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hmem_sum
    simp only [Finsupp.coe_add, Pi.add_apply] at h1
    omega
  have hw_eq : wdeg12 (P * Q) = wdeg12 P + wdeg12 Q := le_antisymm hw_le hw_ge
  refine ⟨hw_eq, ?_⟩
  symm
  refine lead12_eq_of_wdeg_of_ge (mul_ne_zero hP hQ) hmem_sum ?_ ?_
  · dsimp only [mP, mQ] at hmP_w hmQ_w
    simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · let mPQ := lead12 (P * Q) (mul_ne_zero hP hQ)
    have hmPQ_sup : mPQ ∈ (P * Q).support := lead12_mem _
    have hmPQ_w : mPQ 0 + 2 * mPQ 1 = wdeg12 (P * Q) := lead12_wdeg _
    obtain ⟨a, ha, b, hb, hab_eq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hmPQ_sup)
    have ha_w : a 0 + 2 * a 1 ≤ wdeg12 P :=
      Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) ha
    have hb_w : b 0 + 2 * b 1 ≤ wdeg12 Q :=
      Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hb
    have hsum0 : mPQ 0 = a 0 + b 0 := by rw [← hab_eq]; rfl
    have hsum1 : mPQ 1 = a 1 + b 1 := by rw [← hab_eq]; rfl
    have ha_weq : a 0 + 2 * a 1 = wdeg12 P := by omega
    have hb_weq : b 0 + 2 * b 1 = wdeg12 Q := by omega
    have ha_j := lead12_max hP ha ha_weq
    have hb_j := lead12_max hQ hb hb_weq
    change mPQ 1 ≤ (lead12 P hP) 1 + (lead12 Q hQ) 1
    omega

private lemma not_dvd_of_support_avoid_lead12 {G R : Curve} (hG : G ≠ 0) (hR : R ≠ 0)
    (havoid : ∀ m ∈ R.support, m 0 < (lead12 G hG) 0 ∨ m 1 < (lead12 G hG) 1) :
    ¬(G ∣ R) := by
  rintro ⟨Q, hRQ⟩
  have hQ : Q ≠ 0 := fun h0 => hR (by rw [hRQ, h0, mul_zero])
  have hmR_mem : lead12 R hR ∈ R.support := lead12_mem hR
  have hlead_eq : lead12 R hR = lead12 G hG + lead12 Q hQ := by
    subst hRQ
    exact (lead12_mul hG hQ).2
  rcases havoid (lead12 R hR) hmR_mem with h0 | h1
  · simp only [hlead_eq, Finsupp.coe_add, Pi.add_apply] at h0; omega
  · simp only [hlead_eq, Finsupp.coe_add, Pi.add_apply] at h1; omega

private def allW12 (m : ℕ) : Finset (ℕ × ℕ) :=
  (range (m + 1)).biUnion fun j => (range (2 * m + 1 - 2 * j)).image fun i => (i, j)

private lemma mem_allW12 {m : ℕ} {p : ℕ × ℕ} :
    p ∈ allW12 m ↔ p.1 + 2 * p.2 ≤ 2 * m := by
  unfold allW12
  simp only [mem_biUnion, mem_range, mem_image]
  constructor
  · rintro ⟨j, hj, i, hi, rfl⟩; omega
  · intro hle
    exact ⟨p.2, by omega, p.1, by omega, Prod.eta p⟩

private lemma card_allW12 (m : ℕ) : #(allW12 m) = (m + 1) ^ 2 := by
  unfold allW12
  rw [card_biUnion]
  · simp_rw [card_image_of_injective _ (fun a b (h : (a, _) = (b, _)) => (Prod.mk.inj h).1),
      card_range]
    have hrefl := Finset.sum_range_reflect (fun j => 2 * m + 1 - 2 * j) (m + 1)
    rw [← hrefl]
    have hcongr : ∑ j ∈ range (m + 1), (2 * m + 1 - 2 * (m + 1 - 1 - j)) =
        ∑ j ∈ range (m + 1), (2 * j + 1) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      omega
    rw [hcongr]
    clear hrefl hcongr
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
    obtain ⟨i₁, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨i₂, _, heq⟩ := mem_image.mp hp2
    exact (Prod.mk.inj heq).2.symm

private def basisW12 (m i₀ j₀ : ℕ) : Finset (ℕ × ℕ) :=
  (allW12 m).filter fun p => p.1 < i₀ ∨ p.2 < j₀

private lemma card_basisW12_ge {m i₀ j₀ : ℕ} (hm : 2 ≤ m) (hw : 4 ≤ i₀ + 2 * j₀) :
    4 * m ≤ #(basisW12 m i₀ j₀) := by
  let bad := (allW12 m).filter fun p => i₀ ≤ p.1 ∧ j₀ ≤ p.2
  have hpart : #(basisW12 m i₀ j₀) + #bad = #(allW12 m) := by
    have hnot : bad = (allW12 m).filter fun p => ¬(p.1 < i₀ ∨ p.2 < j₀) := by
      ext p; simp only [bad, mem_filter, not_or, not_lt]
    rw [hnot]
    exact card_filter_add_card_filter_not _
  have hbad_le : #bad ≤ #(allW12 (m - 2)) := by
    refine card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 - i₀, p.2 - j₀)) ?_ ?_
    · intro p hp
      have hp' : p ∈ bad := hp
      obtain ⟨hp_all, hi, hj⟩ := mem_filter.mp hp'
      rw [mem_allW12] at hp_all
      show (p.1 - i₀, p.2 - j₀) ∈ allW12 (m - 2)
      rw [mem_allW12]
      dsimp only
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' : p₁ ∈ bad := hp₁
      have hp₂' : p₂ ∈ bad := hp₂
      obtain ⟨_, hi₁, hj₁⟩ := mem_filter.mp hp₁'
      obtain ⟨_, hi₂, hj₂⟩ := mem_filter.mp hp₂'
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      exact Prod.ext (by omega) (by omega)
  rw [card_allW12 m] at hpart
  rw [card_allW12 (m - 2), show m - 2 + 1 = m - 1 by omega] at hbad_le
  have hdiff : 4 * m + (m - 1) ^ 2 = (m + 1) ^ 2 := by
    rcases m with _ | _ | k
    · omega
    · omega
    · simp only [Nat.add_sub_cancel]; ring
  omega

private def evalW12 (W : ℕ) (Q : MvPolynomial (Fin 2) ℤ) (u v x : ℤ) : ℤ :=
  ∑ m ∈ Q.support, coeff m Q * u ^ m 0 * x ^ m 1 * v ^ (W - (m 0 + 2 * m 1))

private lemma evalW12_eq_ring {R : Type} [CommRing R] {W : ℕ} {Q : MvPolynomial (Fin 2) ℤ}
    (hW : ∀ m ∈ Q.support, m 0 + 2 * m 1 ≤ W)
    {u v x : ℤ} (invV : R) (hinvV : (v : R) * invV = 1) :
    (evalW12 W Q u v x : R) * invV ^ W =
      eval ![(u : R) * invV, (x : R) * invV ^ 2] (MvPolynomial.map (Int.castRingHom R) Q) := by
  dsimp [evalW12]
  rw [show MvPolynomial.map (Int.castRingHom R) Q =
    MvPolynomial.map (Int.castRingHom R) (∑ m ∈ Q.support, monomial m (coeff m Q)) by
      rw [← Q.as_sum]]
  rw [Int.cast_sum, sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun m hm => ?_
  have hle := hW m hm
  rw [map_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.coe_castRingHom,
    Int.cast_mul, Int.cast_pow]
  have hv_cancel : (v : R) ^ (W - (m 0 + 2 * m 1)) * invV ^ W = invV ^ m 0 * (invV ^ 2) ^ m 1 := by
    have hsplit : invV ^ W = invV ^ (W - (m 0 + 2 * m 1)) * (invV ^ m 0 * (invV ^ 2) ^ m 1) := by
      rw [← pow_mul, ← pow_add, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, ← mul_assoc, ← mul_pow, hinvV, one_pow, one_mul]
  let cmR : R := ((coeff m Q : ℤ) : R)
  change (cmR * (u : R) ^ m 0 * (x : R) ^ m 1 * (v : R) ^ (W - (m 0 + 2 * m 1))) * invV ^ W =
    cmR * (((u : R) * invV) ^ m 0 * ((x : R) * invV ^ 2) ^ m 1)
  calc (cmR * (u : R) ^ m 0 * (x : R) ^ m 1 * (v : R) ^ (W - (m 0 + 2 * m 1))) * invV ^ W
      = cmR * (u : R) ^ m 0 * (x : R) ^ m 1 *
          ((v : R) ^ (W - (m 0 + 2 * m 1)) * invV ^ W) := by ring
    _ = cmR * (u : R) ^ m 0 * (x : R) ^ m 1 * (invV ^ m 0 * (invV ^ 2) ^ m 1) := by
          rw [hv_cancel]
    _ = cmR * (((u : R) * invV) ^ m 0 * ((x : R) * invV ^ 2) ^ m 1) := by
          rw [mul_pow, mul_pow]; ring

/-- Uniform plane-curve determinant bound `#(locus proj s G) ≤ X ^ (K + 4)` for every prime curve
`G = P_int.map ℚ` of `(1, 2)`-weighted degree `wdeg12 P_int ≥ 4`, requiring only `BaseChartDP1`
(so applicable both on `ChartDP1` and on the `y = 0` branch locus). -/
lemma curve_wdeg_ge_four_bound (K d hC : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      (∀ pt ∈ s, BaseChartDP1 (X ^ K) pt) →
      Set.InjOn proj s →
      ∀ P_int : MvPolynomial (Fin 2) ℤ,
        Prime (MvPolynomial.map (Int.castRingHom ℚ) P_int) → P_int.totalDegree ≤ d → 4 ≤ wdeg12 P_int →
          (∀ m : Power, (coeff m P_int).natAbs ≤ X ^ hC) →
          #(locus proj s (MvPolynomial.map (Int.castRingHom ℚ) P_int)) ≤ X ^ (K + 4) := by
  let m_w : ℕ := K + 4
  let N : ℕ := 4 * m_w
  let L : ℕ := N * (N - 1) / 2
  let W_hom : ℕ := 2 * d
  let kGuard : ℕ := K + 2 * K * d + hC + d + 4
  let detConst : ℕ := N.factorial + 1
  let d_bez : ℕ := max d (2 * m_w)
  let perClass : ℕ := (2 * d_bez + 1) ^ 2
  filter_upwards [eventually_ge_atTop 2,
    eventually_ge_atTop ((d + 1) ^ 2 + 1),
    eventually_ge_atTop (kGuard + 1),
    prime_supply (K + 2),
    eventually_ge_atTop detConst,
    eventually_ge_atTop ((2 * d + 1) ^ 2 + (kGuard + 1) * ((d + 1) * perClass) + 1)]
      with X_sz hX hd_le_X hkGuard hpr hdetC hbig s hs hi P_int hG_pr hP_deg hw4 hP_coeff
  let G : Curve := MvPolynomial.map (Int.castRingHom ℚ) P_int
  let r := locus proj s G
  obtain hr_emp | ⟨pt₀, hpt₀⟩ := r.eq_empty_or_nonempty
  · change #r ≤ _; simp [hr_emp]
  have hr_sub : r ⊆ s := locus_sub _ _ _
  have hG_deg : G.totalDegree ≤ d := by rwa [totalDegree_map_int_rat]
  -- `pderiv 1 G ≠ 0` since `r` is non-empty and `wdeg12 G ≥ 4 > 1`.
  have hpderiv1_ne : pderiv 1 G ≠ 0 := by
    intro hpd0
    have hm1_zero : ∀ m ∈ G.support, m 1 = 0 := by
      intro m hm
      by_contra hm1_ne
      have hl : Finsupp.single (1 : Fin 2) 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
      let k := m - Finsupp.single 1 1
      have hg := coeff_pderiv (i := (1 : Fin 2)) G k
      rw [hpd0, mv_coeff_zero, tsub_add_cancel_of_le hl] at hg
      have hn : (k 1 : ℚ) + 1 ≠ 0 := by positivity
      exact mem_support_iff.mp hm ((mul_eq_zero.mp hg.symm).resolve_right hn)
    let φ : Polynomial ℚ := dehomogBinary G
    let ιX0 : Polynomial ℚ →+* Curve := (Polynomial.aeval (X 0 : Curve)).toRingHom
    have hG_uni : ιX0 φ = G := by
      have hφ_sum : φ = ∑ m ∈ G.support, dehomogBinary (monomial m (coeff m G)) := by
        dsimp only [φ]
        conv_lhs => arg 2; rw [G.as_sum]
        rw [map_sum]
      rw [hφ_sum, map_sum]
      conv_rhs => rw [G.as_sum]
      refine sum_congr rfl fun m hm => ?_
      have hm1 : m 1 = 0 := hm1_zero m hm
      have hm_eq : m = Finsupp.single 0 (m 0) := by ext j; fin_cases j <;> simp [hm1]
      change Polynomial.aeval (X 0 : Curve) (dehomogBinary (monomial m (coeff m G))) = _
      dsimp only [dehomogBinary]
      rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hm1, pow_zero, mul_one,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_eq_C_mul]
      conv_rhs => rw [hm_eq, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pow_zero, mul_one]
      dsimp only [MvPolynomial.coeff]
      conv_lhs => rw [hm_eq]
      simp only [Finsupp.single_eq_same]
    have hφ_root : φ.eval (proj pt₀ 0) = 0 := by
      have hev : eval (proj pt₀) G = 0 := (mem_filter.mp hpt₀).2
      rw [← hG_uni] at hev
      have h1 : ∀ Q : Polynomial ℚ, eval (proj pt₀) (ιX0 Q) = Q.eval (proj pt₀ 0) := by
        intro Q; dsimp [ιX0]
        induction Q using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial n c => simp
      rwa [h1] at hev
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hφ_root
    have hG_fac : G = (X 0 - C (proj pt₀ 0)) * ιX0 Q₁ := by
      rw [← hG_uni, hQ₁, map_mul]
      congr 1; simp [ιX0]
    rcases hG_pr.irreducible.isUnit_or_isUnit hG_fac with hu1 | hu2
    · have hd0 := totalDegree_unit_curve_eq_zero hu1
      have hne01 : (0 : Power) ≠ Finsupp.single (0 : Fin 2) 1 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      have h1 : AddMonoidAlgebra.coeff (X 0 - C (proj pt₀ 0) : Curve) (Finsupp.single 0 1) = 1 := by
        rw [mv_coeff_sub, coeff_X, coeff_C]; simp [hne01]
      have := le_totalDegree (mem_support_iff.mpr (by rw [h1]; exact one_ne_zero))
      simp at this; omega
    · have hd0 := totalDegree_unit_curve_eq_zero hu2
      have hdeg1 : G.totalDegree ≤ 1 := by
        rw [hG_fac]
        refine (totalDegree_mul _ _).trans ?_
        rw [hd0, add_zero]
        simpa using totalDegree_sub_C_le (X 0 : Curve) (proj pt₀ 0)
      have hw_le1 : wdeg12 P_int ≤ 1 := by
        rw [← wdeg12_map_int_rat]
        change G.support.sup (fun m => m 0 + 2 * m 1) ≤ 1
        refine Finset.sup_le fun m hm => ?_
        have hm1 : m 1 = 0 := hm1_zero m hm
        have htot := (support_deg_any hm).trans hdeg1
        omega
      omega
  -- Split `r` into `r_sing` (`pderiv 1 G = 0`) and `r_reg` (`pderiv 1 G ≠ 0`).
  let r_sing := r.filter fun pt => eval (proj pt) (pderiv 1 G) = 0
  let r_reg := r.filter fun pt => ¬(eval (proj pt) (pderiv 1 G) = 0)
  have hr_split : #r = #r_sing + #r_reg := (r.card_filter_add_card_filter_not _).symm
  have hsing_le : #r_sing ≤ (2 * d + 1) ^ 2 := by
    have hpd_lt : (pderiv 1 G).totalDegree < G.totalDegree := by
      have hG_pos : 0 < G.totalDegree := pos_degree hG_pr
      exact (degree_derivative le_rfl 1).trans_lt (by omega)
    have hnot_dvd : ¬(G ∣ pderiv 1 G) := fun h =>
      hpd_lt.not_ge (totalDegree_le_of_dvd_of_isDomain h hpderiv1_ne)
    have hinj_sing : Set.InjOn proj (r_sing : Set Point) :=
      hi.mono ((filter_subset _ _).trans hr_sub)
    rw [← card_image_of_injOn hinj_sing]
    refine plane_bezout hG_pr hnot_dvd hG_deg (hpd_lt.le.trans hG_deg) _ fun z hz => ?_
    obtain ⟨pt, hpts, rfl⟩ := mem_image.mp hz
    exact ⟨(mem_filter.mp (mem_filter.mp hpts).1).2, (mem_filter.mp hpts).2⟩
  -- Choose underlying `DP1Point` for each `pt ∈ r_reg`.
  have hreg_sub_r : r_reg ⊆ r := filter_subset _ _
  have hpt_ex (pt : Point) :
      (pt ∈ r_reg → ∃ p : DP1Point, pt = toSievePoint p ∧ 0 < p 1 ∧ WeightedSmallDP1 (X_sz ^ K) p) :=
    fun hpt => hs pt (hr_sub (hreg_sub_r hpt))
  let p_of (pt : Point) : DP1Point :=
    if hpt : pt ∈ r_reg then (hpt_ex pt hpt).choose else 0
  have hp_of_spec (pt : Point) (hpt : pt ∈ r_reg) :
      pt = toSievePoint (p_of pt) ∧ 0 < p_of pt 1 ∧ WeightedSmallDP1 (X_sz ^ K) (p_of pt) := by
    simp only [p_of, hpt, ↓reduceDIte]; exact (hpt_ex pt hpt).choose_spec
  have hW_P : ∀ m ∈ P_int.support, m 0 + 2 * m 1 ≤ W_hom := by
    intro m hm
    have htot : m 0 + m 1 ≤ d := (support_deg_any hm).trans hP_deg
    dsimp [W_hom]; omega
  have hW_dP : ∀ m ∈ (pderiv 1 P_int).support, m 0 + 2 * m 1 ≤ W_hom := by
    intro m hm
    have hne := mem_support_iff.mp hm
    rw [coeff_pderiv] at hne
    have hmemP : m + Finsupp.single 1 1 ∈ P_int.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have h1 := hW_P _ hmemP
    have hs0 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 := by simp
    have hs1 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = 1 := by simp
    simp only [Finsupp.coe_add, Pi.add_apply, hs0, hs1] at h1
    omega
  have hpderiv_map : MvPolynomial.map (Int.castRingHom ℚ) (pderiv 1 P_int) = pderiv 1 G := by
    ext m
    simp [G, coeff_map, coeff_pderiv]
  let D₁ (p : DP1Point) : ℤ := evalW12 W_hom (pderiv 1 P_int) (p 0) (p 1) (p 2)
  have hD₁_ne (pt : Point) (hpt : pt ∈ r_reg) : D₁ (p_of pt) ≠ 0 := by
    intro h0
    obtain ⟨heq, hv_pos, _⟩ := hp_of_spec pt hpt
    have hvQ : (p_of pt 1 : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have hval := evalW12_eq_ring hW_dP (u := p_of pt 0) (v := p_of pt 1) (x := p_of pt 2)
      ((p_of pt 1 : ℚ)⁻¹) (mul_inv_cancel₀ hvQ)
    change (D₁ (p_of pt) : ℚ) * ((p_of pt 1 : ℚ)⁻¹) ^ W_hom = _ at hval
    rw [h0, Int.cast_zero, zero_mul, hpderiv_map] at hval
    have hproj_eq : ![((p_of pt 0 : ℚ) * (p_of pt 1 : ℚ)⁻¹),
        ((p_of pt 2 : ℚ) * ((p_of pt 1 : ℚ)⁻¹) ^ 2)] = proj pt := by
      conv_rhs => rw [heq, proj_toSievePoint hv_pos.ne']
      ext j; fin_cases j <;> simp [div_eq_mul_inv, inv_pow]
    rw [hproj_eq] at hval
    exact (mem_filter.mp hpt).2 hval.symm
  have hD₁_bound (pt : Point) (hpt : pt ∈ r_reg) :
      (D₁ (p_of pt)).natAbs ≤ (d + 1) ^ 2 * d * X_sz ^ (2 * K * d + hC) := by
    obtain ⟨_, _, hsm⟩ := hp_of_spec pt hpt
    dsimp [D₁, evalW12]
    refine (Int.natAbs_sum_le _ _).trans ?_
    have hcard_dP : #(pderiv 1 P_int).support ≤ (d + 1) ^ 2 := by
      have hdeg_dP : (pderiv 1 P_int).totalDegree ≤ d := by
        rw [← totalDegree_map_int_rat, hpderiv_map]
        exact (degree_derivative hG_deg 1).trans (by omega)
      exact (pderiv 1 P_int).card_support_le.trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hdeg_dP 1) 2)
    have hterm_le (m : Power) (hm : m ∈ (pderiv 1 P_int).support) :
        (coeff m (pderiv 1 P_int) * (p_of pt 0) ^ m 0 * (p_of pt 2) ^ m 1 *
          (p_of pt 1) ^ (W_hom - (m 0 + 2 * m 1))).natAbs ≤ d * X_sz ^ (2 * K * d + hC) := by
      have hleW := hW_dP m hm
      have hne := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hm_P : m + Finsupp.single 1 1 ∈ P_int.support :=
        mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have hm1_lt : m 1 + 1 ≤ d := by
        have htot := (support_deg_any hm_P).trans hP_deg
        have hs0 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 := by simp
        have hs1 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = 1 := by simp
        simp only [Finsupp.coe_add, Pi.add_apply, hs0, hs1] at htot
        omega
      have hc_le : (AddMonoidAlgebra.coeff (pderiv 1 P_int) m).natAbs ≤ d * X_sz ^ hC := by
        rw [coeff_pderiv, Int.natAbs_mul]
        have hcast : ((m 1 : ℤ) + 1).natAbs = m 1 + 1 := by omega
        rw [hcast, mul_comm]
        exact Nat.mul_le_mul hm1_lt (hP_coeff _)
      simp only [Int.natAbs_mul, Int.natAbs_pow]
      dsimp only [MvPolynomial.coeff]
      calc (coeff m (pderiv 1 P_int)).natAbs * (p_of pt 0).natAbs ^ m 0 *
            (p_of pt 2).natAbs ^ m 1 * (p_of pt 1).natAbs ^ (W_hom - (m 0 + 2 * m 1))
          ≤ (d * X_sz ^ hC) * (X_sz ^ K) ^ m 0 * ((X_sz ^ K) ^ 2) ^ m 1 *
              (X_sz ^ K) ^ (W_hom - (m 0 + 2 * m 1)) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul
                (Nat.mul_le_mul hc_le (Nat.pow_le_pow_left hsm.1 _))
                (Nat.pow_le_pow_left hsm.2.2 _))
              (Nat.pow_le_pow_left hsm.2.1 _)
        _ = d * (X_sz ^ hC * ((X_sz ^ K) ^ m 0 * (X_sz ^ K) ^ (2 * m 1) *
              (X_sz ^ K) ^ (W_hom - (m 0 + 2 * m 1)))) := by
              rw [← pow_mul (X_sz ^ K) 2 (m 1)]; ring
        _ = d * X_sz ^ (2 * K * d + hC) := by
              rw [← pow_add (X_sz ^ K), ← pow_add (X_sz ^ K), Nat.add_sub_of_le hleW,
                ← pow_mul, ← pow_add]
              dsimp [W_hom]; congr 2; ring
    calc ∑ m ∈ (pderiv 1 P_int).support,
            (coeff m (pderiv 1 P_int) * (p_of pt 0) ^ m 0 * (p_of pt 2) ^ m 1 *
              (p_of pt 1) ^ (W_hom - (m 0 + 2 * m 1))).natAbs
        ≤ ∑ _m ∈ (pderiv 1 P_int).support, d * X_sz ^ (2 * K * d + hC) := sum_le_sum hterm_le
      _ = #(pderiv 1 P_int).support * (d * X_sz ^ (2 * K * d + hC)) := by simp
      _ ≤ (d + 1) ^ 2 * d * X_sz ^ (2 * K * d + hC) := by
          rw [mul_assoc]; exact (Nat.mul_le_mul_right _ hcard_dP).trans (by rw [mul_assoc])
  -- Choose fixed-size subset `B_set ⊆ basisW12 m_w i₀ j₀` of exact size `N = 4 * m_w`.
  let m₀ := lead12 G hG_pr.ne_zero
  let i₀ := m₀ 0
  let j₀ := m₀ 1
  have hw_m₀ : 4 ≤ i₀ + 2 * j₀ := by
    dsimp [i₀, j₀, m₀]
    rw [lead12_wdeg hG_pr.ne_zero, wdeg12_map_int_rat]
    exact hw4
  obtain ⟨B_set, hB_sub, hB_card⟩ :=
    exists_subset_card_eq (card_basisW12_ge (m := m_w) (by dsimp only [m_w]; omega) hw_m₀)
  let eB : Fin N ≃ B_set := (Fintype.equivFinOfCardEq (by simp [hB_card, N])).symm
  let monPair (j : Fin N) : ℕ × ℕ := (eB j).val
  have hmon_mem (j : Fin N) : monPair j ∈ basisW12 m_w i₀ j₀ := hB_sub (eB j).property
  have hmon_w (j : Fin N) : (monPair j).1 + 2 * (monPair j).2 ≤ 2 * m_w :=
    mem_allW12.mp (mem_filter.mp (hmon_mem j)).1
  have hmon_avoid (j : Fin N) : (monPair j).1 < i₀ ∨ (monPair j).2 < j₀ :=
    (mem_filter.mp (hmon_mem j)).2
  have hmon_inj : Function.Injective monPair := Subtype.val_injective.comp eB.injective
  obtain ⟨tPrimes, ht_card, hq_info, hcov_primes⟩ :=
    cover_sharp (K := K) (k := kGuard) hX hkGuard hpr
  let f_q (q : ℕ) := r_reg.filter fun pt => ¬(q : ℤ) ∣ (p_of pt 1) * D₁ (p_of pt)
  have hreg_cover : r_reg ⊆ tPrimes.biUnion f_q := by
    intro pt hpt
    obtain ⟨_, hv_pos, hsm⟩ := hp_of_spec pt hpt
    have hnz : (p_of pt 1) * D₁ (p_of pt) ≠ 0 := mul_ne_zero hv_pos.ne' (hD₁_ne pt hpt)
    have habs : ((p_of pt 1) * D₁ (p_of pt)).natAbs ≤ X_sz ^ kGuard := by
      rw [Int.natAbs_mul]
      have hd1_X : (d + 1) ^ 2 ≤ X_sz := by omega
      have hd_pow : d ≤ X_sz ^ d := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX d)
      calc (p_of pt 1).natAbs * (D₁ (p_of pt)).natAbs
          ≤ X_sz ^ K * ((d + 1) ^ 2 * d * X_sz ^ (2 * K * d + hC)) :=
            Nat.mul_le_mul hsm.2.1 (hD₁_bound pt hpt)
        _ ≤ X_sz ^ K * (X_sz * X_sz ^ d * X_sz ^ (2 * K * d + hC)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd1_X hd_pow))
        _ = X_sz ^ (K + 1 + d + (2 * K * d + hC)) := by
            rw [← pow_succ' X_sz d, ← pow_add, ← pow_add]; congr 1; ring
        _ ≤ X_sz ^ kGuard := Nat.pow_le_pow_right (by omega) (by dsimp [kGuard]; omega)
    obtain ⟨q, hqt, hnd⟩ := hcov_primes _ hnz habs
    exact mem_biUnion.mpr ⟨q, hqt, mem_filter.mpr ⟨hpt, hnd⟩⟩
  have bound_at_prime (q : ℕ) (hqt : q ∈ tPrimes) :
      #(f_q q) ≤ (d + 1) * perClass * q := by
    obtain ⟨hq_pr, hq_lo, _⟩ := hq_info q hqt
    let _ : Fact q.Prime := ⟨hq_pr⟩
    let resPair (pt : Point) : Fin 2 → ZMod q :=
      ![(p_of pt 0 : ZMod q) / (p_of pt 1 : ZMod q),
        (p_of pt 2 : ZMod q) / ((p_of pt 1 : ZMod q) ^ 2)]
    have hparts_q (pt : Point) (hxf : pt ∈ f_q q) :
        ¬(q : ℤ) ∣ p_of pt 1 ∧ ¬(q : ℤ) ∣ D₁ (p_of pt) := by
      have hnd := (mem_filter.mp hxf).2
      exact ⟨fun h1 => hnd (dvd_mul_of_dvd_left h1 _),
        fun h2 => hnd (dvd_mul_of_dvd_right h2 _)⟩
    have himg_classes : #((f_q q).image resPair) ≤ (d + 1) * q := by
      by_cases hfq_empty : f_q q = ∅
      · simp [hfq_empty]
      obtain ⟨pt_w, hptw_f⟩ := nonempty_iff_ne_empty.mpr hfq_empty
      let P_zq : MvPolynomial (Fin 2) (ZMod q) := MvPolynomial.map (Int.castRingHom (ZMod q)) P_int
      have hPzq_ne : P_zq ≠ 0 := by
        intro hz
        have hvw_zq : (p_of pt_w 1 : ZMod q) ≠ 0 := fun h0 =>
          (hparts_q pt_w hptw_f).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
        have hD_zq := evalW12_eq_ring hW_dP
          (u := p_of pt_w 0) (v := p_of pt_w 1) (x := p_of pt_w 2)
          ((p_of pt_w 1 : ZMod q)⁻¹) (mul_inv_cancel₀ hvw_zq)
        have hpd_map_zq : MvPolynomial.map (Int.castRingHom (ZMod q)) (pderiv 1 P_int) =
            pderiv 1 P_zq := by ext m; simp [P_zq, coeff_map, coeff_pderiv]
        rw [hpd_map_zq, hz, map_zero, map_zero] at hD_zq
        have hD0 : (D₁ (p_of pt_w) : ZMod q) = 0 :=
          (mul_eq_zero.mp hD_zq).resolve_right (pow_ne_zero W_hom (inv_ne_zero hvw_zq))
        exact (hparts_q pt_w hptw_f).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hD0)
      have hPzq_deg : P_zq.totalDegree ≤ d :=
        (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hP_deg
      have hsub_zeros : (f_q q).image resPair ⊆ univ.filter (fun a => eval a P_zq = 0) := by
        intro a ha
        obtain ⟨pt, hptf, rfl⟩ := mem_image.mp ha
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hv_zq : (p_of pt 1 : ZMod q) ≠ 0 := fun h0 =>
          (hparts_q pt hptf).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
        have hP_int_zero : evalW12 W_hom P_int (p_of pt 0) (p_of pt 1) (p_of pt 2) = 0 := by
          obtain ⟨heq, hv_pos, _⟩ := hp_of_spec pt (mem_filter.mp hptf).1
          have hvQ : (p_of pt 1 : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
          have hrat := evalW12_eq_ring hW_P
            (u := p_of pt 0) (v := p_of pt 1) (x := p_of pt 2)
            ((p_of pt 1 : ℚ)⁻¹) (mul_inv_cancel₀ hvQ)
          have hproj_eq : ![(p_of pt 0 : ℚ) * (p_of pt 1 : ℚ)⁻¹,
              (p_of pt 2 : ℚ) * ((p_of pt 1 : ℚ)⁻¹) ^ 2] = proj pt := by
            conv_rhs => rw [heq, proj_toSievePoint hv_pos.ne']
            ext j; fin_cases j <;> simp [div_eq_mul_inv, inv_pow]
          rw [hproj_eq] at hrat
          have hevG : eval (proj pt) G = 0 :=
            (mem_filter.mp (hreg_sub_r (mem_filter.mp hptf).1)).2
          rw [hevG] at hrat
          have h0Q : (evalW12 W_hom P_int (p_of pt 0) (p_of pt 1) (p_of pt 2) : ℚ) = 0 :=
            (mul_eq_zero.mp hrat).resolve_right (pow_ne_zero W_hom (inv_ne_zero hvQ))
          exact_mod_cast h0Q
        have hzq := evalW12_eq_ring hW_P
          (u := p_of pt 0) (v := p_of pt 1) (x := p_of pt 2)
          ((p_of pt 1 : ZMod q)⁻¹) (mul_inv_cancel₀ hv_zq)
        rw [hP_int_zero, Int.cast_zero, zero_mul] at hzq
        simpa [resPair, P_zq, div_eq_mul_inv, inv_pow] using hzq.symm
      exact (card_le_card hsub_zeros).trans
        ((field_zeros hPzq_ne).trans (Nat.mul_le_mul_right q (hPzq_deg.trans (by omega))))
    rw [show (d + 1) * perClass * q = perClass * ((d + 1) * q) by ring]
    refine le_trans ?_ (Nat.mul_le_mul_left perClass himg_classes)
    apply card_le_mul_card_image
    intro cls _
    let S := (f_q q).filter fun pt => resPair pt = cls
    change #S ≤ perClass
    by_cases hS_empty : S = ∅
    · simp [hS_empty]
    obtain ⟨xb, hxb⟩ := nonempty_iff_ne_empty.mpr hS_empty
    have hS_sub_f : S ⊆ f_q q := filter_subset _ _
    have hS_sub_reg : S ⊆ r_reg := fun pt hpt => (mem_filter.mp (hS_sub_f hpt)).1
    let R := ZMod (q ^ L)
    have hinvV_ex (pt : Point) (hxS : pt ∈ S) : ∃ w : R, (p_of pt 1 : R) * w = 1 :=
      zmod_inv_of_not_dvd hq_pr L (hparts_q pt (hS_sub_f hxS)).1
    choose invV hinvV using hinvV_ex
    obtain ⟨invDb, hinvDb⟩ := zmod_inv_of_not_dvd hq_pr L (hparts_q xb (hS_sub_f hxb)).2
    let aR (pt : Point) (hxS : pt ∈ S) : R := (p_of pt 0 : R) * invV pt hxS
    let bR (pt : Point) (hxS : pt ∈ S) : R := (p_of pt 2 : R) * (invV pt hxS) ^ 2
    let a₀R : R := aR xb hxb
    let b₀R : R := bR xb hxb
    let F_R : MvPolynomial (Fin 2) R := MvPolynomial.map (Int.castRingHom R) P_int
    have hpderiv_FR : pderiv 1 F_R = MvPolynomial.map (Int.castRingHom R) (pderiv 1 P_int) := by
      ext m; simp [F_R, coeff_map, coeff_pderiv]
    let u_invR : R := invDb * (p_of xb 1 : R) ^ W_hom
    have hu_invR : eval ![a₀R, b₀R] (pderiv 1 F_R) * u_invR = 1 := by
      rw [hpderiv_FR]
      have hD_R := evalW12_eq_ring hW_dP
        (u := p_of xb 0) (v := p_of xb 1) (x := p_of xb 2)
        (invV xb hxb) (hinvV xb hxb)
      dsimp [a₀R, b₀R, aR, bR, u_invR]
      rw [← hD_R]
      change ((D₁ (p_of xb) : R) * invV xb hxb ^ W_hom) * (invDb * (p_of xb 1 : R) ^ W_hom) = 1
      calc ((D₁ (p_of xb) : R) * invV xb hxb ^ W_hom) * (invDb * (p_of xb 1 : R) ^ W_hom)
          = ((D₁ (p_of xb) : R) * invDb) * ((p_of xb 1 : R) * invV xb hxb) ^ W_hom := by
              rw [mul_pow]; ring
        _ = 1 := by rw [hinvDb, hinvV xb hxb, one_pow, mul_one]
    have hFR_zero (pt : Point) (hxS : pt ∈ S) :
        eval ![aR pt hxS, bR pt hxS] F_R = 0 := by
      have hP_int_zero : evalW12 W_hom P_int (p_of pt 0) (p_of pt 1) (p_of pt 2) = 0 := by
        obtain ⟨heq, hv_pos, _⟩ := hp_of_spec pt (hS_sub_reg hxS)
        have hvQ : (p_of pt 1 : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
        have hrat := evalW12_eq_ring hW_P
          (u := p_of pt 0) (v := p_of pt 1) (x := p_of pt 2)
          ((p_of pt 1 : ℚ)⁻¹) (mul_inv_cancel₀ hvQ)
        have hproj_eq : ![(p_of pt 0 : ℚ) * (p_of pt 1 : ℚ)⁻¹,
            (p_of pt 2 : ℚ) * ((p_of pt 1 : ℚ)⁻¹) ^ 2] = proj pt := by
          conv_rhs => rw [heq, proj_toSievePoint hv_pos.ne']
          ext j; fin_cases j <;> simp [div_eq_mul_inv, inv_pow]
        rw [hproj_eq, (mem_filter.mp (hreg_sub_r (hS_sub_reg hxS))).2] at hrat
        have h0Q : (evalW12 W_hom P_int (p_of pt 0) (p_of pt 1) (p_of pt 2) : ℚ) = 0 :=
          (mul_eq_zero.mp hrat).resolve_right (pow_ne_zero W_hom (inv_ne_zero hvQ))
        exact_mod_cast h0Q
      have hR_eq := evalW12_eq_ring hW_P
        (u := p_of pt 0) (v := p_of pt 1) (x := p_of pt 2)
        (invV pt hxS) (hinvV pt hxS)
      rw [hP_int_zero, Int.cast_zero, zero_mul] at hR_eq
      exact hR_eq.symm
    obtain ⟨QHensel, hQHensel⟩ := hensel_implicit_poly F_R a₀R b₀R u_invR (q : R) hu_invR L
    have hbR_poly (pt : Point) (hxS : pt ∈ S) :
        ∃ ξ : R, aR pt hxS - a₀R = (q : R) * ξ ∧ bR pt hxS = QHensel.eval ((q : R) * ξ) := by
      have hres_eq : resPair pt = resPair xb :=
        (mem_filter.mp hxS).2.trans (mem_filter.mp hxb).2.symm
      have hv1_zq : (p_of pt 1 : ZMod q) ≠ 0 := fun hz =>
        (hparts_q pt (hS_sub_f hxS)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      have hvb_zq : (p_of xb 1 : ZMod q) ≠ 0 := fun hz =>
        (hparts_q xb (hS_sub_f hxb)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      have ha_dvd : (q : ℤ) ∣ p_of pt 0 * p_of xb 1 - p_of xb 0 * p_of pt 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
          sub_eq_zero]
        exact (div_eq_div_iff hv1_zq hvb_zq).mp (congrFun hres_eq 0)
      have hb_dvd : (q : ℤ) ∣ p_of pt 2 * (p_of xb 1) ^ 2 - p_of xb 2 * (p_of pt 1) ^ 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
          Int.cast_pow, Int.cast_pow, sub_eq_zero]
        exact (div_eq_div_iff (pow_ne_zero 2 hv1_zq) (pow_ne_zero 2 hvb_zq)).mp (congrFun hres_eq 1)
      obtain ⟨k_a, hk_a⟩ := ha_dvd
      obtain ⟨k_b, hk_b⟩ := hb_dvd
      let ξ : R := (k_a : R) * invV pt hxS * invV xb hxb
      let ζ : R := (k_b : R) * (invV pt hxS) ^ 2 * (invV xb hxb) ^ 2
      have hξ_eq : aR pt hxS - a₀R = (q : R) * ξ := by
        have hk_aR := congrArg (Int.castRingHom R) hk_a
        simp only [map_sub, map_mul, Int.coe_castRingHom, Int.cast_natCast] at hk_aR
        dsimp [aR, a₀R, ξ]
        calc (p_of pt 0 : R) * invV pt hxS - (p_of xb 0 : R) * invV xb hxb
            = ((p_of pt 0 : R) * ((p_of xb 1 : R) * invV xb hxb)) * invV pt hxS -
                ((p_of xb 0 : R) * ((p_of pt 1 : R) * invV pt hxS)) * invV xb hxb := by
                rw [hinvV xb hxb, hinvV pt hxS, mul_one, mul_one]
          _ = ((p_of pt 0 : R) * (p_of xb 1 : R) - (p_of xb 0 : R) * (p_of pt 1 : R)) *
                invV pt hxS * invV xb hxb := by ring
          _ = (q : R) * ((k_a : R) * invV pt hxS * invV xb hxb) := by rw [hk_aR]; ring
      have hζ_eq : bR pt hxS - b₀R = (q : R) * ζ := by
        have hk_bR := congrArg (Int.castRingHom R) hk_b
        simp only [map_sub, map_mul, map_pow, Int.coe_castRingHom, Int.cast_natCast] at hk_bR
        dsimp [bR, b₀R, ζ]
        calc (p_of pt 2 : R) * invV pt hxS ^ 2 - (p_of xb 2 : R) * invV xb hxb ^ 2
            = ((p_of pt 2 : R) * ((p_of xb 1 : R) * invV xb hxb) ^ 2) * invV pt hxS ^ 2 -
                ((p_of xb 2 : R) * ((p_of pt 1 : R) * invV pt hxS) ^ 2) * invV xb hxb ^ 2 := by
                rw [hinvV xb hxb, hinvV pt hxS, one_pow, mul_one, mul_one]
          _ = ((p_of pt 2 : R) * (p_of xb 1 : R) ^ 2 - (p_of xb 2 : R) * (p_of pt 1 : R) ^ 2) *
                invV pt hxS ^ 2 * invV xb hxb ^ 2 := by ring
          _ = (q : R) * ((k_b : R) * invV pt hxS ^ 2 * invV xb hxb ^ 2) := by rw [hk_bR]; ring
      have ha_add : a₀R + (q : R) * ξ = aR pt hxS := by linear_combination -hξ_eq
      obtain ⟨_, ⟨β, hβ⟩⟩ := hQHensel ξ (bR pt hxS) ζ hζ_eq (by rw [ha_add]; exact hFR_zero pt hxS)
      have hqL0 : (q : R) ^ L = 0 := by
        have h0 : ((q ^ L : ℕ) : R) = 0 := ZMod.natCast_self (q ^ L)
        rwa [Nat.cast_pow] at h0
      rw [pow_succ, hqL0, zero_mul, zero_mul] at hβ
      exact ⟨ξ, hξ_eq, sub_eq_zero.mp hβ⟩
    choose ξ_of hξ_a hξ_b using hbR_poly
    let intMon (j : Fin N) (p : DP1Point) : ℤ :=
      (p 0) ^ (monPair j).1 * (p 2) ^ (monPair j).2 *
        (p 1) ^ (2 * m_w - ((monPair j).1 + 2 * (monPair j).2))
    let ψ (pt : Point) : Fin N → ℚ := fun j =>
      (intMon j (p_of pt) : ℚ) / ((p_of pt 1 : ℚ) ^ (2 * m_w))
    have hdet_zero : ∀ pts : Fin N → Point, (∀ i, pts i ∈ S) →
        (Matrix.of (fun i j => ψ (pts i) j)).det = 0 := by
      intro pts hpts
      let Mint : Matrix (Fin N) (Fin N) ℤ :=
        Matrix.of (fun i j => intMon j (p_of (pts i)))
      have hMint_qL : (Mint.det : R) = 0 := by
        let Qcol (j : Fin N) : Polynomial R :=
          (Polynomial.C a₀R + Polynomial.X) ^ (monPair j).1 * QHensel ^ (monPair j).2
        have hentry (i j : Fin N) :
            (Mint i j : R) = ((p_of (pts i) 1 : R) ^ (2 * m_w)) *
              (Qcol j).eval ((q : R) * ξ_of (pts i) (hpts i)) := by
          have hv_i := hinvV (pts i) (hpts i)
          have ha_i : a₀R + (q : R) * ξ_of (pts i) (hpts i) = aR (pts i) (hpts i) := by
            linear_combination -(hξ_a (pts i) (hpts i))
          have hb_i := (hξ_b (pts i) (hpts i)).symm
          have hle_j := hmon_w j
          simp only [Mint, Matrix.of_apply, intMon, Qcol, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
            ha_i, hb_i]
          dsimp only [R, aR, bR]
          rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_pow]
          let e₁ := (monPair j).1
          let e₂ := (monPair j).2
          calc (p_of (pts i) 0 : R) ^ e₁ * (p_of (pts i) 2 : R) ^ e₂ *
                (p_of (pts i) 1 : R) ^ (2 * m_w - (e₁ + 2 * e₂))
              = (p_of (pts i) 0 : R) ^ e₁ * (p_of (pts i) 2 : R) ^ e₂ *
                (p_of (pts i) 1 : R) ^ (2 * m_w - (e₁ + 2 * e₂)) *
                ((p_of (pts i) 1 : R) * invV (pts i) (hpts i)) ^ (e₁ + 2 * e₂) := by
                  rw [hv_i, one_pow, mul_one]
            _ = ((p_of (pts i) 1 : R) ^ (2 * m_w - (e₁ + 2 * e₂)) *
                  (p_of (pts i) 1 : R) ^ (e₁ + 2 * e₂)) *
                (((p_of (pts i) 0 : R) * invV (pts i) (hpts i)) ^ e₁ *
                  ((p_of (pts i) 2 : R) * invV (pts i) (hpts i) ^ 2) ^ e₂) := by
                  rw [mul_pow, pow_add, pow_mul, mul_pow, mul_pow]; ring
            _ = (p_of (pts i) 1 : R) ^ (2 * m_w) *
                (((p_of (pts i) 0 : R) * invV (pts i) (hpts i)) ^ e₁ *
                  ((p_of (pts i) 2 : R) * invV (pts i) (hpts i) ^ 2) ^ e₂) := by
                  rw [← pow_add, Nat.sub_add_cancel hle_j]
        let MR : Matrix (Fin N) (Fin N) R := Mint.map (Int.castRingHom R)
        have hMR_det : (Mint.det : R) = MR.det := by
          simpa [MR] using (RingHom.map_det (Int.castRingHom R) Mint)
        rw [hMR_det]
        have hMR_eq : MR = Matrix.diagonal (fun i => (p_of (pts i) 1 : R) ^ (2 * m_w)) *
            Matrix.of (fun i j => (Qcol j).eval ((q : R) * ξ_of (pts i) (hpts i))) := by
          ext i j; simp [MR, Matrix.diagonal_mul, hentry i j]
        rw [hMR_eq, Matrix.det_mul,
          zmod_poly_det_vanish a₀R (fun i => ξ_of (pts i) (hpts i)) Qcol, mul_zero]
      have hqL_dvd : ((q ^ L : ℕ) : ℤ) ∣ Mint.det :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd Mint.det (q ^ L)).mp hMint_qL
      have hMint_entry (i j : Fin N) : (Mint i j).natAbs ≤ X_sz ^ (2 * K * m_w) := by
        obtain ⟨_, _, hsmi⟩ := hp_of_spec (pts i) (hS_sub_reg (hpts i))
        have hle_j := hmon_w j
        dsimp [Mint, intMon]
        simp only [Int.natAbs_mul, Int.natAbs_pow]
        calc (p_of (pts i) 0).natAbs ^ (monPair j).1 *
              (p_of (pts i) 2).natAbs ^ (monPair j).2 *
              (p_of (pts i) 1).natAbs ^ (2 * m_w - ((monPair j).1 + 2 * (monPair j).2))
            ≤ (X_sz ^ K) ^ (monPair j).1 * ((X_sz ^ K) ^ 2) ^ (monPair j).2 *
              (X_sz ^ K) ^ (2 * m_w - ((monPair j).1 + 2 * (monPair j).2)) :=
              Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.pow_le_pow_left hsmi.1 _) (Nat.pow_le_pow_left hsmi.2.2 _))
                (Nat.pow_le_pow_left hsmi.2.1 _)
          _ = X_sz ^ (2 * K * m_w) := by
              rw [← pow_mul (X_sz ^ K) 2, ← pow_add, ← pow_add, Nat.add_sub_of_le hle_j, ← pow_mul]
              ring_nf
      have hMint_bound : (Mint.det).natAbs < q ^ L := by
        have hle := det_natAbs_le Mint hMint_entry
        rw [← pow_mul] at hle
        have hL_val : L = 2 * m_w * (4 * m_w - 1) := by
          dsimp only [L, N]
          have hdiv : 4 * m_w * (4 * m_w - 1) = 2 * (2 * m_w * (4 * m_w - 1)) := by ring
          rw [hdiv, Nat.mul_div_right _ (by decide : 0 < 2)]
        have hL_pos : 0 < L := by
          rw [hL_val]
          exact Nat.mul_pos (by dsimp only [m_w]; omega) (by dsimp only [m_w]; omega)
        have hexp_spare : 2 * K * m_w * N + 1 ≤ (K + 2) * L := by
          rw [hL_val]; dsimp only [N, m_w]
          have : 4 * (K + 4) - 1 = 4 * K + 15 := by omega
          rw [this]; nlinarith
        calc (Mint.det).natAbs
            ≤ N.factorial * X_sz ^ (2 * K * m_w * N) := hle
          _ < X_sz * X_sz ^ (2 * K * m_w * N) :=
              Nat.mul_lt_mul_of_pos_right (by dsimp only [detConst] at hdetC; omega) (by positivity)
          _ = X_sz ^ (2 * K * m_w * N + 1) := (pow_succ' X_sz _).symm
          _ ≤ X_sz ^ ((K + 2) * L) := Nat.pow_le_pow_right (by omega) hexp_spare
          _ = (X_sz ^ (K + 2)) ^ L := pow_mul X_sz (K + 2) L
          _ < q ^ L := Nat.pow_lt_pow_left hq_lo hL_pos.ne'
      have hMint_zero : Mint.det = 0 := by
        by_contra hne
        have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
          (Int.natAbs_dvd_natAbs.mpr hqL_dvd)
        simp only [Int.natAbs_natCast] at hlo
        exact not_lt_of_ge hlo hMint_bound
      have hMrat : Matrix.of (fun i j => ψ (pts i) j) =
          Matrix.diagonal (fun i => ((p_of (pts i) 1 : ℚ) ^ (2 * m_w))⁻¹) *
            Mint.map (Int.castRingHom ℚ) := by
        ext i j; simp [ψ, Mint, Matrix.diagonal_mul, div_eq_inv_mul]
      have hdet_q : (Mint.map (Int.castRingHom ℚ)).det = (Mint.det : ℚ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℚ) Mint).symm
      rw [hMrat, Matrix.det_mul, hdet_q, hMint_zero, Int.cast_zero, mul_zero]
    obtain ⟨cVec, hc_ne, hc_rel⟩ := kernel_from_vanishing_dets S ψ hdet_zero
    let monFs (j : Fin N) : Power :=
      Finsupp.equivFunOnFinite.symm ![(monPair j).1, (monPair j).2]
    have hmonFs_inj : Function.Injective monFs := by
      intro j₁ j₂ he
      apply hmon_inj
      have h0 : (monPair j₁).1 = (monPair j₂).1 := Finsupp.ext_iff.mp he 0
      have h1 : (monPair j₁).2 = (monPair j₂).2 := Finsupp.ext_iff.mp he 1
      exact Prod.ext h0 h1
    let Rcurve : Curve := ∑ j : Fin N, monomial (monFs j) (cVec j)
    have hR_ne : Rcurve ≠ 0 := by
      intro h0
      apply hc_ne
      ext j
      have hc := congrArg (fun Q : Curve => coeff (monFs j) Q) h0
      simp only [Rcurve, coeff_sum, coeff_monomial, mv_coeff_zero] at hc
      rw [sum_eq_single j (fun j' _ hne => by simp [hmonFs_inj.ne hne]) (by simp)] at hc
      simpa using hc
    have hR_deg : Rcurve.totalDegree ≤ 2 * m_w := by
      dsimp [Rcurve]
      refine totalDegree_finsetSum_le fun j _ => ?_
      by_cases hcj : cVec j = 0
      · simp [hcj]
      rw [totalDegree_monomial _ hcj, degree_two]
      have hw_j := hmon_w j
      have h0 : (monFs j) 0 = (monPair j).1 := rfl
      have h1 : (monFs j) 1 = (monPair j).2 := rfl
      omega
    have hR_not_dvd : ¬(G ∣ Rcurve) := by
      refine not_dvd_of_support_avoid_lead12 hG_pr.ne_zero hR_ne fun m hm => ?_
      have hne := mem_support_iff.mp hm
      simp only [Rcurve, coeff_sum, coeff_monomial] at hne
      obtain ⟨j, _, hj_eq⟩ : ∃ j ∈ (univ : Finset (Fin N)),
          (if monFs j = m then cVec j else 0) ≠ 0 := by
        by_contra! hall
        exact hne (sum_eq_zero hall)
      have hjm : monFs j = m := by
        by_contra hne_jm; simp [hne_jm] at hj_eq
      subst hjm
      exact hmon_avoid j
    have hR_eval_zero (pt : Point) (hxS : pt ∈ S) : eval (proj pt) Rcurve = 0 := by
      obtain ⟨heq, hv_pos, _⟩ := hp_of_spec pt (hS_sub_reg hxS)
      have hvQ : (p_of pt 1 : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
      have hrel := hc_rel pt hxS
      dsimp [Rcurve]
      rw [map_sum]
      rw [← hrel]
      refine sum_congr rfl fun j _ => ?_
      have hle_j := hmon_w j
      have hproj_pt : proj pt = ![(p_of pt 0 : ℚ) / (p_of pt 1 : ℚ),
          (p_of pt 2 : ℚ) / ((p_of pt 1 : ℚ) ^ 2)] := by
        conv_lhs => rw [heq]
        exact proj_toSievePoint hv_pos.ne'
      have hm0 : (monFs j) 0 = (monPair j).1 := rfl
      have hm1 : (monFs j) 1 = (monPair j).2 := rfl
      rw [hproj_pt, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, hm0, hm1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [ψ, intMon]
      push_cast
      have hexp : (p_of pt 1 : ℚ) ^ (2 * m_w) =
          (p_of pt 1 : ℚ) ^ (monPair j).1 * ((p_of pt 1 : ℚ) ^ 2) ^ (monPair j).2 *
            (p_of pt 1 : ℚ) ^ (2 * m_w - ((monPair j).1 + 2 * (monPair j).2)) := by
        rw [← pow_mul (p_of pt 1 : ℚ) 2, ← pow_add, ← pow_add, Nat.add_sub_cancel' hle_j]
      rw [div_pow, div_pow, hexp]
      field_simp [hvQ]
    have hinj_S : Set.InjOn proj (S : Set Point) :=
      hi.mono ((hS_sub_reg.trans hreg_sub_r).trans hr_sub)
    rw [← card_image_of_injOn hinj_S]
    refine plane_bezout hG_pr hR_not_dvd (hG_deg.trans (le_max_left _ _))
      (hR_deg.trans (le_max_right _ _)) _ fun z hz => ?_
    obtain ⟨pt, hxS, rfl⟩ := mem_image.mp hz
    exact ⟨(mem_filter.mp (hreg_sub_r (hS_sub_reg hxS))).2, hR_eval_zero pt hxS⟩
  have hreg_le : #r_reg ≤ (kGuard + 1) * ((d + 1) * perClass) * X_sz ^ (K + 3) := by
    calc #r_reg ≤ #(tPrimes.biUnion f_q) := card_le_card hreg_cover
      _ ≤ #tPrimes * ((d + 1) * perClass * X_sz ^ (K + 3)) := by
          refine card_biUnion_le_card_mul tPrimes f_q _ fun q hqt => ?_
          exact (bound_at_prime q hqt).trans
            (Nat.mul_le_mul_left ((d + 1) * perClass) (hq_info q hqt).2.2)
      _ = (kGuard + 1) * ((d + 1) * perClass) * X_sz ^ (K + 3) := by rw [ht_card]; ring
  change #r ≤ X_sz ^ (K + 4)
  rw [hr_split]
  have hX3_pos : 1 ≤ X_sz ^ (K + 3) := Nat.one_le_pow _ _ (by omega)
  calc #r_sing + #r_reg
      ≤ (2 * d + 1) ^ 2 * X_sz ^ (K + 3) +
          (kGuard + 1) * ((d + 1) * perClass) * X_sz ^ (K + 3) :=
        Nat.add_le_add ((Nat.le_mul_of_pos_right _ hX3_pos).trans
          (Nat.mul_le_mul_right _ hsing_le)) hreg_le
    _ = ((2 * d + 1) ^ 2 + (kGuard + 1) * ((d + 1) * perClass)) * X_sz ^ (K + 3) :=
        (add_mul _ _ _).symm
    _ ≤ X_sz * X_sz ^ (K + 3) := Nat.mul_le_mul_right _ (Nat.le_of_succ_le hbig)
    _ = X_sz ^ (K + 4) := (pow_succ' X_sz (K + 3)).symm

/-! ## Combined auxiliary curve bound, multi-prime extraction, and `y = 0` branch locus bound -/

theorem curve_bound_dp1 {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) (K d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point, (∀ pt ∈ s, ChartDP1 g h (X ^ K) pt) →
      Set.InjOn proj s → ∀ p : Curve, Prime p → p.totalDegree ≤ d →
        #(locus proj s p) ≤ X ^ (K + 4) := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_ge_atTop ((d + 1) ^ 2),
    eventually_ge_atTop ((2 * d + 1) ^ 2),
    curve_wdeg_one_bound hg hh K,
    curve_wdeg_two_three_bound hg hh K d (liftCost (2 * K) d),
    curve_wdeg_ge_four_bound K d (liftCost (2 * K) d)]
      with X hX hx hbez hw1 hw23 hw4 s hs hi p hp hd
  by_cases hsmall : #(locus proj s p) ≤ (2 * d + 1) ^ 2
  · exact hsmall.trans (hbez.trans (Nat.le_self_pow (by omega) X))
  have hs_z : ∀ pt ∈ s, Small (X ^ (2 * K)) (zeroTwoSieve pt) ∧ pt 3 ≠ 0 := by
    intro pt hpt
    obtain ⟨q, rfl, hv, _, hsm, _, _, _⟩ := hs pt hpt
    exact ⟨zeroTwoSieve_small_pow hsm, pow_ne_zero 2 hv.ne'⟩
  obtain ⟨P_int, hG_pr, hP_deg, hlocus, hP_coeff⟩ :=
    prime_curve_int_coeffs hX hx hs_z hi hp hd (lt_of_not_ge hsmall)
  rw [← hlocus]
  by_cases h1 : wdeg12 P_int ≤ 1
  · exact hw1 s hs hi P_int hG_pr h1
  · by_cases h3 : wdeg12 P_int ≤ 3
    · exact hw23 s hs hi P_int hG_pr (by omega) h3 hP_coeff
    · exact hw4 s (fun pt hpt => (hs pt hpt).toBase) hi P_int hG_pr hP_deg (by omega) hP_coeff

theorem extract_dp1 {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6)
    {K l n : ℕ} (hl : budget n ≤ l) (hk : budget n + (K + 4) ≤ stock l n) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point, Set.InjOn proj (s : Set Point) →
      (∀ pt ∈ s, ChartDP1 g h (X ^ K) pt) →
      X ^ stock l n ≤ #s →
      ∃ (v : Finset Point) (t : Finset ℕ), (∀ pt ∈ v, ChartDP1Sq g h (X ^ (2 * K)) pt) ∧
        0 < #v ∧ Sparse proj d v X ∧ #t = n ∧
        Close X l (slopeLabel (fun z => z 2) X (2 * K)) v t := by
  filter_upwards [curve_bound_dp1 hg hh K d, prime_supply l, eventually_ge_atTop 3,
    eventually_ge_atTop (64 * (labelCostDP1 K g h + 1)),
    eventually_ge_atTop (2 * (2 * d + 1) ^ 2),
    eventually_ge_atTop n] with X hc hpr hX hC hd hn s hπ hs hsize
  have sp : Sparse proj d s (X ^ budget n) := by
    intro p hp hg_deg
    refine le_trans (Nat.mul_le_mul_left _ (hc s hs hπ p hp hg_deg)) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) hk).trans hsize
  have hn' : #((∅ : Finset ℕ)) + n ≤ X ^ l := by
    simp only [card_empty, zero_add]
    exact hn.trans (Nat.le_self_pow (by have := budget_pos n; omega) X)
  obtain ⟨v, t, hv, hpos, hsp, ht, _, ht'⟩ :=
    iterate_sieve (labelDP1_good hg hh hX hs hπ) hπ hl hC hd hsize sp hpr ∅ hn'
  exact ⟨v, t, fun pt hpt => (chartDP1Sq_pow_two_mul g h X K pt).mpr (hs pt (hv hpt)),
    hpos, hsp, ht, ht'⟩

/-- Uniform `O_{g, h, ε}(B^{1 + ε})` bound on the `y = 0` branch locus (`v > 0`, `p 3 = 0`,
`OffAccumulatingDP1 g h p`, `IsPrimitiveDP1 p`). -/
lemma branch_locus_dp1_bound {g h : BinaryForm}
    (hg : g.IsHomogeneous 4) (hh : h.IsHomogeneous 6) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset DP1Point,
      (∀ p ∈ s, 0 < p 1 ∧ p 3 = 0 ∧ WeightedSmallDP1 B p ∧
        OnDP1 g h p ∧ OffAccumulatingDP1 g h p ∧ IsPrimitiveDP1 p) →
      (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  let ιX0_Z : Polynomial ℤ →+* MvPolynomial (Fin 2) ℤ :=
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℤ)).toRingHom
  let F_aff_int : MvPolynomial (Fin 2) ℤ :=
    (X 1) ^ 3 + ιX0_Z (dehomogBinary g) * X 1 + ιX0_Z (dehomogBinary h)
  let F_aff : Curve := MvPolynomial.map (Int.castRingHom ℚ) F_aff_int
  let ιX0 : Polynomial ℚ →+* Curve := (Polynomial.aeval (X 0 : Curve)).toRingHom
  have hF_aff_eq : F_aff =
      (X 1 : Curve) ^ 3 +
        ιX0 (dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) g)) * X 1 +
        ιX0 (dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) h)) := by
    dsimp [F_aff, F_aff_int]
    rw [← dehomogBinary_map, ← dehomogBinary_map]
    have hmap_ι (Q : Polynomial ℤ) :
        MvPolynomial.map (Int.castRingHom ℚ) (ιX0_Z Q) = ιX0 (Q.map (Int.castRingHom ℚ)) := by
      dsimp [ιX0_Z, ιX0]
      induction Q using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial n c =>
        simp [Polynomial.aeval_monomial]
    simp [map_add, map_mul, map_pow, hmap_ι]
  have hι_supp (Q : Polynomial ℚ) {n : ℕ} (hQ : Q.natDegree ≤ n) :
      ∀ m ∈ (ιX0 Q).support, m 0 ≤ n ∧ m 1 = 0 := by
    intro m hm
    dsimp [ιX0] at hm
    rw [Q.as_sum_range] at hm
    rw [map_sum] at hm
    obtain ⟨k, hk_r, hm_k⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_eq_C_mul, X_pow_eq_monomial, C_mul_monomial] at hm_k
    have hck : Q.coeff k ≠ 0 := fun h0 => by simp [h0] at hm_k
    have hmk_eq : m = Finsupp.single 0 k := Finset.mem_singleton.mp <| support_monomial_subset hm_k
    rw [hmk_eq]
    have hs0 : (Finsupp.single (0 : Fin 2) k) 0 = k := Finsupp.single_eq_same
    have hs1 : (Finsupp.single (0 : Fin 2) k) 1 = 0 :=
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)
    rw [hs0, hs1]
    exact ⟨(Polynomial.le_natDegree_of_ne_zero hck).trans hQ, rfl⟩
  have hg_supp := hι_supp _ (dehomogBinary_natDegree_le (hg.map (Int.castRingHom ℚ)))
  have hh_supp := hι_supp _ (dehomogBinary_natDegree_le (hh.map (Int.castRingHom ℚ)))
  have hm03_coeff : AddMonoidAlgebra.coeff F_aff (Finsupp.single 1 3) = 1 := by
    rw [hF_aff_eq, mv_coeff_add, mv_coeff_add]
    have hc1 : AddMonoidAlgebra.coeff ((X 1 : Curve) ^ 3) (Finsupp.single 1 3) = 1 := by
      rw [X_pow_eq_monomial, coeff_monomial]; simp
    have hc2 : AddMonoidAlgebra.coeff
        (ιX0 (dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) g)) * X 1)
        (Finsupp.single 1 3) = 0 := by
      by_contra hne
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
        (MvPolynomial.support_mul _ _ (mem_support_iff.mpr hne))
      have ha1 := (hg_supp a ha).2
      rw [X] at hb
      have hb_eq : b = Finsupp.single 1 1 := Finset.mem_singleton.mp <| support_monomial_subset hb
      have h1 := Finsupp.ext_iff.mp hab 1
      simp only [Finsupp.coe_add, Pi.add_apply, ha1, hb_eq, Finsupp.single_eq_same] at h1
      omega
    have hc3 : AddMonoidAlgebra.coeff
        (ιX0 (dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) h)))
        (Finsupp.single 1 3) = 0 := by
      by_contra hne
      have h0 := (hh_supp _ (mem_support_iff.mpr hne)).2
      have : (Finsupp.single (1 : Fin 2) 3) 1 = 3 := Finsupp.single_eq_same
      omega
    rw [hc1, hc2, hc3, add_zero, add_zero]
  have hF_ne : F_aff ≠ 0 := fun h0 => by
    rw [h0, mv_coeff_zero] at hm03_coeff
    exact one_ne_zero hm03_coeff.symm
  have hF_wdeg_supp : ∀ m ∈ F_aff.support, m 0 + 2 * m 1 ≤ 6 ∧ (m 0 + 2 * m 1 = 6 → m 1 ≤ 3) := by
    intro m hm
    rw [hF_aff_eq] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm12 | hm3
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hm12) with hm1 | hm2
      · rw [X_pow_eq_monomial] at hm1
        have hm_eq : m = Finsupp.single 1 3 := Finset.mem_singleton.mp <| support_monomial_subset hm1
        rw [hm_eq]; simp
      · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm2)
        obtain ⟨ha0, ha1⟩ := hg_supp a ha
        rw [X] at hb
        have hb_eq : b = Finsupp.single 1 1 := Finset.mem_singleton.mp <| support_monomial_subset hb
        rw [hb_eq]
        have hs0 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 := by simp
        have hs1 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = 1 := by simp
        simp only [Finsupp.coe_add, Pi.add_apply, ha1, hs0, hs1]; omega
    · obtain ⟨ha0, ha1⟩ := hh_supp m hm3
      omega
  have hm03_mem : Finsupp.single (1 : Fin 2) 3 ∈ F_aff.support :=
    mem_support_iff.mpr (hm03_coeff ▸ one_ne_zero)
  have hv13 : (Finsupp.single (1 : Fin 2) 3) 0 + 2 * (Finsupp.single (1 : Fin 2) 3) 1 = 6 := by
    simp
  have hF_wdeg6 : wdeg12 F_aff = 6 := by
    apply le_antisymm
    · exact Finset.sup_le fun m hm => (hF_wdeg_supp m hm).1
    · have h1 : (Finsupp.single (1 : Fin 2) 3) 0 + 2 * (Finsupp.single (1 : Fin 2) 3) 1 ≤ wdeg12 F_aff :=
        Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hm03_mem
      omega
  have hF_lead : lead12 F_aff hF_ne = Finsupp.single 1 3 :=
    (lead12_eq_of_wdeg_of_ge hF_ne hm03_mem
      (by rw [hF_wdeg6, hv13])
      (by
        have hle := (hF_wdeg_supp _ (lead12_mem hF_ne)).2 (by rw [lead12_wdeg hF_ne, hF_wdeg6])
        have hs3 : (Finsupp.single (1 : Fin 2) 3) 1 = 3 := Finsupp.single_eq_same
        omega)).symm
  -- Factor `F_aff` into irreducible factors in the UFD `Curve`.
  -- Every prime divisor `q ∣ F_aff` either contains `0` points of `s` (when `wdeg12 q = 2`)
  -- or has `wdeg12 q ≥ 4`!
  obtain ⟨r_sc, hk_sc, he_sc⟩ := choose_sieve_scale (pad := 9) (by decide) hε
  let l_sc := budget (r_sc + 1) + r_sc + 9
  let K_sc := r_sc * l_sc
  change 0 < K_sc at hk_sc
  change (↑(stock l_sc (r_sc + 1)) : ℝ) ≤ (1 + ε) * ↑K_sc at he_sc
  let P_br (B : ℕ) (s : Finset DP1Point) : Prop :=
    ∀ p ∈ s, 0 < p 1 ∧ p 3 = 0 ∧ WeightedSmallDP1 B p ∧
      OnDP1 g h p ∧ OffAccumulatingDP1 g h p ∧ IsPrimitiveDP1 p
  -- Extract a finite set of prime factors covering the zero locus of `F_aff`.
  have hex_fac : ∀ P : Curve, P ≠ 0 →
      ∃ fac : Finset Curve, (∀ q ∈ fac, Prime q ∧ q ∣ P) ∧
        ∀ z : Plane, eval z P = 0 → ∃ q ∈ fac, eval z q = 0 := by
    intro P
    induction P using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact (h rfl).elim
    | h₂ P hu =>
      intro _
      exact ⟨∅, by simp, fun z hz => ((hu.map (eval z)).ne_zero hz).elim⟩
    | h₃ a q ha hpr ih =>
      intro _
      obtain ⟨fac_a, hfa, hza⟩ := ih ha
      refine ⟨insert q fac_a, fun r hr => ?_, fun z hz => ?_⟩
      · rcases mem_insert.mp hr with hrq | hra
        · rw [hrq]; exact ⟨hpr, dvd_mul_right q a⟩
        · exact ⟨(hfa r hra).1, (hfa r hra).2.trans (dvd_mul_left a q)⟩
      · rw [map_mul, mul_eq_zero] at hz
        rcases hz with hzq0 | hza0
        · exact ⟨q, mem_insert_self q fac_a, hzq0⟩
        · obtain ⟨r, hr, hrz⟩ := hza z hza0
          exact ⟨r, mem_insert_of_mem hr, hrz⟩
  obtain ⟨nf, hnf_prime, hnf_cov⟩ := hex_fac F_aff hF_ne
  let nf4 := nf.filter fun q => 4 ≤ wdeg12 q
  -- Clear rational denominators of each `q ∈ nf4` once (fixed independent of `X`).
  have hclear_int (q : Curve) :
      ∃ Q_int : MvPolynomial (Fin 2) ℤ, ∃ c : ℚ, c ≠ 0 ∧
        MvPolynomial.map (Int.castRingHom ℚ) Q_int = C c * q := by
    let D : ℕ := ∏ m ∈ q.support, (coeff m q).den
    have hD_pos : 0 < D := prod_pos fun m _ => (coeff m q).pos
    let Q_int : MvPolynomial (Fin 2) ℤ :=
      ∑ m ∈ q.support, monomial m (((D / (coeff m q).den : ℕ) : ℤ) * (coeff m q).num)
    refine ⟨Q_int, (D : ℚ), by positivity, ?_⟩
    dsimp only [Q_int]
    rw [show C (D : ℚ) * q = C (D : ℚ) * (∑ m ∈ q.support, monomial m (coeff m q)) by
      rw [← q.as_sum]]
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hdvd : (coeff m q).den ∣ D := dvd_prod_of_mem _ hm
    obtain ⟨k, hk⟩ := hdvd
    have hdiv : D / (coeff m q).den = k := by rw [hk, Nat.mul_div_cancel_left k (coeff m q).pos]
    rw [map_monomial, C_mul_monomial, hdiv, hk]
    congr 1
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    calc (k : ℚ) * ((coeff m q).num : ℚ)
        = (k : ℚ) * (coeff m q * ((coeff m q).den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = ((coeff m q).den : ℚ) * (k : ℚ) * coeff m q := by ring
  choose Q_of c_of hc_ne hQ_eq using hclear_int
  let maxCoeff : ℕ := nf4.sup fun q => (Q_of q).support.sup fun m => (coeff m (Q_of q)).natAbs
  let d_max : ℕ := max 6 (nf4.sup fun q => (Q_of q).totalDegree)
  have hf_asymp : ∀ᶠ X_sz : ℕ in atTop, ∀ s : Finset DP1Point,
      P_br (X_sz ^ K_sc) s → #s < 1 * X_sz ^ stock l_sc (r_sc + 1) := by
    filter_upwards [eventually_ge_atTop 2,
      eventually_ge_atTop (maxCoeff + 1),
      eventually_ge_atTop (nf4.card + 2),
      curve_wdeg_ge_four_bound K_sc d_max 1]
        with X_sz hX hX_coeff hX_nf hw4_bound s hs_br
    let s_pt : Finset Point := s.image toSievePoint
    have hinj_pt : Set.InjOn toSievePoint (s : Set DP1Point) :=
      toSievePoint_injOn_pos_v.mono fun p hp => (hs_br p hp).1
    have hcard_eq : #s_pt = #s := card_image_of_injOn hinj_pt
    have hinj_proj : Set.InjOn proj (s_pt : Set Point) := by
      intro pt₁ h₁ pt₂ h₂ hpr_eq
      obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp h₁
      obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp h₂
      obtain ⟨h0, h1, h2⟩ := primitive_pos_v_eq_base_of_proj_eq
        (hs_br p₁ hp₁).1 (hs_br p₂ hp₂).1 (hs_br p₁ hp₁).2.2.2.2.2 (hs_br p₂ hp₂).2.2.2.2.2 hpr_eq
      have h3 : p₁ 3 = p₂ 3 := (hs_br p₁ hp₁).2.1.trans (hs_br p₂ hp₂).2.1.symm
      congr 1; ext i; fin_cases i <;> assumption
    have hs_base : ∀ pt ∈ s_pt, BaseChartDP1 (X_sz ^ K_sc) pt := by
      intro pt hpt
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hpt
      exact ⟨p, rfl, (hs_br p hp).1, (hs_br p hp).2.2.1⟩
    have hιX0_eval (Q : Polynomial ℚ) (z : Plane) : eval z (ιX0 Q) = Q.eval (z 0) := by
      dsimp [ιX0]
      induction Q using Polynomial.induction_on' with
      | add a b ha hb => simp [ha, hb]
      | monomial k c => simp
    -- Every `pt ∈ s_pt` lies in `locus proj s_pt (Q_of q)` for some `q ∈ nf4`.
    have hcov_nf4 : s_pt ⊆ nf4.biUnion (fun q =>
        locus proj s_pt (MvPolynomial.map (Int.castRingHom ℚ) (Q_of q))) := by
      intro pt hpt
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hpt
      obtain ⟨hv_pos, hy0, _, hon, hoff, _⟩ := hs_br p hp
      have hvQ : (p 1 : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
      have hev_F : eval (proj (toSievePoint p)) F_aff = 0 := by
        have hsurf := (onDP1_iff g h p).mp hon
        rw [hy0, zero_pow (by decide)] at hsurf
        have hsurfQ : (0 : ℚ) =
            (p 2 : ℚ) ^ 3 + (eval ![p 0, p 1] g : ℚ) * (p 2 : ℚ) + (eval ![p 0, p 1] h : ℚ) := by
          exact_mod_cast hsurf
        have hbin_ev (P : BinaryForm) (n : ℕ) (hP : P.IsHomogeneous n) :
            eval (proj (toSievePoint p)) (ιX0 (dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) P))) =
              (eval ![p 0, p 1] P : ℚ) / ((p 1 : ℚ) ^ n) := by
          rw [hιX0_eval, dehomogBinary_eval, proj_toSievePoint hv_pos.ne']
          simp only [Matrix.cons_val_zero]
          have hvec : ![(p 0 : ℚ) / (p 1 : ℚ), (1 : ℚ)] =
              fun i : Fin 2 => (p 1 : ℚ)⁻¹ * (![(p 0 : ℚ), (p 1 : ℚ)] i) := by
            ext i; fin_cases i
            · simp [div_eq_inv_mul]
            · simp [inv_mul_cancel₀ hvQ]
          have hcast : (eval ![p 0, p 1] P : ℚ) =
              eval ![(p 0 : ℚ), (p 1 : ℚ)] (MvPolynomial.map (Int.castRingHom ℚ) P) := by
            have hfn : (Int.castRingHom ℚ ∘ ![p 0, p 1]) = ![(p 0 : ℚ), (p 1 : ℚ)] := by
              ext i; fin_cases i <;> rfl
            rw [← hfn]; exact map_eval (Int.castRingHom ℚ) ![p 0, p 1] P
          rw [hvec, scale_eval (hP.map _), hcast, div_eq_inv_mul, inv_pow]
        rw [hF_aff_eq, map_add, map_add, map_mul, map_pow, eval_X,
          hbin_ev g 4 hg, hbin_ev h 6 hh, proj_toSievePoint hv_pos.ne']
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hvQ]
        linear_combination -hsurfQ
      obtain ⟨q, hq_nf, hq_ev⟩ := hnf_cov (proj (toSievePoint p)) hev_F
      obtain ⟨hq_pr, ⟨q_rem, hq_dvd⟩⟩ := hnf_prime q hq_nf
      have hq_rem_ne : q_rem ≠ 0 := fun h0 => hF_ne (by rw [hq_dvd, h0, mul_zero])
      have hlead_sum : lead12 F_aff hF_ne = lead12 q hq_pr.ne_zero + lead12 q_rem hq_rem_ne := by
        conv_lhs => simp only [hq_dvd]
        exact (lead12_mul hq_pr.ne_zero hq_rem_ne).2
      rw [hF_lead] at hlead_sum
      have hq_l0 : (lead12 q hq_pr.ne_zero) 0 = 0 := by
        have h0 := Finsupp.ext_iff.mp hlead_sum 0
        have hs0 : (Finsupp.single (1 : Fin 2) (3 : ℕ)) 0 = 0 := by simp
        simp only [Finsupp.coe_add, Pi.add_apply, hs0] at h0
        omega
      have hq_wdeg : wdeg12 q = 2 * (lead12 q hq_pr.ne_zero) 1 := by
        have hw := lead12_wdeg hq_pr.ne_zero
        omega
      have hq_w4 : 4 ≤ wdeg12 q := by
        by_contra! hw_lt4
        rcases (by omega : (lead12 q hq_pr.ne_zero) 1 = 0 ∨ (lead12 q hq_pr.ne_zero) 1 = 1) with hj0 | hj1
        · have hw0 : wdeg12 q = 0 := by omega
          have hdeg0 : q.totalDegree = 0 := by
            apply Nat.eq_zero_of_le_zero
            unfold totalDegree
            refine Finset.sup_le fun m hm => ?_
            have := (Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hm).trans hw0.le
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
            omega
          have := pos_degree hq_pr
          omega
        · have hw2 : wdeg12 q = 2 := by omega
          have hlead_01 : lead12 q hq_pr.ne_zero = Finsupp.single 1 1 := by
            ext j; fin_cases j <;> simp [hq_l0, hj1]
          let c₁ : ℚ := coeff (Finsupp.single 1 1) q
          have hc₁_ne : c₁ ≠ 0 :=
            mem_support_iff.mp (hlead_01 ▸ lead12_mem hq_pr.ne_zero)
          let Q_q : Polynomial ℚ :=
            Polynomial.C (-coeff 0 q) +
              Polynomial.C (-coeff (Finsupp.single 0 1) q) * Polynomial.X +
              Polynomial.C (-coeff (Finsupp.single 0 2) q) * Polynomial.X ^ 2
          have hq_decomp : q = C c₁ * X 1 - ιX0 Q_q := by
            ext m
            have hrhs_m : AddMonoidAlgebra.coeff (C c₁ * (X 1 : Curve) - ιX0 Q_q) m =
                (if m 0 = 0 ∧ m 1 = 1 then c₁ else 0) -
                ((if m 0 = 0 ∧ m 1 = 0 then -coeff 0 q else 0) +
                 (if m 0 = 1 ∧ m 1 = 0 then -coeff (Finsupp.single 0 1) q else 0) +
                 (if m 0 = 2 ∧ m 1 = 0 then -coeff (Finsupp.single 0 2) q else 0)) := by
              have hpr2 (s : Power) :
                  s.prod (fun i k => (X i : Curve) ^ k) = (X 0) ^ (s 0) * (X 1) ^ (s 1) := by
                rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
              rw [show C c₁ * (X 1 : Curve) - ιX0 Q_q =
                  monomial (Finsupp.single 1 1) c₁ -
                  (monomial (Finsupp.single 0 0) (-coeff 0 q) +
                   monomial (Finsupp.single 0 1) (-coeff (Finsupp.single 0 1) q) +
                   monomial (Finsupp.single 0 2) (-coeff (Finsupp.single 0 2) q)) by
                dsimp only [Q_q, ιX0, RingHom.coe_coe]
                simp only [monomial_eq, hpr2]; simp]
              simp only [mv_coeff_sub, mv_coeff_add, coeff_monomial]
              have hiff0 (a : ℕ) : (Finsupp.single (0 : Fin 2) a = m) ↔ (m 0 = a ∧ m 1 = 0) := by
                constructor
                · intro he; rw [← he]; simp
                · rintro ⟨h0, h1⟩; ext j; fin_cases j <;> simp [h0, h1]
              have hiff1 : (Finsupp.single (1 : Fin 2) 1 = m) ↔ (m 0 = 0 ∧ m 1 = 1) := by
                constructor
                · intro he; rw [← he]; simp
                · rintro ⟨h0, h1⟩; ext j; fin_cases j <;> simp [h0, h1]
              simp only [hiff0 0, hiff0 1, hiff0 2, hiff1]
            rw [hrhs_m]
            by_cases hmw : m 0 + 2 * m 1 ≤ 2
            · rcases (by omega : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨
                  (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1)) with
                ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
              · have hm_eq : m = 0 := by ext j; fin_cases j <;> simp [h0, h1]
                subst hm_eq; simp
              · have hm_eq : m = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp [h0, h1]
                subst hm_eq; simp
              · have hm_eq : m = Finsupp.single 0 2 := by ext j; fin_cases j <;> simp [h0, h1]
                subst hm_eq; simp
              · have hm_eq : m = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp [h0, h1]
                subst hm_eq; simp [c₁]
            · have hm_not : m ∉ q.support := fun hm =>
                hmw ((Finset.le_sup (f := fun k : Power => k 0 + 2 * k 1) hm).trans hw2.le)
              rw [notMem_support_iff.mp hm_not]
              have h1 : ¬(m 0 = 0 ∧ m 1 = 1) := by omega
              have h2 : ¬(m 0 = 0 ∧ m 1 = 0) := by omega
              have h3 : ¬(m 0 = 1 ∧ m 1 = 0) := by omega
              have h4 : ¬(m 0 = 2 ∧ m 1 = 0) := by omega
              simp [h1, h2, h3, h4]
          let A_uni : Polynomial ℚ := Polynomial.C c₁⁻¹ * Q_q
          have hQq_deg : Q_q.natDegree ≤ 2 := by
            dsimp [Q_q]
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
              exact Polynomial.natDegree_mul_le.trans (by simp)
            · exact Polynomial.natDegree_mul_le.trans (by simp)
          have hA_deg2 : A_uni.natDegree ≤ 2 :=
            Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, zero_add]; exact hQq_deg)
          let evA : Curve →+* Polynomial ℚ := eval₂Hom Polynomial.C ![Polynomial.X, A_uni]
          have hevA_ι (Q : Polynomial ℚ) : evA (ιX0 Q) = Q := by
            dsimp [evA, ιX0]
            induction Q using Polynomial.induction_on' with
            | add a b ha hb => simp [ha, hb]
            | monomial k c =>
              simp [Polynomial.aeval_monomial, Polynomial.C_mul_X_pow_eq_monomial]
          have hevA_q : evA q = 0 := by
            rw [hq_decomp, map_sub, map_mul, hevA_ι]
            dsimp only [evA, A_uni]
            rw [eval₂Hom_C, eval₂Hom_X']
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc₁_ne, Polynomial.C_1,
              one_mul, sub_self]
          have hevA_F : evA F_aff = 0 := by
            rw [hq_dvd, map_mul, hevA_q, zero_mul]
          have hA_cubic : (0 : Polynomial ℚ) ^ 2 =
              A_uni ^ 3 + dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) g) * A_uni +
                dehomogBinary (MvPolynomial.map (Int.castRingHom ℚ) h) := by
            rw [zero_pow (by decide)]
            symm
            have h1 := hevA_F
            rw [hF_aff_eq, map_add, map_add, map_mul, map_pow, hevA_ι, hevA_ι] at h1
            dsimp only [evA] at h1
            simpa using h1
          let A₂ := homogUni 2 A_uni
          let B₃ : MvPolynomial (Fin 2) ℚ := 0
          have hAB_hom : B₃ ^ 2 =
              A₂ ^ 3 + MvPolynomial.map (Int.castRingHom ℚ) g * A₂ +
                MvPolynomial.map (Int.castRingHom ℚ) h := by
            apply sub_eq_zero.mp
            apply eq_zero_of_isHomogeneous_of_dehomogBinary_eq_zero (n := 6)
            · rw [show B₃ ^ 2 = (0 : MvPolynomial (Fin 2) ℚ) by simp [B₃]]
              refine IsHomogeneous.sub (isHomogeneous_zero (Fin 2) ℚ 6) ?_
              refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) (hh.map _)
              · exact (homogUni_isHomogeneous 2 A_uni).pow 3
              · exact (hg.map _).mul (homogUni_isHomogeneous 2 A_uni)
            · simp only [B₃, map_sub, map_add, map_mul, map_pow, map_zero,
                zero_pow (by decide : 2 ≠ 0)]
              rw [dehomogBinary_homogUni hA_deg2, ← hA_cubic, zero_pow (by decide : 2 ≠ 0), sub_self]
          have hx_A₂ : (p 2 : ℚ) = eval ![(p 0 : ℚ), (p 1 : ℚ)] A₂ := by
            have h1 := hq_ev
            rw [hq_decomp, map_sub, map_mul, eval_C, eval_X, hιX0_eval,
              proj_toSievePoint hv_pos.ne'] at h1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
            have hb_eq : (p 2 : ℚ) / ((p 1 : ℚ) ^ 2) = A_uni.eval ((p 0 : ℚ) / (p 1 : ℚ)) := by
              dsimp [A_uni]; rw [Polynomial.eval_mul, Polynomial.eval_C]
              field_simp [hc₁_ne, hvQ] at h1 ⊢; linarith
            rw [show A₂ = homogUni 2 A_uni from rfl, eval_homogUni hA_deg2 hvQ, ← hb_eq]
            field_simp [hvQ]
          exact hoff.1 ⟨A₂, 0, homogUni_isHomogeneous 2 A_uni, isHomogeneous_zero (Fin 2) ℚ 3,
            hAB_hom, hx_A₂, by simp [hy0]⟩
      refine mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hq_nf, hq_w4⟩, ?_⟩
      refine mem_filter.mpr ⟨mem_image_of_mem _ hp, ?_⟩
      rw [hQ_eq q, map_mul, eval_C, hq_ev, mul_zero]
    -- Bound each `q ∈ nf4` via `hw4_bound`!
    have hq_bound (q : Curve) (hq4 : q ∈ nf4) :
        #(locus proj s_pt (MvPolynomial.map (Int.castRingHom ℚ) (Q_of q))) ≤ X_sz ^ (K_sc + 4) := by
      obtain ⟨hq_nf, hq_w4⟩ := mem_filter.mp hq4
      have hq_pr : Prime q := (hnf_prime q hq_nf).1
      let u_c : Curveˣ := Units.map C.toMonoidHom (Units.mk0 (c_of q) (hc_ne q))
      have hassoc : Associated q (MvPolynomial.map (Int.castRingHom ℚ) (Q_of q)) :=
        ⟨u_c, by change q * C (c_of q) = _; rw [mul_comm, ← hQ_eq q]⟩
      have hQ_pr : Prime (MvPolynomial.map (Int.castRingHom ℚ) (Q_of q)) := hassoc.prime hq_pr
      have hQ_deg : (Q_of q).totalDegree ≤ d_max :=
        (Finset.le_sup (f := fun r => (Q_of r).totalDegree) hq4).trans (le_max_right _ _)
      have hQ_w4 : 4 ≤ wdeg12 (Q_of q) := by
        rw [← wdeg12_map_int_rat, hQ_eq q]
        have hsupp_eq : (C (c_of q) * q).support = q.support := by
          ext m; simp [coeff_C_mul, hc_ne q]
        simpa [wdeg12, hsupp_eq] using hq_w4
      have hQ_coeff (m : Power) : (coeff m (Q_of q)).natAbs ≤ X_sz ^ 1 := by
        rw [pow_one]
        by_cases hm : m ∈ (Q_of q).support
        · have h1 : (coeff m (Q_of q)).natAbs ≤ maxCoeff :=
            (Finset.le_sup (f := fun k : Power => (coeff k (Q_of q)).natAbs) hm).trans
              (Finset.le_sup (f := fun r : Curve =>
                (Q_of r).support.sup fun k => (coeff k (Q_of r)).natAbs) hq4)
          exact h1.trans (Nat.le_of_succ_le hX_coeff)
        · dsimp only [MvPolynomial.coeff]; rw [notMem_support_iff.mp hm]; simp
      exact hw4_bound s_pt hs_base hinj_proj (Q_of q) hQ_pr hQ_deg hQ_w4 hQ_coeff
    rw [one_mul, ← hcard_eq]
    have hstock_spare : K_sc + 5 ≤ stock l_sc (r_sc + 1) := by
      dsimp [stock, K_sc, l_sc]; nlinarith
    calc #s_pt ≤ #(nf4.biUnion fun q =>
            locus proj s_pt (MvPolynomial.map (Int.castRingHom ℚ) (Q_of q))) :=
            card_le_card hcov_nf4
      _ ≤ nf4.card * X_sz ^ (K_sc + 4) := card_biUnion_le_card_mul _ _ _ hq_bound
      _ < X_sz * X_sz ^ (K_sc + 4) :=
            Nat.mul_lt_mul_of_pos_right (by omega : nf4.card < X_sz) (by positivity)
      _ = X_sz ^ (K_sc + 5) := (pow_succ' X_sz (K_sc + 4)).symm
      _ ≤ X_sz ^ stock l_sc (r_sc + 1) := Nat.pow_le_pow_right (by omega) hstock_spare
  obtain ⟨C, hC, hb⟩ := dyadic_chart_bound (by decide : 0 < 1) P_br
    (fun {B₁ B₂} hle {s} hs p hp =>
      let ⟨hv, hy0, hsm, hon, hoff, hprim⟩ := hs p hp
      ⟨hv, hy0, ⟨hsm.1.trans hle, hsm.2.1.trans hle, hsm.2.2.trans (Nat.pow_le_pow_left hle 2)⟩,
        hon, hoff, hprim⟩)
    hf_asymp hk_sc he_sc
  exact ⟨C, hC, hb⟩

end TruthMines.DelPezzoDegreeOne

end
