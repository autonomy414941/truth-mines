-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.MomentBasis
import Mathlib.Tactic

/-! The complementary Dynkin separator moment and its exact quotient degree. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial

/-- A nonseparator root power gives a zero character value. -/
theorem dynkinTwoEmbed_power_zero (a b₀ : ℕ) (ζ : Fin (b₀ - 1) → ℤ)
    (t : ℕ) (ht₀ : 0 < t) (htN : t < a * b₀) (ht : ¬ a ∣ t) :
    dynkinTwoEmbed a b₀ ζ (exponentIndex (a * b₀) t ht₀ htN) = 0 := by
  have hi : (exponentIndex (a * b₀) t ht₀ htN).1 + 1 = a * b₀ - t := by
    simp only [exponentIndex]
    omega
  have hmod : ((a * b₀ - t) % a) ≠ 0 := by
    intro hz
    have hd : a ∣ a * b₀ - t := Nat.dvd_of_mod_eq_zero hz
    have hdN : a ∣ a * b₀ := Nat.dvd_mul_right a b₀
    apply ht
    rw [← Nat.sub_sub_self htN.le]
    exact Nat.dvd_sub hdN hd
  simp [dynkinTwoEmbed, hi, hmod]

/-- On a separator the embedding is the specified coordinate. -/
theorem dynkinTwoEmbed_power_separator (a b₀ : ℕ) (ha : 0 < a)
    (ζ : Fin (b₀ - 1) → ℤ) (s : Fin (b₀ - 1))
    (ht₀ : 0 < a * b₀ - (s.1 + 1) * a)
    (htN : a * b₀ - (s.1 + 1) * a < a * b₀) :
    dynkinTwoEmbed a b₀ ζ (exponentIndex (a * b₀)
      (a * b₀ - (s.1 + 1) * a) ht₀ htN) = ζ s := by
  have hle : (s.1 + 1) * a ≤ a * b₀ := by
    rw [Nat.mul_comm (s.1 + 1)]
    exact Nat.mul_le_mul_left a (by have := s.isLt; omega)
  have hi : (exponentIndex (a * b₀) (a * b₀ - (s.1 + 1) * a) ht₀ htN).1 + 1 =
      (s.1 + 1) * a := by
    simp only [exponentIndex]
    omega
  simp [dynkinTwoEmbed, hi, Nat.mul_div_cancel _ ha, s.isLt]

/-- A shifted noncentral entry of the diagonal-moment array cannot be a separator. -/
private theorem not_dvd_shifted_separator {a t : ℕ} (ht₀ : a ≤ t) (ht : a ∣ t)
    {i j : Fin a} (hij : i ≠ j) : ¬ a ∣ t - (i.1 + 1) + j.1 + 1 := by
  intro h
  have hi := i.isLt
  have hj := j.isLt
  have hd : (a : ℤ) ∣ ((j.1 : ℤ) - i.1) := by
    have hdiff := Int.dvd_sub (Int.natCast_dvd_natCast.mpr h)
      (Int.natCast_dvd_natCast.mpr ht)
    convert hdiff using 1; push_cast; omega
  have hlt : (((j.1 : ℤ) - i.1)).natAbs < (a : ℤ).natAbs := by
    simp only [Int.natAbs_natCast]
    omega
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
  exact hij (Fin.ext (by omega))

/-- A nonzero complementary-character fiber of index dividing q^a is necessarily
the full degree-a algebra over F_q. The conclusion follows from the actual diagonal
array of root powers and does not assume Nakayama or divide a functional off its domain. -/
theorem dynkinFiber_full_degree (a b₀ q d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b₀)
    (hq : q.Prime) (hd : d ∣ q ^ a)
    (ζ : Fin (b₀ - 1) → ℤ) (hz : ∃ s, ¬ (q : ℤ) ∣ ζ s)
    (c : ℤ) (J : Ideal ℤ[X]) (hJ : Nat.card (ℤ[X] ⧸ J) = d)
    (h : haveI : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
      (∑ β : Fin (a * b₀ - 1) → ZMod (q ^ a),
        if steinbergCharPoly (a * b₀) (zmodLiftVec (a * b₀) (q ^ a) β) c ∈ J
        then ZMod.stdAddChar
          (-frequencyPairing (dynkinTwoEmbed a b₀ (fun s => ((q : ℤ) ^ (a - 1)) * ζ s)) β)
        else 0) ≠ 0) :
    d = q ^ a ∧ (q : ℤ[X] ⧸ J) = 0 ∧
      Function.Surjective
        (digitCombination (fun i : Fin a => (Ideal.Quotient.mk J X) ^ (i.1 + 1)) q) := by
  classical
  have : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let N := a * b₀
  let A := ℤ[X] ⧸ J
  let x := Ideal.Quotient.mk J X
  let ξ := dynkinTwoEmbed a b₀ (fun s => ((q : ℤ) ^ (a - 1)) * ζ s)
  have hM : ((q ^ a : ℕ) : A) = 0 := by
    obtain ⟨k, hk⟩ := hd
    have hd0 : d • (1 : A) = 0 := by rw [← hJ]; exact card_nsmul_eq_zero'
    rw [hk, Nat.cast_mul, ← nsmul_one, hd0, zero_mul]
  let f := quotientCoeffMap N (q ^ a) J hM
  let g := frequencyPairing (M := q ^ a) ξ
  have hker : f.ker ≤ g.ker := ker_le_of_nonzero_idealFiber N _ c ξ J hM h
  obtain ⟨s, hs⟩ := hz
  let t₀ := N - (s.1 + 1) * a
  have hsN : (s.1 + 1) * a + a ≤ N := by
    rw [← Nat.add_one_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left a (by have := s.isLt; omega)
  have hsa : 0 < (s.1 + 1) * a := Nat.mul_pos (by omega) (by omega)
  have ht₀a : a ≤ t₀ := by dsimp [t₀]; omega
  have ht₀N : t₀ + a ≤ N := by
    dsimp [t₀]
    have hs0 : a ≤ (s.1 + 1) * a := by
      simp [Nat.add_mul]
    omega
  have ht₀ : 0 < t₀ := by omega
  have htN : t₀ < N := by omega
  have htdiv : a ∣ t₀ := by
    exact Nat.dvd_sub (Nat.dvd_mul_right a b₀) (Nat.dvd_mul_left a (s.1 + 1))
  let m := g (powerColumn N (q ^ a) t₀ ht₀ htN)
  have hm : addOrderOf m = q := by
    change addOrderOf (frequencyPairing (M := q ^ a) ξ
      (signedColumn N (q ^ a) (exponentIndex N t₀ ht₀ htN))) = _
    rw [order_frequencyPairing_signedColumn]
    rw [show ξ (exponentIndex N t₀ ht₀ htN) = ((q : ℤ) ^ (a - 1)) * ζ s from
      dynkinTwoEmbed_power_separator a b₀ (by omega) _ s ht₀ htN]
    simpa [show a - (a - 1) = 1 by omega] using
      addOrderOf_primePow_scaled q a (a - 1) hq (by omega) (ζ s) hs
  let shift : Fin a → ℕ := fun i => t₀ - (i.1 + 1)
  have hshift (i j : Fin a) : shift i + j.1 + 1 < N := by
    dsimp [shift]
    have := i.isLt
    have := j.isLt
    omega
  have hdiag (i j : Fin a) :
      g (powerColumn N (q ^ a) (shift i + j.1 + 1) (by omega) (hshift i j)) =
        if i = j then m else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left (by rfl)]
      have he : shift i + i.1 + 1 = t₀ := by dsimp [shift]; have := i.isLt; omega
      simp only [m, powerColumn]
      congr 2
      apply Fin.ext
      simp [exponentIndex, he]
    · rw [ite_eq_right hij]
      change frequencyPairing (M := q ^ a) ξ
        (powerColumn N (q ^ a) (shift i + j.1 + 1) _ _) = 0
      rw [frequencyPairing_powerColumn]
      have hn : ¬ a ∣ shift i + j.1 + 1 :=
        not_dvd_shifted_separator ht₀a htdiv hij
      rw [show ξ (exponentIndex N (shift i + j.1 + 1) _ _) = 0 from
        dynkinTwoEmbed_power_zero a b₀ _ _ _ _ hn]
      simp
  have hrel (z : Fin a → ℤ)
      (hz : integerCombination (fun i : Fin a => x ^ (i.1 + 1)) z = 0) :
      ∀ i, (q : ℤ) ∣ z i := by
    apply powerDigitRelation_of_moments J hM ξ hker (by
      have := Nat.mul_le_mul_left a hb
      omega : a < N) shift hshift (fun _ => m) hdiag (fun _ => hm) z hz
  have hd₀ : d ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd
    exact pow_ne_zero _ hq.ne_zero hd
  have : Finite A := (Nat.card_pos_iff.mp (hJ.symm ▸ Nat.pos_of_ne_zero hd₀)).2
  have hcardle := digitCombination_card_le (fun i : Fin a => x ^ (i.1 + 1)) hrel
  have hcard : Nat.card A = q ^ a := by
    apply le_antisymm
    · rw [hJ]
      exact Nat.le_of_dvd (pow_pos hq.pos _) hd
    · exact hcardle
  have hsurj := digitCombination_surjective (fun i : Fin a => x ^ (i.1 + 1)) hrel hcard
  have hq0 := digitCombination_annihilation (fun i : Fin a => x ^ (i.1 + 1)) hrel hsurj (1 : A)
  exact ⟨hJ.symm.trans hcard, by simpa using hq0, hsurj⟩

/-- The only monic degree-a relations contributing to the nonzero complementary
frequency at q^a are the binomials X^a-t, with t a nonzero residue. -/
theorem dynkinFiber_binomial (a b₀ q d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b₀)
    (hq : q.Prime) (hd : d ∣ q ^ a)
    (ζ : Fin (b₀ - 1) → ℤ) (hz : ∃ s, ¬ (q : ℤ) ∣ ζ s)
    (c : ℤ) (J : Ideal ℤ[X]) (hJ : Nat.card (ℤ[X] ⧸ J) = d)
    (h : haveI : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
      (∑ β : Fin (a * b₀ - 1) → ZMod (q ^ a),
        if steinbergCharPoly (a * b₀) (zmodLiftVec (a * b₀) (q ^ a) β) c ∈ J
        then ZMod.stdAddChar
          (-frequencyPairing (dynkinTwoEmbed a b₀ (fun s => ((q : ℤ) ^ (a - 1)) * ζ s)) β)
        else 0) ≠ 0) :
    d = q ^ a ∧ ∃ t : (ZMod q)ˣ, J = modMonicIdeal q (X ^ a - C (t : ZMod q)) := by
  classical
  have : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  let N := a * b₀
  let A := ℤ[X] ⧸ J
  let x := Ideal.Quotient.mk J X
  let ξ := dynkinTwoEmbed a b₀ (fun s => ((q : ℤ) ^ (a - 1)) * ζ s)
  obtain ⟨hd', hq0, hsurj⟩ := dynkinFiber_full_degree a b₀ q d ha hb hq hd ζ hz c J hJ h
  have hM : ((q ^ a : ℕ) : A) = 0 := by
    rw [Nat.cast_pow, hq0, zero_pow (by omega : a ≠ 0)]
  let f := quotientCoeffMap N (q ^ a) J hM
  let g := frequencyPairing (M := q ^ a) ξ
  have hn : a < N := by
    have := Nat.mul_le_mul_left a hb
    omega
  have hker : f.ker ≤ g.ker := ker_le_of_nonzero_idealFiber N _ c ξ J hM h
  let v : Fin a → Fin (N - 1) → ZMod (q ^ a) :=
    fun i => powerColumn N (q ^ a) (i.1 + 1) (by omega) (by have := i.isLt; omega)
  have hv (i : Fin a) : f (v i) = x ^ (i.1 + 1) :=
    quotientCoeffMap_powerColumn N _ J hM _ _ _
  have hfs : Function.Surjective f :=
    surjective_of_digitCombination_image f v (by simpa only [hv] using hsurj)
  let ell := totalFiberFunctional f g hfs hker
  have hL (t : ℕ) (ht₀ : 0 < t) (htN : t < N) :
      ell (x ^ t) =
        frequencyPairing (M := q ^ a) ξ (powerColumn N (q ^ a) t ht₀ htN) := by
    rw [← quotientCoeffMap_powerColumn N _ J hM t ht₀ htN]
    exact totalFiberFunctional_apply f g hfs hker _
  have hmoff (t : ℕ) (ht₀ : 0 < t) (htN : t < N) (ht : ¬ a ∣ t) :
      ell (x ^ t) = 0 := by
    rw [hL t ht₀ htN, frequencyPairing_powerColumn,
      show ξ (exponentIndex N t ht₀ htN) = 0 from
        dynkinTwoEmbed_power_zero a b₀ _ t ht₀ htN ht]
    simp
  have hLnonzero : ell (x ^ a) ≠ 0 := by
    intro hzero
    have haAll (i : Fin a) : ell (x ^ (i.1 + 1)) = 0 := by
      by_cases hi : i.1 + 1 = a
      · rw [hi, hzero]
      · apply hmoff _ (by omega) (by have := i.isLt; omega)
        intro hdvd
        have hpos : 0 < i.1 + 1 := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        have := i.isLt
        omega
    have ell0 (z : A) : ell z = 0 := by
      obtain ⟨w, rfl⟩ := hsurj z
      simp only [digitCombination, integerCombination_apply, map_sum, map_zsmul]
      apply Finset.sum_eq_zero
      intro i _
      change ((w i).1 : ℤ) • ell (x ^ (i.1 + 1)) = 0
      rw [haAll, smul_zero]
    obtain ⟨s, hs⟩ := hz
    let t := N - (s.1 + 1) * a
    have hsN : (s.1 + 1) * a + a ≤ N := by
      rw [← Nat.add_one_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_left a (by have := s.isLt; omega)
    have hsa : 0 < (s.1 + 1) * a := Nat.mul_pos (by omega) (by omega)
    have ht₀ : 0 < t := by dsimp [t]; omega
    have htN : t < N := by dsimp [t]; omega
    have ht := ell0 (x ^ t)
    rw [hL t ht₀ htN] at ht
    have horder : addOrderOf (frequencyPairing (M := q ^ a) ξ
        (powerColumn N (q ^ a) t ht₀ htN)) = q := by
      rw [powerColumn, order_frequencyPairing_signedColumn]
      rw [show ξ (exponentIndex N t ht₀ htN) = (q : ℤ) ^ (a - 1) * ζ s from
        dynkinTwoEmbed_power_separator a b₀ (by omega) _ s ht₀ htN]
      simpa [show a - (a - 1) = 1 by omega] using
        addOrderOf_primePow_scaled q a (a - 1) hq (by omega) (ζ s) hs
    rw [ht, addOrderOf_zero] at horder
    exact hq.ne_one horder.symm
  have horder : addOrderOf (ell (x ^ a)) = q := by
    apply addOrderOf_eq_prime_of_nsmul_eq_zero hq hLnonzero
    rw [← map_nsmul, nsmul_eq_mul, hq0, zero_mul, map_zero]
  have hx : IsUnit x := isUnit_of_positive_power_digits x hsurj
  have hsurj₀ := digitCombination_pow_surj x hx hsurj
  have hmSmall (t : ℕ) (ht₀ : 0 < t) (ht : t < 2 * a) (hne : t ≠ a) :
      ell (x ^ t) = 0 := by
    apply hmoff t ht₀ (by have := Nat.mul_le_mul_left a hb; omega)
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hk₀ : 0 < k := by
      by_contra! hn
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
      omega
    have hk2 : k < 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left a hn
      omega
    have hk1 : k = 1 := by omega
    apply hne
    simpa [hk1] using hk
  obtain ⟨t, ht⟩ := power_eq_scalar_of_sparse_moments ha hq.pos x ell hsurj₀ hmSmall horder
  have hcard : Nat.card A = q ^ a := hJ.trans hd'
  have hA : Nontrivial A := by
    by_contra! hnA
    let _ : Subsingleton A := hnA
    have hc : Nat.card A = 1 := Nat.card_unique
    have hgt : 1 < q ^ a := one_lt_pow₀ hq.one_lt (by omega : a ≠ 0)
    omega
  have ht₀ : (t.1 : ZMod q) ≠ 0 := by
    intro hz
    have htz : t.1 = 0 := by
      have hdiv := (ZMod.natCast_eq_zero_iff t.1 q).mp hz
      exact Nat.eq_zero_of_dvd_of_lt hdiv t.isLt
    have hp : x ^ a = 0 := by rw [ht, htz, Nat.cast_zero]
    exact (hx.pow a).ne_zero hp
  let T : (ZMod q)ˣ := Units.mk0 (t.1 : ZMod q) ht₀
  refine ⟨hd', T, eq_modMonicIdeal_of_relation q J hq0 (X ^ a - C (T : ZMod q))
    (monic_X_pow_sub_C _ (by omega)) ?_ ?_⟩
  · simp [T, x, ht]
  · rw [natDegree_X_pow_sub_C]
    exact hcard

/-- The normalized direction of the binomial ratio on the complementary separators. -/
def dynkinRatioProfile {F : Type*} [Field F] {n : ℕ} (z : Fin n → F) (v : Fˣ) : Prop :=
  ∀ i : Fin n, z i = (v : F) ^ (n - 1 - i.1) * z ⟨n - 1, by have := i.isLt; omega⟩

/-- A compatible nonzero separator tuple has no zero coordinates. -/
theorem dynkinRatioProfile_nonzero {F : Type*} [Field F] {n : ℕ} (z : Fin n → F) (v : Fˣ)
    (h : dynkinRatioProfile z v) (hn : ∃ i, z i ≠ 0) :
    ∀ i, z i ≠ 0 := by
  obtain ⟨j, hj⟩ := hn
  have hlast : z ⟨n - 1, by have := j.isLt; omega⟩ ≠ 0 := by
    intro he
    exact hj (by rw [h j, he, mul_zero])
  intro i
  rw [h i]
  exact mul_ne_zero (pow_ne_zero _ v.ne_zero) hlast

/-- Adjacent entries have ratio v. -/
theorem dynkinRatioProfile_adjacent {F : Type*} [Field F] {n : ℕ} (z : Fin n → F)
    (v : Fˣ) (h : dynkinRatioProfile z v) (i : ℕ) (hi : i + 1 < n) :
    z ⟨i, by omega⟩ = (v : F) * z ⟨i + 1, hi⟩ := by
  rw [h ⟨i, by omega⟩, h ⟨i+1, hi⟩]
  have hp : n - 1 - i = n - 1 - (i + 1) + 1 := by omega
  rw [hp, pow_succ']
  ring

/-- Conversely adjacent ratios give the whole geometric tuple. -/
theorem dynkinRatioProfile_of_adjacent {F : Type*} [Field F] {n : ℕ} (z : Fin n → F) (v : Fˣ)
    (h : ∀ i : ℕ, (hi : i+1 < n) →
      z ⟨i, by omega⟩ = (v : F) * z ⟨i+1, hi⟩) :
    dynkinRatioProfile z v := by
  intro i
  have hgen (k : ℕ) (hk : i.1 + k < n) :
      z i = (v : F) ^ k * z ⟨i.1 + k, hk⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : i.1 + k < n := by omega
      rw [ih hk', h (i.1 + k) (by omega), pow_succ, mul_assoc]
      have hfin : (⟨i.1+k+1, by omega⟩ : Fin n) = ⟨i.1+(k+1), hk⟩ := by
        apply Fin.ext
        change i.1+k+1=i.1+(k+1)
        omega
      rw [hfin]
  have hk : i.1 + (n - 1 - i.1) < n := by have := i.isLt; omega
  have he : (⟨i.1 + (n - 1 - i.1), hk⟩ : Fin n) = ⟨n - 1, by have := i.isLt; omega⟩ := by
    apply Fin.ext
    change i.1 + (n - 1 - i.1) = n - 1
    have := i.isLt
    omega
  simpa only [he] using hgen (n - 1 - i.1) hk

/-- A nonzero geometric profile is uniquely determined by its first two coordinates. -/
theorem dynkinRatioProfile_unique {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → F) (v w : Fˣ) (hv : dynkinRatioProfile z v) (hw : dynkinRatioProfile z w)
    (hz : ∃ i, z i ≠ 0) : v = w := by
  have h₁ := dynkinRatioProfile_adjacent z v hv 0 (by omega)
  have h₂ := dynkinRatioProfile_adjacent z w hw 0 (by omega)
  have hne := dynkinRatioProfile_nonzero z v hv hz ⟨1, by omega⟩
  apply Units.ext
  exact mul_right_cancel₀ hne (h₁.symm.trans h₂)

/-- The local adjacent cross-product relations and nonvanishing imply the full geometric
profile, with the ratio given by the first two entries. -/
theorem dynkinRatioProfile_exists {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → F) (hz : ∀ i, z i ≠ 0)
    (h : ∀ i : ℕ, (hi : i + 2 < n) →
      z ⟨i, by omega⟩ * z ⟨i+2, hi⟩ = z ⟨i+1, by omega⟩ ^ 2) :
    ∃! v : Fˣ, dynkinRatioProfile z v := by
  let r := z ⟨0, by omega⟩ / z ⟨1, by omega⟩
  have hr : r ≠ 0 := div_ne_zero (hz _) (hz _)
  let v := Units.mk0 r hr
  have hstep (i : ℕ) (hi : i + 1 < n) :
      z ⟨i, by omega⟩ = (v : F) * z ⟨i+1, hi⟩ := by
    induction i with
    | zero =>
      change z ⟨0, by omega⟩ = (z ⟨0, by omega⟩ / z ⟨1, by omega⟩) * z ⟨1, by omega⟩
      field_simp [hz ⟨1, by omega⟩]
    | succ i ih =>
      have hi' : i + 1 < n := by omega
      have hc := h i (by omega)
      have hh := ih hi'
      rw [hh] at hc
      apply mul_left_cancel₀ (hz ⟨i + 1, hi'⟩)
      symm
      calc
        z ⟨i+1, hi'⟩ * ((v : F) * z ⟨i+1+1, by omega⟩) =
            z ⟨i+1, hi'⟩ ^ 2 := by linear_combination hc
        _ = _ := by ring
  have hp := dynkinRatioProfile_of_adjacent z v hstep
  exact ⟨v, hp, fun w hw => dynkinRatioProfile_unique hn z w v hw hp ⟨⟨0, by omega⟩, hz _⟩⟩

end TruthMines.Results.ArthurStratificationInversion
