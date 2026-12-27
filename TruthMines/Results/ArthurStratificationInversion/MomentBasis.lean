-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.PontryaginHankel
import Mathlib.Tactic

/-! Diagonal moment matrices and exact cardinality of their monogenic quotient fibers. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial

/-- Integer linear combinations of a finite family. -/
def integerCombination {A : Type*} [AddCommGroup A] {n : ℕ} (v : Fin n → A) :
    (Fin n → ℤ) →+ A where
  toFun z := ∑ i, z i • v i
  map_zero' := by simp
  map_add' z w := by simp [add_zsmul, Finset.sum_add_distrib]

theorem integerCombination_apply {A : Type*} [AddCommGroup A] {n : ℕ}
    (v : Fin n → A) (z : Fin n → ℤ) :
    integerCombination v z = ∑ i, z i • v i := rfl

theorem map_integerCombination {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {n : ℕ} (f : A →+ B) (v : Fin n → A) (z : Fin n → ℤ) :
    f (integerCombination v z) = integerCombination (fun i => f (v i)) z := by
  simp [integerCombination_apply]

theorem integerCombination_single {A : Type*} [AddCommGroup A] {n : ℕ}
    (v : Fin n → A) (i : Fin n) (z : ℤ) :
    integerCombination v (Pi.single i z) = z • v i := by
  rw [integerCombination_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- A diagonal array of shifted character values forces every relation coefficient to
be divisible by the common order of the diagonal moments. -/
theorem integerRelation_dvd_of_diagonal {G A B : Type*}
    [AddCommGroup G] [CommRing A] [AddCommGroup B]
    {n o : ℕ}
    (f : G →+ A) (g : G →+ B) (hker : f.ker ≤ g.ker)
    (v : Fin n → G) (v' : Fin n → Fin n → G) (s : Fin n → A)
    (m : Fin n → B)
    (hshift : ∀ i j, f (v' i j) = s i * f (v j))
    (hdiag : ∀ i j, g (v' i j) = if i = j then m i else 0)
    (hord : ∀ i, addOrderOf (m i) = o)
    (z : Fin n → ℤ) (hz : integerCombination (fun i => f (v i)) z = 0) :
    ∀ i, (o : ℤ) ∣ z i := by
  intro i
  have hmul : f (integerCombination (v' i) z) =
      s i * integerCombination (fun j => f (v j)) z := by
    rw [map_integerCombination, integerCombination_apply, integerCombination_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hshift]
    simp [zsmul_eq_mul]
    ring
  have hf : f (integerCombination (v' i) z) = 0 := by rw [hmul, hz, mul_zero]
  have hg := AddMonoidHom.mem_ker.mp (hker (AddMonoidHom.mem_ker.mpr hf))
  rw [map_integerCombination, integerCombination_apply] at hg
  have hsum : (∑ j, z j • g (v' i j)) = z i • m i := by
    rw [Finset.sum_eq_single i]
    · simp [hdiag]
    · intro j _ hj
      simp [hdiag, Ne.symm hj]
    · simp
  rw [hsum] at hg
  rw [← hord i]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hg

/-- A representative vector of nonnegative digits, evaluated in the actual additive group. -/
def digitCombination {A : Type*} [AddCommGroup A] {n : ℕ} (v : Fin n → A) (o : ℕ)
    (z : Fin n → Fin o) : A :=
  integerCombination v (fun i => (z i).1)

/-- The diagonal-moment relation condition makes the digit combination injective. -/
theorem digitCombination_injective {A : Type*} [AddCommGroup A] {n o : ℕ}
    (v : Fin n → A)
    (hker : ∀ z : Fin n → ℤ, integerCombination v z = 0 → ∀ i, (o : ℤ) ∣ z i) :
    Function.Injective (digitCombination v o) := by
  intro x y hxy
  funext i
  have hsub : integerCombination v
      ((fun i => ((x i).1 : ℤ)) - (fun i => ((y i).1 : ℤ))) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hxy
  have hd := hker _ hsub i
  change (o : ℤ) ∣ ((x i).1 : ℤ) - (y i).1 at hd
  have hlt : (((x i).1 : ℤ) - (y i).1).natAbs < (o : ℤ).natAbs := by
    have := (x i).isLt
    have := (y i).isLt
    simp only [Int.natAbs_natCast]
    omega
  have heq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
  apply Fin.ext
  omega

theorem digitCombination_card_le {A : Type*} [AddCommGroup A] [Finite A] {n o : ℕ}
    (v : Fin n → A)
    (hker : ∀ z : Fin n → ℤ, integerCombination v z = 0 → ∀ i, (o : ℤ) ∣ z i) :
    o ^ n ≤ Nat.card A := by
  have h := Nat.card_le_card_of_injective _ (digitCombination_injective v hker)
  simpa [Nat.card_fun] using h

/-- At equality in the cardinality bound, the digit map reaches every group element. -/
theorem digitCombination_surjective {A : Type*} [AddCommGroup A] [Finite A] {n o : ℕ}
    (v : Fin n → A)
    (hker : ∀ z : Fin n → ℤ, integerCombination v z = 0 → ∀ i, (o : ℤ) ∣ z i)
    (hcard : Nat.card A = o ^ n) :
    Function.Surjective (digitCombination v o) := by
  apply ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨digitCombination_injective v hker, ?_⟩).2
  simp [hcard]

/-- In the equality case, each generator is annihilated by the common order. -/
theorem digitCombination_smul_eq_zero {A : Type*} [AddCommGroup A] {n o : ℕ}
    (v : Fin n → A)
    (hker : ∀ z : Fin n → ℤ, integerCombination v z = 0 → ∀ i, (o : ℤ) ∣ z i)
    (hsurj : Function.Surjective (digitCombination v o)) (i : Fin n) :
    o • v i = 0 := by
  obtain ⟨z, hz⟩ := hsurj (o • v i)
  let w : Fin n → ℤ := Pi.single i (o : ℤ)
  have hFw : integerCombination v w = o • v i := by
    rw [show w = Pi.single i (o : ℤ) from rfl, integerCombination_single]
    simp
  have hrel : integerCombination v (w - fun j => ((z j).1 : ℤ)) = 0 := by
    rw [map_sub, hFw, ← hz]
    exact sub_self _
  have hzero (j : Fin n) : (z j).1 = 0 := by
    have hd := hker _ hrel j
    change (o : ℤ) ∣ w j - (z j).1 at hd
    have hw : (o : ℤ) ∣ w j := by
      by_cases hij : j = i
      · subst j; simp [w]
      · simp [w, Pi.single_eq_of_ne hij]
    have hz' := Int.dvd_sub hw hd
    rw [sub_sub_cancel] at hz'
    have hzlt := (z j).isLt
    have hh : (((z j).1 : ℤ)).natAbs < (o : ℤ).natAbs := by simp
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hz' hh
    omega
  rw [← hz]
  simp [digitCombination, integerCombination_apply, hzero]

/-- Consequently the common order annihilates the entire group, not only the listed moments. -/
theorem digitCombination_annihilation {A : Type*} [AddCommGroup A] {n o : ℕ}
    (v : Fin n → A)
    (hker : ∀ z : Fin n → ℤ, integerCombination v z = 0 → ∀ i, (o : ℤ) ∣ z i)
    (hsurj : Function.Surjective (digitCombination v o)) (x : A) :
    o • x = 0 := by
  obtain ⟨z, rfl⟩ := hsurj x
  simp [digitCombination, integerCombination_apply, Finset.smul_sum,
    smul_comm o, digitCombination_smul_eq_zero v hker hsurj]

/-- Exact additive order of the prime-power-scaled frequency. -/
theorem addOrderOf_primePow_scaled (q r v : ℕ) (hq : q.Prime) (hv : v ≤ r) (u : ℤ)
    (hu : ¬ (q : ℤ) ∣ u) :
    addOrderOf ((((q : ℤ) ^ v) * u : ℤ) : ZMod (q ^ r)) = q ^ (r - v) := by
  have : NeZero (q ^ r) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hc : q.Coprime u.natAbs :=
    hq.coprime_iff_not_dvd.mpr (fun h => hu (Int.natCast_dvd.mpr h))
  have hpow : q ^ r = q ^ v * q ^ (r - v) := by
    rw [← pow_add, Nat.add_sub_of_le hv]
  rw [← zsmul_one, addOrderOf_zsmul, ZMod.addOrderOf_one]
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hpow, Nat.gcd_mul_left,
    (hc.pow_left (r - v)).gcd_eq_one, Nat.mul_one]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos hq.pos)

/-- A surjective digit expansion in positive powers implies the root is a unit. -/
theorem isUnit_of_positive_power_digits {A : Type*} [CommRing A] {n o : ℕ} (x : A)
    (hsurj : Function.Surjective (digitCombination (fun i : Fin n => x ^ (i.1 + 1)) o)) :
    IsUnit x := by
  obtain ⟨z, hz⟩ := hsurj 1
  let y := ∑ i : Fin n, ((z i).1 : ℤ) • x ^ i.1
  have hxy : x * y = 1 := by
    rw [← hz]
    simp only [y, Finset.mul_sum, digitCombination, integerCombination_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    ring
  exact ⟨⟨x, y, hxy, (mul_comm y x).trans hxy⟩, rfl⟩

/-- Shift a surjective digit expansion from positive powers to powers beginning at zero. -/
theorem digitCombination_pow_surj {A : Type*} [CommRing A] {n o : ℕ} (x : A)
    (hx : IsUnit x)
    (hsurj : Function.Surjective (digitCombination (fun i : Fin n => x ^ (i.1 + 1)) o)) :
    Function.Surjective (digitCombination (fun i : Fin n => x ^ i.1) o) := by
  intro y
  obtain ⟨z, hz⟩ := hsurj (x * y)
  refine ⟨z, hx.mul_right_injective ?_⟩
  change x * digitCombination (fun i : Fin n => x ^ i.1) o z = x * y
  rw [← hz]
  simp only [digitCombination, integerCombination_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_eq_mul, zsmul_eq_mul, pow_succ]
  ring

/-- A polynomial quotient defined by reduction modulo o followed by a monic relation. -/
def modMonicMap (o : ℕ) (P : (ZMod o)[X]) : ℤ[X] →+* AdjoinRoot P :=
  (AdjoinRoot.mk P).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod o)))

theorem modMonicMap_surjective (o : ℕ) (P : (ZMod o)[X]) :
    Function.Surjective (modMonicMap o P) :=
  (AdjoinRoot.mk_surjective (g := P)).comp (Polynomial.map_surjective _ ZMod.intCast_surjective)

def modMonicIdeal (o : ℕ) (P : (ZMod o)[X]) : Ideal ℤ[X] :=
  RingHom.ker (modMonicMap o P)

theorem card_adjoinRoot_monic (o : ℕ) [NeZero o] (P : (ZMod o)[X]) (hP : P.Monic) :
    Nat.card (AdjoinRoot P) = o ^ P.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' hP).equivFun.toEquiv]
  simp

theorem card_modMonicIdeal (o : ℕ) [NeZero o] (P : (ZMod o)[X]) (hP : P.Monic) :
    Nat.card (ℤ[X] ⧸ modMonicIdeal o P) = o ^ P.natDegree := by
  unfold modMonicIdeal
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (modMonicMap_surjective o P)).toEquiv, card_adjoinRoot_monic o P hP]

/-- A kernel-compatible functional on a surjective coefficient map. -/
def totalFiberFunctional {G A B : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    (f : G →+ A) (g : G →+ B) (hf : Function.Surjective f) (hker : f.ker ≤ g.ker) :
    A →+ B :=
  (fiberFunctional f g hker).comp
    { toFun := fun a => ⟨a, hf a⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }

theorem totalFiberFunctional_apply {G A B : Type*}
    [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    (f : G →+ A) (g : G →+ B) (hf : Function.Surjective f) (hker : f.ker ≤ g.ker)
    (z : G) :
    totalFiberFunctional f g hf hker (f z) = g z := by
  exact fiberFunctional_apply f g hker z

/-- A quotient with exactly the cardinality of a monic root algebra and satisfying that
relation is the actual polynomial preimage ideal of the monic root algebra. -/
theorem eq_modMonicIdeal_of_relation (o : ℕ) [NeZero o] (J : Ideal ℤ[X])
    (hO : (o : ℤ[X] ⧸ J) = 0) (P : (ZMod o)[X]) (hP : P.Monic)
    (hroot : P.eval₂ (quotientResidueHom o J hO) (Ideal.Quotient.mk J X) = 0)
    (hcard : Nat.card (ℤ[X] ⧸ J) = o ^ P.natDegree) :
    J = modMonicIdeal o P := by
  let φ := AdjoinRoot.lift (quotientResidueHom o J hO) (Ideal.Quotient.mk J X) hroot
  have hcomp : φ.comp (modMonicMap o P) = Ideal.Quotient.mk J := by
    apply Polynomial.ringHom_ext
    · intro z
      change φ (AdjoinRoot.mk P ((C z).map (Int.castRingHom (ZMod o)))) =
        Ideal.Quotient.mk J (C z)
      rw [Polynomial.map_C]
      change φ (AdjoinRoot.mk P (C (z : ZMod o))) = Ideal.Quotient.mk J (C z)
      rw [AdjoinRoot.mk_C, show φ (AdjoinRoot.of P (z : ZMod o)) =
        quotientResidueHom o J hO (z : ZMod o) from AdjoinRoot.lift_of hroot]
      rw [map_intCast]
      exact (map_intCast ((Ideal.Quotient.mk J).comp C) z).symm
    · change φ (AdjoinRoot.mk P (X.map (Int.castRingHom (ZMod o)))) = Ideal.Quotient.mk J X
      rw [Polynomial.map_X]
      change φ (AdjoinRoot.root P) = Ideal.Quotient.mk J X
      exact AdjoinRoot.lift_root hroot
  have hsurj : Function.Surjective φ := by
    intro a
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨modMonicMap o P z, by rw [← hz]; exact DFunLike.congr_fun hcomp z⟩
  have hcard' := card_adjoinRoot_monic o P hP
  have hpos : 0 < Nat.card (AdjoinRoot P) := by rw [hcard']; exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne o)) _
  have : Finite (AdjoinRoot P) := (Nat.card_pos_iff.mp hpos).2
  have hinj := ((Nat.bijective_iff_surjective_and_card φ).mpr
    ⟨hsurj, hcard'.trans hcard.symm⟩).1
  ext z
  change z ∈ J ↔ modMonicMap o P z = 0
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hcomp]
  change φ (modMonicMap o P z) = 0 ↔ modMonicMap o P z = 0
  rw [← map_zero φ, hinj.eq_iff]

/-- Nonzero fibers have a global linear functional when the signed root columns span. -/
theorem ker_le_of_nonzero_idealFiber (N M : ℕ) [NeZero M] (c : ℤ)
    (ξ : Fin (N - 1) → ℤ) (J : Ideal ℤ[X]) (hM : (M : ℤ[X] ⧸ J) = 0)
    (h : (∑ β : Fin (N - 1) → ZMod M,
      if steinbergCharPoly N (zmodLiftVec N M β) c ∈ J
      then ZMod.stdAddChar (-frequencyPairing ξ β) else 0) ≠ 0) :
    (quotientCoeffMap N M J hM).ker ≤ (frequencyPairing (M := M) ξ).ker := by
  simp_rw [steinberg_mem_iff_coeffFiber N M J hM c] at h
  have hn := ker_le_of_nonzero_fiberSum (quotientCoeffMap N M J hM)
    (-frequencyPairing (M := M) ξ) _ (by simpa only [AddMonoidHom.neg_apply] using h)
  intro z hz
  have hh := AddMonoidHom.mem_ker.mp (hn hz)
  exact AddMonoidHom.mem_ker.mpr (by simpa using hh)

/-- Surjectivity of a digit expansion by actual image columns implies surjectivity of the map. -/
theorem surjective_of_digitCombination_image {G A : Type*}
    [AddCommGroup G] [AddCommGroup A] {n o : ℕ}
    (f : G →+ A) (v : Fin n → G)
    (h : Function.Surjective (digitCombination (fun i => f (v i)) o)) :
    Function.Surjective f := by
  intro a
  obtain ⟨z, rfl⟩ := h a
  exact ⟨integerCombination v (fun i => (z i).1), map_integerCombination f v _⟩

/-- Signed root-power column, indexed by its exponent rather than by the coefficient. -/
def powerColumn (N M t : ℕ) (ht₀ : 0 < t) (htN : t < N) :
    Fin (N - 1) → ZMod M :=
  signedColumn N M (exponentIndex N t ht₀ htN)

theorem quotientCoeffMap_powerColumn (N M : ℕ) (J : Ideal ℤ[X])
    (hM : (M : ℤ[X] ⧸ J) = 0) (t : ℕ) (ht₀ : 0 < t) (htN : t < N) :
    quotientCoeffMap N M J hM (powerColumn N M t ht₀ htN) =
      (Ideal.Quotient.mk J X) ^ t := by
  rw [powerColumn, quotientCoeffMap_signedColumn]
  congr 1
  simp [exponentIndex]
  omega

theorem frequencyPairing_powerColumn (N M : ℕ) (ξ : Fin (N - 1) → ℤ)
    (t : ℕ) (ht₀ : 0 < t) (htN : t < N) :
    frequencyPairing (M := M) ξ (powerColumn N M t ht₀ htN) =
      (-1 : ZMod M) ^ (N - 1 - t + 1) * (ξ (exponentIndex N t ht₀ htN) : ZMod M) := by
  rw [powerColumn, frequencyPairing_signedColumn]
  rfl

/-- Any diagonal array of shifted root powers gives the digit-relation obstruction. -/
theorem powerDigitRelation_of_moments {N M n o : ℕ} (J : Ideal ℤ[X])
    (hM : (M : ℤ[X] ⧸ J) = 0) (ξ : Fin (N - 1) → ℤ)
    (hker : (quotientCoeffMap N M J hM).ker ≤ (frequencyPairing (M := M) ξ).ker)
    (hn : n < N) (shift : Fin n → ℕ) (hshift : ∀ i j : Fin n, shift i + j.1 + 1 < N)
    (m : Fin n → ZMod M)
    (hdiag : ∀ i j : Fin n,
      frequencyPairing (M := M) ξ
        (powerColumn N M (shift i + j.1 + 1) (by omega) (hshift i j)) =
        if i = j then m i else 0)
    (hord : ∀ i, addOrderOf (m i) = o)
    (z : Fin n → ℤ)
    (hz : integerCombination (fun i : Fin n => (Ideal.Quotient.mk J X) ^ (i.1 + 1)) z = 0) :
    ∀ i, (o : ℤ) ∣ z i := by
  let f := quotientCoeffMap N M J hM
  let g := frequencyPairing (M := M) ξ
  let v : Fin n → Fin (N - 1) → ZMod M :=
    fun i => powerColumn N M (i.1 + 1) (by omega) (by have := i.isLt; omega)
  let v' : Fin n → Fin n → Fin (N - 1) → ZMod M :=
    fun i j => powerColumn N M (shift i + j.1 + 1) (by omega) (hshift i j)
  let x := Ideal.Quotient.mk J X
  have hv (i : Fin n) : f (v i) = x ^ (i.1 + 1) :=
    quotientCoeffMap_powerColumn N M J hM _ _ _
  have hv' (i j : Fin n) : f (v' i j) = x ^ shift i * f (v j) := by
    rw [hv, show f (v' i j) = x ^ (shift i + j.1 + 1) from
      quotientCoeffMap_powerColumn N M J hM _ _ _, ← pow_add, Nat.add_assoc]
  exact integerRelation_dvd_of_diagonal f g hker v v' (fun i => x ^ shift i) m hv'
    hdiag hord z (by simpa only [hv] using hz)

/-- A nonzero diagonal moment has prime additive order when the whole group has
prime exponent. -/
theorem addOrderOf_eq_prime_of_nsmul_eq_zero {G : Type*} [AddCommGroup G]
    {q : ℕ} (hq : q.Prime) {x : G} (hx : x ≠ 0) (hqx : q • x = 0) :
    addOrderOf x = q := by
  rcases (Nat.dvd_prime hq).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hqx) with h | h
  · have h0 := addOrderOf_nsmul_eq_zero x
    rw [h, one_nsmul] at h0
    exact False.elim (hx h0)
  · exact h

/-- If the only nonzero moment among powers 1,...,2a-1 occurs at a and has order q,
the actual power-basis relation is a scalar binomial. -/
theorem power_eq_scalar_of_sparse_moments {A B : Type*} [CommRing A] [AddCommGroup B]
    {a q : ℕ} (ha : 2 ≤ a) (_hq : 0 < q) (x : A) (ell : A →+ B)
    (hsurj : Function.Surjective (digitCombination (fun i : Fin a => x ^ i.1) q))
    (hm : ∀ t : ℕ, 0 < t → t < 2 * a → t ≠ a → ell (x ^ t) = 0)
    (hord : addOrderOf (ell (x ^ a)) = q) :
    ∃ t : Fin q, x ^ a = (t.1 : A) := by
  obtain ⟨z, hz⟩ := hsurj (x ^ a)
  have hrel : (∑ j : Fin a, ((z j).1 : ℤ) • x ^ j.1) = x ^ a := hz
  have hzero (i : Fin a) (hi : i.1 ≠ 0) : (z i).1 = 0 := by
    let k := a - i.1
    have hk₀ : 0 < k := by have := i.isLt; omega
    have hk : k < a := by omega
    have heq : x ^ (a + k) = ∑ j : Fin a, ((z j).1 : ℤ) • x ^ (j.1 + k) := by
      rw [pow_add, ← hrel, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add, zsmul_eq_mul, zsmul_eq_mul]
      ring
    have hy := congrArg ell heq
    rw [map_sum, hm (a+k) (by omega) (by omega) (by omega)] at hy
    have hsum : (∑ j : Fin a, ell (((z j).1 : ℤ) • x ^ (j.1 + k))) =
        ((z i).1 : ℤ) • ell (x ^ a) := by
      rw [Finset.sum_eq_single i]
      · rw [map_zsmul, show i.1 + k = a by have := i.isLt; omega]
      · intro j _ hj
        have hne : j.1 + k ≠ a := by
          intro h
          apply hj
          apply Fin.ext
          have := i.isLt
          omega
        rw [map_zsmul, hm (j.1 + k) (by omega) (by have := j.isLt; omega) hne, smul_zero]
      · simp
    rw [hsum] at hy
    have hd : (q : ℤ) ∣ (z i).1 := by
      have h0 : (addOrderOf (ell (x ^ a)) : ℤ) ∣ ((z i).1 : ℤ) :=
        addOrderOf_dvd_iff_zsmul_eq_zero.mpr hy.symm
      simpa only [hord] using h0
    have hlt : (((z i).1 : ℤ)).natAbs < (q : ℤ).natAbs := by simp
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
    omega
  let i₀ : Fin a := ⟨0, by omega⟩
  refine ⟨z i₀, ?_⟩
  rw [← hrel, Finset.sum_eq_single i₀]
  · simp [i₀]
  · intro j _ hj
    have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    simp [hzero j hne]
  · simp

end TruthMines.Results.ArthurStratificationInversion
