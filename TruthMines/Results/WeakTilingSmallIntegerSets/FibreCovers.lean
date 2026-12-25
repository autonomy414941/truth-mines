module

public import TruthMines.Results.WeakTilingSmallIntegerSets.DelsarteBound

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.WeakTilingSmallIntegerSets

open scoped BigOperators Classical
open Polynomial

/-! ## 6. Fact (F2), Fibre Cover Bound (Corollary 3.1), Fact (F3), Theorem 4, and Corollary 5 -/

def IsValidFibreSet (N : ℕ) (J : Finset (ℕ × ℕ)) : Prop :=
  ∀ pe ∈ J, pe.1.Prime ∧ 1 ≤ pe.2 ∧ pe.2 ≤ N.factorization pe.1

def fibreStep (N p e : ℕ) : ℕ :=
  p ^ (e - 1) * (N / p ^ (N.factorization p))

noncomputable def fibreDigitMap (N : ℕ) (J : Finset (ℕ × ℕ))
    (c : ∀ pe : J, Fin pe.1.1) : ZMod N :=
  ∑ pe : J, ((((c pe : ℕ) * fibreStep N pe.1.1 pe.1.2 : ℕ)) : ZMod N)

noncomputable def fibreSet (N : ℕ) (J : Finset (ℕ × ℕ)) : Finset (ZMod N) :=
  Finset.univ.image (fibreDigitMap N J)

lemma not_prime_dvd_div_pow_factorization {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) :
    ¬ (p ∣ N / p ^ (N.factorization p)) := by
  have hdvd : p ^ (N.factorization p) ∣ N := Nat.ordProj_dvd N p
  intro hdiv
  have hmul : p ^ (N.factorization p + 1) ∣ N := by
    rcases hdiv with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hN_eq : p ^ (N.factorization p) * (N / p ^ (N.factorization p)) = N :=
      Nat.mul_div_cancel' hdvd
    calc N = p ^ (N.factorization p) * (N / p ^ (N.factorization p)) := hN_eq.symm
      _ = p ^ (N.factorization p) * (p * k) := by rw [hk]
      _ = p ^ (N.factorization p + 1) * k := by rw [pow_succ]; ring
  have hle : N.factorization p + 1 ≤ N.factorization p :=
    (hp.pow_dvd_iff_le_factorization hN).mp hmul
  omega

lemma prime_pow_factorization_dvd_other_div {N p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p ^ (N.factorization p) ∣ (N / q ^ (N.factorization q)) := by
  have hq_dvd : q ^ (N.factorization q) ∣ N := Nat.ordProj_dvd N q
  have hp_dvd : p ^ (N.factorization p) ∣ N := Nat.ordProj_dvd N p
  have hN_eq : N = (N / q ^ (N.factorization q)) * q ^ (N.factorization q) :=
    (Nat.div_mul_cancel hq_dvd).symm
  have hp_dvd' : p ^ (N.factorization p) ∣
      (N / q ^ (N.factorization q)) * q ^ (N.factorization q) := by
    conv_rhs => rw [← hN_eq]
    exact hp_dvd
  have hcop : Nat.Coprime (p ^ (N.factorization p)) (q ^ (N.factorization q)) :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm)).pow _ _
  exact hcop.dvd_of_dvd_mul_right hp_dvd'

lemma natCast_zmod_zero_of_dvd {m k : ℕ} (h : m ∣ k) : ((k : ℕ) : ZMod m) = 0 := by
  rcases h with ⟨t, rfl⟩
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

lemma fibreDigitMap_injective {N : ℕ} [NeZero N] {J : Finset (ℕ × ℕ)}
    (hJ : IsValidFibreSet N J) :
    Function.Injective (fibreDigitMap N J) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  intro c₁ c₂ h_eq
  by_contra h_ne
  have hex : ∃ pe : J, c₁ pe ≠ c₂ pe := by
    by_contra hall
    apply h_ne
    funext pe
    by_contra hpe
    exact hall ⟨pe, hpe⟩
  rcases hex with ⟨pe₀, hpe₀⟩
  let p := pe₀.1.1
  have hp : p.Prime := (hJ pe₀.1 pe₀.2).1
  let DiffE : Finset ℕ :=
    (J.attach.filter (fun pe => pe.1.1 = p ∧ c₁ pe ≠ c₂ pe)).image (fun pe => pe.1.2)
  have hDiff_ne : DiffE.Nonempty := by
    refine ⟨pe₀.1.2, Finset.mem_image.mpr ⟨pe₀, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl, hpe₀⟩
  let emin := DiffE.min' hDiff_ne
  have hemin_mem : emin ∈ DiffE := Finset.min'_mem DiffE hDiff_ne
  rcases Finset.mem_image.mp hemin_mem with ⟨pe_m, hpe_m_filt, hemin_eq⟩
  rcases Finset.mem_filter.mp hpe_m_filt with ⟨-, hp_eq, hc_ne_m⟩
  have hvalid_m := hJ pe_m.1 pe_m.2
  rw [hp_eq, hemin_eq] at hvalid_m
  have hemin_ge1 : 1 ≤ emin := hvalid_m.2.1
  have hemin_le : emin ≤ N.factorization p := hvalid_m.2.2
  have hpe_dvd_N : p ^ emin ∣ N :=
    dvd_trans (Nat.pow_dvd_pow p hemin_le) (Nat.ordProj_dvd N p)
  let φ : ZMod N →+* ZMod (p ^ emin) := ZMod.castHom hpe_dvd_N (ZMod (p ^ emin))
  have hφ := congrArg φ h_eq
  unfold fibreDigitMap at hφ
  simp only [map_sum, map_natCast] at hφ
  have hsub : ∑ pe : J, (((c₁ pe : ℕ) : ZMod (p ^ emin)) - ((c₂ pe : ℕ) : ZMod (p ^ emin))) *
      ((fibreStep N pe.1.1 pe.1.2 : ℕ) : ZMod (p ^ emin)) = 0 := by
    have h1 : (∑ pe : J, ((((c₁ pe : ℕ) * fibreStep N pe.1.1 pe.1.2 : ℕ)) : ZMod (p ^ emin))) -
        (∑ pe : J, ((((c₂ pe : ℕ) * fibreStep N pe.1.1 pe.1.2 : ℕ)) : ZMod (p ^ emin))) = 0 :=
      sub_eq_zero.mpr hφ
    rw [← Finset.sum_sub_distrib] at h1
    convert h1 using 2 with pe
    push_cast
    ring
  rw [Finset.sum_eq_single pe_m] at hsub
  · have hint : (p ^ emin : ℤ) ∣ (((c₁ pe_m : ℕ) : ℤ) - ((c₂ pe_m : ℕ) : ℤ)) *
        (fibreStep N p emin : ℤ) := by
      let z_int : ℤ := (((c₁ pe_m : ℕ) : ℤ) - ((c₂ pe_m : ℕ) : ℤ)) * (fibreStep N p emin : ℤ)
      have hstep_eq : fibreStep N pe_m.1.1 pe_m.1.2 = fibreStep N p emin := by
        rw [hp_eq, hemin_eq]
      have hz : (z_int : ZMod (p ^ emin)) = 0 := by
        dsimp [z_int]
        push_cast
        rwa [← hstep_eq]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd z_int (p ^ emin)).mp hz
    unfold fibreStep at hint
    have hpow_eq : (p ^ emin : ℤ) = (p ^ (emin - 1) : ℤ) * (p : ℤ) := by
      have he : emin = (emin - 1) + 1 := by omega
      conv_lhs => rw [he, pow_succ]
    rw [hpow_eq] at hint
    have hmul_eq : (((c₁ pe_m : ℕ) : ℤ) - ((c₂ pe_m : ℕ) : ℤ)) *
        ((p ^ (emin - 1) * (N / p ^ N.factorization p) : ℕ) : ℤ) =
        (p ^ (emin - 1) : ℤ) * ((((c₁ pe_m : ℕ) : ℤ) - ((c₂ pe_m : ℕ) : ℤ)) *
          ((N / p ^ N.factorization p : ℕ) : ℤ)) := by
      push_cast; ring
    rw [hmul_eq] at hint
    have hp_pow_ne0 : (p ^ (emin - 1) : ℤ) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hp_dvd_prod : (p : ℤ) ∣
        (((c₁ pe_m : ℕ) : ℤ) - ((c₂ pe_m : ℕ) : ℤ)) * ((N / p ^ N.factorization p : ℕ) : ℤ) :=
      (mul_dvd_mul_iff_left hp_pow_ne0).mp hint
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_prime_int.dvd_or_dvd hp_dvd_prod with hdvd_diff | hdvd_tp
    · have hc1_lt : (c₁ pe_m : ℕ) < p := (c₁ pe_m).isLt.trans_eq hp_eq
      have hc2_lt : (c₂ pe_m : ℕ) < p := (c₂ pe_m).isLt.trans_eq hp_eq
      rcases hdvd_diff with ⟨k, hk⟩
      have habs : |((c₁ pe_m : ℕ) : ℤ) - ((c₂ pe_m : ℕ) : ℤ)| < (p : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      have hk0 : k = 0 := by
        by_contra hkne
        have hge : (p : ℤ) ≤ |((c₁ pe_m : ℕ) : ℤ) - ((c₂ pe_m : ℕ) : ℤ)| := by
          rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
          have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
          nlinarith
        omega
      rw [hk0, mul_zero] at hk
      have heq_nat : (c₁ pe_m : ℕ) = (c₂ pe_m : ℕ) := by omega
      exact hc_ne_m (Fin.ext heq_nat)
    · have hnat : p ∣ (N / p ^ N.factorization p) := Int.ofNat_dvd.mp hdvd_tp
      exact not_prime_dvd_div_pow_factorization hN0 hp hnat
  · intro pe _ hpe_ne
    by_cases hq : pe.1.1 = p
    · by_cases hcd : c₁ pe = c₂ pe
      · simp [hcd]
      · have hmem_diff : pe.1.2 ∈ DiffE :=
          Finset.mem_image.mpr ⟨pe, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hq, hcd⟩, rfl⟩
        have hle_pe : emin ≤ pe.1.2 := Finset.min'_le DiffE pe.1.2 hmem_diff
        have hne_e : pe.1.2 ≠ emin := by
          intro he_eq
          apply hpe_ne
          apply Subtype.ext
          exact Prod.ext (hq.trans hp_eq.symm) (he_eq.trans hemin_eq.symm)
        have hgt_e : emin ≤ pe.1.2 - 1 := by omega
        have hdvd_step : p ^ emin ∣ fibreStep N pe.1.1 pe.1.2 := by
          unfold fibreStep
          rw [hq]
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hgt_e) _
        rw [natCast_zmod_zero_of_dvd hdvd_step, mul_zero]
    · have hvalid_pe := hJ pe.1 pe.2
      have hq_prime : pe.1.1.Prime := hvalid_pe.1
      have hdvd_tp : p ^ N.factorization p ∣ (N / pe.1.1 ^ N.factorization pe.1.1) :=
        prime_pow_factorization_dvd_other_div hp hq_prime (Ne.symm hq)
      have hdvd_step : p ^ emin ∣ fibreStep N pe.1.1 pe.1.2 := by
        unfold fibreStep
        exact dvd_mul_of_dvd_right (dvd_trans (Nat.pow_dvd_pow p hemin_le) hdvd_tp) _
      rw [natCast_zmod_zero_of_dvd hdvd_step, mul_zero]
  · intro habs; exact False.elim (habs (Finset.mem_univ pe_m))

lemma card_fibreSet {N : ℕ} [NeZero N] {J : Finset (ℕ × ℕ)} (hJ : IsValidFibreSet N J) :
    (fibreSet N J).card = ∏ pe ∈ J, pe.1 := by
  unfold fibreSet
  rw [Finset.card_image_of_injective _ (fibreDigitMap_injective hJ), Finset.card_univ,
      Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort]

lemma X_pow_sum_natCast_sub_val_dvd {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    ((X : R[X]) ^ N - 1) ∣
      ((X : R[X]) ^ (∑ i ∈ S, f i) - X ^ ((∑ i ∈ S, (f i : ZMod N)).val)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    let m := ∑ i ∈ S, f i
    let u : ZMod N := (f a : ZMod N)
    let v : ZMod N := ∑ i ∈ S, (f i : ZMod N)
    have h1 : ((X : R[X]) ^ N - 1) ∣ ((X : R[X]) ^ (f a + m) - X ^ (f a + v.val)) := by
      rw [pow_add, pow_add, ← mul_sub]
      exact dvd_mul_of_dvd_right ih _
    have h2 : ((X : R[X]) ^ N - 1) ∣ ((X : R[X]) ^ (f a + v.val) - X ^ (u.val + v.val)) := by
      rw [pow_add, pow_add, ← sub_mul]
      refine dvd_mul_of_dvd_left ?_ _
      have hu_val : u.val = (f a) % N := ZMod.val_natCast (n := N) (f a)
      have hdiv_mod : u.val + N * (f a / N) = f a := by
        rw [hu_val, add_comm]
        exact Nat.div_add_mod (f a) N
      have hpow_fa : (X : R[X]) ^ (f a) = X ^ u.val * ((X : R[X]) ^ N) ^ (f a / N) := by
        rw [← pow_mul, ← pow_add, hdiv_mod]
      have hsub_pow : ((X : R[X]) ^ N - 1) ∣ (((X : R[X]) ^ N) ^ (f a / N) - 1) :=
        sub_one_dvd_pow_sub_one _ _
      rcases hsub_pow with ⟨Q, hQ⟩
      refine ⟨X ^ u.val * Q, ?_⟩
      rw [hpow_fa]
      calc X ^ u.val * (X ^ N) ^ (f a / N) - X ^ u.val
          = X ^ u.val * ((X ^ N) ^ (f a / N) - 1) := by ring
        _ = X ^ u.val * ((X ^ N - 1) * Q) := by rw [hQ]
        _ = (X ^ N - 1) * (X ^ u.val * Q) := by ring
    have h3 : ((X : R[X]) ^ N - 1) ∣ ((X : R[X]) ^ (u.val + v.val) - X ^ (u + v).val) :=
      X_pow_val_add_sub_val_dvd u v
    have h12 := dvd_add h1 h2
    rw [sub_add_sub_cancel] at h12
    have h123 := dvd_add h12 h3
    rw [sub_add_sub_cancel] at h123
    exact h123

lemma maskPoly_fibreSet_sub_prod_dvd {N : ℕ} [NeZero N] {J : Finset (ℕ × ℕ)}
    (hJ : IsValidFibreSet N J) :
    ((X : ℤ[X]) ^ N - 1) ∣
      (maskPoly (fibreSet N J) -
        ∏ pe ∈ J, ∑ c ∈ Finset.range pe.1, (X : ℤ[X]) ^ (c * fibreStep N pe.1 pe.2)) := by
  unfold maskPoly fibreSet
  rw [Finset.sum_image (fun _ _ _ _ h => fibreDigitMap_injective hJ h)]
  have hrhs : (∏ pe ∈ J, ∑ c ∈ Finset.range pe.1, (X : ℤ[X]) ^ (c * fibreStep N pe.1 pe.2)) =
      ∑ c : (∀ pe : J, Fin pe.1.1),
        (X : ℤ[X]) ^ (∑ pe : J, (c pe : ℕ) * fibreStep N pe.1.1 pe.1.2) := by
    rw [← Finset.prod_coe_sort J]
    have hinner : ∀ pe : J, (∑ c ∈ Finset.range pe.1.1, (X : ℤ[X]) ^ (c * fibreStep N pe.1.1 pe.1.2)) =
        ∑ c : Fin pe.1.1, (X : ℤ[X]) ^ ((c : ℕ) * fibreStep N pe.1.1 pe.1.2) := by
      intro pe
      exact (Fin.sum_univ_eq_sum_range (fun c => (X : ℤ[X]) ^ (c * fibreStep N pe.1.1 pe.1.2)) pe.1.1).symm
    simp_rw [hinner]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hrhs, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun c _ => ?_)
  unfold fibreDigitMap
  have hdvd := X_pow_sum_natCast_sub_val_dvd (R := ℤ) (N := N) (Finset.univ : Finset J)
    (fun pe : J => (c pe : ℕ) * fibreStep N pe.1.1 pe.1.2)
  have hneg := dvd_neg.mpr hdvd
  simpa using hneg

lemma cyclotomic_dvd_fibreSingle_poly {N s p e : ℕ} [NeZero N]
    (hs_dvd : s ∣ N) (hs_gt1 : 1 < s) (hp : p.Prime)
    (he_ge1 : 1 ≤ e) (hvp : s.factorization p = e) :
    cyclotomic s ℤ ∣ ∑ c ∈ Finset.range p, (X : ℤ[X]) ^ (c * fibreStep N p e) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hs0 : s ≠ 0 := by omega
  have hpe_dvd_s : p ^ e ∣ s := by rw [← hvp]; exact Nat.ordProj_dvd s p
  let u := s / p ^ e
  have hs_eq : p ^ e * u = s := Nat.mul_div_cancel' hpe_dvd_s
  have hcop_u : Nat.Coprime u (p ^ (N.factorization p)) := by
    have hnot : ¬ (p ∣ u) := by
      have hu_eq : u = s / p ^ (s.factorization p) := by rw [hvp]
      rw [hu_eq]
      exact not_prime_dvd_div_pow_factorization hs0 hp
    exact (hp.coprime_iff_not_dvd.mpr hnot).symm.pow_right _
  have hu_dvd_tp : u ∣ (N / p ^ (N.factorization p)) := by
    have hN_eq : N = p ^ (N.factorization p) * (N / p ^ (N.factorization p)) :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd N p)).symm
    have hu_dvd_N : u ∣ N := dvd_trans ⟨p ^ e, by rw [mul_comm, hs_eq]⟩ hs_dvd
    rw [hN_eq] at hu_dvd_N
    exact hcop_u.dvd_of_dvd_mul_left hu_dvd_N
  rcases hu_dvd_tp with ⟨k, hk⟩
  have hstep_pos : 0 < fibreStep N p e := by
    unfold fibreStep
    refine Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)) ?_
    have h1 : p ^ (N.factorization p) ≤ N := Nat.le_of_dvd (NeZero.pos N) (Nat.ordProj_dvd N p)
    exact Nat.div_pos h1 (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
  let M1 := fibreStep N p e
  have hpM1 : p * M1 = s * k := by
    unfold M1 fibreStep
    rw [hk]
    have hpow : p * p ^ (e - 1) = p ^ e := by
      have he1 : (e - 1) + 1 = e := by omega
      rw [← pow_succ', he1]
    calc p * (p ^ (e - 1) * (u * k)) = (p * p ^ (e - 1) * u) * k := by ring
      _ = (p ^ e * u) * k := by rw [hpow]
      _ = s * k := by rw [hs_eq]
  have hM2_pos : 0 < p * M1 := Nat.mul_pos hp.pos hstep_pos
  rw [cyclotomic_int_dvd_iff_rat]
  have hmap : (∑ c ∈ Finset.range p, (X : ℤ[X]) ^ (c * M1)).map (Int.castRingHom ℚ) =
      ∑ c ∈ Finset.range p, ((X : ℚ[X]) ^ M1) ^ c := by
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp [mul_comm c M1, pow_mul]
  rw [hmap]
  have hgeom : (∑ c ∈ Finset.range p, ((X : ℚ[X]) ^ M1) ^ c) * ((X : ℚ[X]) ^ M1 - 1) =
      (X : ℚ[X]) ^ (p * M1) - 1 := by
    rw [geom_sum_mul, ← pow_mul, mul_comm M1 p]
  have hdvd_prod : cyclotomic s ℚ ∣ ((X : ℚ[X]) ^ (p * M1) - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hM2_pos ℚ]
    have hs_mem : s ∈ (p * M1).divisors :=
      Nat.mem_divisors.mpr ⟨⟨k, hpM1⟩, hM2_pos.ne'⟩
    exact Finset.dvd_prod_of_mem _ hs_mem
  rw [← hgeom] at hdvd_prod
  have hcop_M1 : IsCoprime (cyclotomic s ℚ) ((X : ℚ[X]) ^ M1 - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hstep_pos ℚ]
    refine IsCoprime.prod_right (fun d hd => ?_)
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hds : s ≠ d := by
      intro heq
      subst heq
      have hs_dvd_M1 : s ∣ M1 := (Nat.mem_divisors.mp hd).1
      have hpe_M1 : p ^ e ∣ M1 := dvd_trans hpe_dvd_s hs_dvd_M1
      unfold M1 fibreStep at hpe_M1
      have hpow_eq : p ^ e = p ^ (e - 1) * p := by
        have he1 : e = (e - 1) + 1 := by omega
        conv_lhs => rw [he1, pow_succ]
      rw [hpow_eq] at hpe_M1
      have hp_tp : p ∣ (N / p ^ N.factorization p) :=
        (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))).mp hpe_M1
      exact not_prime_dvd_div_pow_factorization hN0 hp hp_tp
    exact isCoprime_cyclotomic_rat (by omega) hd_pos hds
  rw [mul_comm] at hdvd_prod
  exact hcop_M1.dvd_of_dvd_mul_left hdvd_prod

lemma cyclotomic_dvd_maskPoly_fibreSet {N s : ℕ} [NeZero N] {J : Finset (ℕ × ℕ)}
    (hJ : IsValidFibreSet N J) (hs_dvd : s ∣ N) (hs_gt1 : 1 < s)
    {p : ℕ} (hmem : (p, s.factorization p) ∈ J) :
    cyclotomic s ℤ ∣ maskPoly (fibreSet N J) := by
  have hN : 0 < N := NeZero.pos N
  have hv := hJ (p, s.factorization p) hmem
  have hs_cyc_XN : cyclotomic s ℤ ∣ ((X : ℤ[X]) ^ N - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hN ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs_dvd, hN.ne'⟩)
  have hsingle := cyclotomic_dvd_fibreSingle_poly hs_dvd hs_gt1 hv.1 hv.2.1 rfl
  have hprod : cyclotomic s ℤ ∣
      ∏ pe ∈ J, ∑ c ∈ Finset.range pe.1, (X : ℤ[X]) ^ (c * fibreStep N pe.1 pe.2) :=
    dvd_trans hsingle (Finset.dvd_prod_of_mem _ hmem)
  have hdiff := dvd_trans hs_cyc_XN (maskPoly_fibreSet_sub_prod_dvd hJ)
  simpa using dvd_add hdiff hprod

/-- **Corollary 3.1 (Fibre Cover Bound)**:
If `A` weakly tiles `ZMod N` and `J` is a valid set of prime-exponent pairs `(p, e)`
(`1 ≤ e ≤ v_p(N)`) such that every `s ∈ S_N(A)` has `(p, v_p(s)) ∈ J` for some `p`,
then `|A| ≤ ∏_{(p, e) ∈ J} p`. -/
theorem fibre_cover_card_le {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A) {J : Finset (ℕ × ℕ)} (hJ : IsValidFibreSet N J)
    (hcov : ∀ s ∈ cyclotomicDivisors N A, ∃ p : ℕ, (p, s.factorization p) ∈ J) :
    A.card ≤ ∏ pe ∈ J, pe.1 := by
  let B := fibreSet N J
  let indB : ZMod N → ℝ := fun x => if x ∈ B then 1 else 0
  let indNegB : ZMod N → ℝ := fun x => if -x ∈ B then 1 else 0
  let g : ZMod N → ℝ := fun x => ∑ u : ZMod N, indB u * indNegB (-x - u)
  have hg_nonneg : ∀ x : ZMod N, 0 ≤ g x := by
    intro x
    refine Finset.sum_nonneg (fun u _ => mul_nonneg ?_ ?_)
    · simp only [indB]; split_ifs <;> norm_num
    · simp only [indNegB]; split_ifs <;> norm_num
  have hg0 : g 0 = (B.card : ℝ) := by
    simp only [g, neg_zero, zero_sub, indB, indNegB, neg_neg]
    have hsq : ∀ u : ZMod N, (if u ∈ B then (1 : ℝ) else 0) * (if u ∈ B then 1 else 0) =
        if u ∈ B then 1 else 0 := by
      intro u; split_ifs <;> norm_num
    simp_rw [hsq, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hg_sum : (∑ x : ZMod N, g x) = (B.card : ℝ) ^ 2 := by
    simp only [g]
    rw [Finset.sum_comm]
    have hinner : ∀ u : ZMod N, (∑ x : ZMod N, indB u * indNegB (-x - u)) =
        indB u * (B.card : ℝ) := by
      intro u
      rw [← Finset.mul_sum]
      congr 1
      have hbij : (∑ x : ZMod N, indNegB (-x - u)) = ∑ y : ZMod N, indB y := by
        refine Finset.sum_bij (fun (x : ZMod N) _ => -(-x - u)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ h
          have h1 : -x₁ - u = -x₂ - u := neg_injective h
          have h2 : -x₁ = -x₂ := sub_left_injective h1
          exact neg_injective h2
        · intro y _
          refine ⟨y - u, Finset.mem_univ _, ?_⟩
          ring
        · intro x _; simp only [indNegB, indB]
      rw [hbij]
      simp only [indB, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const,
                 nsmul_eq_mul, mul_one]
    simp_rw [hinner, ← Finset.sum_mul, indB, ← Finset.sum_filter, Finset.filter_univ_mem,
             Finset.sum_const, nsmul_eq_mul, mul_one, sq]
  have hg_vanish : ∀ s ∈ cyclotomicDivisors N A,
      cyclotomic s ℝ ∣ polyOfFun (fun x : ZMod N => g (-x)) := by
    intro s hs
    have hs_filt := Finset.mem_filter.mp hs
    have hs_dvd : s ∣ N := (Nat.mem_divisors.mp hs_filt.1).1
    have hs_gt1 : 1 < s := hs_filt.2.1
    rcases hcov s hs with ⟨p, hp_mem⟩
    have hdvd_B_int : cyclotomic s ℤ ∣ maskPoly B :=
      cyclotomic_dvd_maskPoly_fibreSet hJ hs_dvd hs_gt1 hp_mem
    have hdvd_B_real : cyclotomic s ℝ ∣ (maskPoly B).map (Int.castRingHom ℝ) := by
      have h1 := (cyclotomic_rat_dvd_iff_real.mp (cyclotomic_int_dvd_iff_rat.mp hdvd_B_int))
      have hmap : ((maskPoly B).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) =
          (maskPoly B).map (Int.castRingHom ℝ) := by
        rw [Polynomial.map_map]; congr 1
      rwa [hmap] at h1
    have hN : 0 < N := NeZero.pos N
    have hdvd_XN : cyclotomic s ℝ ∣ ((X : ℝ[X]) ^ N - 1) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hN ℝ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs_dvd, hN.ne'⟩)
    have hconv_eq : (fun x : ZMod N => g (-x)) = (fun w : ZMod N => ∑ u : ZMod N, indB u * indNegB (w - u)) := by
      ext w; simp [g]
    rw [hconv_eq]
    have hmod := polyOfFun_mul_sub_conv_dvd indB indNegB
    rw [polyOfFun_indicator_eq_map_maskPoly] at hmod
    have h1 : cyclotomic s ℝ ∣ ((maskPoly B).map (Int.castRingHom ℝ) * polyOfFun indNegB) :=
      dvd_mul_of_dvd_left hdvd_B_real _
    have h2 : cyclotomic s ℝ ∣
        ((maskPoly B).map (Int.castRingHom ℝ) * polyOfFun indNegB -
         polyOfFun (fun w => ∑ u : ZMod N, indB u * indNegB (w - u))) :=
      dvd_trans hdvd_XN hmod
    simpa using dvd_sub h1 h2
  have hineq := delsarte_linear_programming_bound hw hg_nonneg hg_vanish
  rw [hg0, hg_sum] at hineq
  have hB_pos : 0 < B.card := by
    rw [card_fibreSet hJ]
    exact Finset.prod_pos (fun pe hpe => (hJ pe hpe).1.pos)
  have hB_pos_real : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hle_real : (A.card : ℝ) ≤ (B.card : ℝ) := by
    nlinarith
  have hle_nat : A.card ≤ B.card := Nat.cast_le.mp hle_real
  rwa [card_fibreSet hJ] at hle_nat

/-! ## 7. Prime-Power Index Bijection, Fact (F3), Theorem 4, and Corollary 5 -/

noncomputable def allFibrePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  N.primeFactors.biUnion (fun p =>
    (Finset.Icc 1 (N.factorization p)).image (fun e => (p, e)))

lemma allFibrePairs_valid {N : ℕ} : IsValidFibreSet N (allFibrePairs N) := by
  intro pe hpe
  unfold allFibrePairs at hpe
  rcases Finset.mem_biUnion.mp hpe with ⟨p, hp_mem, hpe_img⟩
  rcases Finset.mem_image.mp hpe_img with ⟨e, he_mem, rfl⟩
  rw [Finset.mem_Icc] at he_mem
  exact ⟨Nat.prime_of_mem_primeFactors hp_mem, he_mem.1, he_mem.2⟩

lemma mem_allFibrePairs_iff {N p e : ℕ} [NeZero N] :
    (p, e) ∈ allFibrePairs N ↔ p.Prime ∧ 1 ≤ e ∧ e ≤ N.factorization p := by
  constructor
  · intro h; exact allFibrePairs_valid (p, e) h
  · rintro ⟨hp, he1, he2⟩
    unfold allFibrePairs
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ⟨he1, he2⟩, rfl⟩⟩
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, NeZero.ne N⟩
    simpa using dvd_trans (Nat.pow_dvd_pow p (he1.trans he2)) (Nat.ordProj_dvd N p)

lemma prod_allFibrePairs {N : ℕ} [NeZero N] :
    (∏ pe ∈ allFibrePairs N, pe.1) = N := by
  unfold allFibrePairs
  rw [Finset.prod_biUnion]
  · calc (∏ p ∈ N.primeFactors, ∏ pe ∈ (Finset.Icc 1 (N.factorization p)).image (fun e => (p, e)), pe.1)
        = ∏ p ∈ N.primeFactors, ∏ _e ∈ Finset.Icc 1 (N.factorization p), p := by
            refine Finset.prod_congr rfl (fun p _ => ?_)
            rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.injEq _ _ _ _).mp h |>.2)]
      _ = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := by
            refine Finset.prod_congr rfl (fun p _ => ?_)
            rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      _ = N := by rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self (NeZero.ne N))
  · intro p₁ _ p₂ _ hp12 s hs1 hs2 x hx
    have h1 := hs1 hx
    have h2 := hs2 hx
    rcases Finset.mem_image.mp h1 with ⟨e₁, -, heq1⟩
    rcases Finset.mem_image.mp h2 with ⟨e₂, -, heq2⟩
    have hfst : p₁ = p₂ := by
      calc p₁ = x.1 := congrArg Prod.fst heq1
        _ = p₂ := (congrArg Prod.fst heq2).symm
    exact False.elim (hp12 hfst)

lemma prod_inS_fibrePairs {N : ℕ} [NeZero N] (A : Finset (ZMod N)) :
    (∏ pe ∈ (allFibrePairs N).filter (fun pe => pe.1 ^ pe.2 ∈ cyclotomicDivisors N A), pe.1) =
      ∏ s ∈ primePowerDivisors N A, s.minFac := by
  refine Finset.prod_bij (fun pe _ => pe.1 ^ pe.2) ?_ ?_ ?_ ?_
  · intro pe hpe
    rcases Finset.mem_filter.mp hpe with ⟨h_all, h_inS⟩
    rcases mem_allFibrePairs_iff.mp h_all with ⟨hp, he1, -⟩
    exact Finset.mem_filter.mpr ⟨h_inS, hp.isPrimePow.pow (by omega)⟩
  · intro pe₁ hpe₁ pe₂ hpe₂ heq
    rcases mem_allFibrePairs_iff.mp (Finset.mem_filter.mp hpe₁).1 with ⟨hp₁, he₁, -⟩
    rcases mem_allFibrePairs_iff.mp (Finset.mem_filter.mp hpe₂).1 with ⟨hp₂, he₂, -⟩
    have hmin1 : (pe₁.1 ^ pe₁.2).minFac = pe₁.1 := hp₁.pow_minFac (by omega)
    have hmin2 : (pe₂.1 ^ pe₂.2).minFac = pe₂.1 := hp₂.pow_minFac (by omega)
    have hp_eq : pe₁.1 = pe₂.1 := by rw [← hmin1, heq, hmin2]
    have hfac := congrArg (fun n => n.factorization pe₁.1) heq
    rw [hp₁.factorization_pow, Finsupp.single_eq_same] at hfac
    rw [← hp_eq, hp₁.factorization_pow, Finsupp.single_eq_same] at hfac
    exact Prod.ext hp_eq hfac
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_S, hs_pp⟩
    have hs_dvd : s ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs_S).1).1
    let p := s.minFac
    let e := s.factorization p
    have hp : p.Prime := minFac_prime_of_isPrimePow hs_pp
    have hpow : p ^ e = s := hs_pp.minFac_pow_factorization_eq
    have he1 : 1 ≤ e := by
      have hne0 : e ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hpow; exact hs_pp.ne_one hpow.symm
      omega
    have hs_pos : 0 < s := by
      have hgt1 := (Finset.mem_filter.mp hs_S).2.1
      omega
    have he2 : e ≤ N.factorization p :=
      (Nat.factorization_le_iff_dvd hs_pos.ne' (NeZero.ne N)).mpr hs_dvd p
    refine ⟨(p, e), Finset.mem_filter.mpr ⟨mem_allFibrePairs_iff.mpr ⟨hp, he1, he2⟩, ?_⟩, hpow⟩
    rwa [hpow]
  · intro pe hpe
    rcases mem_allFibrePairs_iff.mp (Finset.mem_filter.mp hpe).1 with ⟨hp, he1, -⟩
    exact (hp.pow_minFac (by omega)).symm

/-- **(F3) Coven–Meyerowitz Sufficiency**:
If `A ⊆ ZMod N` satisfies `(T1)` and `(T2)`, then `A` properly tiles `ZMod N`. -/
theorem tiles_of_satisfies_coven_meyerowitz {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hT1 : SatisfiesT1 N A) (hT2 : SatisfiesT2 N A) :
    Tiles N A := by
  have hN : 0 < N := NeZero.pos N
  let J' := (allFibrePairs N).filter (fun pe => pe.1 ^ pe.2 ∉ cyclotomicDivisors N A)
  have hJ'_valid : IsValidFibreSet N J' :=
    fun pe hpe => allFibrePairs_valid pe (Finset.mem_filter.mp hpe).1
  let B := fibreSet N J'
  -- Step 1: `A.card * B.card = N`
  have hcard_mul : A.card * B.card = N := by
    rw [hT1, card_fibreSet hJ'_valid, ← prod_inS_fibrePairs A]
    exact Finset.prod_filter_mul_prod_filter_not (allFibrePairs N)
      (fun pe => pe.1 ^ pe.2 ∈ cyclotomicDivisors N A) (fun pe => pe.1) ▸ prod_allFibrePairs
  -- Step 2: Every `d ∈ N.divisors.erase 1` satisfies `cyclotomic d ℤ ∣ maskPoly A * maskPoly B`
  have hdvd_all : ∀ d ∈ N.divisors.erase 1, cyclotomic d ℤ ∣ (maskPoly A * maskPoly B) := by
    intro d hd
    have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
    have hd_div : d ∈ N.divisors := Finset.mem_of_mem_erase hd
    have hd_dvd : d ∣ N := (Nat.mem_divisors.mp hd_div).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
    have hd_gt1 : 1 < d := by omega
    by_cases hex : ∃ p ∈ d.primeFactors, p ^ (d.factorization p) ∉ cyclotomicDivisors N A
    · rcases hex with ⟨p, hp_pf, hp_notS⟩
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp_pf
      have he1 : 1 ≤ d.factorization p :=
        (hp.pow_dvd_iff_le_factorization hd_pos.ne').mp (by simpa using hp_dvd_d)
      have he2 : d.factorization p ≤ N.factorization p :=
        (Nat.factorization_le_iff_dvd hd_pos.ne' hN.ne').mpr hd_dvd p
      have hmem_J' : (p, d.factorization p) ∈ J' :=
        Finset.mem_filter.mpr ⟨mem_allFibrePairs_iff.mpr ⟨hp, he1, he2⟩, hp_notS⟩
      exact dvd_mul_of_dvd_right (cyclotomic_dvd_maskPoly_fibreSet hJ'_valid hd_dvd hd_gt1 hmem_J') _
    · have hall : ∀ p ∈ d.primeFactors, p ^ (d.factorization p) ∈ cyclotomicDivisors N A := by
        intro p hp_pf
        by_contra hnot
        exact hex ⟨p, hp_pf, hnot⟩
      let T : Finset ℕ := d.primeFactors.image (fun p => p ^ (d.factorization p))
      have hT_sub : T ⊆ primePowerDivisors N A := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨p, hp_pf, rfl⟩
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp_pf
        have he1 : 1 ≤ d.factorization p :=
          (hp.pow_dvd_iff_le_factorization hd_pos.ne').mp (by simpa using hp_dvd_d)
        exact Finset.mem_filter.mpr ⟨hall p hp_pf, hp.isPrimePow.pow (by omega)⟩
      have hinj_T : ∀ p₁ ∈ d.primeFactors, ∀ p₂ ∈ d.primeFactors,
          p₁ ^ (d.factorization p₁) = p₂ ^ (d.factorization p₂) → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hpr1 := Nat.prime_of_mem_primeFactors hp₁
        have hpr2 := Nat.prime_of_mem_primeFactors hp₂
        have he1 : 1 ≤ d.factorization p₁ :=
          (hpr1.pow_dvd_iff_le_factorization hd_pos.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hp₁)
        have he2 : 1 ≤ d.factorization p₂ :=
          (hpr2.pow_dvd_iff_le_factorization hd_pos.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hp₂)
        calc p₁ = (p₁ ^ d.factorization p₁).minFac := (hpr1.pow_minFac (by omega)).symm
          _ = (p₂ ^ d.factorization p₂).minFac := by rw [heq]
          _ = p₂ := hpr2.pow_minFac (by omega)
      have hprod_T : ∏ s ∈ T, s = d := by
        unfold T
        rw [Finset.prod_image hinj_T]
        rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self hd_pos.ne')
      have hT_ne : T.Nonempty := by
        obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hd_ne1
        refine ⟨p ^ (d.factorization p), Finset.mem_image.mpr ⟨p, ?_, rfl⟩⟩
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, hd_pos.ne'⟩
      have hd_inS : d ∈ cyclotomicDivisors N A := by
        by_cases hcard1 : T.card = 1
        · rcases Finset.card_eq_one.mp hcard1 with ⟨s₀, hs₀⟩
          have hd_eq : d = s₀ := by rw [← hprod_T, hs₀, Finset.prod_singleton]
          have hs₀_mem : s₀ ∈ T := by rw [hs₀]; exact Finset.mem_singleton_self s₀
          rw [hd_eq]
          exact (Finset.mem_filter.mp (hT_sub hs₀_mem)).1
        · have hcard_pos : 0 < T.card := hT_ne.card_pos
          have hcard2 : 2 ≤ T.card := by omega
          have hpair : (T : Set ℕ).Pairwise (fun s₁ s₂ => s₁.minFac ≠ s₂.minFac) := by
            intro s₁ hs₁ s₂ hs₂ hne
            rcases Finset.mem_image.mp hs₁ with ⟨p₁, hp₁, rfl⟩
            rcases Finset.mem_image.mp hs₂ with ⟨p₂, hp₂, rfl⟩
            have hpr1 := Nat.prime_of_mem_primeFactors hp₁
            have hpr2 := Nat.prime_of_mem_primeFactors hp₂
            have he1 : 1 ≤ d.factorization p₁ :=
              (hpr1.pow_dvd_iff_le_factorization hd_pos.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hp₁)
            have he2 : 1 ≤ d.factorization p₂ :=
              (hpr2.pow_dvd_iff_le_factorization hd_pos.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hp₂)
            rw [hpr1.pow_minFac (by omega), hpr2.pow_minFac (by omega)]
            intro hp_eq
            exact hne (by rw [hp_eq])
          rw [← hprod_T]
          exact hT2 T hT_sub hcard2 hpair
      exact dvd_mul_of_dvd_left (Finset.mem_filter.mp hd_inS).2.2 _
  have hgeom_dvd : geomPoly ℤ N ∣ (maskPoly A * maskPoly B) := by
    unfold geomPoly
    rw [← prod_cyclotomic_eq_geom_sum hN ℤ]
    exact prod_cyclotomic_int_dvd
      (fun d hd => Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)) hdvd_all
  rcases hgeom_dvd with ⟨Q, hQ⟩
  -- Evaluate at `1` to see `eval 1 Q = 1`
  have hev1 : eval 1 Q = 1 := by
    have hev := congrArg (eval 1) hQ
    rw [eval_mul, eval_mul, eval_one_geomPoly] at hev
    have hA1 : eval 1 (maskPoly A) = (A.card : ℤ) := by simp [maskPoly, eval_finsetSum]
    have hB1 : eval 1 (maskPoly B) = (B.card : ℤ) := by simp [maskPoly, eval_finsetSum]
    rw [hA1, hB1] at hev
    have hAB : (A.card : ℤ) * (B.card : ℤ) = (N : ℤ) := by exact_mod_cast hcard_mul
    rw [hAB] at hev
    have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact mul_left_cancel₀ hN0 (by linarith)
  -- Deduce convolution `(conv 1_A 1_B) w = 1` for all `w : ZMod N`
  let indA : ZMod N → ℤ := fun x => if x ∈ A then 1 else 0
  let indB : ZMod N → ℤ := fun x => if x ∈ B then 1 else 0
  have hdvd1 := polyOfFun_mul_sub_conv_dvd indA indB
  rw [polyOfFun_indicator_eq_map_maskPoly, polyOfFun_indicator_eq_map_maskPoly] at hdvd1
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := by ext n; simp
  simp only [hid, Polynomial.map_id] at hdvd1
  have hdvd2 := geomPoly_mul_sub_eval_one_dvd (N := N) Q
  rw [← hQ, hev1, C_1, one_mul, ← polyOfFun_const_one_eq_geomPoly] at hdvd2
  have hdvd3 : ((X : ℤ[X]) ^ N - 1) ∣
      polyOfFun (fun w : ZMod N => (∑ u : ZMod N, indA u * indB (w - u)) - 1) := by
    have hdiff := dvd_sub hdvd2 hdvd1
    have hring : (maskPoly A * maskPoly B - polyOfFun (fun _ : ZMod N => (1 : ℤ))) -
        (maskPoly A * maskPoly B - polyOfFun (fun w => ∑ u : ZMod N, indA u * indB (w - u))) =
        polyOfFun (fun w => ∑ u : ZMod N, indA u * indB (w - u)) -
          polyOfFun (fun _ : ZMod N => (1 : ℤ)) := by ring
    rw [hring] at hdiff
    have hsub_eq : polyOfFun (fun w => ∑ u : ZMod N, indA u * indB (w - u)) -
        polyOfFun (fun _ : ZMod N => (1 : ℤ)) =
        polyOfFun (fun w : ZMod N => (∑ u : ZMod N, indA u * indB (w - u)) - 1) := by
      unfold polyOfFun
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_sub, sub_mul]
    rwa [hsub_eq] at hdiff
  have hzero := polyOfFun_eq_zero_of_dvd_X_pow_sub_one hdvd3
  refine ⟨B, (isTiling_iff_filter_card A B).mpr ?_⟩
  intro w
  have hw1 : (∑ u : ZMod N, indA u * indB (w - u)) = 1 := sub_eq_zero.mp (hzero w)
  have hcard_int : ((A.filter (fun a => w - a ∈ B)).card : ℤ) = 1 := by
    rw [← hw1]
    simp only [indA, indB, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Int.ofNat.inj hcard_int

/-- **Theorem 4 (Part 1 — `(T1)` from Anchored Cyclotomic Divisors)**:
Let `A ⊆ ZMod N` weakly tile `ZMod N`. If every `s ∈ S_N(A)` has a prime `p ∣ s` such that
`p^{v_p(s)} ∈ S_N(A)`, then `A` satisfies the Coven–Meyerowitz condition `(T1)`. -/
theorem satisfiesT1_of_anchored_divisors {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A)
    (hanc : ∀ s ∈ cyclotomicDivisors N A,
      ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ^ (s.factorization p) ∈ cyclotomicDivisors N A) :
    SatisfiesT1 N A := by
  let J := (allFibrePairs N).filter (fun pe => pe.1 ^ pe.2 ∈ cyclotomicDivisors N A)
  have hJ_valid : IsValidFibreSet N J :=
    fun pe hpe => allFibrePairs_valid pe (Finset.mem_filter.mp hpe).1
  have hcov : ∀ s ∈ cyclotomicDivisors N A, ∃ p : ℕ, (p, s.factorization p) ∈ J := by
    intro s hs
    rcases hanc s hs with ⟨p, hp, hp_dvd_s, hpe_inS⟩
    have hs_dvd : s ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
    have hs_pos : 0 < s := by
      have hgt1 := (Finset.mem_filter.mp hs).2.1
      omega
    have he1 : 1 ≤ s.factorization p :=
      (hp.pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hp_dvd_s)
    have he2 : s.factorization p ≤ N.factorization p :=
      (Nat.factorization_le_iff_dvd hs_pos.ne' (NeZero.ne N)).mpr hs_dvd p
    exact ⟨p, Finset.mem_filter.mpr ⟨mem_allFibrePairs_iff.mpr ⟨hp, he1, he2⟩, hpe_inS⟩⟩
  have hle : A.card ≤ ∏ s ∈ primePowerDivisors N A, s.minFac := by
    rw [← prod_inS_fibrePairs A]
    exact fibre_cover_card_le hw hJ_valid hcov
  have hdvd : (∏ s ∈ primePowerDivisors N A, s.minFac) ∣ A.card :=
    primePowerDivisors_prod_dvd_card A
  have hA_pos : 0 < A.card := (weaklyTiles_nonempty hw).card_pos
  exact le_antisymm hle (Nat.le_of_dvd hA_pos hdvd)

/-- **Theorem 4 (Part 2 — Prime-Power Size Implies Proper Tiling, General `p ^ k` Form)**:
Under the hypotheses of Theorem 4, if `|A| = p ^ k` for some prime `p` and `k : ℕ`,
then `A` properly tiles `ZMod N`. -/
theorem tiles_of_anchored_divisors_and_prime_pow_card {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A)
    (hanc : ∀ s ∈ cyclotomicDivisors N A,
      ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ^ (s.factorization p) ∈ cyclotomicDivisors N A)
    (hpp : ∃ p k : ℕ, p.Prime ∧ A.card = p ^ k) :
    Tiles N A := by
  have hT1 : SatisfiesT1 N A := satisfiesT1_of_anchored_divisors hw hanc
  rcases hpp with ⟨p, k, hp, hcard⟩
  have hT2 : SatisfiesT2 N A := by
    intro T hT_sub hT_card2 hT_pair
    -- Every `s ∈ primePowerDivisors N A` has `s.minFac = p`, so `2 ≤ T.card` is impossible!
    have hall_p : ∀ s ∈ T, s.minFac = p := by
      intro s hs
      have hs_pp : IsPrimePow s := (Finset.mem_filter.mp (hT_sub hs)).2
      have hq : s.minFac.Prime := minFac_prime_of_isPrimePow hs_pp
      have hq_dvd_prod : s.minFac ∣ ∏ t ∈ primePowerDivisors N A, t.minFac :=
        Finset.dvd_prod_of_mem _ (hT_sub hs)
      rw [← hT1, hcard] at hq_dvd_prod
      have hq_dvd_p : s.minFac ∣ p := hq.dvd_of_dvd_pow hq_dvd_prod
      exact ((hp.dvd_iff_eq hq.ne_one).mp hq_dvd_p).symm
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have hmin_ne := hT_pair hs₁ hs₂ hne
    exact False.elim (hmin_ne ((hall_p s₁ hs₁).trans (hall_p s₂ hs₂).symm))
  exact tiles_of_satisfies_coven_meyerowitz hT1 hT2

/-- **Theorem 4 (Part 2 — `IsPrimePow |A|` Form)**:
Under the hypotheses of Theorem 4, if `IsPrimePow A.card`, then `A` properly tiles `ZMod N`. -/
theorem tiles_of_anchored_divisors_and_isPrimePow_card {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A)
    (hanc : ∀ s ∈ cyclotomicDivisors N A,
      ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ^ (s.factorization p) ∈ cyclotomicDivisors N A)
    (hpp : IsPrimePow A.card) :
    Tiles N A :=
  tiles_of_anchored_divisors_and_prime_pow_card hw hanc
    ⟨A.card.minFac, A.card.factorization A.card.minFac,
      minFac_prime_of_isPrimePow hpp, hpp.minFac_pow_factorization_eq.symm⟩

/-- **Corollary 5**: Every weak tile of `ZMod (p ^ m)` (`p` prime) properly tiles `ZMod (p ^ m)`. -/
theorem tiles_of_weaklyTiles_prime_pow_modulus {p m : ℕ} (hp : p.Prime)
    (A : Finset (ZMod (p ^ m))) (hw : WeaklyTiles (p ^ m) A) :
    Tiles (p ^ m) A := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hanc : ∀ s ∈ cyclotomicDivisors (p ^ m) A,
      ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ q ^ (s.factorization q) ∈ cyclotomicDivisors (p ^ m) A := by
    intro s hs
    have hs_filt := Finset.mem_filter.mp hs
    have hs_dvd : s ∣ p ^ m := (Nat.mem_divisors.mp hs_filt.1).1
    have hs_gt1 : 1 < s := hs_filt.2.1
    rcases (Nat.dvd_prime_pow hp).mp hs_dvd with ⟨k, -, rfl⟩
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, pow_zero] at hs_gt1
      omega
    refine ⟨p, hp, dvd_pow_self p (by omega), ?_⟩
    rw [hp.factorization_pow, Finsupp.single_eq_same]
    exact hs
  have hT1 : SatisfiesT1 (p ^ m) A := satisfiesT1_of_anchored_divisors hw hanc
  have hpp : ∃ q k : ℕ, q.Prime ∧ A.card = q ^ k := by
    refine ⟨p, (primePowerDivisors (p ^ m) A).card, hp, ?_⟩
    rw [hT1]
    calc (∏ s ∈ primePowerDivisors (p ^ m) A, s.minFac)
        = ∏ _s ∈ primePowerDivisors (p ^ m) A, p := by
            refine Finset.prod_congr rfl (fun s hs => ?_)
            have hs_S := (Finset.mem_filter.mp hs).1
            have hs_dvd : s ∣ p ^ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs_S).1).1
            have hs_gt1 : 1 < s := (Finset.mem_filter.mp hs_S).2.1
            rcases (Nat.dvd_prime_pow hp).mp hs_dvd with ⟨k, -, rfl⟩
            have hk1 : 1 ≤ k := by
              by_contra hk0
              have hk_eq : k = 0 := by omega
              rw [hk_eq, pow_zero] at hs_gt1
              omega
            exact hp.pow_minFac (by omega)
      _ = p ^ (primePowerDivisors (p ^ m) A).card := Finset.prod_const p
  exact tiles_of_anchored_divisors_and_prime_pow_card hw hanc hpp

end TruthMines.Results.WeakTilingSmallIntegerSets
