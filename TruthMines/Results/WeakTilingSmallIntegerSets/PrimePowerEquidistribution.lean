module

public import TruthMines.Results.WeakTilingSmallIntegerSets.FibreCovers

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.WeakTilingSmallIntegerSets

open scoped BigOperators Classical
open Polynomial

/-! ## 8. Universal `expand` Slice Lemma, Fact (F4), and Fact (F5) Descent -/

/-- **Universal `expand` Slice Lemma**:
If `0 < m`, `0 < k`, and `R u ∈ ℚ[X]` (`u < k`) each satisfy `R u = 0 ∨ (R u).natDegree < φ(m)`,
then `(expand ℚ k) (Φ_m) ∣ ∑_{u < k} X^u * (expand ℚ k) (R u)` forces `R u = 0` for all `u < k`. -/
lemma expand_cyclotomic_dvd_slices_eq_zero {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (R : ℕ → ℚ[X])
    (hdeg : ∀ u ∈ Finset.range k, R u = 0 ∨ (R u).natDegree < m.totient)
    (hdvd : (expand ℚ k) (cyclotomic m ℚ) ∣
      ∑ u ∈ Finset.range k, (X : ℚ[X]) ^ u * (expand ℚ k) (R u)) :
    ∀ u ∈ Finset.range k, R u = 0 := by
  set F : ℚ[X] := ∑ u ∈ Finset.range k, (X : ℚ[X]) ^ u * (expand ℚ k) (R u) with hF_def
  have hphi_pos : 0 < m.totient := Nat.totient_pos.mpr hm
  have hkm_pos : 0 < k * m.totient := Nat.mul_pos hk hphi_pos
  have hk_le : k ≤ k * m.totient := Nat.le_mul_of_pos_right k hphi_pos
  have hF_deg : F.natDegree ≤ k * m.totient - 1 := by
    rw [hF_def]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun u hu => ?_⟩
    have hu_lt : u < k := Finset.mem_range.mp hu
    rcases hdeg u hu with h0 | hlt
    · simp [h0]
    · by_cases hR0 : R u = 0
      · simp [hR0]
      · refine (natDegree_mul_le).trans ?_
        rw [natDegree_X_pow, natDegree_expand, mul_comm _ k]
        have hle1 : (R u).natDegree ≤ m.totient - 1 := by omega
        have hmul_le : k * (R u).natDegree ≤ k * (m.totient - 1) := Nat.mul_le_mul_left k hle1
        have hdist : k * (m.totient - 1) = k * m.totient - k := by
          simpa using Nat.mul_sub_left_distrib k m.totient 1
        omega
  have hF0 : F = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hdvd hne
    rw [natDegree_expand, natDegree_cyclotomic, mul_comm _ k] at hle
    omega
  intro u₀ hu₀
  have hu₀_lt : u₀ < k := Finset.mem_range.mp hu₀
  ext d
  rw [coeff_zero]
  have hc := congrArg (fun P : ℚ[X] => P.coeff (u₀ + k * d)) hF0
  rw [hF_def] at hc
  simp only [finsetSum_coeff, coeff_zero] at hc
  rw [Finset.sum_eq_single u₀] at hc
  · have hle_add : u₀ ≤ u₀ + k * d := Nat.le_add_right u₀ (k * d)
    rw [mul_comm (X ^ u₀), coeff_mul_X_pow'] at hc
    simp only [hle_add, ↓reduceIte, Nat.add_sub_cancel_left, coeff_expand hk] at hc
    have hdvd_kd : k ∣ k * d := dvd_mul_right k d
    simp only [hdvd_kd, ↓reduceIte, Nat.mul_div_cancel_left d hk] at hc
    exact hc
  · intro u hu hne
    have hu_lt : u < k := Finset.mem_range.mp hu
    rw [mul_comm (X ^ u), coeff_mul_X_pow']
    split_ifs with hle_u
    · rw [coeff_expand hk]
      have hnot_dvd : ¬ (k ∣ (u₀ + k * d - u)) := by
        rintro ⟨q, hq⟩
        have hmod := congrArg (· % k) hq
        have hlhs : (u₀ + k * d - u) % k = (u₀ + k - u) % k := by
          by_cases hd0 : d = 0
          · subst hd0
            have hle0 : u ≤ u₀ := by simpa using hle_u
            have h1 : u₀ - u < k := by omega
            have h2 : (u₀ + k - u) = (u₀ - u) + k := by omega
            rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt h1, h2, Nat.add_mod_right,
                Nat.mod_eq_of_lt h1]
          · have hdecomp : u₀ + k * d - u = (u₀ + k - u) + k * (d - 1) := by
              have hk1 : k * d = k + k * (d - 1) := by
                conv_lhs => rw [show d = 1 + (d - 1) by omega]
                ring
              omega
            rw [hdecomp, Nat.add_mul_mod_self_left]
        have hrhs : (k * q) % k = 0 := Nat.mul_mod_right k q
        rw [hlhs, hrhs] at hmod
        by_cases hcmp : u ≤ u₀
        · have hlt_diff : u₀ - u < k := by omega
          have h2 : u₀ + k - u = (u₀ - u) + k := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_diff] at hmod
          exact hne (by omega)
        · have hlt_diff : 0 < u₀ + k - u ∧ u₀ + k - u < k := by omega
          rw [Nat.mod_eq_of_lt hlt_diff.2] at hmod
          omega
      simp only [hnot_dvd, ↓reduceIte]
    · rfl
  · intro habs; exact False.elim (habs hu₀)

/-- Helper: a polynomial `C_r` of degree `< p` (`p` prime) is divisible by `Φ_p(X) = ∑_{q<p} X^q`
in `ℚ[X]` if and only if all its coefficients `0, ..., p - 1` are equal. -/
lemma cyclotomic_prime_dvd_of_deg_lt_iff {p : ℕ} (hp : p.Prime) (f : ℕ → ℚ) :
    cyclotomic p ℚ ∣ (∑ q ∈ Finset.range p, C (f q) * (X : ℚ[X]) ^ q) ↔
      ∀ q₁ < p, ∀ q₂ < p, f q₁ = f q₂ := by
  set P : ℚ[X] := ∑ q ∈ Finset.range p, C (f q) * (X : ℚ[X]) ^ q with hP_def
  have : Fact p.Prime := ⟨hp⟩
  have hPhi : cyclotomic p ℚ = ∑ q ∈ Finset.range p, (X : ℚ[X]) ^ q :=
    cyclotomic_prime ℚ p
  have hP_coeff : ∀ q < p, P.coeff q = f q := by
    intro q hq
    rw [hP_def]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro habs; exact False.elim (habs (Finset.mem_range.mpr hq))
  constructor
  · rintro ⟨Q, hQ⟩
    by_cases hQ0 : Q = 0
    · intro q₁ hq₁ q₂ hq₂
      rw [hQ0, mul_zero] at hQ
      have h1 := hP_coeff q₁ hq₁
      have h2 := hP_coeff q₂ hq₂
      rw [hQ, coeff_zero] at h1 h2
      rw [← h1, ← h2]
    · have hP_deg : P.natDegree ≤ p - 1 := by
        rw [hP_def]
        refine (natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun q hq => ?_⟩
        refine (natDegree_C_mul_X_pow_le _ _).trans ?_
        have hlt := Finset.mem_range.mp hq
        omega
      have hPhi0 : cyclotomic p ℚ ≠ 0 := (cyclotomic.monic p ℚ).ne_zero
      have hmul_deg : (cyclotomic p ℚ * Q).natDegree = (p - 1) + Q.natDegree := by
        rw [natDegree_mul hPhi0 hQ0, natDegree_cyclotomic, Nat.totient_prime hp]
      rw [← hQ] at hmul_deg
      have hQ_deg0 : Q.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hQ_deg0] at hQ
      have hcoeff_all : ∀ q < p, P.coeff q = Q.coeff 0 := by
        intro q hq
        rw [hQ, hPhi, mul_comm, C_mul', coeff_smul, finsetSum_coeff]
        simp only [coeff_X_pow, smul_eq_mul]
        rw [Finset.sum_eq_single q]
        · simp
        · intro b _ hne; simp [Ne.symm hne]
        · intro habs; exact False.elim (habs (Finset.mem_range.mpr hq))
      intro q₁ hq₁ q₂ hq₂
      rw [← hP_coeff q₁ hq₁, ← hP_coeff q₂ hq₂, hcoeff_all q₁ hq₁, hcoeff_all q₂ hq₂]
  · intro hall
    refine ⟨C (f 0), ?_⟩
    rw [hP_def, hPhi, mul_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [hall q (Finset.mem_range.mp hq) 0 hp.pos]

/-- **(F4) Prime-Power Equidistribution**:
For prime `p` and `e ≥ 1`, `Φ_{p^e}(X) ∣ ∑_{a ∈ B} X^{g a}` in `ℤ[X]` if and only if each residue
class modulo `p^{e-1}` splits into `p` equal-sized residue classes modulo `p^e`. -/
theorem cyclotomic_prime_pow_dvd_iff_equidistributed {α : Type*} (B : Finset α) (g : α → ℕ)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    cyclotomic (p ^ e) ℤ ∣ (∑ a ∈ B, (X : ℤ[X]) ^ (g a)) ↔
      ∀ r < p ^ (e - 1), ∀ q₁ < p, ∀ q₂ < p,
        (B.filter (fun a => g a % (p ^ e) = r + q₁ * p ^ (e - 1))).card =
        (B.filter (fun a => g a % (p ^ e) = r + q₂ * p ^ (e - 1))).card := by
  let K := p ^ (e - 1)
  have hK_pos : 0 < K := pow_pos hp.pos (e - 1)
  have hpe_eq : p ^ e = p * K := by
    dsimp [K]
    have he1 : e = (e - 1) + 1 := by omega
    conv_lhs => rw [he1, pow_succ']
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  -- Expand `Φ_{p^e}(X) = (expand ℚ K) (Φ_p(X))`!
  have hPhi_exp : cyclotomic (p ^ e) ℚ = (expand ℚ K) (cyclotomic p ℚ) := by
    have hind : ∀ t : ℕ, cyclotomic (p ^ (t + 1)) ℚ = (expand ℚ (p ^ t)) (cyclotomic p ℚ) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hmul : p ^ (t + 2) = p ^ (t + 1) * p := by rw [pow_succ]
        rw [hmul, ← cyclotomic_expand_eq_cyclotomic hp (dvd_pow_self p (by omega)) ℚ, ih,
            expand_expand, ← pow_succ']
    have he_sub : (e - 1) + 1 = e := by omega
    simpa [K, he_sub] using hind (e - 1)
  -- Reduce `(∑ a ∈ B, X^{g a})` modulo `X^{p^e} - 1` into `∑_{r < K} X^r * expand K (C_r)`
  let count (r q : ℕ) : ℚ :=
    ((B.filter (fun a => g a % (p ^ e) = r + q * K)).card : ℚ)
  let Cr (r : ℕ) : ℚ[X] := ∑ q ∈ Finset.range p, C (count r q) * (X : ℚ[X]) ^ q
  have hmod_pe : ((X : ℚ[X]) ^ (p ^ e) - 1) ∣
      ((∑ a ∈ B, (X : ℚ[X]) ^ (g a)) -
        ∑ r ∈ Finset.range K, (X : ℚ[X]) ^ r * (expand ℚ K) (Cr r)) := by
    -- Step A: `X^{p^e} - 1` divides `∑_{a ∈ B} (X^{g a} - X^{g a % p^e})`
    have hstepA : ((X : ℚ[X]) ^ (p ^ e) - 1) ∣
        ((∑ a ∈ B, (X : ℚ[X]) ^ (g a)) - ∑ a ∈ B, (X : ℚ[X]) ^ (g a % (p ^ e))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum (fun a _ => ?_)
      have hdm : (g a % p ^ e) + p ^ e * (g a / p ^ e) = g a := by
        rw [add_comm]; exact Nat.div_add_mod (g a) (p ^ e)
      have hpow_g : (X : ℚ[X]) ^ (g a) =
          (X : ℚ[X]) ^ (g a % p ^ e) * ((X : ℚ[X]) ^ (p ^ e)) ^ (g a / p ^ e) := by
        rw [← pow_mul, ← pow_add, hdm]
      rcases sub_one_dvd_pow_sub_one ((X : ℚ[X]) ^ (p ^ e)) (g a / p ^ e) with ⟨Q, hQ⟩
      refine ⟨X ^ (g a % p ^ e) * Q, ?_⟩
      rw [hpow_g]
      calc X ^ (g a % p ^ e) * (X ^ p ^ e) ^ (g a / p ^ e) - X ^ (g a % p ^ e)
          = X ^ (g a % p ^ e) * ((X ^ p ^ e) ^ (g a / p ^ e) - 1) := by ring
        _ = (X ^ p ^ e - 1) * (X ^ (g a % p ^ e) * Q) := by rw [hQ]; ring
    -- Step B: `∑_{a ∈ B} X^{g a % p^e} = ∑_{r < K} X^r * expand K (Cr r)` identically!
    have hstepB : (∑ a ∈ B, (X : ℚ[X]) ^ (g a % (p ^ e))) =
        ∑ r ∈ Finset.range K, (X : ℚ[X]) ^ r * (expand ℚ K) (Cr r) := by
      -- Partition `B` by `c = g a % p^e < p * K`
      have hpart : (∑ a ∈ B, (X : ℚ[X]) ^ (g a % (p ^ e))) =
          ∑ c ∈ Finset.range (p ^ e),
            C ((B.filter (fun a => g a % (p ^ e) = c)).card : ℚ) * (X : ℚ[X]) ^ c := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => g a % (p ^ e))
          (fun a _ => Finset.mem_range.mpr (Nat.mod_lt (g a) hpe_pos))]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have hfg : ∑ a ∈ B.filter (fun a => g a % (p ^ e) = c), (X : ℚ[X]) ^ (g a % (p ^ e)) =
            ∑ _a ∈ B.filter (fun a => g a % (p ^ e) = c), (X : ℚ[X]) ^ c :=
          Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2])
        rw [hfg, Finset.sum_const, nsmul_eq_mul, map_natCast]
      rw [hpart]
      -- Reindex `c ∈ range (p * K)` as `r + q * K` (`r < K, q < p`)
      have hbij : (∑ r ∈ Finset.range K, (X : ℚ[X]) ^ r * (expand ℚ K) (Cr r)) =
          ∑ r ∈ Finset.range K, ∑ q ∈ Finset.range p,
            C (count r q) * (X : ℚ[X]) ^ (r + q * K) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp [Cr]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, mul_comm K q,
            ← mul_assoc, mul_comm (X ^ r) (C _), mul_assoc, ← pow_add]
      rw [hbij, ← Finset.sum_product']
      refine Finset.sum_bij (fun c _ => (c % K, c / K)) ?_ ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_range, hpe_eq] at hc
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.mod_lt c hK_pos, (Nat.div_lt_iff_lt_mul hK_pos).mpr hc⟩
      · intro c₁ _ c₂ _ h
        rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨hm, hd⟩
        calc c₁ = K * (c₁ / K) + c₁ % K := (Nat.div_add_mod c₁ K).symm
          _ = K * (c₂ / K) + c₂ % K := by rw [hm, hd]
          _ = c₂ := Nat.div_add_mod c₂ K
      · rintro ⟨r, q⟩ hrq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrq
        refine ⟨r + q * K, ?_, ?_⟩
        · rw [Finset.mem_range, hpe_eq]; nlinarith
        · ext
          · dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrq.1]
          · dsimp; rw [Nat.add_mul_div_right _ _ hK_pos, Nat.div_eq_of_lt hrq.1, zero_add]
      · intro c _
        dsimp [count]
        have hce : c % K + (c / K) * K = c := by
          rw [mul_comm (c / K) K, add_comm]; exact Nat.div_add_mod c K
        rw [hce]
    rwa [← hstepB]
  have hPhi_XN : cyclotomic (p ^ e) ℚ ∣ ((X : ℚ[X]) ^ (p ^ e) - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hpe_pos ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl _, hpe_pos.ne'⟩)
  have hdiff_Phi : cyclotomic (p ^ e) ℚ ∣
      ((∑ a ∈ B, (X : ℚ[X]) ^ (g a)) -
        ∑ r ∈ Finset.range K, (X : ℚ[X]) ^ r * (expand ℚ K) (Cr r)) :=
    dvd_trans hPhi_XN hmod_pe
  rw [cyclotomic_int_dvd_iff_rat]
  have hmap_sum : (∑ a ∈ B, (X : ℤ[X]) ^ (g a)).map (Int.castRingHom ℚ) =
      ∑ a ∈ B, (X : ℚ[X]) ^ (g a) := by
    simp [Polynomial.map_sum]
  rw [hmap_sum]
  have hdvd_iff_sum : (cyclotomic (p ^ e) ℚ ∣ ∑ a ∈ B, (X : ℚ[X]) ^ (g a)) ↔
      (cyclotomic (p ^ e) ℚ ∣ ∑ r ∈ Finset.range K, (X : ℚ[X]) ^ r * (expand ℚ K) (Cr r)) := by
    constructor
    · intro h; simpa using dvd_sub h hdiff_Phi
    · intro h; simpa using dvd_add hdiff_Phi h
  rw [hdvd_iff_sum, hPhi_exp]
  constructor
  · intro hdvd_exp
    -- Take remainder `Rr r := Cr r %ₘ cyclotomic p ℚ` of degree `< φ(p) = p - 1`
    let Rr (r : ℕ) : ℚ[X] := Cr r %ₘ cyclotomic p ℚ
    have hmon_p : (cyclotomic p ℚ).Monic := cyclotomic.monic p ℚ
    have hRr_deg : ∀ r ∈ Finset.range K, Rr r = 0 ∨ (Rr r).natDegree < p.totient := by
      intro r _
      by_cases h0 : Rr r = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        have hlt_deg : (Rr r).degree < (cyclotomic p ℚ).degree :=
          degree_modByMonic_lt (Cr r) hmon_p
        have h1 : (Rr r).natDegree < (cyclotomic p ℚ).natDegree :=
          (Nat.cast_lt (α := WithBot ℕ)).mp (by
            rwa [degree_eq_natDegree h0, degree_eq_natDegree hmon_p.ne_zero] at hlt_deg)
        rwa [natDegree_cyclotomic] at h1
    have hdvd_Rr : (expand ℚ K) (cyclotomic p ℚ) ∣
        ∑ r ∈ Finset.range K, (X : ℚ[X]) ^ r * (expand ℚ K) (Rr r) := by
      have hdiff_r : (expand ℚ K) (cyclotomic p ℚ) ∣
          (∑ r ∈ Finset.range K, (X : ℚ[X]) ^ r * (expand ℚ K) (Cr r) -
           ∑ r ∈ Finset.range K, (X : ℚ[X]) ^ r * (expand ℚ K) (Rr r)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum (fun r _ => ?_)
        rw [← mul_sub, ← map_sub]
        refine dvd_mul_of_dvd_right ?_ _
        have hmod_sub : cyclotomic p ℚ ∣ (Cr r - Rr r) := by
          dsimp [Rr]
          refine ⟨Cr r /ₘ cyclotomic p ℚ, ?_⟩
          have hdiv : Cr r %ₘ cyclotomic p ℚ + cyclotomic p ℚ * (Cr r /ₘ cyclotomic p ℚ) = Cr r :=
            modByMonic_add_div (Cr r) (cyclotomic p ℚ)
          calc Cr r - Cr r %ₘ cyclotomic p ℚ
              = (Cr r %ₘ cyclotomic p ℚ + cyclotomic p ℚ * (Cr r /ₘ cyclotomic p ℚ)) -
                  Cr r %ₘ cyclotomic p ℚ := by rw [hdiv]
            _ = cyclotomic p ℚ * (Cr r /ₘ cyclotomic p ℚ) := by ring
        rcases hmod_sub with ⟨Q, hQ⟩
        exact ⟨(expand ℚ K) Q, by rw [hQ, map_mul]⟩
      simpa using dvd_sub hdvd_exp hdiff_r
    have hall_zero := expand_cyclotomic_dvd_slices_eq_zero hp.pos hK_pos Rr hRr_deg hdvd_Rr
    intro r hr q₁ hq₁ q₂ hq₂
    have hRr0 : Cr r %ₘ cyclotomic p ℚ = 0 := hall_zero r (Finset.mem_range.mpr hr)
    have hPhi_Cr : cyclotomic p ℚ ∣ Cr r := (modByMonic_eq_zero_iff_dvd hmon_p).mp hRr0
    have heq_rat := (cyclotomic_prime_dvd_of_deg_lt_iff hp (count r)).mp hPhi_Cr q₁ hq₁ q₂ hq₂
    exact Nat.cast_injective (R := ℚ) heq_rat
  · intro hall
    refine Finset.dvd_sum (fun r hr => ?_)
    refine dvd_mul_of_dvd_right ?_ _
    have hPhi_Cr : cyclotomic p ℚ ∣ Cr r := by
      refine (cyclotomic_prime_dvd_of_deg_lt_iff hp (count r)).mpr (fun q₁ hq₁ q₂ hq₂ => ?_)
      dsimp [count]
      exact_mod_cast hall r (Finset.mem_range.mp hr) q₁ hq₁ q₂ hq₂
    rcases hPhi_Cr with ⟨Q, hQ⟩
    exact ⟨(expand ℚ K) Q, by rw [hQ, map_mul]⟩

/-! ## 9. Fact (F5): Periodicity & Descent to `N' = lcm(S_N(A))` -/

theorem weaklyTiles_descent_lcm {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hw : WeaklyTiles N A) :
    let N' := (cyclotomicDivisors N A).lcm id
    ∃ (hN'_dvd : N' ∣ N) (hN'_pos : 0 < N'),
      letI : NeZero N' := ⟨hN'_pos.ne'⟩
      let π : ZMod N →+* ZMod N' := ZMod.castHom hN'_dvd (ZMod N')
      Set.InjOn π (A : Set (ZMod N)) ∧
      WeaklyTiles N' (A.image π) ∧
      cyclotomicDivisors N' (A.image π) = cyclotomicDivisors N A ∧
      (Tiles N' (A.image π) → Tiles N A) := by
  have hN : 0 < N := NeZero.pos N
  let S := cyclotomicDivisors N A
  let N' := S.lcm id
  have hN'_dvd : N' ∣ N := by
    refine Finset.lcm_dvd (fun s hs => ?_)
    exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
  have hN'_pos : 0 < N' := Nat.pos_of_dvd_of_pos hN'_dvd hN
  have : NeZero N' := ⟨hN'_pos.ne'⟩
  let π : ZMod N →+* ZMod N' := ZMod.castHom hN'_dvd (ZMod N')
  refine ⟨hN'_dvd, hN'_pos, ?_⟩
  rcases hw with ⟨y, hy⟩
  obtain ⟨-, hQS_dvd⟩ := weakTiling_sum_and_nonS_dvd hy
  let k := N / N'
  have hk_mul : N' * k = N := Nat.mul_div_cancel' hN'_dvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, mul_zero] at hk_mul
      exact False.elim (hN.ne' hk_mul.symm)
    · exact hpos
  let repPoly : ℝ[X] := ∑ j ∈ Finset.range k, (X : ℝ[X]) ^ (j * N')
  have hrep_mul : ((X : ℝ[X]) ^ N' - 1) * repPoly = (X : ℝ[X]) ^ N - 1 := by
    dsimp [repPoly]
    have h1 : (∑ j ∈ Finset.range k, ((X : ℝ[X]) ^ N') ^ j) * ((X : ℝ[X]) ^ N' - 1) =
        ((X : ℝ[X]) ^ N') ^ k - 1 := geom_sum_mul ((X : ℝ[X]) ^ N') k
    have h2 : (∑ j ∈ Finset.range k, (X : ℝ[X]) ^ (j * N')) =
        ∑ j ∈ Finset.range k, ((X : ℝ[X]) ^ N') ^ j :=
      Finset.sum_congr rfl (fun j _ => by rw [mul_comm j N', pow_mul])
    rw [mul_comm, h2, h1, ← pow_mul, hk_mul]
  have hN'_sub_N : N'.divisors ⊆ N.divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hN'_dvd, hN.ne'⟩
  have hXN'_ne0 : ((X : ℝ[X]) ^ N' - 1) ≠ 0 := by
    have hX1 : ((X : ℝ[X]) ^ N' - 1) = X ^ N' - C 1 := by simp
    rw [hX1]
    exact (monic_X_pow_sub_C (1 : ℝ) hN'_pos.ne').ne_zero
  have hrep_eq_prod : repPoly = ∏ d ∈ N.divisors \ N'.divisors, cyclotomic d ℝ := by
    have hprod_split := Finset.prod_sdiff hN'_sub_N (f := fun d => cyclotomic d ℝ)
    rw [prod_cyclotomic_eq_X_pow_sub_one hN'_pos ℝ,
        prod_cyclotomic_eq_X_pow_sub_one hN ℝ, mul_comm] at hprod_split
    exact mul_left_cancel₀ hXN'_ne0 (hrep_mul.trans hprod_split.symm)
  have hdiff_sub_Sc : N.divisors \ N'.divisors ⊆ (N.divisors.erase 1) \ S := by
    intro d hd
    rcases Finset.mem_sdiff.mp hd with ⟨hdN, hd_notN'⟩
    have hd_not_dvd : ¬ (d ∣ N') := fun h => hd_notN' (Nat.mem_divisors.mpr ⟨h, hN'_pos.ne'⟩)
    have hd_ne1 : d ≠ 1 := fun h => hd_not_dvd (h ▸ one_dvd N')
    have hd_notS : d ∉ S := fun h => hd_not_dvd (Finset.dvd_lcm h)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hd_ne1, hdN⟩, hd_notS⟩
  have hrep_dvd_y : repPoly ∣ polyOfFun y := by
    refine dvd_trans ?_ hQS_dvd
    rw [hrep_eq_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun d => cyclotomic d ℝ) hdiff_sub_Sc
  rcases hrep_dvd_y with ⟨R, hR⟩
  have hy_poly_ne0 : polyOfFun y ≠ 0 := by
    intro h0
    have hc0 := coeff_polyOfFun_val y 0
    rw [h0, coeff_zero, hy.2.1] at hc0
    norm_num at hc0
  have hR_ne0 : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hy_poly_ne0 hR
  have hrep_ne0 : repPoly ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hR; exact hy_poly_ne0 hR
  have hrep_deg : repPoly.natDegree = N - N' := by
    have hmul_deg := congrArg natDegree hrep_mul
    rw [natDegree_mul hXN'_ne0 hrep_ne0] at hmul_deg
    have h1 : ((X : ℝ[X]) ^ N' - 1).natDegree = N' := by
      have hx : ((X : ℝ[X]) ^ N' - 1) = X ^ N' - C 1 := by simp
      rw [hx, natDegree_X_pow_sub_C]
    have h2 : ((X : ℝ[X]) ^ N - 1).natDegree = N := by
      have hx : ((X : ℝ[X]) ^ N - 1) = X ^ N - C 1 := by simp
      rw [hx, natDegree_X_pow_sub_C]
    rw [h1, h2] at hmul_deg
    have hle : N' ≤ N := Nat.le_of_dvd hN hN'_dvd
    omega
  have hy_deg : (polyOfFun y).natDegree ≤ N - 1 := by
    unfold polyOfFun
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun b _ => (natDegree_C_mul_X_pow_le _ _).trans ?_⟩
    have hb := ZMod.val_lt b
    omega
  have hR_deg : R.natDegree ≤ N' - 1 := by
    have h1 : (polyOfFun y).natDegree = repPoly.natDegree + R.natDegree := by
      rw [hR, natDegree_mul hrep_ne0 hR_ne0]
    omega
  -- Show `π x = ((x.val : ℕ) : ZMod N')` and `(π x).val = x.val % N'`
  have hπ_val : ∀ x : ZMod N, (π x).val = x.val % N' := by
    intro x
    have hcast : π x = ((x.val : ℕ) : ZMod N') := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact map_natCast π x.val
    rw [hcast, ZMod.val_natCast]
  -- Show `y x = R.coeff (π x).val` for every `x : ZMod N`
  have hy_eq_R : ∀ x : ZMod N, y x = R.coeff (π x).val := by
    intro x
    rw [← coeff_polyOfFun_val y x, hR, hπ_val x]
    let q := x.val / N'
    let r := x.val % N'
    have hxr : x.val = q * N' + r := by
      dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
    have hq_lt : q < k := by
      dsimp [q]
      exact (Nat.div_lt_iff_lt_mul hN'_pos).mpr (by rw [mul_comm, hk_mul]; exact ZMod.val_lt x)
    have hr_lt : r < N' := Nat.mod_lt x.val hN'_pos
    change (repPoly * R).coeff x.val = R.coeff r
    rw [hxr]
    dsimp [repPoly]
    rw [Finset.sum_mul, finsetSum_coeff]
    rw [Finset.sum_eq_single q]
    · have hle_q : q * N' ≤ q * N' + r := Nat.le_add_right _ _
      rw [mul_comm (X ^ (q * N')), coeff_mul_X_pow']
      simp only [hle_q, ↓reduceIte, Nat.add_sub_cancel_left]
    · intro j hj hne
      have hj_lt : j < k := Finset.mem_range.mp hj
      rw [mul_comm (X ^ (j * N')), coeff_mul_X_pow']
      split_ifs with hle_j
      · have hj_lt_q : j < q := by
          by_contra hge
          have hjq : q + 1 ≤ j := by omega
          have hmul_ge : (q + 1) * N' ≤ j * N' := Nat.mul_le_mul_right N' hjq
          have h1 : (q + 1) * N' = q * N' + N' := by ring
          omega
        have hdiff_ge : N' ≤ q * N' + r - j * N' := by
          have hjq : j + 1 ≤ q := by omega
          have hmul_ge : (j + 1) * N' ≤ q * N' := Nat.mul_le_mul_right N' hjq
          have h1 : (j + 1) * N' = j * N' + N' := by ring
          omega
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
    · intro habs; exact False.elim (habs (Finset.mem_range.mpr hq_lt))
  -- Step 2: `π` is injective on `A`
  have hinj_A : Set.InjOn π (A : Set (ZMod N)) := by
    intro a₁ ha₁ a₂ ha₂ hπ_eq
    by_contra hne
    have hsub_sub : ({a₁, a₂} : Finset (ZMod N)) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle_conv : ∑ a ∈ ({a₁, a₂} : Finset (ZMod N)), y (a₁ - a) ≤ ∑ a ∈ A, y (a₁ - a) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_sub (fun a _ _ => hy.1 (a₁ - a))
    rw [Finset.sum_pair hne, sub_self, hy.2.1, hy.2.2 a₁] at hle_conv
    have hπ_diff : π (a₁ - a₂) = π 0 := by rw [map_sub, hπ_eq, sub_self, map_zero]
    have hy_diff : y (a₁ - a₂) = 1 := by
      rw [hy_eq_R (a₁ - a₂), hπ_diff, ← hy_eq_R 0, hy.2.1]
    linarith
  -- Step 3: `y' z := R.coeff z.val` is a weak tiling of `ZMod N'` by `A' := A.image π`
  let A' := A.image π
  let y' : ZMod N' → ℝ := fun z => R.coeff z.val
  have hy_comp : ∀ x : ZMod N, y' (π x) = y x := fun x => (hy_eq_R x).symm
  have hlift : ∀ z : ZMod N', π ((z.val : ℕ) : ZMod N) = z := by
    intro z
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hw' : WeaklyTiles N' A' := by
    refine ⟨y', ?_, ?_, ?_⟩
    · intro z
      rw [← hlift z, hy_comp]
      exact hy.1 _
    · have h0 : (0 : ZMod N') = π 0 := (map_zero π).symm
      rw [h0, hy_comp, hy.2.1]
    · intro z
      let x : ZMod N := ((z.val : ℕ) : ZMod N)
      have hx : π x = z := hlift z
      rw [← hx]
      dsimp [A']
      rw [Finset.sum_image (fun u hu v hv h => hinj_A hu hv h)]
      have hterm : ∀ a ∈ A, y' (π x - π a) = y (x - a) := by
        intro a _
        rw [← map_sub, hy_comp]
      rw [Finset.sum_congr rfl hterm]
      exact hy.2.2 x
  -- Step 4: `cyclotomicDivisors N' A' = cyclotomicDivisors N A`
  have hmask_mod : ((X : ℤ[X]) ^ N' - 1) ∣ (maskPoly A - maskPoly A') := by
    dsimp [maskPoly, A']
    rw [Finset.sum_image (fun u hu v hv h => hinj_A hu hv h), ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun a _ => ?_)
    rw [hπ_val a]
    have hdm : (a.val % N') + N' * (a.val / N') = a.val := by
      rw [add_comm]; exact Nat.div_add_mod a.val N'
    have hpow_a : (X : ℤ[X]) ^ a.val = X ^ (a.val % N') * ((X : ℤ[X]) ^ N') ^ (a.val / N') := by
      rw [← pow_mul, ← pow_add, hdm]
    rcases sub_one_dvd_pow_sub_one ((X : ℤ[X]) ^ N') (a.val / N') with ⟨Q, hQ⟩
    refine ⟨X ^ (a.val % N') * Q, ?_⟩
    rw [hpow_a]
    calc X ^ (a.val % N') * (X ^ N') ^ (a.val / N') - X ^ (a.val % N')
        = X ^ (a.val % N') * ((X ^ N') ^ (a.val / N') - 1) := by ring
      _ = (X ^ N' - 1) * (X ^ (a.val % N') * Q) := by rw [hQ]; ring
  have hS_eq : cyclotomicDivisors N' A' = cyclotomicDivisors N A := by
    ext s
    simp only [cyclotomicDivisors, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hs_dvd', _⟩, hs_gt1, hs_cyc'⟩
      have hs_XN' : cyclotomic s ℤ ∣ ((X : ℤ[X]) ^ N' - 1) := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one hN'_pos ℤ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs_dvd', hN'_pos.ne'⟩)
      have hs_cyc : cyclotomic s ℤ ∣ maskPoly A := by
        simpa using dvd_add (dvd_trans hs_XN' hmask_mod) hs_cyc'
      exact ⟨⟨dvd_trans hs_dvd' hN'_dvd, hN.ne'⟩, hs_gt1, hs_cyc⟩
    · rintro ⟨⟨hs_dvd, _⟩, hs_gt1, hs_cyc⟩
      have hs_inS : s ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hs_dvd, hN.ne'⟩, hs_gt1, hs_cyc⟩
      have hs_dvd' : s ∣ N' := Finset.dvd_lcm hs_inS
      have hs_XN' : cyclotomic s ℤ ∣ ((X : ℤ[X]) ^ N' - 1) := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one hN'_pos ℤ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs_dvd', hN'_pos.ne'⟩)
      have hs_cyc' : cyclotomic s ℤ ∣ maskPoly A' := by
        simpa using dvd_sub hs_cyc (dvd_trans hs_XN' hmask_mod)
      exact ⟨⟨hs_dvd', hN'_pos.ne'⟩, hs_gt1, hs_cyc'⟩
  -- Step 5: `Tiles N' A' → Tiles N A`
  have htiles_lift : Tiles N' A' → Tiles N A := by
    rintro ⟨C', hC'⟩
    rw [isTiling_iff_filter_card] at hC'
    let C : Finset (ZMod N) := Finset.univ.filter (fun x : ZMod N => π x ∈ C')
    refine ⟨C, (isTiling_iff_filter_card A C).mpr ?_⟩
    intro w
    rw [← hC' (π w)]
    refine Finset.card_bij (fun a _ => π a) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haA, hwC⟩
      have hπC' : π (w - a) ∈ C' := (Finset.mem_filter.mp hwC).2
      rw [map_sub] at hπC'
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem π haA, hπC'⟩
    · intro a₁ ha₁ a₂ ha₂ h
      exact hinj_A (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1 h
    · intro a' ha'
      rcases Finset.mem_filter.mp ha' with ⟨ha'A', hwC'⟩
      rcases Finset.mem_image.mp ha'A' with ⟨a, haA, rfl⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨haA, ?_⟩, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [map_sub]
  exact ⟨hinj_A, hw', hS_eq, htiles_lift⟩

end TruthMines.Results.WeakTilingSmallIntegerSets
