module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.VaughanMeanValue
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.CharacterSumsCommon
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.TotientMean
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.ConductorIndex

/-!
# Induced character errors

The conductor reduction of von Mangoldt sums includes precisely the possible
prime-power terms at primes dividing the larger modulus. The principal term
is preserved under induction.

Reference: R. C. Vaughan, lecture notes on the Bombieri–Vinogradov theorem,
pp. 3–5 (https://personal.science.psu.edu/rcv4/Bombieri.pdf).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset ArithmeticFunction DirichletCharacter

private theorem primePower_dvd_modulus_pow {q n X : ℕ} (hn : n ≤ X)
    (hp : IsPrimePow n) (hc : ¬ n.Coprime q) : n ∣ q ^ Nat.clog 2 X := by
  obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
  have hd : p ∣ q := by
    rw [Nat.coprime_pow_left_iff hk, hprime.coprime_iff_not_dvd] at hc
    exact not_not.mp hc
  have hb : 2^k ≤ 2^Nat.clog 2 X :=
    ((Nat.pow_le_pow_left hprime.two_le k).trans hn).trans (Nat.le_pow_clog (by norm_num) X)
  have hkl : k ≤ Nat.clog 2 X := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hb
  exact (pow_dvd_pow_of_dvd hd k).trans (Nat.pow_dvd_pow q hkl)

/-- Lowering a character to its native primitive conductor changes the von
Mangoldt sum by at most the logarithmic contribution of excluded prime powers. -/
theorem norm_mangoldt_induction_sub_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X y : ℕ) (hy : y ≤ X) :
    ‖(∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ)) -
      ∑ n ∈ Ioc 0 y, χ.primitiveCharacter n * (Λ n : ℂ)‖ ≤
      (Nat.clog 2 X : ℝ) * Real.log q := by
  classical
  let s := (Ioc 0 y).filter fun n => Λ n ≠ 0 ∧ ¬ n.Coprime q
  have hs : s ⊆ (q ^ Nat.clog 2 X).divisors := by
    intro n hn
    obtain ⟨hn1,hn2,hn3⟩ := mem_filter.mp hn
    exact Nat.mem_divisors.mpr ⟨primePower_dvd_modulus_pow
      ((mem_Ioc.mp hn1).2.trans hy) (vonMangoldt_ne_zero_iff.mp hn2) hn3,
      pow_ne_zero _ (NeZero.ne q)⟩
  have hzero (n : ℕ) (hn : n ∈ Ioc 0 y) (hns : n ∉ s) :
      χ n * (Λ n : ℂ) - χ.primitiveCharacter n * (Λ n : ℂ) = 0 := by
    by_cases hΛ : Λ n = 0
    · simp [hΛ]
    have hc : n.Coprime q := by
      by_contra h
      exact hns (mem_filter.mpr ⟨hn,hΛ,h⟩)
    have he := χ.primitiveCharacter_apply_of_isCoprime
      (show IsCoprime (n:ℤ) (q:ℤ) by exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hc))
    push_cast at he
    rw [he,sub_self]
  rw [← sum_sub_distrib]
  have heq :
      (∑ n ∈ Ioc 0 y, (χ n * (Λ n:ℂ) - χ.primitiveCharacter n * (Λ n:ℂ))) =
        ∑ n ∈ s, (χ n * (Λ n:ℂ) - χ.primitiveCharacter n * (Λ n:ℂ)) := by
    exact (sum_subset (filter_subset _ _) fun n hn hns => hzero n hn hns).symm
  rw [heq]
  calc
    _ ≤ ∑ n ∈ s, Λ n := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      have hc := (mem_filter.mp hn).2.2
      have hnunit : ¬ IsUnit (n:ZMod q) := by simpa [ZMod.isUnit_iff_coprime] using hc
      rw [MulChar.map_nonunit _ hnunit, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)
    _ ≤ ∑ n ∈ (q ^ Nat.clog 2 X).divisors, Λ n :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => vonMangoldt_nonneg
    _ = _ := by rw [vonMangoldt_sum, Nat.cast_pow, Real.log_pow]

private theorem primitiveCharacter_eq_one_iff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : χ.primitiveCharacter = 1 ↔ χ = 1 := by
  have : NeZero χ.conductor :=
    ⟨fun h => NeZero.ne q (conductor_eq_zero_iff_level_eq_zero.mp h)⟩
  rw [eq_one_iff_conductor_eq_one, eq_one_iff_conductor_eq_one,
    (isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive]

open Classical in
/-- The corrected von Mangoldt error after primitive induction, including
the principal-character term. -/
theorem norm_mangoldt_error_induced_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X y : ℕ) (hy : y ≤ X) :
    ‖(∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ)) - (if χ = 1 then (y:ℂ) else 0)‖ ≤
    ‖(∑ n ∈ Ioc 0 y, χ.primitiveCharacter n * (Λ n : ℂ)) -
      (if χ.primitiveCharacter = 1 then (y:ℂ) else 0)‖ +
      (Nat.clog 2 X : ℝ) * Real.log q := by
  classical
  rw [primitiveCharacter_eq_one_iff χ]
  set a : ℂ := ∑ n ∈ Ioc 0 y, χ n * (Λ n:ℂ)
  set b : ℂ := ∑ n ∈ Ioc 0 y, χ.primitiveCharacter n * (Λ n:ℂ)
  set c : ℂ := if χ = 1 then (y:ℂ) else 0
  rw [show a-c=(b-c)+(a-b) by ring]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_mangoldt_induction_sub_le χ X y hy) _)

open Classical in
private theorem sum_induced_character_le_divisor_sum {q : ℕ} (hq : 0 < q)
    (P : ℕ → Prop) (f : (r : ℕ) → DirichletCharacter ℂ r → ℝ)
    (hf : ∀ r ψ, 0 ≤ f r ψ) :
    (∑ χ : DirichletCharacter ℂ q with P χ.conductor,
      f χ.conductor χ.primitiveCharacter) ≤
      ∑ r ∈ q.divisors, ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ P r, f r ψ := by
  classical
  let enc := LargeSieve.primitiveIndex (q:=q)
  have hinj : Function.Injective enc := LargeSieve.primitiveIndex_injective q
  let s := (univ : Finset (DirichletCharacter ℂ q)).filter fun χ => P χ.conductor
  let t := q.divisors.sigma (fun r => ({q/r} : Finset ℕ).sigma (fun _ =>
    (univ : Finset (DirichletCharacter ℂ r)).filter fun ψ => ψ.IsPrimitive ∧ P r))
  have hsub : s.image enc ⊆ t := by
    intro z hz
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hz
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩,
      mem_sigma.mpr ⟨mem_singleton_self _,mem_filter.mpr
        ⟨mem_univ _,χ.primitiveCharacter_isPrimitive,(mem_filter.mp hχ).2⟩⟩⟩
  calc
    _ = ∑ z ∈ s.image enc, f z.1 z.2.2 := (sum_image hinj.injOn).symm
    _ ≤ ∑ z ∈ t, f z.1 z.2.2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hf z.1 z.2.2
    _ = _ := by
      rw [sum_sigma]
      refine sum_congr rfl fun r _=>?_
      rw [sum_sigma,sum_singleton]

open Classical in
/-- The average over induced native Dirichlet characters, with an arbitrary
conductor filter, is controlled by the primitive average. The reciprocal-totient
sum is responsible for the single extra logarithm. -/
theorem induced_character_mean_le (Q : ℕ) (hQ : 1 ≤ Q) (P : ℕ → Prop)
    (f : (r : ℕ) → DirichletCharacter ℂ r → ℝ) (hf : ∀ r ψ, 0 ≤ f r ψ) :
    (∑ q ∈ Ioc 0 Q, (q.totient : ℝ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q with P χ.conductor, f χ.conductor χ.primitiveCharacter) ≤
      4*(1+Real.log Q)*(∑ r ∈ Ioc 0 Q, (r.totient:ℝ)⁻¹ *
        ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ P r, f r ψ) := by
  classical
  let A (r : ℕ) := (r.totient:ℝ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ P r, f r ψ
  let B (r : ℕ) := (r.totient:ℝ)⁻¹
  have hA (r : ℕ) : 0 ≤ A r :=
    mul_nonneg (by positivity) (sum_nonneg fun ψ _ => hf r ψ)
  have hterm (q : ℕ) (hq : 0 < q) :
      (q.totient : ℝ)⁻¹ *
      (∑ χ : DirichletCharacter ℂ q with P χ.conductor, f χ.conductor χ.primitiveCharacter) ≤
      ∑ r ∈ q.divisors, A r * B (q/r) := by
    calc
      _ ≤ (q.totient:ℝ)⁻¹ *
          ∑ r ∈ q.divisors, ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ P r, f r ψ :=
        mul_le_mul_of_nonneg_left (sum_induced_character_le_divisor_sum hq P f hf) (by positivity)
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun r hr => ?_
        have hd := (Nat.mem_divisors.mp hr).1
        have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h; subst r; simp [hq.ne'] at hd)
        have hm0 : 0 < q/r := Nat.div_pos (Nat.le_of_dvd hq hd) hr0
        have hmul := Nat.mul_div_cancel' hd
        have hφ : (r.totient:ℝ)*(q/r:ℕ).totient ≤ q.totient := by
          exact_mod_cast (Nat.totient_super_multiplicative r (q/r)).trans_eq (by rw [hmul])
        have h1 : (0:ℝ)<r.totient := by exact_mod_cast Nat.totient_pos.mpr hr0
        have h2 : (0:ℝ)<(q/r:ℕ).totient := by exact_mod_cast Nat.totient_pos.mpr hm0
        have h3 : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
        have hh : (q.totient:ℝ)⁻¹≤ (r.totient:ℝ)⁻¹*((q/r:ℕ).totient:ℝ)⁻¹ := by
          calc
            _ ≤ ((r.totient:ℝ)*((q/r:ℕ).totient:ℝ))⁻¹ := inv_anti₀ (by positivity) hφ
            _ = _ := by field_simp
        let S := ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ P r, f r ψ
        have hS : 0 ≤ S := sum_nonneg fun ψ _ => hf r ψ
        change (q.totient:ℝ)⁻¹*S ≤ ((r.totient:ℝ)⁻¹*S)*((q/r:ℕ).totient:ℝ)⁻¹
        calc
          _ ≤ ((r.totient:ℝ)⁻¹*((q/r:ℕ).totient:ℝ)⁻¹)*S :=
            mul_le_mul_of_nonneg_right hh hS
          _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ Ioc 0 Q, ∑ r ∈ q.divisors, A r*B (q/r) :=
      sum_le_sum fun q hq => hterm q (mem_Ioc.mp hq).1
    _ = ∑ r ∈ Ioc 0 Q, A r*∑ m ∈ Ioc 0 (Q/r), B m :=
      sum_divisor_products_eq A B (by simp [A]) (by simp [B]) Q
    _ ≤ ∑ r ∈ Ioc 0 Q, A r*(4*(1+Real.log Q)) := by
      refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hA r)
      have hs : Ioc 0 (Q/r) ⊆ Ioc 0 Q :=
        Ioc_subset_Ioc_right (Nat.div_le_self _ _)
      exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity).trans
        (sum_inv_totient_le Q hQ)
    _ = _ := by rw [← sum_mul,mul_comm]

open Classical in
/-- The absolute error of the actual twisted von Mangoldt sum at a natural cutoff. -/
noncomputable def characterMangoldtError {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℕ) : ℝ :=
    ‖(∑ n ∈ Ioc 0 y, χ n * (Λ n:ℂ)) - (if χ=1 then (y:ℂ) else 0)‖

open Classical in
/-- One simultaneous choice of maximal primitive cutoffs suffices to bound the
actual corrected character mean for all conductor filters and independent
cutoffs at the larger moduli. -/
theorem exists_character_mean_cutoffs (Q X : ℕ) (hQ : 1≤Q) :
    ∃ T : (r : ℕ) → DirichletCharacter ℂ r → ℕ,
      (∀ r ψ, T r ψ ≤ X) ∧
      (∀ P : ℕ → Prop, ∀ Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ,
        (∀ q χ, Y q χ ≤ X) →
        (∑ q ∈ Ioc 0 Q, (q.totient:ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q with P χ.conductor, characterMangoldtError χ (Y q χ)) ≤
          4*(1+Real.log Q)*(∑ r ∈ Ioc 0 Q, (r.totient:ℝ)⁻¹ *
            ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ P r,
              characterMangoldtError ψ (T r ψ)) +
          Q*(Nat.clog 2 X:ℝ)*Real.log Q) := by
  classical
  have hmax (q : ℕ) (χ : DirichletCharacter ℂ q) :=
    exists_max_image (range (X+1)) (characterMangoldtError χ)
      (⟨0,mem_range.mpr (by omega)⟩)
  let T (q : ℕ) (χ : DirichletCharacter ℂ q) := Classical.choose (hmax q χ)
  have hT (q : ℕ) (χ : DirichletCharacter ℂ q) : T q χ≤X := by
    have h := mem_range.mp (Classical.choose_spec (hmax q χ)).1
    change Classical.choose (hmax q χ) ≤ X
    omega
  have hTm (q : ℕ) (χ : DirichletCharacter ℂ q) (y : ℕ) (hy : y≤X) :
      characterMangoldtError χ y ≤ characterMangoldtError χ (T q χ) :=
    (Classical.choose_spec (hmax q χ)).2 y (mem_range.mpr (by omega))
  refine ⟨T,hT,?_⟩
  intro P Y hY
  let f (q : ℕ) (χ : DirichletCharacter ℂ q) := characterMangoldtError χ (T q χ)
  have hf (q : ℕ) (χ : DirichletCharacter ℂ q) : 0≤ f q χ := norm_nonneg _
  let k := (Nat.clog 2 X : ℝ)
  have hterm (q : ℕ) (hq : 0<q) :
      (q.totient:ℝ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ q with P χ.conductor, characterMangoldtError χ (Y q χ)) ≤
      (q.totient:ℝ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ q with P χ.conductor, f χ.conductor χ.primitiveCharacter) +
        k*Real.log q := by
    have : NeZero q := ⟨hq.ne'⟩
    have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hcount : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hk : 0≤k*Real.log q := mul_nonneg (by positivity) (Real.log_natCast_nonneg q)
    let s := (univ : Finset (DirichletCharacter ℂ q)).filter fun χ => P χ.conductor
    have hcard : (#s:ℝ) ≤ q.totient := by
      exact_mod_cast (card_filter_le (s:=(univ : Finset (DirichletCharacter ℂ q)))
        (fun χ=>P χ.conductor)).trans_eq (by simpa using hcount)
    calc
      _ ≤ (q.totient:ℝ)⁻¹ *
          ∑ χ ∈ s, (f χ.conductor χ.primitiveCharacter+k*Real.log q) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _=>?_ ) (by positivity)
        have h := norm_mangoldt_error_induced_le χ X (Y q χ) (hY q χ)
        exact h.trans (add_le_add_left (hTm _ _ _ (hY q χ)) _)
      _ = (q.totient:ℝ)⁻¹ * ∑ χ ∈ s, f χ.conductor χ.primitiveCharacter +
          (q.totient:ℝ)⁻¹*(#s*(k*Real.log q)) := by
        rw [sum_add_distrib,mul_add,sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        refine add_le_add_right ?_ _
        calc
          _ ≤ (q.totient:ℝ)⁻¹*(q.totient*(k*Real.log q)) := by gcongr
          _ = _ := by field_simp
  calc
    _ ≤ ∑ q ∈ Ioc 0 Q, ((q.totient:ℝ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ q with P χ.conductor, f χ.conductor χ.primitiveCharacter) +
        k*Real.log q) := sum_le_sum fun q hq=>hterm q (mem_Ioc.mp hq).1
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine add_le_add (induced_character_mean_le Q hQ P f hf) ?_
      calc
        _ ≤ ∑ q ∈ Ioc 0 Q, k*Real.log Q := by
          refine sum_le_sum fun q hq=>mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hq).1)
            (by exact_mod_cast (mem_Ioc.mp hq).2)
        _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]; ring

end TruthMines.Core.NumberTheory.Analytic
