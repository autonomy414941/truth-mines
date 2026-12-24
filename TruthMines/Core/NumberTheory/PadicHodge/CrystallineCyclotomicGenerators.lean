module

public import TruthMines.Core.NumberTheory.PadicHodge.CyclotomicFrobeniusFiltration
import Mathlib.RingTheory.Henselian
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Cyclotomic divided powers in Fontaine's ring

We use the actual cyclotomic numerator and its normalized divided powers in
the crystalline ring. The change from the original theta-kernel generator is
integral even for p = 2.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal Finset Filter IsLocalRing TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

local notation "O" => integers C
local notation "R" => PreTilt O p
local notation "W" => WittVector p R
local notation "A" => ACris p C
local notation "B⁺" => BDeRhamPlus (integers C) p
local notation "ι" => wittToACris p C
local notation "φ" => WittVector.frobeniusEquiv p R
local notation "Φ" => frobeniusACris p C
local notation "θ" => thetaACris p C
local notation "δ" => dividedPowersACris p C

variable (eps : PreTilt (integers C) p)
local notation "π₀" => cyclotomicPi p C eps 0
local notation "π₁" => cyclotomicPi p C eps 1
local notation "ω" => cyclotomicOmega eps

omit [IsAlgClosed C] in
private theorem exists_cyclotomicOmega_correction (heps : IsTateGenerator eps) :
    ∃ u : W, ω = π₁^(p-1) + (p : W)*u := by
  have h₀ : ω-π₁^(p-1) ∈ span {(p : W)} := by
    rw [← WittVector.ker_constantCoeff,RingHom.mem_ker,map_sub,map_pow]
    change (ω).coeff 0 - ((π₁).coeff 0)^(p-1) = 0
    rw [coeff_zero_cyclotomicOmega heps.ne_one,cyclotomicPi_apply]
    change _ - (WittVector.constantCoeff (WittVector.teichmuller p ((frobeniusEquiv R p).symm eps) - 1))^(p-1) = 0
    rw [map_sub,map_one]
    change _ - (((WittVector.teichmuller p ((frobeniusEquiv R p).symm eps)).coeff 0)-1)^(p-1) = 0
    rw [WittVector.teichmuller_coeff_zero,sub_self]
  obtain ⟨u,hu⟩ := mem_span_singleton.mp h₀
  exact ⟨u,by rw [← hu]; ring⟩

omit [CompleteSpace C] [IsAlgClosed C] in
private theorem cyclotomicOmega_mul_pi : ω*π₁ = π₀ := by
  simpa [cyclotomicOmegaIter] using cyclotomicOmegaIter_mul_pi p C eps 0

theorem exists_normalized_cyclotomicPi (heps : IsTateGenerator eps) :
    ∃ z : A, (p : A)*z = (ι π₀)^(p-1) := by
  obtain ⟨u,hu⟩ := exists_cyclotomicOmega_correction p C eps heps
  have hw : ι ω ∈ RingHom.ker θ := wittToACris_mem_ker p C (fontaineTheta_cyclotomicOmega heps)
  let z : A := ((p-1).factorial : A) * (δ).dpow p (ι ω) - (ι ω)^(p-1)*ι u
  refine ⟨z,?_⟩
  have h₁ := DividedPowers.factorial_mul_dpow_eq_pow δ (n := p) hw
  have hp : p = (p-1)+1 := by have := (Fact.out : p.Prime).pos; omega
  have hfac : p.factorial = p*(p-1).factorial := by
    nth_rw 1 [hp]
    rw [Nat.factorial_succ,← hp]
  rw [hfac,Nat.cast_mul] at h₁
  have h₂ := congrArg ι hu
  rw [map_add,map_pow,map_mul,map_natCast] at h₂
  calc (p : A)*z = (ι ω)^p - (ι ω)^(p-1)*((p : A)*ι u) := by
        dsimp [z]
        linear_combination h₁
    _ = (ι ω)^(p-1) * ((ι ω)-(p : A)*ι u) := by
      have hpow : (ι ω)^p = (ι ω)^(p-1)*(ι ω) := by
        conv_lhs => arg 2; rw [hp]
        rw [pow_succ]
      rw [hpow]; ring
    _ = (ι ω)^(p-1) * (ι π₁)^(p-1) := by rw [h₂]; ring
    _ = (ι π₀)^(p-1) := by rw [← mul_pow,← map_mul,cyclotomicOmega_mul_pi]

/-- The integral normalized cyclotomic element `([ε]-1)^(p-1)/p`. -/
noncomputable def normalizedCyclotomicPi (heps : IsTateGenerator eps) : A :=
  (exists_normalized_cyclotomicPi p C eps heps).choose

theorem p_mul_normalizedCyclotomicPi (heps : IsTateGenerator eps) :
    (p : A)*normalizedCyclotomicPi p C eps heps = (ι π₀)^(p-1) :=
  (exists_normalized_cyclotomicPi p C eps heps).choose_spec

theorem normalizedCyclotomicPi_mem_ker (heps : IsTateGenerator eps) :
    normalizedCyclotomicPi p C eps heps ∈ RingHom.ker θ := by
  have h := congrArg θ (p_mul_normalizedCyclotomicPi p C eps heps)
  have hθ : WittVector.fontaineTheta O p π₀ = 0 :=
    theta_frobeniusIter_cyclotomicPi p C eps heps 0
  rw [map_mul,map_natCast,map_pow,thetaACris_wittToACris,hθ,zero_pow
    (by have := (Fact.out : p.Prime).one_lt; omega)] at h
  exact (mul_eq_zero.mp h).resolve_left (p_int_ne_zero p C)

omit [CompleteSpace C] [IsAlgClosed C] in
private theorem frobenius_cyclotomicPi_succ (n : ℕ) :
    φ (cyclotomicPi p C eps (n+1)) = cyclotomicPi p C eps n := by
  rw [cyclotomicPi,Function.iterate_succ_apply',RingEquiv.apply_symm_apply]
  rfl

omit [CompleteSpace C] [IsAlgClosed C] in
private theorem frobenius_cyclotomicOmega_eq (u : W)
    (hu : ω = π₁^(p-1)+(p : W)*u) :
    φ ω = π₀^(p-1)+(p : W)*φ u := by
  rw [hu,map_add,map_pow,map_mul,map_natCast,frobenius_cyclotomicPi_succ]

theorem exists_frobeniusCyclotomic_factor (heps : IsTateGenerator eps) :
    ∃ u : W, Φ (ι ω) = (p : A)*(ι u+normalizedCyclotomicPi p C eps heps) ∧
      θ (ι u) = 1 := by
  obtain ⟨v,hv⟩ := exists_cyclotomicOmega_correction p C eps heps
  have h := frobenius_cyclotomicOmega_eq p C eps v hv
  refine ⟨φ v, ?_, ?_⟩
  · rw [frobeniusACris_wittToACris]
    change ι (φ ω) = _
    rw [h,map_add,map_pow,map_mul,map_natCast,← p_mul_normalizedCyclotomicPi p C eps heps]
    ring
  · have h₁ := theta_frobeniusIter_omega_of_lt p C eps heps (i := 0) (n := 1) (by decide)
    rw [cyclotomicOmegaIter,Function.iterate_zero_apply,wittFrobeniusIter_apply,
      Function.iterate_one] at h₁
    have hθ : WittVector.fontaineTheta O p π₀ = 0 :=
      theta_frobeniusIter_cyclotomicPi p C eps heps 0
    rw [h,map_add,map_mul,map_natCast,map_pow,hθ,zero_pow
        (by have := (Fact.out : p.Prime).one_lt; omega),zero_add] at h₁
    rw [thetaACris_wittToACris]
    exact mul_left_cancel₀ (p_int_ne_zero p C) (h₁.trans (mul_one _).symm)

omit [CompleteSpace C] [IsAlgClosed C] in
private theorem isUnit_of_coeff_zero_isUnit (v : W) (hv : IsUnit (v.coeff 0)) :
    IsUnit v := by
  let := isLocalHom_of_le_jacobson_bot (span {(p : W)})
    (IsAdicComplete.le_jacobson_bot (span {(p : W)}))
  apply (isUnit_map_iff (Ideal.Quotient.mk (span {(p : W)})) v).mp
  apply (isUnit_map_iff (WittVector.quotientPEquiv : W ⧸ span {(p : W)} ≃+* R) _).mp
  exact hv

omit [CompleteSpace C] [IsAlgClosed C] in
theorem isUnit_witt_natCast_of_not_dvd (n : ℕ) (hn : ¬ p ∣ n) : IsUnit (n : W) := by
  apply isUnit_of_coeff_zero_isUnit p C
  have hc : n.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn).symm
  obtain ⟨a,b,hab⟩ := hc.isCoprime.map (Int.castRingHom R)
  simp only [map_natCast,CharP.cast_eq_zero R p,mul_zero,add_zero] at hab
  change IsUnit (WittVector.constantCoeff (n : W))
  rw [map_natCast]
  exact IsUnit.of_mul_eq_one_right a (by simpa [mul_comm] using hab)

omit [IsAlgClosed C] in
theorem isUnit_witt_of_fontaineTheta_one (u : W)
    (hu : WittVector.fontaineTheta O p u = 1) : IsUnit u := by
  apply isUnit_of_coeff_zero_isUnit p C
  rw [isUnit_iff_dvd_one,dvd_iff_untilt_dvd,map_one,← isUnit_iff_dvd_one,isUnit_iff_norm]
  have h := WittVector.mk_fontaineTheta u
  rw [hu,map_one,← mk_untiltRoot 0,untiltRoot_zero] at h
  have h₁ : (u.coeff 0).untilt-1 ∈ span {(p : O)} := by
    rw [← Ideal.Quotient.eq]
    simpa using h.symm
  have h₂ := mem_span_iff_norm_le.mp h₁
  have hn : ‖(u.coeff 0).untilt-1‖ < 1 :=
    h₂.trans_lt (norm_p_integers_lt_one p C)
  apply le_antisymm (norm_le_one _)
  by_contra! hlt
  have hh := IsUltrametricDist.norm_add_le_max ((u.coeff 0).untilt : C) (-(((u.coeff 0).untilt : C)-1))
  rw [show ((u.coeff 0).untilt : C) + -(((u.coeff 0).untilt : C)-1) = 1 by ring,
    norm_one,norm_neg] at hh
  exact (not_lt_of_ge hh) (max_lt hlt hn)

private theorem linear_le_prime_pow (k : ℕ) :
    (p-1)*(2*k-1)+1 ≤ p^k := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; simp; omega
    have h₀ : 2 ≤ (p-1)*(2*k-1)+1 := by
      have h : 1 ≤ (p-1)*(2*k-1) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    calc
      (p-1)*(2*(k+1)-1)+1 = (p-1)*2 + ((p-1)*(2*k-1)+1) := by
        rw [show 2*(k+1)-1 = 2+(2*k-1) by omega,mul_add]; omega
      _ ≤ (p-1)*((p-1)*(2*k-1)+1)+((p-1)*(2*k-1)+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h₀) _
      _ = ((p-1)+1)*((p-1)*(2*k-1)+1) := by rw [add_mul,one_mul]
      _ = p*((p-1)*(2*k-1)+1) := by rw [show p-1+1=p by omega]
      _ ≤ p*p^k := Nat.mul_le_mul_left _ ih
      _ = p^(k+1) := (pow_succ' _ _).symm

private theorem exists_log_quotient_term (heps : IsTateGenerator eps) (n : ℕ) :
    ∃ a : A, ((n+1 : ℕ) : A)*a = (ι π₀)^n ∧
      ∀ m : ℕ, (p-1)*(2*m+1) ≤ n → (p : A)^m ∣ a := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨k,d,hn,hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n.succ_ne_zero) p (by omega)
  change n+1 = p^k*d at hd
  have hd' : d ≠ 0 := by rintro rfl; simp at hd
  have h₁ : p^k ≤ n+1 := by rw [hd]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd')
  have h₂ := (linear_le_prime_pow p k).trans h₁
  let j := n/(p-1)
  let r := n%(p-1)
  have hpos : 0 < p-1 := by omega
  have hdec : (p-1)*j+r=n := by
    rw [add_comm]; exact Nat.mod_add_div _ _
  have hk : k ≤ j := by
    by_cases hk : k=0
    · simp [hk]
    refine (Nat.le_div_iff_mul_le hpos).mpr ?_
    have hh : k ≤ 2*k-1 := by omega
    have := Nat.mul_le_mul_left (p-1) hh
    rw [mul_comm k]
    omega
  obtain ⟨v,hv⟩ := (isUnit_witt_natCast_of_not_dvd p C d hn).exists_right_inv
  have hv' := congrArg ι hv
  rw [map_mul,map_natCast,map_one] at hv'
  let a : A := (p : A)^(j-k) * normalizedCyclotomicPi p C eps heps ^ j * (ι π₀)^r * ι v
  refine ⟨a, ?_, ?_⟩
  · calc ((n+1 : ℕ) : A)*a = ((p : A)^k*(d : A))*a := by rw [hd,Nat.cast_mul,Nat.cast_pow]
      _ = (p : A)^j * normalizedCyclotomicPi p C eps heps ^ j * (ι π₀)^r := by
        dsimp [a]
        have he : (p : A)^k * (p : A)^(j-k) = (p : A)^j := by rw [← pow_add,Nat.add_sub_of_le hk]
        calc _ = ((p : A)^k*(p : A)^(j-k)) *
            (normalizedCyclotomicPi p C eps heps ^ j * (ι π₀)^r) *
              ((d : A)*ι v) := by ring
          _ = _ := by rw [he,hv',mul_one]; ring
      _ = (ι π₀)^n := by rw [← mul_pow,p_mul_normalizedCyclotomicPi,← pow_mul,← pow_add,hdec]
  · intro m hm
    have hj : 2*m+1 ≤ j := (Nat.le_div_iff_mul_le hpos).mpr (by rwa [mul_comm])
    have hj' : 2*k-1 ≤ j := (Nat.le_div_iff_mul_le hpos).mpr (by
      rw [mul_comm]; omega)
    exact ((pow_dvd_pow (p : A) (show m ≤ j-k by omega)).mul_right _).mul_right _ |>.mul_right _

/-- The cyclotomic logarithm differs from its numerator by a unit of the
actual integral crystalline ring, not just a unit after inverting p. -/
theorem exists_periodLog_eq_cyclotomicPi_mul_unit (heps : IsTateGenerator eps) :
    ∃ v : A, IsUnit v ∧ periodLog eps = (ι π₀ : B⁺)*(v : B⁺) := by
  choose a ha hb using exists_log_quotient_term p C eps heps
  let b (n : ℕ) : A := (-1 : A)^n*a n
  have hn : IsAdicNull (span {(p : A)}) b := by
    intro m
    filter_upwards [eventually_ge_atTop ((p-1)*(2*m+1))] with n hn
    rw [mem_span_singleton_pow]
    exact (hb n m hn).mul_left _
  obtain ⟨v,hv⟩ := hn.exists_hasAdicSum
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have : CharZero O := ⟨by
    intro m n h
    have h' : (m : C) = (n : C) := congrArg (fun z : O => (z : C)) h
    exact_mod_cast h'⟩
  have hθa (n : ℕ) : θ (a n) = if n=0 then 1 else 0 := by
    have h := congrArg θ (ha n)
    rw [map_mul,map_natCast,map_pow,thetaACris_wittToACris] at h
    have hπ : WittVector.fontaineTheta O p π₀ = 0 :=
      theta_frobeniusIter_cyclotomicPi p C eps heps 0
    rw [hπ] at h
    cases n with
    | zero => simpa using h
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero _)] at h
      simp only [Nat.succ_ne_zero,ite_false]
      exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hθv : θ v = 1 := by
    have ht : HasAdicSum (span {(p : O)}) (fun n => θ (b n)) (θ v) :=
      hv.map θ ((span_singleton_le_iff_mem _).mpr (by rw [Ideal.mem_comap,map_natCast]; exact mem_span_singleton_self _))
    refine ht.unique ?_
    have hterm (n : ℕ) : θ (b n) = (Pi.single 0 (1 : O) : ℕ → O) n := by
      simp only [b,map_mul,map_pow,map_neg,map_one,hθa]
      by_cases h : n=0
      · subst n; simp
      · simp [h]
    rw [show (fun n => θ (b n)) = Pi.single 0 1 by funext n; exact hterm n]
    simpa using (hasAdicSum_of_forall_eq_zero (I := span {(p : O)})
      (b := Pi.single 0 1) (n := 1) (fun k hk => by simp [Pi.single_eq_of_ne (show k ≠ 0 by omega)]))
  have hu : v-1 ∈ RingHom.ker θ := by rw [RingHom.mem_ker,map_sub,map_one,hθv,sub_self]
  have hpow : (v-1)^p ∈ span {(p : A)} := by
    rw [← DividedPowers.factorial_mul_dpow_eq_pow δ (n := p) hu]
    apply Ideal.mul_mem_right
    obtain ⟨c,hc⟩ := Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl
    exact mem_span_singleton.mpr ⟨(c : A), by exact_mod_cast hc⟩
  have hr : v-1 ∈ (span {(p : A)}).radical := ⟨p,hpow⟩
  have hj : (span {(p : A)}).radical ≤ Ideal.jacobson ⊥ := by
    refine Ideal.radical_le_jacobson.trans ?_
    rw [← Ideal.jacobson_idem (I := (⊥ : Ideal A))]
    exact Ideal.jacobson_mono (IsAdicComplete.le_jacobson_bot _)
  refine ⟨v,isUnit_of_sub_one_mem_jacobson_bot v (hj hr),?_⟩
  symm
  apply HasAdicSum.eq_of_divPowCompletion (p := p) (ξ := xi p C)
    (hx := hv.mul_left (ι π₀))
  have hker : (ι π₀ : B⁺) ∈ maximalIdeal B⁺ := by
    rw [mem_maximalIdeal_bDeRhamPlus_iff,← coe_thetaACris,thetaACris_wittToACris]
    exact_mod_cast (show WittVector.fontaineTheta O p π₀ = 0 from
      theta_frobeniusIter_cyclotomicPi p C eps heps 0)
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  have hspan : maximalIdeal B⁺ = span {algebraMap W B⁺ (xi p C)} := maximalIdeal_bDeRhamPlus_eq_span_xi
  rw [← hspan]
  have ht := adicLog_sub_logPartial_mem (maximalIdeal B⁺)
    (u := 1+(ι π₀ : B⁺)) (by simpa using hker) n
  rw [add_sub_cancel_left] at ht
  have he : periodLog eps = adicLog (maximalIdeal B⁺) (1+(ι π₀ : B⁺)) := by
    rw [periodLog_eq_adicLog_one_add]
    congr 1
  rw [← he,logPartial_eq_sum] at ht
  refine Ideal.pow_le_pow_right (hn.trans n.le_succ) ?_
  convert ht using 3 with i
  push_cast
  have hm := congrArg (fun t : A => (t : B⁺)) (ha i)
  push_cast at hm
  apply (isUnit_natCast_of_algebraRat (B := B⁺) (Nat.succ_ne_zero i)).mul_left_cancel
  dsimp [b]
  change ((i+1 : ℕ) : B⁺) * ((ι π₀ : B⁺)*((-1)^i*(a i : B⁺))) =
    ((i+1 : ℕ) : B⁺) * (((-1 : ℚ)^i/(↑i+1)) • (ι π₀ : B⁺)^(i+1))
  have hrat : (↑i+1 : ℚ)*((-1)^i/(↑i+1)) = (-1)^i := by
    field_simp
  calc
    _ = (-1)^i*(ι π₀ : B⁺)^(i+1) := by
      rw [pow_succ]
      push_cast
      linear_combination (-1 : B⁺)^i*(ι π₀ : B⁺)*hm
    _ = _ := by
      rw [Algebra.smul_def,← mul_assoc,← map_natCast (algebraMap ℚ B⁺) (i+1),← map_mul]
      push_cast
      have hc := congrArg (algebraMap ℚ B⁺) hrat
      simp only [map_add,map_natCast,map_one,map_mul,map_pow,map_neg] at hc
      exact congrArg (fun t : B⁺ => t * (ι π₀ : B⁺)^(i+1)) hc.symm

end TruthMines.Core.NumberTheory.PadicHodge
