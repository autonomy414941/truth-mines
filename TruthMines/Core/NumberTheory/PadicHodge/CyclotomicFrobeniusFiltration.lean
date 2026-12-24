module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallinePeriod

/-!
# The Frobenius-stable cyclotomic filtration of the Witt ring

The actual kernels of every iterate of the crystalline Frobenius followed by
Fontaine's theta are used to construct its integral Frobenius-stable
filtration. Their simultaneous divisibility yields the cyclotomic generator
in Fontaine–Ouyang, §6.2.1.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal Finset
open TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C]

local notation "O" => integers C
local notation "R" => PreTilt O p
local notation "W" => WittVector p R
local notation "φ" => WittVector.frobeniusEquiv p R
set_option quotPrecheck false in
local notation "ψ" => RingEquiv.symm (WittVector.frobeniusEquiv p R)
set_option quotPrecheck false in
local notation "φR" => frobeniusEquiv R p
set_option quotPrecheck false in
local notation "ψR" => RingEquiv.symm (frobeniusEquiv R p)
local notation "θ" => WittVector.fontaineTheta O p

/-- The nth actual Witt Frobenius iterate as a ring homomorphism. -/
noncomputable def wittFrobeniusIter : ℕ → W →+* W
  | 0 => RingHom.id W
  | n+1 => ((φ).toRingHom).comp (wittFrobeniusIter n)

omit [CompleteSpace C] in
theorem wittFrobeniusIter_apply (n : ℕ) (x : W) :
    wittFrobeniusIter p C n x = φ^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wittFrobeniusIter, RingHom.comp_apply, ih, Function.iterate_succ_apply']
    rfl

variable {p C}

omit [CompleteSpace C] in
private theorem wittFrob_teich (x : R) :
    φ (WittVector.teichmuller p x) = WittVector.teichmuller p (φR x) := by
  change WittVector.frobenius (WittVector.teichmuller p x) = _
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
  rfl

omit [CompleteSpace C] in
private theorem wittFrobInv_teich (x : R) :
    ψ (WittVector.teichmuller p x) = WittVector.teichmuller p (ψR x) := by
  apply (φ).injective
  rw [RingEquiv.apply_symm_apply, wittFrob_teich, RingEquiv.apply_symm_apply]

omit [CompleteSpace C] in
private theorem witt_iterate_teich (n : ℕ) (x : R) :
    φ^[n] (WittVector.teichmuller p x) = WittVector.teichmuller p (φR^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, wittFrob_teich, Function.iterate_succ_apply']

private theorem untilt_iterate_frob_one {x : R} (hx : x.untilt = 1) (n : ℕ) :
    (φR^[n] x).untilt = 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((φR^[n] x)^p).untilt = 1
    rw [map_pow, ih, one_pow]

variable (p C)

/-- The actual inverse Frobenius iterates of the cyclotomic period numerator. -/
noncomputable def cyclotomicPi (eps : R) (n : ℕ) : W :=
  ψ^[n] (WittVector.teichmuller p eps - 1)

/-- The actual inverse Frobenius iterates of the cyclotomic generator of theta's kernel. -/
noncomputable def cyclotomicOmegaIter (eps : R) (n : ℕ) : W := ψ^[n] (cyclotomicOmega eps)

variable (eps : PreTilt (integers C) p)


omit [CompleteSpace C] in
theorem cyclotomicPi_apply (n : ℕ) :
    cyclotomicPi p C eps n = WittVector.teichmuller p (ψR^[n] eps) - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cyclotomicPi, Function.iterate_succ_apply']
    change ψ (cyclotomicPi p C eps n) = _
    rw [ih, map_sub, map_one, wittFrobInv_teich, Function.iterate_succ_apply']

omit [CompleteSpace C] in
theorem cyclotomicOmegaIter_mul_pi (n : ℕ) : cyclotomicOmegaIter p C eps n * cyclotomicPi p C eps (n+1) = cyclotomicPi p C eps n := by
  rw [cyclotomicOmegaIter, cyclotomicPi, cyclotomicPi, Function.iterate_succ_apply,
    ← iterate_map_mul]
  rw [map_sub, wittFrobInv_teich, map_one, cyclotomicOmega_mul]

omit [CompleteSpace C] in
private theorem witt_frob_cancel (n : ℕ) (x : W) :
    φ^[n] (ψ^[n] x) = x :=
  (Function.LeftInverse.iterate (RingEquiv.apply_symm_apply φ) n) x

omit [CompleteSpace C] in
theorem wittFrobeniusIter_omega_self (n : ℕ) :
    wittFrobeniusIter p C n (cyclotomicOmegaIter p C eps n) = cyclotomicOmega eps := by
  rw [wittFrobeniusIter_apply, cyclotomicOmegaIter, witt_frob_cancel]

theorem theta_frobeniusIter_omega_self (heps : IsTateGenerator eps) (n : ℕ) :
    θ (wittFrobeniusIter p C n (cyclotomicOmegaIter p C eps n)) = 0 := by
  rw [wittFrobeniusIter_omega_self, fontaineTheta_cyclotomicOmega heps]

private theorem theta_frobeniusIter_omega_succ (heps : IsTateGenerator eps) (n : ℕ) :
    θ (wittFrobeniusIter p C (n+1) (cyclotomicOmega eps)) = p := by
  have ht : θ (wittFrobeniusIter p C (n+1) (WittVector.teichmuller p (ψR eps))) = 1 := by
    rw [wittFrobeniusIter_apply, witt_iterate_teich, Function.iterate_succ_apply,
      RingEquiv.apply_symm_apply, WittVector.fontaineTheta_teichmuller,
      untilt_iterate_frob_one heps.untilt_eq_one]
  simp [cyclotomicOmega, map_sum, map_pow, ht]

theorem theta_frobeniusIter_omega_of_lt (heps : IsTateGenerator eps) {i n : ℕ} (hi : i < n) :
    θ (wittFrobeniusIter p C n (cyclotomicOmegaIter p C eps i)) = p := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt hi
  subst n
  have hn : i+k+1 = k+1+i := by omega
  rw [wittFrobeniusIter_apply, cyclotomicOmegaIter, hn, Function.iterate_add_apply,
    witt_frob_cancel, ← wittFrobeniusIter_apply]
  exact theta_frobeniusIter_omega_succ p C eps heps k

theorem theta_frobeniusIter_cyclotomicPi (heps : IsTateGenerator eps) (n : ℕ) :
    θ (wittFrobeniusIter p C n (cyclotomicPi p C eps 0)) = 0 := by
  rw [cyclotomicPi_apply, Function.iterate_zero_apply, map_sub, map_one,
    wittFrobeniusIter_apply, witt_iterate_teich, map_sub, map_one, WittVector.fontaineTheta_teichmuller,
    untilt_iterate_frob_one heps.untilt_eq_one, sub_self]

/-- Every simultaneous Frobenius–theta kernel element is divisible by the
product of the first n genuine cyclotomic kernel generators. -/
theorem prod_cyclotomicOmegaIter_dvd (heps : IsTateGenerator eps) {a : W}
    (ha : ∀ n, θ (wittFrobeniusIter p C n a) = 0) (n : ℕ) :
    (∏ i ∈ range n, cyclotomicOmegaIter p C eps i) ∣ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    have hprod : θ (wittFrobeniusIter p C n (∏ i ∈ range n, cyclotomicOmegaIter p C eps i)) = (p : O)^n := by
      rw [map_prod, map_prod]
      calc
        ∏ i ∈ range n, θ (wittFrobeniusIter p C n (cyclotomicOmegaIter p C eps i)) = ∏ _i ∈ range n, (p : O) := by
          apply prod_congr rfl
          intro i hi
          exact theta_frobeniusIter_omega_of_lt p C eps heps (mem_range.mp hi)
        _ = (p : O)^n := by simp
    have hθb : θ (wittFrobeniusIter p C n b) = 0 := by
      have h := ha n
      rw [hb, map_mul, map_mul, hprod] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (p_int_ne_zero p C))
    have hdvd : cyclotomicOmega eps ∣ wittFrobeniusIter p C n b := by
      apply mem_span_singleton.mp
      rw [← ker_fontaineTheta_eq_span_cyclotomicOmega heps, RingHom.mem_ker]
      exact hθb
    obtain ⟨c,hc⟩ := hdvd
    have hbc : b = cyclotomicOmegaIter p C eps n * ψ^[n] c := by
      apply ((φ).injective.iterate n)
      rw [iterate_map_mul, cyclotomicOmegaIter, witt_frob_cancel, witt_frob_cancel,
        ← wittFrobeniusIter_apply, hc]
    refine ⟨ψ^[n] c, ?_⟩
    rw [prod_range_succ, hb, hbc, mul_assoc]

omit [CompleteSpace C] in
theorem prod_cyclotomicOmegaIter_mul_pi (n : ℕ) :
    (∏ i ∈ range n, cyclotomicOmegaIter p C eps i) * cyclotomicPi p C eps n =
      cyclotomicPi p C eps 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, mul_assoc, cyclotomicOmegaIter_mul_pi, ih]

omit [CompleteSpace C] in
theorem cyclotomicPi_coeff_zero (n : ℕ) :
    (cyclotomicPi p C eps n).coeff 0 = ψR^[n] (eps - 1) := by
  rw [cyclotomicPi_apply]
  change WittVector.constantCoeff (WittVector.teichmuller p (ψR^[n] eps) - 1) = _
  rw [map_sub, map_one, iterate_map_sub, iterate_map_one]
  rfl

private theorem norm_cyclotomicPi_coeff_zero_pow (n : ℕ) :
    ‖((cyclotomicPi p C eps n).coeff 0).untilt‖ ^ p ^ n = ‖(eps-1).untilt‖ := by
  rw [cyclotomicPi_coeff_zero, ← untiltRoot_apply, ← norm_pow, untiltRoot_pow]

/-- Reduction of any element of the simultaneous Frobenius–theta kernel is
divisible by the cyclotomic numerator. The products of finite kernel
generators detect the limiting valuation without assuming an infinite
product in the Witt ring. -/
theorem cyclotomicPi_coeff_zero_dvd_of_theta_frobeniusIter (heps : IsTateGenerator eps)
    {a : W} (ha : ∀ n, θ (wittFrobeniusIter p C n a) = 0) :
    (cyclotomicPi p C eps 0).coeff 0 ∣ a.coeff 0 := by
  rw [dvd_iff_untilt_dvd, dvd_iff_norm_le, cyclotomicPi_coeff_zero, Function.iterate_zero_apply]
  let α := ‖(a.coeff 0).untilt‖
  let β := ‖(eps-1).untilt‖
  have hβ : 0 < β := norm_pos_iff.mpr
    (fun h ↦ heps.ne_one (sub_eq_zero.mp (untilt_eq_zero.mp h)))
  have hnorm (n : ℕ) : α * ‖((cyclotomicPi p C eps n).coeff 0).untilt‖ ≤ β := by
    obtain ⟨b,hb⟩ := prod_cyclotomicOmegaIter_dvd p C eps heps ha n
    have hab : a * cyclotomicPi p C eps n = cyclotomicPi p C eps 0 * b := by
      rw [hb, mul_right_comm, prod_cyclotomicOmegaIter_mul_pi]
    have h := congrArg (fun w : W ↦ ‖(w.coeff 0).untilt‖) hab
    change ‖(WittVector.constantCoeff (a * cyclotomicPi p C eps n)).untilt‖ =
      ‖(WittVector.constantCoeff (cyclotomicPi p C eps 0 * b)).untilt‖ at h
    rw [map_mul, map_mul, map_mul, map_mul, norm_mul, norm_mul] at h
    change α * ‖((cyclotomicPi p C eps n).coeff 0).untilt‖ =
      ‖((cyclotomicPi p C eps 0).coeff 0).untilt‖ * ‖(b.coeff 0).untilt‖ at h
    rw [cyclotomicPi_coeff_zero p C eps 0, Function.iterate_zero_apply] at h
    change α * ‖((cyclotomicPi p C eps n).coeff 0).untilt‖ = β * ‖(b.coeff 0).untilt‖ at h
    rw [h]
    exact mul_le_of_le_one_right hβ.le (norm_le_one _)
  change α ≤ β
  by_contra! h
  have hα : 0 < α := hβ.trans h
  have hr : β/α < 1 := (div_lt_one hα).mpr h
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hβ hr
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt m (Fact.out : p.Prime).one_lt
  have htail : ‖((cyclotomicPi p C eps n).coeff 0).untilt‖ ≤ β/α :=
    (le_div_iff₀ hα).mpr (by rw [mul_comm]; exact hnorm n)
  have hp := pow_le_pow_left₀ (norm_nonneg _) htail (p^n)
  rw [norm_cyclotomicPi_coeff_zero_pow] at hp
  exact (not_lt_of_ge (hp.trans
    (pow_le_pow_of_le_one (div_nonneg hβ.le hα.le) hr.le hn.le))) hm

private theorem cyclotomicPi_approximation (heps : IsTateGenerator eps) {a : W}
    (ha : ∀ n, θ (wittFrobeniusIter p C n a) = 0) :
    ∃ y z : W, a = cyclotomicPi p C eps 0 * y + (p : W) * z ∧
      ∀ n, θ (wittFrobeniusIter p C n z) = 0 := by
  obtain ⟨v,hv⟩ := cyclotomicPi_coeff_zero_dvd_of_theta_frobeniusIter p C eps heps ha
  have hmem : a - cyclotomicPi p C eps 0 * WittVector.teichmuller p v ∈ span {(p : W)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, map_mul]
    change a.coeff 0 - (cyclotomicPi p C eps 0).coeff 0 * (WittVector.teichmuller p v).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, hv, sub_self]
  obtain ⟨z,hz⟩ := mem_span_singleton.mp hmem
  refine ⟨WittVector.teichmuller p v,z,by rw [← hz]; ring,fun n ↦ ?_⟩
  have hn := congrArg ((θ).comp (wittFrobeniusIter p C n)) hz
  simp only [RingHom.comp_apply, map_sub, map_mul, map_natCast, ha,
    theta_frobeniusIter_cyclotomicPi p C eps heps, zero_mul, sub_zero] at hn
  exact (mul_eq_zero.mp hn.symm).resolve_left (p_int_ne_zero p C)

/-- Fontaine–Ouyang's first Frobenius-stable Witt ideal is the principal ideal
generated by the actual cyclotomic numerator. -/
theorem forall_theta_frobeniusIter_eq_zero_iff_dvd (heps : IsTateGenerator eps) (a : W) :
    (∀ n, θ (wittFrobeniusIter p C n a) = 0) ↔ cyclotomicPi p C eps 0 ∣ a := by
  constructor
  · intro ha
    choose! f g hfg hg using fun (x : W) (hx : ∀ n, θ (wittFrobeniusIter p C n x) = 0) ↦
      cyclotomicPi_approximation p C eps heps hx
    let P : W := p
    let π₀ := cyclotomicPi p C eps 0
    have hrem (n : ℕ) : ∀ k, θ (wittFrobeniusIter p C k (g^[n] a)) = 0 := by
      induction n with
      | zero => exact ha
      | succ n ih => rw [Function.iterate_succ_apply']; exact hg _ ih
    let s (n : ℕ) : W := ∑ i ∈ range n, P^i * f (g^[i] a)
    have hs (n : ℕ) : a = π₀ * s n + P^n * g^[n] a := by
      induction n with
      | zero => simp [s]
      | succ n ih =>
        have h₁ := hfg _ (hrem n)
        have h₂ : s (n+1) = s n + P^n * f (g^[n] a) := by simp only [s, sum_range_succ]
        rw [h₂, Function.iterate_succ_apply']
        calc a = π₀ * s n + P^n * g^[n] a := ih
          _ = π₀ * s n + P^n * (π₀ * f (g^[n] a) + P * g (g^[n] a)) := by
            rw [← h₁]
          _ = _ := by ring
    have hprec := (WittVector.isAdicCompleteIdealSpanP (p := p) (k := R)).toIsPrecomplete
    have hhaus := (WittVector.isAdicCompleteIdealSpanP (p := p) (k := R)).toIsHausdorff
    obtain ⟨x,hx⟩ := hprec.prec (f := s) (by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton, ← dvd_neg,
        neg_sub]
      change P^m ∣ ∑ i ∈ range n, _ - ∑ i ∈ range m, _
      rw [← sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
      exact dvd_sum fun i hi ↦ (pow_dvd_pow P (mem_Ico.mp hi).1).mul_right _)
    refine ⟨x, hhaus.eq_iff_smodEq.mpr fun n ↦ ?_⟩
    have hxn := hx n
    rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton] at hxn ⊢
    obtain ⟨c,hc⟩ := hxn
    refine ⟨g^[n] a + π₀*c, ?_⟩
    calc a - π₀*x = (π₀*s n + P^n*g^[n] a) - π₀*x := by rw [← hs n]
      _ = P^n*g^[n] a + π₀*(s n-x) := by ring
      _ = _ := by rw [hc]; ring
  · rintro ⟨b,rfl⟩ n
    rw [map_mul, map_mul, theta_frobeniusIter_cyclotomicPi p C eps heps, zero_mul]

private theorem cyclotomicOmega_ne_zero (heps : IsTateGenerator eps) :
    cyclotomicOmega eps ≠ 0 := by
  intro h
  have h₁ := cyclotomicOmega_mul eps
  rw [h, zero_mul] at h₁
  have h₂ := congrArg (WittVector.constantCoeff : W →+* R) h₁
  rw [map_zero, map_sub, map_one] at h₂
  change 0 = eps-1 at h₂
  exact heps.ne_one (sub_eq_zero.mp h₂.symm)

private theorem cyclotomicOmega_prime (heps : IsTateGenerator eps) :
    Prime (cyclotomicOmega eps) := by
  apply (Ideal.span_singleton_prime (cyclotomicOmega_ne_zero p C eps heps)).mp
  rw [← ker_fontaineTheta_eq_span_cyclotomicOmega heps]
  exact RingHom.ker_isPrime _

/-- Every forward Frobenius iterate of the cyclotomic numerator has exactly one
theta-kernel factor, and its remaining factor has nonzero theta. -/
theorem exists_wittFrobeniusIter_pi_factor (heps : IsTateGenerator eps) (n : ℕ) :
    ∃ u : W, wittFrobeniusIter p C n (cyclotomicPi p C eps 0) = cyclotomicOmega eps * u ∧
      θ u ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨cyclotomicPi p C eps 1, ?_, ?_⟩
    · change cyclotomicPi p C eps 0 = cyclotomicOmega eps * cyclotomicPi p C eps 1
      exact (cyclotomicOmegaIter_mul_pi p C eps 0).symm
    · have h := heps 1
      rw [pow_one] at h
      rw [cyclotomicPi_apply, Function.iterate_one, map_sub, map_one,
        WittVector.fontaineTheta_teichmuller, untilt_frobeniusEquiv_symm, sub_ne_zero]
      exact h.ne_one (Fact.out : p.Prime).one_lt
  | succ n ih =>
    obtain ⟨u,hu,hθu⟩ := ih
    have hπ : wittFrobeniusIter p C (n+1) (cyclotomicPi p C eps 1) =
        wittFrobeniusIter p C n (cyclotomicPi p C eps 0) := by
      rw [wittFrobeniusIter_apply, wittFrobeniusIter_apply, cyclotomicPi, cyclotomicPi,
        Function.iterate_succ_apply, Function.iterate_one, Function.iterate_zero_apply,
        RingEquiv.apply_symm_apply]
    let v := wittFrobeniusIter p C (n+1) (cyclotomicOmega eps) * u
    refine ⟨v, ?_, ?_⟩
    · have h₀ : cyclotomicPi p C eps 0 = cyclotomicOmega eps * cyclotomicPi p C eps 1 :=
        (cyclotomicOmegaIter_mul_pi p C eps 0).symm
      rw [h₀, map_mul, hπ, hu]
      dsimp only [v]
      ring
    · change θ (wittFrobeniusIter p C (n+1) (cyclotomicOmega eps) * u) ≠ 0
      rw [map_mul, theta_frobeniusIter_omega_succ p C eps heps]
      exact mul_ne_zero (p_int_ne_zero p C) hθu

/-- Fontaine's integral Frobenius-stable Witt filtration has its full
cyclotomic principal-ideal description in every degree. -/
theorem forall_omega_pow_dvd_frobeniusIter_iff_pi_pow_dvd
    (heps : IsTateGenerator eps) (r : ℕ) (a : W) :
    (∀ n, cyclotomicOmega eps ^ r ∣ wittFrobeniusIter p C n a) ↔
      cyclotomicPi p C eps 0 ^ r ∣ a := by
  have := isDomain_preTilt (integers C) p
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    constructor
    · intro h
      have hθ (n : ℕ) : θ (wittFrobeniusIter p C n a) = 0 := by
        have hmem := mem_span_singleton.mpr (h n)
        rw [← span_singleton_pow, ← ker_fontaineTheta_eq_span_cyclotomicOmega heps] at hmem
        exact Ideal.pow_le_self (Nat.succ_ne_zero r) hmem
      obtain ⟨b,rfl⟩ := (forall_theta_frobeniusIter_eq_zero_iff_dvd p C eps heps a).mp hθ
      have hb (n : ℕ) : cyclotomicOmega eps ^ r ∣ wittFrobeniusIter p C n b := by
        obtain ⟨u,hu,hθu⟩ := exists_wittFrobeniusIter_pi_factor p C eps heps n
        have hₙ := h n
        rw [map_mul, hu, mul_assoc, pow_succ'] at hₙ
        have hₙ' := (mul_dvd_mul_iff_left (cyclotomicOmega_ne_zero p C eps heps)).mp hₙ
        apply (cyclotomicOmega_prime p C eps heps).pow_dvd_of_dvd_mul_left r _ hₙ'
        rintro ⟨v,rfl⟩
        exact hθu (by rw [map_mul, fontaineTheta_cyclotomicOmega heps, zero_mul])
      obtain ⟨v,rfl⟩ := (ih b).mp hb
      exact ⟨v,by rw [pow_succ', mul_assoc]⟩
    · rintro ⟨v,rfl⟩ n
      obtain ⟨u,hu,_⟩ := exists_wittFrobeniusIter_pi_factor p C eps heps n
      rw [map_mul, map_pow, hu, mul_pow, mul_assoc]
      exact dvd_mul_right _ _

end TruthMines.Core.NumberTheory.PadicHodge
