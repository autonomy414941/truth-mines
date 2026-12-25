module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineFrobeniusSurjectivity
import TruthMines.Core.NumberTheory.PadicHodge.AdicExpansion
import Mathlib.Data.Nat.Choose.Factorization

/-!
# The Frobenius-stable integral crystalline filtration

The simultaneous conditions on every Frobenius iterate are used to normalize
the lowest coefficient of a genuinely convergent cyclotomic expansion.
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
local notation "B⁺" => BDeRhamPlus O p
local notation "ι" => wittToACris p C
local notation "Φ" => frobeniusACris p C
local notation "θ" => thetaACris p C
local notation "δ" => dividedPowersACris p C
local notation "𝔪" => maximalIdeal B⁺
local notation "Fil" => crystallineFiltration p C

variable (eps : PreTilt (integers C) p) (heps : IsTateGenerator eps)
local notation "π₀" => cyclotomicPi p C eps 0
local notation "ω" => cyclotomicOmega eps
local notation "z" => normalizedCyclotomicPi p C eps heps
local notation "γz" => normalizedCyclotomicDivPow p C eps heps

/-- Weight s cyclotomic divided power, with the p=2 normalization included. -/
noncomputable def normalizedCyclotomicWeight (s : ℕ) : A :=
  (ι π₀)^(s%(p-1))*γz (s/(p-1))

local notation "G" => normalizedCyclotomicWeight p C eps heps

theorem normalizedCyclotomicWeight_denominator (s : ℕ) :
    (p : A)^(s/(p-1))*((s/(p-1)).factorial : A)*G s = (ι π₀)^s := by
  let q := s/(p-1)
  let v := s%(p-1)
  have hd : v+(p-1)*q=s := Nat.mod_add_div s (p-1)
  have hγ := DividedPowers.factorial_mul_dpow_eq_pow δ (n := q)
    (normalizedCyclotomicPi_mem_ker p C eps heps)
  calc
    _ = (ι π₀)^v * ((p : A)^q * ((q.factorial : A)*(δ).dpow q z)) := by
      rw [normalizedCyclotomicWeight,normalizedCyclotomicDivPow]; ring
    _ = _ := by rw [hγ,← mul_pow,p_mul_normalizedCyclotomicPi,← pow_mul,← pow_add,hd]

theorem normalizedCyclotomicWeight_mem_filtration (s : ℕ) : G s ∈ Fil s := by
  have hθ : θ (ι π₀) = 0 := by
    rw [thetaACris_wittToACris]
    exact theta_frobeniusIter_cyclotomicPi p C eps heps 0
  have hπ : (ι π₀ : B⁺) ∈ 𝔪 := by rw [mem_maximalIdeal_bDeRhamPlus_iff,← coe_thetaACris,hθ]; rfl
  change (G s : B⁺) ∈ 𝔪^s
  have hs : s%(p-1)+(p-1)*(s/(p-1))=s := Nat.mod_add_div s (p-1)
  rw [normalizedCyclotomicWeight]
  push_cast
  have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ (s%(p-1)))
    (show (γz (s/(p-1)) : B⁺) ∈ 𝔪^((p-1)*(s/(p-1))) from
      normalizedCyclotomicDivPow_mem_filtration p C eps heps _)
  rw [← pow_add,hs] at h
  exact h

theorem exists_weight_succ_coefficient (s : ℕ) :
    ∃ c : W, ι π₀*G s = ι c*G (s+1) := by
  let q := s/(p-1)
  let v := s%(p-1)
  have hp : 0<p-1 := by have := (Fact.out : p.Prime).one_lt; omega
  have hv : v<p-1 := Nat.mod_lt _ hp
  have hs : (p-1)*q+v=s := by rw [add_comm]; exact Nat.mod_add_div _ _
  by_cases h : v+1<p-1
  · have h₁ : (s+1)/(p-1)=q := by
      have he : s+1=(p-1)*q+(v+1) := by omega
      rw [he,Nat.mul_add_div hp,Nat.div_eq_of_lt h,add_zero]
    have h₂ : (s+1)%(p-1)=v+1 := by
      have he : s+1=q*(p-1)+(v+1) := by rw [mul_comm q]; omega
      rw [he,Nat.mul_add_mod_of_lt h]
    refine ⟨1,?_⟩
    rw [map_one,one_mul,normalizedCyclotomicWeight,normalizedCyclotomicWeight,h₁,h₂,pow_succ']
    rw [← mul_assoc]
  · have hv' : v+1=p-1 := by omega
    have he : s+1=(p-1)*(q+1) := by rw [Nat.mul_succ]; omega
    have h₁ : (s+1)/(p-1)=q+1 := by rw [he,Nat.mul_div_cancel_left _ hp]
    have h₂ : (s+1)%(p-1)=0 := by rw [he,Nat.mul_mod_right]
    refine ⟨(p : W)*(q+1 : ℕ),?_⟩
    change ι π₀*((ι π₀)^v*γz q) = ι _*G (s+1)
    rw [normalizedCyclotomicWeight,h₁,h₂,pow_zero,one_mul,map_mul,map_natCast,map_natCast,
      ← mul_assoc,← pow_succ',hv',← p_mul_normalizedCyclotomicPi p C eps heps]
    have hz := normalizedCyclotomicPi_mem_ker p C eps heps
    have hh := DividedPowers.mul_dpow δ (m := 1) (n := q) hz
    rw [DividedPowers.dpow_one δ hz,Nat.choose_one_right,add_comm 1 q] at hh
    rw [mul_assoc,normalizedCyclotomicDivPow,hh,normalizedCyclotomicDivPow]
    ring

noncomputable local instance : Algebra W A := (ι).toAlgebra

/-- Every integral crystalline period has a restricted expansion with one
normalized generator at each natural filtration weight. -/
theorem exists_crystalline_weight_expansion (x : A) :
    ∃ a : ℕ → W, IsAdicNull (span {(p : W)}) a ∧
      HasAdicSum (span {(p : A)}) (fun n => ι (a n)*G n) x := by
  have hgen (x : A) : ∃ N : ℕ, ∃ a : ℕ → W, ∃ y : A,
      x=(∑ j ∈ range N, ι (a j)*G j)+(p : A)*y := by
    obtain ⟨a,ha,hx⟩ := exists_crystalline_cyclotomic_expansion p C eps heps x
    obtain ⟨N,hN⟩ := (hx 1).exists
    rw [pow_one,mem_span_singleton] at hN
    obtain ⟨v,hv⟩ := hN
    have hγ (n : ℕ) : γz n = G ((p-1)*n) := by
      rw [normalizedCyclotomicWeight,Nat.mul_div_cancel_left _ (by have := (Fact.out : p.Prime).one_lt; omega),
        Nat.mul_mod_right,pow_zero,one_mul]
    let M : Submodule W A := Submodule.span W (Set.range G)
    have hmem : (∑ j ∈ range N, ι (a j)*γz j) ∈ M := by
      apply M.sum_mem
      intro j hj
      rw [hγ]
      exact M.smul_mem (a j) (Submodule.subset_span ⟨_,rfl⟩)
    obtain ⟨m,b,hb⟩ := exists_sum_range_of_mem_span G hmem
    change (∑ j ∈ range m, ι (b j)*G j) = _ at hb
    exact ⟨m,b,v,by rw [hb,← hv]; ring⟩
  simpa only [map_natCast] using exists_adic_expansion_of_finite_mod (p : W) ι G
    (fun x => by simpa only [map_natCast] using hgen x) x

omit heps

/-- The nth iterate of the actual integral crystalline Frobenius. -/
noncomputable def crystallineFrobeniusIter : ℕ → A →+* A
  | 0 => RingHom.id A
  | n+1 => (Φ).comp (crystallineFrobeniusIter n)

local notation "Φn" => crystallineFrobeniusIter p C
local notation "φn" => wittFrobeniusIter p C

theorem crystallineFrobeniusIter_witt (n : ℕ) (a : W) : Φn n (ι a)=ι (φn n a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [crystallineFrobeniusIter,RingHom.comp_apply,ih,frobeniusACris_wittToACris,
      wittFrobeniusIter,RingHom.comp_apply]; rfl

theorem crystallineFrobeniusIter_add (m n : ℕ) (x : A) : Φn (m+n) x=Φn m (Φn n x) := by
  induction m with
  | zero => simp [crystallineFrobeniusIter]
  | succ m ih => rw [Nat.succ_add,crystallineFrobeniusIter,crystallineFrobeniusIter,
      RingHom.comp_apply,RingHom.comp_apply,ih]

include heps

theorem frobenius_normalizedCyclotomicWeight (u : W)
    (hu : Φ (ι ω)=(p : A)*(ι u+z)) (s : ℕ) :
    Φ (G s)=(p : A)^s*(ι u+z)^s*G s := by
  have hs := Nat.mod_add_div s (p-1)
  rw [normalizedCyclotomicWeight,map_mul,map_pow,frobenius_cyclotomicPi_factor p C eps heps u hu,
    mul_pow,mul_pow,frobenius_normalizedCyclotomicDivPow p C eps heps u hu]
  calc
    _ = (p : A)^(s%(p-1)+(p-1)*(s/(p-1))) * (ι u+z)^(s%(p-1)+(p-1)*(s/(p-1))) *
      ((ι π₀)^(s%(p-1))*γz (s/(p-1))) := by rw [pow_add,pow_add]; ring
    _ = _ := by rw [hs]

private noncomputable def cyclotomicFactorIter (u : W) : ℕ → A
  | 0 => 1
  | n+1 => Φ (cyclotomicFactorIter u n)*(ι u+z)

private theorem iterate_normalizedCyclotomicWeight (u : W)
    (hu : Φ (ι ω)=(p : A)*(ι u+z)) (k s : ℕ) :
    Φn k (G s) = (p : A)^(k*s)*(cyclotomicFactorIter p C eps heps u k)^s*G s := by
  induction k with
  | zero => simp [crystallineFrobeniusIter,cyclotomicFactorIter]
  | succ k ih =>
    rw [crystallineFrobeniusIter,RingHom.comp_apply,ih,map_mul,map_mul,map_pow,map_natCast,
      map_pow,frobenius_normalizedCyclotomicWeight p C eps heps u hu,
      cyclotomicFactorIter,Nat.succ_mul,pow_add,mul_pow]
    ring

private theorem theta_iter_cyclotomicFactor (u : W)
    (hu : Φ (ι ω)=(p : A)*(ι u+z)) (m : ℕ) :
    θ (Φn m (ι u+z))=1 := by
  have hω : θ (Φn (m+1) (ι ω))=(p : O) := by
    rw [crystallineFrobeniusIter_witt,thetaACris_wittToACris]
    simpa [cyclotomicOmegaIter] using theta_frobeniusIter_omega_of_lt p C eps heps
      (i := 0) (n := m+1) (by omega)
  have hcomp : Φn (m+1) (ι ω)=Φn m (Φ (ι ω)) := crystallineFrobeniusIter_add p C m 1 _
  rw [hcomp,hu,map_mul,map_natCast,map_mul,map_natCast] at hω
  exact mul_left_cancel₀ (p_int_ne_zero p C) (hω.trans (mul_one _).symm)

private theorem theta_iter_cyclotomicFactorIter (u : W)
    (hu : Φ (ι ω)=(p : A)*(ι u+z)) (k m : ℕ) :
    θ (Φn m (cyclotomicFactorIter p C eps heps u k))=1 := by
  induction k generalizing m with
  | zero => simp [cyclotomicFactorIter]
  | succ k ih =>
    rw [cyclotomicFactorIter,map_mul,map_mul,theta_iter_cyclotomicFactor p C eps heps u hu,
      mul_one]
    change θ (Φn m (Φ (cyclotomicFactorIter p C eps heps u k)))=1
    have h : Φn m (Φ (cyclotomicFactorIter p C eps heps u k)) =
        Φn (m+1) (cyclotomicFactorIter p C eps heps u k) :=
      (crystallineFrobeniusIter_add p C m 1 _).symm
    rw [h,ih]

private theorem maximalIdeal_eq_span_cyclotomicPi :
    𝔪=span {(ι π₀ : B⁺)} := by
  obtain ⟨v,hv,he⟩ := exists_periodLog_eq_cyclotomicPi_mul_unit p C eps heps
  have hv' : IsUnit (v : B⁺) := hv.map (ACris p C).subtype
  rw [maximalIdeal_bDeRhamPlus_eq_span_periodLog heps,he,mul_comm,
    span_singleton_mul_left_unit hv']

private theorem cyclotomicPi_ne_zero : (ι π₀ : B⁺)≠0 := by
  obtain ⟨v,hv,he⟩ := exists_periodLog_eq_cyclotomicPi_mul_unit p C eps heps
  intro h
  rw [h,zero_mul] at he
  exact (irreducible_periodLog heps).ne_zero he

private theorem theta_zero_of_weight_mul_mem_succ (u : W)
    (hu : Φ (ι ω)=(p : A)*(ι u+z)) (k r : ℕ) (a : W)
    (hx : ι (φn k a)*Φn k (G r) ∈ Fil (r+1)) :
    WittVector.fontaineTheta O p (φn k a)=0 := by
  let V := cyclotomicFactorIter p C eps heps u k
  have hV : θ V=1 := theta_iter_cyclotomicFactorIter p C eps heps u hu k 0
  have hVu : IsUnit (V : B⁺) := by
    by_contra h
    have hmem : (V : B⁺) ∈ 𝔪 := h
    have hh := mem_maximalIdeal_bDeRhamPlus_iff.mp hmem
    rw [← coe_thetaACris,hV] at hh
    exact one_ne_zero hh
  rw [iterate_normalizedCyclotomicWeight p C eps heps u hu] at hx
  change ((ι (φn k a) * ((p : A)^(k*r)*V^r*G r) : A) : B⁺) ∈ 𝔪^(r+1) at hx
  push_cast at hx
  let q := r/(p-1)
  have hden := congrArg (fun x : A => (x : B⁺)) (normalizedCyclotomicWeight_denominator p C eps heps r)
  push_cast at hden
  have h₂ := Ideal.mul_mem_left _ ((p : B⁺)^q*(q.factorial : B⁺)) hx
  have hE : ((p : B⁺)^q*(q.factorial : B⁺))*((ι (φn k a) : B⁺)*((p : B⁺)^(k*r)*(V : B⁺)^r*(G r : B⁺))) =
      ((p : B⁺)^(k*r)*(V : B⁺)^r)*((ι (φn k a) : B⁺)*(ι π₀ : B⁺)^r) := by
    rw [← hden]
    ring
  rw [hE] at h₂
  have hpunit : IsUnit (p : B⁺) := isUnit_natCast_bDeRhamPlus
  have hgood := (Ideal.unit_mul_mem_iff_mem _ ((hpunit.pow (k*r)).mul (hVu.pow r))).mp h₂
  rw [maximalIdeal_eq_span_cyclotomicPi p C eps heps,mem_span_singleton_pow] at hgood
  obtain ⟨c,hc⟩ := hgood
  have he : (ι (φn k a) : B⁺)=(ι π₀ : B⁺)*c := by
    apply mul_left_cancel₀ (pow_ne_zero r (cyclotomicPi_ne_zero p C eps heps))
    rw [pow_succ] at hc
    linear_combination hc
  have hθπ : WittVector.fontaineTheta O p π₀ = 0 :=
    theta_frobeniusIter_cyclotomicPi p C eps heps 0
  have hθ := congrArg (thetaDeRham O p C) he
  rw [map_mul,← coe_thetaACris,← coe_thetaACris,thetaACris_wittToACris,thetaACris_wittToACris,hθπ] at hθ
  push_cast at hθ
  rw [zero_mul] at hθ
  exact_mod_cast hθ

/-- The simultaneous de Rham filtration condition on every Frobenius iterate
gives a restricted expansion in the normalized generators of
weight at least r. This is the actual Frobenius-stable integral filtration. -/
theorem exists_crystalline_stable_filtration_expansion (r : ℕ) (x : A)
    (hx : ∀ k, Φn k x ∈ Fil r) :
    ∃ a : ℕ → W, IsAdicNull (span {(p : W)}) a ∧
      HasAdicSum (span {(p : A)}) (fun n => ι (a n)*G (r+n)) x := by
  obtain ⟨u,hu,_⟩ := exists_frobeniusCyclotomic_factor p C eps heps
  induction r with
  | zero =>
    simpa only [zero_add] using exists_crystalline_weight_expansion p C eps heps x
  | succ r ih =>
    have hx' (k : ℕ) : Φn k x ∈ Fil r :=
      (Ideal.comap_mono (Ideal.pow_le_pow_right (Nat.le_succ r))) (hx k)
    obtain ⟨a,ha,hs⟩ := ih hx'
    let y : A := x-ι (a 0)*G r
    have hy : HasAdicSum (span {(p : A)}) (fun n => ι (a (n+1))*G (r+1+n)) y := by
      have ht := hs.tail
      change HasAdicSum (span {(p : A)}) (fun n => ι (a (n+1))*G (r+(n+1))) y at ht
      convert ht using 1
      funext n
      congr 2
      omega
    have hyf (k : ℕ) : Φn k y ∈ Fil (r+1) := by
      apply crystallineFiltration_mem_of_hasAdicSum p C (r+1)
        (hy.map (Φn k) ((span_singleton_le_iff_mem _).mpr (by rw [Ideal.mem_comap,map_natCast]; exact mem_span_singleton_self _)))
      intro n
      rw [map_mul,iterate_normalizedCyclotomicWeight p C eps heps u hu]
      apply Ideal.mul_mem_left
      apply Ideal.mul_mem_left
      exact (Ideal.comap_mono (Ideal.pow_le_pow_right (show r+1≤r+1+n by omega)))
        (normalizedCyclotomicWeight_mem_filtration p C eps heps _)
    have hcoeff (k : ℕ) : WittVector.fontaineTheta O p (φn k (a 0))=0 := by
      apply theta_zero_of_weight_mul_mem_succ p C eps heps u hu k r (a 0)
      have hh : Φn k (ι (a 0)*G r) = Φn k x-Φn k y := by
        simp only [y,map_sub,map_mul]
        ring
      rw [map_mul,crystallineFrobeniusIter_witt] at hh
      rw [hh]
      exact sub_mem (hx k) (hyf k)
    obtain ⟨c,hc⟩ := (forall_theta_frobeniusIter_eq_zero_iff_dvd p C eps heps (a 0)).mp hcoeff
    obtain ⟨d,hd⟩ := exists_weight_succ_coefficient p C eps heps r
    have hfirst : ι (a 0)*G r = ι (c*d)*G (r+1) := by
      rw [hc,map_mul,mul_comm (ι π₀),mul_assoc,hd,map_mul,← mul_assoc]
    let a' (n : ℕ) := a (n+1)+(Pi.single 0 (c*d) : ℕ → W) n
    refine ⟨a',ha.tail.add (isAdicNull_single 0 _),?_⟩
    have hsingle : HasAdicSum (span {(p : A)})
        (fun n => ι ((Pi.single 0 (c*d) : ℕ → W) n)*G (r+1+n)) (ι (c*d)*G (r+1)) := by
      simpa using (hasAdicSum_of_forall_eq_zero (I := span {(p : A)})
        (b := fun n => ι ((Pi.single 0 (c*d) : ℕ → W) n)*G (r+1+n)) (n := 1)
        (fun k hk => by rw [Pi.single_eq_of_ne (show k≠0 by omega),map_zero,zero_mul]))
    have hh := hy.add hsingle
    have hxy : y+ι (c*d)*G (r+1)=x := by
      change x-ι (a 0)*G r+ι (c*d)*G (r+1)=x
      rw [← hfirst,sub_add_cancel]
    rw [hxy] at hh
    simpa only [a',map_add,add_mul,Nat.succ_eq_add_one] using hh

omit heps

omit [CompleteSpace C] [IsAlgClosed C] in
private theorem exists_weight_denominator_complement (s : ℕ) :
    ∃ c : W, (p : W)^(s/(p-1))*((s/(p-1)).factorial : W)*c=(p : W)^(2*s) := by
  let q := s/(p-1)
  let k := q.factorial.factorization p
  let d := ordCompl[p] (q.factorial)
  have hk : k≤q := (Nat.factorization_factorial_le_div_pred (Fact.out : p.Prime) q).trans
    (Nat.div_le_self _ _)
  have hq : q≤s := Nat.div_le_self _ _
  have hle : q+k≤2*s := by omega
  obtain ⟨v,hv⟩ := (isUnit_witt_natCast_of_not_dvd p C d
    (Nat.not_dvd_ordCompl (Fact.out : p.Prime) (Nat.factorial_ne_zero _))).exists_right_inv
  have hd := Nat.ordProj_mul_ordCompl_eq_self q.factorial p
  change p^k*d=q.factorial at hd
  have hd' := congrArg (fun n : ℕ => (n : W)) hd
  push_cast at hd'
  refine ⟨(p : W)^(2*s-(q+k))*v,?_⟩
  change (p : W)^q*(q.factorial : W)*((p : W)^(2*s-(q+k))*v)=_
  rw [← hd']
  calc
    _ = ((p : W)^q*(p : W)^k)*(p : W)^(2*s-(q+k))*((d : W)*v) := by ring
    _ = _ := by rw [hv,mul_one,← pow_add,← pow_add,Nat.add_sub_of_le hle]

include heps

/-- Every simultaneous Frobenius filtration condition implies integral
divisibility after two Frobenius iterations, uniformly in p including p=2.
This is the integral estimate that removes negative powers of the
crystalline period from fixed periods of nonnegative Hodge filtration. -/
theorem exists_divided_periodLog_after_frobenius_two (r : ℕ) (x : A)
    (hx : ∀ k, Φn k x ∈ Fil r) :
    ∃ y : A, (Φn 2 x : B⁺) = periodLog eps ^ r*(y : B⁺) := by
  obtain ⟨a,ha,hs⟩ := exists_crystalline_stable_filtration_expansion p C eps heps r x hx
  obtain ⟨u,hu,_⟩ := exists_frobeniusCyclotomic_factor p C eps heps
  let V := cyclotomicFactorIter p C eps heps u 2
  choose c hc using exists_weight_denominator_complement p C
  have hG (s : ℕ) : Φn 2 (G s) = ι (c s)*V^s*(ι π₀)^s := by
    have hC := congrArg ι (hc s)
    simp only [map_mul,map_pow,map_natCast] at hC
    have hnz : (p : A)^(s/(p-1))*((s/(p-1)).factorial : A) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    apply mul_left_cancel₀ hnz
    rw [iterate_normalizedCyclotomicWeight p C eps heps u hu]
    calc
      _ = (p : A)^(2*s)*V^s*((p : A)^(s/(p-1))*((s/(p-1)).factorial : A)*G s) := by ring
      _ = (p : A)^(2*s)*V^s*(ι π₀)^s := by rw [normalizedCyclotomicWeight_denominator]
      _ = _ := by rw [← hC]; ring
  obtain ⟨v,hv,hlog⟩ := exists_periodLog_eq_cyclotomicPi_mul_unit p C eps heps
  obtain ⟨w,hw⟩ := hv.exists_right_inv
  let t : A := ι π₀*v
  have htw : t*w = ι π₀ := by dsimp [t]; rw [mul_assoc,hw,mul_one]
  let b (n : ℕ) := ι (c (r+n))*V^(r+n)*(ι π₀)^n*w^r
  have hshift (n : ℕ) : Φn 2 (G (r+n)) = t^r*b n := by
    rw [hG,show (ι π₀)^(r+n)=(ι π₀)^r*(ι π₀)^n by rw [pow_add]]
    dsimp [b]
    have h₀ : t^r*w^r=(ι π₀)^r := by rw [← mul_pow,htw]
    rw [← h₀]
    ring
  let e (n : ℕ) := Φn 2 (ι (a n))*b n
  have hnull : IsAdicNull (span {(p : A)}) e := by
    have hh := (ha.map ((Φn 2).comp ι) ((span_singleton_le_iff_mem _).mpr (by
      rw [Ideal.mem_comap,map_natCast]; exact mem_span_singleton_self _))).mul_left b
    simpa only [e,mul_comm,RingHom.comp_apply] using hh
  obtain ⟨y,hy⟩ := hnull.exists_hasAdicSum
  have he : Φn 2 x=t^r*y := by
    have hh := hs.map (Φn 2) ((span_singleton_le_iff_mem _).mpr (by
      rw [Ideal.mem_comap,map_natCast]; exact mem_span_singleton_self _))
    have hh' := hy.mul_left (t^r)
    apply hh.unique
    simpa only [e,map_mul,hshift,mul_assoc,mul_left_comm] using hh'
  refine ⟨y,?_⟩
  have he' := congrArg (fun x : A => (x : B⁺)) he
  push_cast at he'
  have ht : (t : B⁺) = periodLog eps := by rw [hlog]; rfl
  rw [ht] at he'
  exact he'

end TruthMines.Core.NumberTheory.PadicHodge
