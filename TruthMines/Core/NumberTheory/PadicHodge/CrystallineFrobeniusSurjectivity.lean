module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineDividedExpansion
import TruthMines.Core.NumberTheory.PadicHodge.TiltFrobeniusEquation

/-!
# Filtered crystalline Frobenius equations

For every integral crystalline period b and nonnegative degree r, there is
an actual filtered integral period x with φ(x) = p^r (x + b). We do not
assert that φ/p^r is integral on the whole filtered piece. The construction
uses the cyclotomic divided powers and integral Witt Frobenius equations.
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
local notation "φ" => WittVector.frobeniusEquiv p R
local notation "Φ" => frobeniusACris p C
local notation "θ" => thetaACris p C
local notation "δ" => dividedPowersACris p C
local notation "𝔪" => maximalIdeal B⁺

/-- The actual de Rham filtration induced on the integral crystalline ring. -/
noncomputable def crystallineFiltration (r : ℕ) : Ideal A :=
  (𝔪^r).comap (ACris p C).subtype

local notation "Fil" => crystallineFiltration p C

variable (eps : PreTilt (integers C) p) (heps : IsTateGenerator eps)

local notation "π₀" => cyclotomicPi p C eps 0
local notation "π₁" => cyclotomicPi p C eps 1
local notation "ω" => cyclotomicOmega eps
local notation "z" => normalizedCyclotomicPi p C eps heps
local notation "γz" => normalizedCyclotomicDivPow p C eps heps

private theorem cyclotomicPi_mem_maximalIdeal (heps : IsTateGenerator eps) : (ι π₀ : B⁺) ∈ 𝔪 := by
  rw [mem_maximalIdeal_bDeRhamPlus_iff,← coe_thetaACris,thetaACris_wittToACris]
  exact_mod_cast (show WittVector.fontaineTheta O p π₀ = 0 from
    theta_frobeniusIter_cyclotomicPi p C eps heps 0)

private theorem cyclotomicOmega_mem_maximalIdeal (heps : IsTateGenerator eps) : (ι ω : B⁺) ∈ 𝔪 := by
  rw [mem_maximalIdeal_bDeRhamPlus_iff,← coe_thetaACris,thetaACris_wittToACris]
  exact_mod_cast fontaineTheta_cyclotomicOmega heps

private theorem normalizedCyclotomicPi_mem_pow : (z : B⁺) ∈ 𝔪^(p-1) := by
  apply (Ideal.unit_mul_mem_iff_mem _ (show IsUnit (p : B⁺) from isUnit_natCast_bDeRhamPlus)).mp
  have h := congrArg (fun x : A => (x : B⁺)) (p_mul_normalizedCyclotomicPi p C eps heps)
  push_cast at h
  rw [h]
  exact Ideal.pow_mem_pow (cyclotomicPi_mem_maximalIdeal p C eps heps) _

theorem normalizedCyclotomicDivPow_mem_filtration (n : ℕ) : γz n ∈ Fil ((p-1)*n) := by
  change (γz n : B⁺) ∈ 𝔪^((p-1)*n)
  apply (Ideal.unit_mul_mem_iff_mem _ (isUnit_natCast_of_algebraRat n.factorial_ne_zero)).mp
  have h := congrArg (fun x : A => (x : B⁺))
    (DividedPowers.factorial_mul_dpow_eq_pow δ (n := n) (normalizedCyclotomicPi_mem_ker p C eps heps))
  push_cast at h
  rw [normalizedCyclotomicDivPow,h,pow_mul]
  exact Ideal.pow_mem_pow (normalizedCyclotomicPi_mem_pow p C eps heps) _

private theorem omega_mul_dpow_mem_filtration (j n : ℕ) :
    (ι ω)^j * γz n ∈ Fil (j+(p-1)*n) := by
  change ((↑((ι ω)^j * γz n) : B⁺)) ∈ 𝔪^(j+(p-1)*n)
  push_cast
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (cyclotomicOmega_mem_maximalIdeal p C eps heps) j)
    (normalizedCyclotomicDivPow_mem_filtration p C eps heps n)

theorem frobenius_cyclotomicPi_factor (u : W)
    (hu : Φ (ι ω) = (p : A)*(ι u+z)) :
    Φ (ι π₀) = (p : A)*(ι u+z)*ι π₀ := by
  have hπ : ω*π₁ = π₀ := by
    simpa [cyclotomicOmegaIter] using cyclotomicOmegaIter_mul_pi p C eps 0
  rw [← hπ,map_mul,map_mul,hu,frobeniusACris_wittToACris]
  change _ * ι (φ π₁) = _
  rw [frobenius_cyclotomicPi_succ p C eps 0,← map_mul,hπ]

theorem frobenius_normalizedCyclotomicDivPow (u : W)
    (hu : Φ (ι ω) = (p : A)*(ι u+z)) (n : ℕ) :
    Φ (γz n) = (p : A)^((p-1)*n)*(ι u+z)^((p-1)*n)*γz n := by
  have hfπ := frobenius_cyclotomicPi_factor p C eps heps u hu
  have hfz : Φ z = (p : A)^(p-1)*(ι u+z)^(p-1)*z := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have h := congrArg Φ (p_mul_normalizedCyclotomicPi p C eps heps)
    rw [map_mul,map_natCast,map_pow,hfπ,mul_pow,mul_pow] at h
    calc _ = _ := h
      _ = _ := by rw [← p_mul_normalizedCyclotomicPi p C eps heps]; ring
  have hfac := DividedPowers.factorial_mul_dpow_eq_pow δ (n := n)
    (normalizedCyclotomicPi_mem_ker p C eps heps)
  have h := congrArg Φ hfac
  rw [map_mul,map_natCast,map_pow,hfz,mul_pow,mul_pow,← pow_mul,← pow_mul] at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [normalizedCyclotomicDivPow]
  linear_combination h - (p : A)^((p-1)*n)*(ι u+z)^((p-1)*n)*hfac

private theorem frobenius_omega_mul_dpow (u : W)
    (hu : Φ (ι ω) = (p : A)*(ι u+z)) (j n : ℕ) :
    Φ ((ι ω)^j*γz n) = (p : A)^(j+(p-1)*n)*(ι u+z)^(j+(p-1)*n)*γz n := by
  rw [map_mul,map_pow,hu,mul_pow,frobenius_normalizedCyclotomicDivPow p C eps heps u hu]
  rw [pow_add,pow_add]
  ring

private theorem cyclotomic_dpow_mul_pow (n k : ℕ) :
    z^k*γz n = ι (((k.factorial*((k+n).choose k) : ℕ) : W))*γz (k+n) := by
  rw [← DividedPowers.factorial_mul_dpow_eq_pow δ (n := k)
    (normalizedCyclotomicPi_mem_ker p C eps heps),mul_assoc,normalizedCyclotomicDivPow,
    DividedPowers.mul_dpow δ (normalizedCyclotomicPi_mem_ker p C eps heps)]
  simp only [Nat.cast_mul,map_mul,map_natCast,normalizedCyclotomicDivPow]
  ring

private def approximateFrobeniusImage (r : ℕ) : AddSubgroup A where
  carrier := {b | ∃ x ∈ Fil r, ∃ c : A, Φ x = (p : A)^r*(x+b+(p : A)*c)}
  zero_mem' := ⟨0,zero_mem _,0,by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx,c,hc⟩ ⟨y,hy,d,hd⟩
    refine ⟨x+y,add_mem hx hy,c+d,?_⟩
    rw [map_add,hc,hd]
    ring
  neg_mem' := by
    rintro b ⟨x,hx,c,hc⟩
    refine ⟨-x,neg_mem hx,-c,?_⟩
    rw [map_neg,hc]
    ring

local notation "N" => approximateFrobeniusImage p C

private theorem p_mul_mem_approximateFrobeniusImage (r : ℕ) (a : A) :
    (p : A)*a ∈ N r := ⟨0,zero_mem _,-a,by simp⟩

private theorem high_dpow_mem_approx (r n : ℕ) (a u : W)
    (hu : Φ (ι ω) = (p : A)*(ι u+z)) (h : r < (p-1)*n) :
    ι a*γz n ∈ N r := by
  let w := (p-1)*n
  let b : A := ι a*γz n
  have hmem : b ∈ Fil r := Ideal.mul_mem_left _ _ ((Ideal.comap_mono
    (Ideal.pow_le_pow_right h.le)) (normalizedCyclotomicDivPow_mem_filtration p C eps heps n))
  refine ⟨-b,neg_mem hmem,-((p : A)^(w-r-1)*ι (φ a)*(ι u+z)^w*γz n),?_⟩
  dsimp [b]
  rw [map_neg,map_mul,frobeniusACris_wittToACris,frobenius_normalizedCyclotomicDivPow p C eps heps u hu]
  have hpow : (p : A)^w = (p : A)^r*(p : A)*(p : A)^(w-r-1) := by
    rw [← pow_succ,← pow_add]
    congr 1
    omega
  change -(ι (φ a)*((p : A)^w*(ι u+z)^w*γz n)) = _
  rw [hpow]
  ring

private theorem cyclotomic_binomial (u y : W) (r n : ℕ) :
    ι y*(ι u+z)^r*γz n =
      ι (y*u^r)*γz n +
        ∑ k ∈ range r, ι (y*u^(r-(k+1))*((r.choose (k+1) : ℕ) : W)*
          (((k+1).factorial*(((k+1)+n).choose (k+1)) : ℕ) : W))*γz ((k+1)+n) := by
  rw [add_comm (ι u) z,add_pow,mul_sum,sum_mul,Finset.sum_range_succ']
  have h₀ : ι y*(z^0*(ι u)^(r-0)*(r.choose 0 : A))*γz n = ι (y*u^r)*γz n := by
    simp [map_mul,map_pow]
  rw [h₀,add_comm]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hEq := cyclotomic_dpow_mul_pow p C eps heps n (k+1)
  simp only [map_mul,map_pow,map_natCast]
  calc ι y * (z^(k+1)*(ι u)^(r-(k+1))*(r.choose (k+1) : A))*γz n =
      ι y*(ι u)^(r-(k+1))*(r.choose (k+1) : A)*(z^(k+1)*γz n) := by ring
    _ = _ := by rw [hEq,map_natCast]; ring

private theorem all_dpow_mem_approx (r : ℕ) (u : W) (hu : Φ (ι ω) = (p : A)*(ι u+z))
    (huunit : IsUnit u) (n : ℕ) (a : W) : ι a*γz n ∈ N r := by
  have key (d : ℕ) : ∀ n : ℕ, r < (p-1)*n+d → ∀ a : W, ι a*γz n ∈ N r := by
    induction d with
    | zero =>
      intro n h a
      exact high_dpow_mem_approx p C eps heps r n a u hu (by simpa using h)
    | succ d ih =>
      intro n hd a
      by_cases hhigh : r < (p-1)*n
      · exact high_dpow_mem_approx p C eps heps r n a u hu hhigh
      let j := r-(p-1)*n
      have hj : j+(p-1)*n=r := Nat.sub_add_cancel (not_lt.mp hhigh)
      obtain ⟨v,hv⟩ := (huunit.pow r).exists_right_inv
      obtain ⟨y,hy⟩ := exists_witt_frobenius_sub_mul_eq p C (v*ω^j) (v*a)
      have he : u^r*φ y-ω^j*y=a := by
        calc
          u^r*φ y-ω^j*y = u^r*(φ y-(v*ω^j)*y) := by
            linear_combination (ω^j*y)*hv
          _ = a := by rw [hy,← mul_assoc,hv,one_mul]
      let c (k : ℕ) : W := (φ y)*u^(r-(k+1))*((r.choose (k+1) : ℕ) : W)*
          (((k+1).factorial*(((k+1)+n).choose (k+1)) : ℕ) : W)
      let E : A := ∑ k ∈ range r, ι (c k)*γz ((k+1)+n)
      have hE : E ∈ N r := by
        apply (N r).sum_mem
        intro k hk
        apply ih ((k+1)+n) _ (c k)
        have hp : 2≤p := (Fact.out : p.Prime).two_le
        have hle : 1≤(p-1)*(k+1) := Nat.mul_pos (by omega) (by omega)
        rw [Nat.mul_add]
        omega
      let x : A := ι y*((ι ω)^j*γz n)
      have hx : x ∈ Fil r := Ideal.mul_mem_left _ _ (hj ▸ omega_mul_dpow_mem_filtration p C eps heps j n)
      have hsol : ι a*γz n+E ∈ N r := by
        refine ⟨x,hx,0,?_⟩
        dsimp [x]
        rw [map_mul,frobeniusACris_wittToACris,frobenius_omega_mul_dpow p C eps heps u hu,hj,mul_zero,add_zero]
        change ι (φ y)*((p : A)^r*(ι u+z)^r*γz n) = _
        have hB := cyclotomic_binomial p C eps heps u (φ y) r n
        have hW := congrArg ι he
        simp only [map_sub,map_mul,map_pow] at hW
        calc
          _ = (p : A)^r*(ι (φ y)*(ι u+z)^r*γz n) := by ring
          _ = (p : A)^r*(ι ((φ y)*u^r)*γz n+E) := by rw [hB]
          _ = _ := by
            simp only [map_mul,map_pow]
            linear_combination (p : A)^r*γz n*hW
      simpa using (N r).sub_mem hsol hE
  exact key (r+1) n (by omega) a

include heps

/-- Every right hand side of the normalized filtered Frobenius equation is
solvable modulo p in the actual integral crystalline ring. -/
theorem exists_filtered_frobenius_approximation (r : ℕ) (b : A) :
    ∃ x ∈ Fil r, ∃ c : A, Φ x = (p : A)^r*(x+b+(p : A)*c) := by
  obtain ⟨u,hu,hθ⟩ := exists_frobeniusCyclotomic_factor p C eps heps
  have hunit := isUnit_witt_of_fontaineTheta_one p C u
    (by rwa [thetaACris_wittToACris] at hθ)
  obtain ⟨a,ha,hb⟩ := exists_crystalline_cyclotomic_expansion p C eps heps b
  obtain ⟨m,hm⟩ := (hb 1).exists
  rw [pow_one,mem_span_singleton] at hm
  obtain ⟨c,hc⟩ := hm
  have hs : (∑ j ∈ range m, ι (a j)*γz j) ∈ N r :=
    (N r).sum_mem (fun j _ => all_dpow_mem_approx p C eps heps r u hu hunit j (a j))
  have h : b ∈ N r := by
    have hb' : b = (∑ j ∈ range m, ι (a j)*γz j)+(p : A)*c := by rw [← hc]; ring
    rw [hb']
    exact (N r).add_mem hs (p_mul_mem_approximateFrobeniusImage p C r c)
  exact h

omit heps

/-- The induced crystalline filtration is closed for the p-adic topology on
the integral crystalline ring. -/
theorem crystallineFiltration_mem_of_adic_approx (r : ℕ) (x : A)
    (h : ∀ m : ℕ, ∃ y ∈ Fil r, x-y ∈ span {(p : A)}^m) : x ∈ Fil r := by
  change (x : B⁺) ∈ 𝔪^r
  have hspan : 𝔪 = span {algebraMap W B⁺ (xi p C)} :=
    maximalIdeal_bDeRhamPlus_eq_span_xi
  rw [hspan]
  apply mem_span_pow_of_forall_exists_mem (p := p)
  intro m
  obtain ⟨y,hy,hxy⟩ := h m
  obtain ⟨v,hv⟩ := mem_span_singleton_pow.mp hxy
  have hB := congrArg (fun x : A => (x : B⁺)) hv
  push_cast at hB
  refine ⟨(v : B⁺),v.prop,?_⟩
  have he : (x : B⁺)-(p : B⁺)^m*(v : B⁺) = y := by linear_combination hB
  rw [he,← hspan]
  exact hy

/-- The p-adic sum of elements of the induced crystalline filtration remains
in that filtration. -/
theorem crystallineFiltration_mem_of_hasAdicSum (r : ℕ) {f : ℕ → A} {x : A}
    (h : HasAdicSum (span {(p : A)}) f x) (hf : ∀ n, f n ∈ Fil r) : x ∈ Fil r := by
  apply crystallineFiltration_mem_of_adic_approx p C r x
  intro m
  obtain ⟨n,hn⟩ := (h m).exists
  exact ⟨_,(Fil r).sum_mem (fun k _ => hf k),hn⟩

include heps

/-- The integral lifting statement of Fontaine–Ouyang, Proposition 6.24:
for every integral b and nonnegative r, there is x in the actual Fil^r
A_cris satisfying φ(x) = p^r (x+b). In particular φ(x) is divisible by p^r
for the chosen x, not necessarily for all elements of the filtered piece. -/
theorem exists_filtered_frobenius_preimage (r : ℕ) (b : A) :
    ∃ x ∈ Fil r, Φ x = (p : A)^r*(x+b) := by
  choose f hf c hfc using exists_filtered_frobenius_approximation p C eps heps r
  let g (b : A) := -c b
  let P : A := p
  let L (x : A) := Φ x-P^r*x
  have hfg (b : A) : P^r*b = L (f b)+P^(r+1)*g b := by
    dsimp [L,g]
    rw [hfc b,pow_succ]
    ring
  have hadd (x y : A) : L (x+y) = L x+L y := by simp only [L,map_add,mul_add]; ring
  have hsub (x y : A) : L (x-y) = L x-L y := by simp only [L,map_sub,mul_sub]; ring
  have hpow (n : ℕ) (x : A) : L (P^n*x) = P^n*L x := by
    simp only [L,P,map_mul,map_pow,map_natCast]; ring
  let t (n : ℕ) := P^n*f (g^[n] b)
  let s (n : ℕ) := ∑ i ∈ range n,t i
  have hn : IsAdicNull (span {P}) t :=
    IsAdicNull.of_forall_mem_pow fun n => mem_span_singleton_pow.mpr (dvd_mul_right _ _)
  obtain ⟨x,hx⟩ := hn.exists_hasAdicSum
  have hs (n : ℕ) : P^r*b = L (s n)+P^n*P^r*g^[n] b := by
    induction n with
    | zero => simp [s,L]
    | succ n ih =>
      have h₁ := hfg (g^[n] b)
      have h₂ : s (n+1) = s n + P^n*f (g^[n] b) := by simp [s,t,sum_range_succ]
      rw [h₂,hadd,hpow,Function.iterate_succ_apply']
      calc
        P^r*b = L (s n)+P^n*P^r*g^[n] b := ih
        _ = L (s n)+P^n*(L (f (g^[n] b))+P^(r+1)*g (g^[n] b)) := by rw [← h₁]; ring
        _ = _ := by rw [pow_succ,pow_succ]; ring
  have hxm (n : ℕ) : x-s n ∈ span {P}^n :=
    hx.sub_sum_range_mem fun k hk => mem_span_singleton_pow.mpr ((pow_dvd_pow P hk).mul_right _)
  refine ⟨x, crystallineFiltration_mem_of_adic_approx p C r x (fun n => ?_),?_⟩
  · exact ⟨s n,(Fil r).sum_mem fun k _ => Ideal.mul_mem_left _ _ (hf _),hxm n⟩
  · have hL : L x = P^r*b := by
      apply (isAdicComplete_aCris p C).toIsHausdorff.eq_iff_smodEq.mpr
      intro n
      rw [SModEq.sub_mem,smul_eq_mul,mul_top,mem_span_singleton_pow]
      obtain ⟨a,ha⟩ := mem_span_singleton_pow.mp (hxm n)
      refine ⟨L a-P^r*g^[n] b,?_⟩
      calc
        L x-P^r*b = L x-(L (s n)+P^n*P^r*g^[n] b) := by rw [← hs n]
        _ = L (x-s n)-P^n*P^r*g^[n] b := by rw [hsub]; ring
        _ = _ := by rw [ha,hpow]; ring
    dsimp [L,P] at hL
    linear_combination hL

end TruthMines.Core.NumberTheory.PadicHodge
