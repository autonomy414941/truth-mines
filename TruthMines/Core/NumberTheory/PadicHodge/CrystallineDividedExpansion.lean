module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineCyclotomicGenerators
import TruthMines.Core.NumberTheory.PadicHodge.AdicExpansion
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integral cyclotomic divided-power expansion

The entire crystalline ring admits restricted Witt expansions in divided
powers of the normalized cyclotomic generator, including at p = 2.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal Finset Filter

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

open TruthMines.Core.NumberTheory.Arith.Local

local notation "O" => integers C
local notation "R" => PreTilt O p
local notation "W" => WittVector p R
local notation "A" => ACris p C
local notation "B⁺" => BDeRhamPlus O p
local notation "ι" => wittToACris p C
local notation "θ" => thetaACris p C
local notation "δ" => dividedPowersACris p C

noncomputable local instance : Algebra W A := (ι).toAlgebra

private theorem factorization_factorial_mul_add (m j : ℕ) (hj : j < p) :
    (p*m+j).factorial.factorization p = m.factorial.factorization p+m := by
  induction j with
  | zero => simpa using Nat.factorization_factorial_mul (Fact.out : p.Prime) (n := m)
  | succ j ih =>
    rw [show p*m+(j+1)=(p*m+j)+1 by omega,Nat.factorial_succ,Nat.factorization_mul
      (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),Finsupp.add_apply,ih (by omega)]
    have hlt : p*m+j+1 < p*(m+1) := by rw [Nat.mul_succ]; omega
    have h : ¬ p ∣ p*m+j+1 := Nat.not_dvd_of_lt_of_lt_mul_succ (by omega) hlt
    rw [Nat.factorization_eq_zero_of_not_dvd h,zero_add]

omit [CompleteSpace C] [IsAlgClosed C] in
private theorem exists_factorial_unit_ratio (m j : ℕ) (hj : j < p) :
    ∃ b : W, ((p*m+j).factorial : W)*b = (p : W)^m*(m.factorial : W) := by
  let k := m.factorial.factorization p
  let d := ordCompl[p] ((p*m+j).factorial)
  let e := ordCompl[p] (m.factorial)
  have hd : ¬p ∣ d := Nat.not_dvd_ordCompl (Fact.out : p.Prime) (Nat.factorial_ne_zero _)
  obtain ⟨v,hv⟩ := (isUnit_witt_natCast_of_not_dvd p C d hd).exists_right_inv
  have hn' := Nat.ordProj_mul_ordCompl_eq_self ((p*m+j).factorial) p
  have hm' := Nat.ordProj_mul_ordCompl_eq_self (m.factorial) p
  change p^((p*m+j).factorial.factorization p)*d=(p*m+j).factorial at hn'
  rw [factorization_factorial_mul_add p m j hj] at hn'
  have hn : ((p*m+j).factorial : W) = (p : W)^(k+m)*(d : W) := by
    have hh := congrArg (fun n : ℕ => (n : W)) hn'.symm
    push_cast at hh
    exact hh
  have hm : (m.factorial : W) = (p : W)^k*(e : W) := by
    have hh := congrArg (fun n : ℕ => (n : W)) hm'.symm
    push_cast at hh
    exact hh
  refine ⟨(e : W)*v,?_⟩
  rw [hn,hm,pow_add]
  calc _ = (p : W)^m*(p : W)^k*(e : W)*((d : W)*v) := by ring
    _ = _ := by rw [hv,mul_one]; ring

variable (eps : PreTilt (integers C) p) (heps : IsTateGenerator eps)

local notation "z" => normalizedCyclotomicPi p C eps heps
local notation "ω" => cyclotomicOmega eps
/-- The divided powers of the integral normalized cyclotomic element. -/
noncomputable def normalizedCyclotomicDivPow (n : ℕ) : A := (δ).dpow n z

local notation "γz" => normalizedCyclotomicDivPow p C eps heps

private noncomputable def cyclotomicSpan : Submodule W A := Submodule.span W (Set.range γz)

local notation "M" => cyclotomicSpan p C eps heps

private theorem gamma_mem_cyclotomicSpan (n : ℕ) : γz n ∈ M :=
  Submodule.subset_span ⟨n,rfl⟩

private theorem one_mem_cyclotomicSpan : (1 : A) ∈ M := by
  simpa only [normalizedCyclotomicDivPow,DividedPowers.dpow_zero δ (normalizedCyclotomicPi_mem_ker p C eps heps)]
    using gamma_mem_cyclotomicSpan p C eps heps 0

private theorem witt_mul_mem_cyclotomicSpan (a : W) {x : A} (hx : x ∈ M) :
    ι a*x ∈ M := (M).smul_mem a hx

private theorem mul_mem_cyclotomicSpan {x y : A} (hx : x ∈ M) (hy : y ∈ M) : x*y ∈ M := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      rw [normalizedCyclotomicDivPow,normalizedCyclotomicDivPow,DividedPowers.mul_dpow δ (normalizedCyclotomicPi_mem_ker p C eps heps)]
      rw [← map_natCast ι]
      change ι (((i+j).choose i : ℕ) : W)*γz (i+j) ∈ M
      exact witt_mul_mem_cyclotomicSpan p C eps heps _ (gamma_mem_cyclotomicSpan p C eps heps _)
    | zero => simp
    | add x y hx hy ihx ihy => simpa [mul_add] using (M).add_mem ihx ihy
    | smul a x hx ih =>
      change (γz i)*(ι a*x) ∈ M
      rw [mul_left_comm]
      exact witt_mul_mem_cyclotomicSpan p C eps heps _ ih
  | zero => simp
  | add x y hx hy ihx ihy => simpa [add_mul] using (M).add_mem ihx ihy
  | smul a x hx ih =>
    change (ι a*x)*y ∈ M
    rw [mul_assoc]
    exact witt_mul_mem_cyclotomicSpan p C eps heps _ ih

private theorem omega_dpow_mem_cyclotomicSpan (n : ℕ) : (δ).dpow n (ι ω) ∈ M := by
  have hw : ι ω ∈ RingHom.ker θ :=
    wittToACris_mem_ker p C (fontaineTheta_cyclotomicOmega heps)
  obtain ⟨u,hu⟩ := exists_cyclotomicOmega_correction p C eps heps
  let v : W := ω^(p-1)*u
  have hv : ι v ∈ RingHom.ker θ := by
    rw [RingHom.mem_ker]
    change θ (ι (ω^(p-1)*u)) = 0
    rw [map_mul,map_pow,map_mul,map_pow,thetaACris_wittToACris,
      fontaineTheta_cyclotomicOmega heps,zero_pow
        (by have := (Fact.out : p.Prime).one_lt; omega),zero_mul]
  let z' : A := z + ι v
  have hz' : z' ∈ RingHom.ker θ := add_mem (normalizedCyclotomicPi_mem_ker p C eps heps) hv
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow : (p : A)*z' = (ι ω)^p := by
    dsimp [z',v]
    rw [mul_add,p_mul_normalizedCyclotomicPi,map_mul,map_pow]
    have hπ : ω*cyclotomicPi p C eps 1 = cyclotomicPi p C eps 0 := by
      simpa [cyclotomicOmegaIter] using cyclotomicOmegaIter_mul_pi p C eps 0
    have hω := congrArg ι hu
    rw [map_add,map_pow,map_mul,map_natCast] at hω
    have h₀ : (ι ω)^p=(ι ω)^(p-1)*ι ω := by
      conv_lhs => arg 2; rw [show p=(p-1)+1 by omega]
      rw [pow_succ]
    rw [← hπ,map_mul,mul_pow,h₀]
    linear_combination -(ι ω)^(p-1)*hω
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let m := n/p
    let j := n%p
    have hnj : p*m+j=n := by rw [add_comm]; exact Nat.mod_add_div n p
    have hj : j<p := Nat.mod_lt _ (by omega)
    obtain ⟨b,hb⟩ := exists_factorial_unit_ratio p C m j hj
    have hba := congrArg ι hb
    simp only [map_mul,map_pow,map_natCast,hnj] at hba
    have hEq : (δ).dpow n (ι ω) = ι b*(ι ω)^j*(δ).dpow m z' := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      rw [DividedPowers.factorial_mul_dpow_eq_pow δ hw]
      calc (ι ω)^n = (ι ω)^(p*m+j) := by rw [hnj]
        _ = ((p : A)*z')^m * (ι ω)^j := by rw [hpow,pow_add,pow_mul]
        _ = ((n.factorial : A)*ι b)*((ι ω)^j*(δ).dpow m z') := by
          rw [hba,mul_pow]
          have hh := DividedPowers.factorial_mul_dpow_eq_pow δ (n := m) hz'
          linear_combination (p : A)^m*(ι ω)^j*hh.symm
        _ = _ := by ring
    rw [hEq,← map_pow,← map_mul]
    apply witt_mul_mem_cyclotomicSpan
    by_cases hm : m=0
    · simpa [hm,DividedPowers.dpow_zero δ hz'] using one_mem_cyclotomicSpan p C eps heps
    rw [show z'=z+ι v from rfl,DividedPowers.dpow_add δ
      (normalizedCyclotomicPi_mem_ker p C eps heps) hv]
    apply (M).sum_mem
    intro ij hij
    have hij' := mem_antidiagonal.mp hij
    apply mul_mem_cyclotomicSpan _ _ _ _
    · exact gamma_mem_cyclotomicSpan p C eps heps _
    let l := (p-1)*ij.2
    have hl : l<n := by
      have hi : ij.2≤m := by omega
      have hle := Nat.mul_le_mul_left (p-1) hi
      have hlt : (p-1)*m < p*m := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hm)
      dsimp [l]; omega
    have hl' : ij.2≤l := by
      dsimp [l]
      exact Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨c,hc⟩ := Nat.factorial_dvd_factorial hl'
    have hEq' : (δ).dpow ij.2 (ι v) = ι ((c : W)*u^ij.2)*(δ).dpow l (ι ω) := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ij.2))
      rw [DividedPowers.factorial_mul_dpow_eq_pow δ hv]
      have hc' : (l.factorial : A) = (ij.2.factorial : A)*(c : A) := by exact_mod_cast hc
      simp only [v,map_mul,map_pow,map_natCast,mul_pow,← pow_mul]
      calc
        _ = (ι u)^ij.2 * ((l.factorial : A)*(δ).dpow l (ι ω)) := by
          rw [DividedPowers.factorial_mul_dpow_eq_pow δ hw]; ring
        _ = _ := by rw [hc']; ring
    rw [hEq']
    exact witt_mul_mem_cyclotomicSpan p C eps heps _ (ih l hl)

private theorem xi_dpow_mem_cyclotomicSpan (n : ℕ) : (δ).dpow n (ι (xi p C)) ∈ M := by
  have hxi : WittVector.fontaineTheta O p (xi p C) = 0 := by
    rw [← RingHom.mem_ker,ker_fontaineTheta_integers]
    exact mem_span_singleton_self _
  have hξ : xi p C ∈ span {ω} := by
    rw [← ker_fontaineTheta_eq_span_cyclotomicOmega heps,RingHom.mem_ker]
    exact hxi
  obtain ⟨v,hv⟩ := mem_span_singleton.mp hξ
  have hw : ι ω ∈ RingHom.ker θ := wittToACris_mem_ker p C (fontaineTheta_cyclotomicOmega heps)
  rw [hv,map_mul,mul_comm,DividedPowers.dpow_mul δ hw,← map_pow]
  exact witt_mul_mem_cyclotomicSpan p C eps heps _ (omega_dpow_mem_cyclotomicSpan p C eps heps n)

private theorem exists_cyclotomic_finite_mod (x : A) :
    ∃ N : ℕ, ∃ a : ℕ → W, ∃ r : A,
      x = (∑ j ∈ range N, ι (a j)*γz j) + (p : A)*r := by
  obtain ⟨a,ha,hx⟩ := x.prop
  let g (n : ℕ) : A := (δ).dpow n (ι (xi p C))
  have hnull : IsAdicNull (span {(p : A)}) (fun n => ι (a n)*g n) := by
    have h := (ha.map ι ((span_singleton_le_iff_mem _).mpr (by rw [Ideal.mem_comap,map_natCast]; exact mem_span_singleton_self _))).mul_left g
    simpa only [mul_comm] using h
  obtain ⟨y,hy⟩ := hnull.exists_hasAdicSum
  have hξ : ι (xi p C) ∈ RingHom.ker θ := wittToACris_mem_ker p C (by
    rw [← RingHom.mem_ker,ker_fontaineTheta_integers]; exact mem_span_singleton_self _)
  have hxy : y=x := by
    apply Subtype.ext
    apply hy.eq_of_divPowCompletion (ξ := xi p C)
    have halg : algebraMap W B⁺ = wittToBDeRhamPlus O p := rfl
    simpa only [HasDivPowSum,g,Subring.coe_mul,coe_dividedPowersACris_dpow p C hξ,coe_wittToACris,halg] using hx
  subst y
  obtain ⟨n,hn⟩ := (hy 1).exists
  rw [pow_one] at hn
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hn
  have hm : (∑ j ∈ range n, ι (a j)*g j) ∈ M :=
    (M).sum_mem fun j _ => witt_mul_mem_cyclotomicSpan p C eps heps _
      (xi_dpow_mem_cyclotomicSpan p C eps heps j)
  obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  let N := b.support.sup id+1
  have he : b.support ⊆ range N := fun k hk => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) hk))
  have hb' : ∑ j ∈ range N, ι (b j)*γz j = ∑ j ∈ range n, ι (a j)*g j := by
    rw [← sum_subset he (fun k hk hnot => by
      simp [Finsupp.notMem_support_iff.mp hnot])]
    exact hb
  exact ⟨N,b,r,by rw [hb',← hr]; ring⟩

/-- Every actual integral crystalline period is a convergent restricted Witt
series in the divided powers of the normalized cyclotomic generator. -/
theorem exists_crystalline_cyclotomic_expansion (x : A) :
    ∃ a : ℕ → W, IsAdicNull (span {(p : W)}) a ∧
      HasAdicSum (span {(p : A)}) (fun n => ι (a n)*γz n) x := by
  simpa only [map_natCast] using exists_adic_expansion_of_finite_mod (p : W) ι γz
    (fun x => by simpa only [map_natCast] using exists_cyclotomic_finite_mod p C eps heps x) x

end TruthMines.Core.NumberTheory.PadicHodge
