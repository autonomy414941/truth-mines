-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicLocalValuation
public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicSquareShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Every individual summand is independent of the chosen uniformizers
and representative of its precise ideal residue class, including the
ramified dyadic case. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K:Type*}[Field K][NumberField K]

theorem local_overorder_factor (p:∀ v:FinPlace K,LocalIntegers v)
    (hp:IsUniformizerFamily p) {d:Ideal (𝓞 K)}(hd:d≠⊥){α:𝓞 K}
    (h:SatisfiesOverorderCongruence p d α)(v:FinPlace K):
    ∃ β:LocalIntegers v,
      algebraMap (𝓞 K) (LocalIntegers v) α=(p v)^(2*multiplicity v.asIdeal d)*β∧
      SquareModFour β:=by
  by_cases h₂:(2:𝓞 K)∈v.asIdeal
  · obtain ⟨s,w,e⟩:=h.2 v h₂
    exact ⟨s^2+4*w,e,s,w,rfl⟩
  · have fD:FiniteMultiplicity v.asIdeal d:=FiniteMultiplicity.of_prime_left v.prime hd
    have eD:v.asIdeal^multiplicity v.asIdeal d∣d:=(fD.pow_dvd_iff_le_multiplicity).2 le_rfl
    have e:v.asIdeal^(2*multiplicity v.asIdeal d)∣d^2:=by
      rw [mul_comm 2 _,pow_mul]
      exact pow_dvd_pow_of_dvd eD 2
    obtain ⟨β,hβ⟩:=(adic_pow_dvd_global_iff v (uniformizer_irreducible (hp v)) α _).2
      ((Ideal.dvd_iff_le.mp e) h.1)
    exact ⟨β,hβ,squareModFour_of_two_unit (adic_global_two_unit v h₂) _⟩

private theorem local_rescaled_factor (v:FinPlace K){p p' β t:LocalIntegers v}
    (u:(LocalIntegers v)ˣ)(he:p*u=p') (r ν:ℕ):
    p'^(2*r)*((↑(u⁻¹^r):LocalIntegers v)^2*(β+4*p^ν*t))=
      p^(2*r)*(β+4*p^ν*t):=by
  have E:p'^r*(↑(u⁻¹^r):LocalIntegers v)=p^r:=by
    rw [←he,mul_pow,Units.val_pow_eq_pow_val,mul_assoc,←mul_pow,Units.mul_inv,one_pow,mul_one]
  simp only [show 2*r=r*2 by omega,pow_mul]
  calc
    _=(p'^r*(↑(u⁻¹^r):LocalIntegers v))^2*(β+4*p^ν*t):=by ring
    _=_:=by rw [E]

private theorem local_rescaled_square (v:FinPlace K){p β t:LocalIntegers v}
    (u:(LocalIntegers v)ˣ)(r ν:ℕ)(h:SquareModFour β):
    SquareModFour ((↑(u⁻¹^r):LocalIntegers v)^2*(β+4*p^ν*t)):=by
  rw [mul_assoc 4 (p^ν) t]
  exact (h.add_four _).mul_sq_unit _

private theorem discriminant_diff_member {a d:Ideal (𝓞 K)}{x y c:𝓞 K}
    (h:y-x∈beKloostermanModulus a d):
    (y^2-4*c)-(x^2-4*c)∈d^2:=by
  have hle:beKloostermanModulus a d≤d^2:=Ideal.mul_le_right
  have h':y-x∈d^2:=hle h
  rw [show (y^2-4*c)-(x^2-4*c)=(y-x)*(y+x) by ring]
  exact Ideal.mul_mem_right _ _ h'

private theorem local_discriminant_shift (p:∀ v:FinPlace K,LocalIntegers v)
    (hp:IsUniformizerFamily p){a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥)
    {x y c:𝓞 K}(h:y-x∈beKloostermanModulus a d)(v:FinPlace K):
    ∃ t:LocalIntegers v,
      algebraMap (𝓞 K) (LocalIntegers v) (y^2-4*c)=
        algebraMap (𝓞 K) (LocalIntegers v) (x^2-4*c)+
          4*(p v)^(2*multiplicity v.asIdeal d)*(p v)^multiplicity v.asIdeal a*t:=by
  obtain ⟨t,ht⟩:=adic_congruence_difference v (uniformizer_irreducible (hp v)) ha hd h
  refine ⟨t*algebraMap (𝓞 K) (LocalIntegers v) (y+x),?_⟩
  calc
    _=algebraMap (𝓞 K) (LocalIntegers v) (x^2-4*c)+
      algebraMap (𝓞 K) (LocalIntegers v) ((y-x)*(y+x)):=by
        rw [←map_add]
        congr 1
        ring
    _=_:=by rw [map_mul,ht,pow_add];ring

private theorem overorder_shift_forward (p q:∀ v:FinPlace K,LocalIntegers v)
    (hp:IsUniformizerFamily p)(hq:IsUniformizerFamily q)
    {a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥)
    {x y c:𝓞 K}(h:y-x∈beKloostermanModulus a d)
    (hx:SatisfiesOverorderCongruence p d (x^2-4*c)):
    SatisfiesOverorderCongruence q d (y^2-4*c):=by
  constructor
  · have e:((y^2-4*c)-(x^2-4*c))+(x^2-4*c)∈d^2:=
      (d^2).add_mem (discriminant_diff_member h (c:=c)) hx.1
    simpa using e
  · intro v hv
    obtain ⟨β,hβ,hBs⟩:=local_overorder_factor p hp hd hx v
    obtain ⟨t,ht⟩:=local_discriminant_shift p hp ha hd h (c:=c) v
    obtain ⟨u,hu⟩:=associated_of_irreducible _ (uniformizer_irreducible (hp v))
      (uniformizer_irreducible (hq v))
    let r:=multiplicity v.asIdeal d
    let ν:=multiplicity v.asIdeal a
    let γ:LocalIntegers v:=((↑(u⁻¹^r):LocalIntegers v)^2)*(β+4*(p v)^ν*t)
    have hG:SquareModFour γ:=local_rescaled_square v u r ν hBs
    obtain ⟨s,w,hsw⟩:=hG
    refine ⟨s,w,?_⟩
    rw [←hsw]
    change _=(q v)^(2*r)*γ
    rw [local_rescaled_factor v u hu r ν,ht,hβ]
    dsimp only [r,ν]
    ring

private theorem local_div_factor (v:FinPlace K){p β:LocalIntegers v}(hp:Irreducible p)
    {α:𝓞 K}{m:ℕ}(h:algebraMap (𝓞 K) (LocalIntegers v) α=p^m*β):
    (algebraMap K (LocalField v) (α:K))/(algebraMap (LocalIntegers v) (LocalField v) p)^m=
      algebraMap (LocalIntegers v) (LocalField v) β:=by
  have h' :=congrArg (algebraMap (LocalIntegers v) (LocalField v)) h
  simp only [map_mul,map_pow] at h'
  change (algebraMap K (LocalField v) (α:K))=_ at h'
  rw [h']
  have p0:algebraMap (LocalIntegers v) (LocalField v) p≠0:=by simpa using hp.ne_zero
  field_simp

private def localSymbolPower (v:FinPlace K)(p:LocalIntegers v)
    (a d:Ideal (𝓞 K))(α:𝓞 K):ℤ:=
    (restrictedHilbertSymbol v p
      ((algebraMap K (LocalField v) (α:K))/
        (algebraMap (LocalIntegers v) (LocalField v) p)^(2*multiplicity v.asIdeal d)))^
      multiplicity v.asIdeal a

private theorem symbolPower_eq_of_factor (v:FinPlace K){p β:LocalIntegers v}
    (hp:Irreducible p){a d:Ideal (𝓞 K)}{α:𝓞 K}
    (h:algebraMap (𝓞 K) (LocalIntegers v) α=p^(2*multiplicity v.asIdeal d)*β):
    localSymbolPower v p a d α=
      (restrictedHilbertSymbol v p (algebraMap (LocalIntegers v) (LocalField v) β))^multiplicity v.asIdeal a:=by
  unfold localSymbolPower
  exact congrArg (fun t:LocalField v=>(restrictedHilbertSymbol v p t)^multiplicity v.asIdeal a)
    (local_div_factor v hp h)

private theorem local_symbol_power_shift (p q:∀ v:FinPlace K,LocalIntegers v)
    (hp:IsUniformizerFamily p)(hq:IsUniformizerFamily q)
    {a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥)
    {x y c:𝓞 K}(h:y-x∈beKloostermanModulus a d)
    (hx:SatisfiesOverorderCongruence p d (x^2-4*c))(v:FinPlace K):
    localSymbolPower v (q v) a d (y^2-4*c)=localSymbolPower v (p v) a d (x^2-4*c):=by
  by_cases hν:multiplicity v.asIdeal a=0
  · simp only [localSymbolPower,hν,pow_zero]
  obtain ⟨β,hβ,hBs⟩:=local_overorder_factor p hp hd hx v
  obtain ⟨t,ht⟩:=local_discriminant_shift p hp ha hd h (c:=c) v
  have hpp:Irreducible (p v):=uniformizer_irreducible (hp v)
  have hqq:Irreducible (q v):=uniformizer_irreducible (hq v)
  obtain ⟨u,hu⟩:=associated_of_irreducible _ hpp hqq
  let r:=multiplicity v.asIdeal d
  let ν:=multiplicity v.asIdeal a
  let γ:LocalIntegers v:=((↑(u⁻¹^r):LocalIntegers v)^2)*(β+4*(p v)^ν*t)
  have hγ:algebraMap (𝓞 K) (LocalIntegers v) (y^2-4*c)=(q v)^(2*r)*γ:=by
    rw [local_rescaled_factor v u hu r ν,ht,hβ]
    dsimp only [r,ν];ring
  have Eν:ν=1+(ν-1):=by dsimp [ν];omega
  have pν:(p v)^ν=(p v)*(p v)^(ν-1):=by
    calc
      _=(p v)^(1+(ν-1)):=congrArg (fun n:ℕ=>(p v)^n) Eν
      _=_:=by rw [pow_add,pow_one]
  have harg:γ=((↑(u⁻¹^r):LocalIntegers v)^2)*(β+4*(p v)*((p v)^(ν-1)*t)):=by
    unfold γ
    rw [pν]
    ring
  have e:restrictedHilbertSymbol v (q v) (algebraMap (LocalIntegers v) (LocalField v) γ)=
      restrictedHilbertSymbol v (p v) (algebraMap (LocalIntegers v) (LocalField v) β):=by
    exact (congrArg (fun z:LocalIntegers v=>restrictedHilbertSymbol v (q v)
      (algebraMap (LocalIntegers v) (LocalField v) z)) harg).trans
        (restrictedHilbertSymbol_shift v hpp hqq hBs (u⁻¹^r) ((p v)^(ν-1)*t))
  exact (symbolPower_eq_of_factor v hqq (a:=a) (d:=d) (α:=y^2-4*c) hγ).trans
    ((congrArg (fun j:ℤ=>j^multiplicity v.asIdeal a) e).trans
      (symbolPower_eq_of_factor v hpp (a:=a) (d:=d) (α:=x^2-4*c) hβ).symm)

theorem beKloostermanSummand_congr
    (p q:∀ v:FinPlace K,LocalIntegers v)(hp:IsUniformizerFamily p)(hq:IsUniformizerFamily q)
    (c:𝓞 K){a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥)
    {x y:𝓞 K}(h:y-x∈beKloostermanModulus a d):
    beKloostermanSummand q c a d y=beKloostermanSummand p c a d x:=by
  have hrev:x-y∈beKloostermanModulus a d:=by simpa [neg_sub] using (beKloostermanModulus a d).neg_mem h
  have E:SatisfiesOverorderCongruence q d (y^2-4*c)↔SatisfiesOverorderCongruence p d (x^2-4*c):=
    ⟨overorder_shift_forward q p hq hp ha hd hrev,overorder_shift_forward p q hp hq ha hd h⟩
  unfold beKloostermanSummand
  rw [E]
  split
  next hC =>
    unfold modifiedHilbertSymbol
    exact finprod_congr (local_symbol_power_shift p q hp hq ha hd h hC)
  next => rfl

theorem beKloostermanSum_invariant
    (p q:∀ v:FinPlace K,LocalIntegers v)(hp:IsUniformizerFamily p)(hq:IsUniformizerFamily q)
    (rep rep':∀ I:Ideal (𝓞 K),(𝓞 K⧸I)→𝓞 K)
    (hrep:IsCosetSection rep)(hrep':IsCosetSection rep')
    (c:𝓞 K){a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥):
    (∀ x:𝓞 K⧸beKloostermanModulus a d,
      beKloostermanSummand p c a d (rep _ x)=beKloostermanSummand q c a d (rep' _ x))∧
    beKloostermanSum p rep c a d=beKloostermanSum q rep' c a d:=by
  have E(x:𝓞 K⧸beKloostermanModulus a d):
      beKloostermanSummand p c a d (rep _ x)=beKloostermanSummand q c a d (rep' _ x):=by
    have H:rep' (beKloostermanModulus a d) x-rep (beKloostermanModulus a d) x∈beKloostermanModulus a d:=
      Ideal.Quotient.eq.mp ((hrep' _ x).trans (hrep _ x).symm)
    exact (beKloostermanSummand_congr p q hp hq c ha hd H).symm
  exact ⟨E,tsum_congr E⟩

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
