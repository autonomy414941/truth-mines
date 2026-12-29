-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicPlaces
import Mathlib.Tactic.Ring

/-! Stability of the square-modulo-four predicate and the restricted
conic sign under the exact local modulus shifts. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

def SquareModFour {R:Type*} [CommRing R](β:R):Prop:=∃ s w:R,β=s^2+4*w

section General
variable {R:Type*}[CommRing R]

theorem SquareModFour.add_four {β:R}(h:SquareModFour β)(t:R):SquareModFour (β+4*t):=by
  obtain ⟨s,w,hw⟩:=h
  refine ⟨s,w+t,?_⟩
  rw [hw];ring

theorem SquareModFour.mul_sq_unit {β:R}(h:SquareModFour β)(u:Rˣ):
    SquareModFour ((u:R)^2*β):=by
  obtain ⟨s,w,hw⟩:=h
  refine ⟨(u:R)*s,(u:R)^2*w,?_⟩
  rw [hw];ring

theorem squareModFour_of_two_unit (h:IsUnit (2:R))(β:R):SquareModFour β:=by
  obtain ⟨u,hu⟩:=h
  refine ⟨0,(↑u⁻¹:R)^2*β,?_⟩
  have E:(4:R)=(u:R)^2:=by rw [hu];norm_num
  rw [E,zero_pow (by decide : (2:ℕ)≠0),zero_add,←mul_assoc,←mul_pow,Units.mul_inv,one_pow,one_mul]

theorem square_mul_unit_sq_iff (u:Rˣ)(β:R):
    (∃ z:R,z^2=(u:R)^2*β)↔∃ z:R,z^2=β:=by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨(↑u⁻¹:R)*z,?_⟩
    rw [mul_pow,hz,←mul_assoc,←mul_pow,Units.inv_mul,one_pow,one_mul]
  · rintro ⟨z,hz⟩
    exact ⟨(u:R)*z,by rw [mul_pow,hz]⟩

theorem unit_mul_unit_sq_iff (u:Rˣ)(β:R):IsUnit ((u:R)^2*β)↔IsUnit β:=by
  exact ⟨isUnit_of_mul_isUnit_right,fun h=>(u.isUnit.pow _).mul h⟩
end General

section Local
variable {R:Type*}[CommRing R][IsLocalRing R]

theorem unit_add_four_nonunit_iff {p β:R}(hp:¬IsUnit p)(t:R):
    IsUnit (β+4*p*t)↔IsUnit β:=by
  have e:residue R p=0:=(residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hp)
  rw [←residue_ne_zero_iff_isUnit,←residue_ne_zero_iff_isUnit]
  simp [e]
end Local

section Hensel
variable {R:Type*}[CommRing R][HenselianLocalRing R]

theorem square_add_four_uniformizer_iff {p β:R}(hp:Irreducible p)(hβ:IsUnit β)(t:R):
    (∃ z:R,z^2=β+4*p*t)↔∃ z:R,z^2=β:=by
  obtain ⟨u,rfl⟩:=hβ
  obtain ⟨r,hr⟩:=exists_square_of_unit_mod_four_uniformizer hp (1:Rˣ) ((↑u⁻¹:R)*t)
    (β:=1+4*p*((↑u⁻¹:R)*t)) (by simp)
  have hEq:(u:R)+4*p*t=(u:R)*r^2:=by
    rw [hr]
    calc
      _=(u:R)+4*p*((u:R)*(↑u⁻¹:R))*t:=by rw [Units.mul_inv,mul_one]
      _=_:=by ring
  have ur:IsUnit r:=by
    have h:= (unit_add_four_nonunit_iff hp.not_isUnit (β:=(1:R)) ((↑u⁻¹:R)*t)).2 isUnit_one
    rw [←hr] at h
    rw [pow_two] at h
    exact isUnit_of_mul_isUnit_right h
  obtain ⟨v,rfl⟩:=ur
  rw [hEq,mul_comm (u:R),square_mul_unit_sq_iff]
end Hensel

variable {K:Type*}[Field K][NumberField K]

theorem restrictedHilbertSymbol_unit_cases (v:FinPlace K)
    {p β:v.adicCompletionIntegers K}(hp:Irreducible p)(hβ:IsUnit β):
    restrictedHilbertSymbol v p (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) β)=1∨
      restrictedHilbertSymbol v p (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) β)=-1:=by
  rw [restrictedHilbertSymbol_of_unit v p β hβ]
  have h₁:algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) β≠0:=by simpa using hβ.ne_zero
  have h₂:algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) p≠0:=by simpa using hp.ne_zero
  unfold localHilbertSymbol
  simp only [h₁,h₂,or_self,ite_false]
  split <;> simp

/-- In the exact local modulus, a unit-square rescaling (including a
change of uniformizer) and a four-uniformizer shift do not change the restricted sign. -/
theorem restrictedHilbertSymbol_shift (v:FinPlace K)
    {p p' β:v.adicCompletionIntegers K}(hp:Irreducible p)(hp':Irreducible p')
    (hβ:SquareModFour β)(u:(v.adicCompletionIntegers K)ˣ)(t:v.adicCompletionIntegers K):
    restrictedHilbertSymbol v p'
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
        ((u:v.adicCompletionIntegers K)^2*(β+4*p*t)))=
    restrictedHilbertSymbol v p (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) β):=by
  let :=adic_integer_henselian v
  let γ: v.adicCompletionIntegers K:=(u:v.adicCompletionIntegers K)^2*(β+4*p*t)
  have U:IsUnit γ↔IsUnit β:=(unit_mul_unit_sq_iff u _).trans (unit_add_four_nonunit_iff hp.not_isUnit t)
  have hγ:SquareModFour γ:=by
    unfold γ
    rw [mul_assoc 4 p t]
    exact (hβ.add_four (p*t)).mul_sq_unit u
  change restrictedHilbertSymbol v p' (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) γ)=_
  by_cases hβu:IsUnit β
  · have hγu:=U.2 hβu
    have E:(∃ z:v.adicCompletionIntegers K,z^2=γ)↔∃ z:v.adicCompletionIntegers K,z^2=β:=
      (square_mul_unit_sq_iff u _).trans (square_add_four_uniformizer_iff hp hβu t)
    have H: (restrictedHilbertSymbol v p' (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) γ)=1)↔
      restrictedHilbertSymbol v p (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) β)=1:=
      (restrictedHilbertSymbol_of_square_congruence_iff v hp' hγu hγ).trans
        (E.trans (restrictedHilbertSymbol_of_square_congruence_iff v hp hβu hβ).symm)
    rcases restrictedHilbertSymbol_unit_cases v hp hβu with hv|hv
    · exact (H.2 hv).trans hv.symm
    · rcases restrictedHilbertSymbol_unit_cases v hp' hγu with hw|hw
      · have q:=H.1 hw
        rw [hv] at q
        norm_num at q
      · exact hw.trans hv.symm
  · rw [restrictedHilbertSymbol_of_nonunit v p' γ (fun h=>hβu (U.1 h)),
        restrictedHilbertSymbol_of_nonunit v p β hβu]

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
