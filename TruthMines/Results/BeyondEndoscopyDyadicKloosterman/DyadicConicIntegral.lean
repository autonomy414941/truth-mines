-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicConicHensel
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Integral normalization of the conic equation, and its all-residue-
characteristic consequence for the restricted Hilbert symbol. -/
@[expose] public noncomputable section

open IsLocalRing IsDiscreteValuationRing
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {R:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem res_zero_iff_nonunit (x:R):residue R x=0↔¬IsUnit x:=by
  rw [residue_eq_zero_iff,mem_maximalIdeal,mem_nonunits_iff]

private theorem res_unit_ne {x:R}(hx:IsUnit x):residue R x≠0:=by
  exact (hx.map (residue R)).ne_zero

private theorem dvd_uniformizer_of_nonunit {ϖ x:R}(hϖ:Irreducible ϖ)(hx:¬IsUnit x):
    ϖ∣x:=by
  rw [←Ideal.mem_span_singleton,hϖ.maximalIdeal_eq.symm,mem_maximalIdeal,mem_nonunits_iff]
  exact hx

/-- Divide a nonzero integral triple by a common divisor so that at least
one coordinate is a unit. This is just total divisibility in a DVR. -/
private theorem primitive_triple (x y z:R)(h:(x,y,z)≠(0,0,0)):
    ∃ d a b c:R,d≠0∧x=d*a∧y=d*b∧z=d*c∧
      (IsUnit a∨IsUnit b∨IsUnit c):=by
  have caseX(hxy:x∣y)(hxz:x∣z):∃ d a b c:R,d≠0∧x=d*a∧y=d*b∧z=d*c∧
      (IsUnit a∨IsUnit b∨IsUnit c):=by
    obtain ⟨b,hb⟩:=hxy
    obtain ⟨c,hc⟩:=hxz
    have hx:x≠0:=by
      intro e
      apply h
      simp [e,hb,hc]
    exact ⟨x,1,b,c,hx,(mul_one _).symm,hb,hc,Or.inl isUnit_one⟩
  have caseY(hyx:y∣x)(hyz:y∣z):∃ d a b c:R,d≠0∧x=d*a∧y=d*b∧z=d*c∧
      (IsUnit a∨IsUnit b∨IsUnit c):=by
    obtain ⟨a,ha⟩:=hyx
    obtain ⟨c,hc⟩:=hyz
    have hy:y≠0:=by
      intro e
      apply h
      simp [e,ha,hc]
    exact ⟨y,a,1,c,hy,ha,(mul_one _).symm,hc,Or.inr (Or.inl isUnit_one)⟩
  have caseZ(hzx:z∣x)(hzy:z∣y):∃ d a b c:R,d≠0∧x=d*a∧y=d*b∧z=d*c∧
      (IsUnit a∨IsUnit b∨IsUnit c):=by
    obtain ⟨a,ha⟩:=hzx
    obtain ⟨b,hb⟩:=hzy
    have hz:z≠0:=by
      intro e
      apply h
      simp [e,ha,hb]
    exact ⟨z,a,b,1,hz,ha,hb,(mul_one _).symm,Or.inr (Or.inr isUnit_one)⟩
  rcases ValuationRing.dvd_total x y with hxy|hyx
  · rcases ValuationRing.dvd_total x z with hxz|hzx
    · exact caseX hxy hxz
    · exact caseZ hzx (hzx.trans hxy)
  · rcases ValuationRing.dvd_total y z with hyz|hzy
    · exact caseY hyx hyz
    · exact caseZ (hzy.trans hyx) hzy

/-- A nonzero fraction-field conic point over a unit beta and a uniformizer
can be normalized to x=1 with both remaining coordinates integral. -/
theorem conic_integral_unit {F:Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {ϖ β:R}(hϖ:Irreducible ϖ)
    (H:∃ x y z:F,(x,y,z)≠(0,0,0)∧
       z^2=algebraMap R F β*x^2+algebraMap R F ϖ*y^2):
    ∃ y z:R,z^2=β+ϖ*y^2 := by
  obtain ⟨x,y,z,hn,he⟩:=H
  obtain ⟨a,d,hd,hx⟩:=IsFractionRing.div_surjective (A:=R) x
  obtain ⟨b,e,he0,hy⟩:=IsFractionRing.div_surjective (A:=R) y
  obtain ⟨c,f,hf,hz⟩:=IsFractionRing.div_surjective (A:=R) z
  let X:=a*e*f
  let Y:=b*d*f
  let Z:=c*d*e
  have inj:Function.Injective (algebraMap R F):=IsFractionRing.injective R F
  have dn:algebraMap R F d≠0:=by simpa using hd
  have en:algebraMap R F e≠0:=by simpa using he0
  have fn:algebraMap R F f≠0:=by simpa using hf
  have hd0:d≠0:=fun h=>dn (by simp [h])
  have he1:e≠0:=fun h=>en (by simp [h])
  have hf0:f≠0:=fun h=>fn (by simp [h])
  have C:Z^2=β*X^2+ϖ*Y^2:=by
    apply inj
    rw [←hx,←hy,←hz] at he
    simp only [map_mul,map_pow,map_add] at he ⊢
    unfold X Y Z
    simp only [map_mul]
    field_simp [dn,en,fn] at he
    linear_combination he
  have CN:(X,Y,Z)≠(0,0,0):=by
    intro H0
    have hX:X=0:=congrArg Prod.fst H0
    have hY:Y=0:=congrArg (fun p:R×R×R=>p.2.1) H0
    have hZ:Z=0:=congrArg (fun p:R×R×R=>p.2.2) H0
    have a0:a=0:=by simpa [X, mul_eq_zero,he1,hf0] using hX
    have b0:b=0:=by simpa [Y, mul_eq_zero,hd0,hf0] using hY
    have c0:c=0:=by simpa [Z, mul_eq_zero,hd0,he1] using hZ
    apply hn
    rw [←hx,←hy,←hz];simp [a0,b0,c0]
  obtain ⟨k,A,B,D,hk,hA,hB,hD,prim⟩:=primitive_triple X Y Z CN
  rw [hA,hB,hD] at C
  have E:D^2=β*A^2+ϖ*B^2:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    linear_combination C
  have πz:residue R ϖ=0:=(res_zero_iff_nonunit _).2 hϖ.not_isUnit
  have au:IsUnit A:=by
    by_contra nA
    have az:residue R A=0:=(res_zero_iff_nonunit _).2 nA
    have Eq:=congrArg (residue R) E
    have dz:residue R D=0:=by
      simp only [map_pow,map_mul,map_add,πz,az,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,
        add_zero] at Eq
      exact eq_zero_of_pow_eq_zero Eq
    have nD:¬IsUnit D:=(res_zero_iff_nonunit _).1 dz
    obtain ⟨A',hA'⟩:=dvd_uniformizer_of_nonunit hϖ nA
    obtain ⟨D',hD'⟩:=dvd_uniformizer_of_nonunit hϖ nD
    have eqB:B^2=ϖ*(D'^2-β*A'^2):=by
      apply mul_left_cancel₀ hϖ.ne_zero
      rw [hA',hD'] at E
      linear_combination -E
    have hzB:residue R B=0:=by
      have h:=congrArg (residue R) eqB
      simpa [πz] using h
    exact prim.elim nA (fun h=>h.elim ((res_zero_iff_nonunit _).1 hzB) nD)
  obtain ⟨u,rfl⟩:=au
  refine ⟨(↑u⁻¹:R)*B,(↑u⁻¹:R)*D,?_⟩
  have U:(↑u⁻¹:R)*(u:R)=1:=Units.inv_mul _
  calc
    _=(↑u⁻¹:R)^2*D^2:=by ring
    _=(↑u⁻¹:R)^2*(β*(u:R)^2+ϖ*B^2):=by rw [E]
    _=β*((↑u⁻¹:R)*(u:R))^2+ϖ*((↑u⁻¹:R)*B)^2:=by ring
    _=_:=by rw [U,one_pow,mul_one]

/-- For a unit discriminant divisible by four off a square, an integral
conic solution necessarily has its second coordinate divisible by two. -/
theorem conic_coordinate_dvd_two {ϖ β s w y z:R}(hϖ:Irreducible ϖ)
    (hβ:β=s^2+4*w)(h:z^2=β+ϖ*y^2):(2:R)∣y:=by
  by_contra hn
  have yn:y≠0:=by intro e;apply hn;rw [e];exact dvd_zero _
  obtain ⟨k,hk⟩:=(ValuationRing.dvd_total y (2:R)).resolve_right hn
  have kn:¬IsUnit k:=by
    intro h
    obtain ⟨u,rfl⟩:=h
    apply hn
    refine ⟨↑u⁻¹,?_⟩
    rw [hk,mul_assoc,Units.mul_inv,mul_one]
  have kz:residue R k=0:=(res_zero_iff_nonunit _).2 kn
  have πz:residue R ϖ=0:=(res_zero_iff_nonunit _).2 hϖ.not_isUnit
  let d:=z-s
  have eqd:d^2+2*s*d=4*w+ϖ*y^2:=by dsimp [d];linear_combination h+hβ
  have yd:y∣d:=by
    by_contra hn'
    have dn:d≠0:=by intro e;apply hn';rw [e];exact dvd_zero _
    obtain ⟨l,hl⟩:=(ValuationRing.dvd_total d y).resolve_right hn'
    have ln:¬IsUnit l:=by
      intro h
      obtain ⟨u,rfl⟩:=h
      apply hn'
      refine ⟨↑u⁻¹,?_⟩
      rw [hl,mul_assoc,Units.mul_inv,mul_one]
    have lz:residue R l=0:=(res_zero_iff_nonunit _).2 ln
    have eq:1+l*k*s=l^2*(k^2*w+ϖ):=by
      apply mul_left_cancel₀ (pow_ne_zero 2 dn)
      have E:(2:R)=d*l*k:=by rw [hk,hl,mul_assoc]
      have E4:(4:R)=(d*l*k)^2:=by rw [←E];norm_num
      rw [E,E4,hl] at eqd
      linear_combination eqd
    have H:=congrArg (residue R) eq
    simp [lz] at H
  obtain ⟨t,ht⟩:=yd
  have eq:t^2+k*s*t=k^2*w+ϖ:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 yn)
    have E4:(4:R)=(y*k)^2:=by rw [←hk];norm_num
    rw [ht,hk,E4] at eqd
    linear_combination eqd
  have tz:residue R t=0:=by
    have H:=congrArg (residue R) eq
    simpa [kz,πz] using H
  obtain ⟨K,hK⟩:=dvd_uniformizer_of_nonunit hϖ kn
  obtain ⟨T,hT⟩:=dvd_uniformizer_of_nonunit hϖ ((res_zero_iff_nonunit _).1 tz)
  have impossible:1=ϖ*(T^2+K*s*T-K^2*w):=by
    apply mul_left_cancel₀ hϖ.ne_zero
    rw [hK,hT] at eq
    linear_combination -eq
  have H:=congrArg (residue R) impossible
  simp [πz] at H

/-- The exact square criterion for the projective-conic Hilbert symbol
on unit discriminants that satisfy the dyadic overorder congruence. -/
theorem localHilbertSymbol_eq_one_iff_square {F:Type*} [Field F] [Algebra R F]
    [IsFractionRing R F] [HenselianLocalRing R]
    {ϖ β:R}(hϖ:Irreducible ϖ)(hu:IsUnit β)
    (hs:∃ s w:R,β=s^2+4*w):
    localHilbertSymbol (algebraMap R F β) (algebraMap R F ϖ)=1 ↔
      ∃ z:R,z^2=β := by
  have b0:algebraMap R F β≠0:=by simpa using hu.ne_zero
  have p0:algebraMap R F ϖ≠0:=by simpa using hϖ.ne_zero
  unfold localHilbertSymbol
  simp only [b0,p0,or_self,ite_false]
  split
  next h =>
    simp only [true_iff]
    obtain ⟨y,z,e⟩:=conic_integral_unit hϖ h
    obtain ⟨s,w,hw⟩:=hs
    obtain ⟨t,ht⟩:=conic_coordinate_dvd_two hϖ hw e
    have zu:IsUnit z:=by
      apply (residue_ne_zero_iff_isUnit _).1
      intro hz
      have πz:residue R ϖ=0:=(res_zero_iff_nonunit _).2 hϖ.not_isUnit
      have H:=congrArg (residue R) e
      simp [hz,πz] at H
      exact res_unit_ne hu H.symm
    obtain ⟨u,rfl⟩:=zu
    apply exists_square_of_unit_mod_four_uniformizer hϖ u (-(t^2))
    rw [ht] at e
    linear_combination -e
  next h =>
    constructor
    · intro hn
      norm_num at hn
    · rintro ⟨z,hz⟩
      exfalso
      apply h
      refine ⟨1,0,algebraMap R F z,by simp,?_⟩
      simp [←map_pow,hz]

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
