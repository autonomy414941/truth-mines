-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.Statement
public import TruthMines.Core.NumberTheory.Arith.Local.Adic
public import TruthMines.Core.NumberTheory.Arith.Place.AdicCompletionComparison
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The actual conic Hilbert symbol on a unit congruent to a square
modulo four, uniformly in the dyadic ramification. The proof uses only
divisibility in a DVR and lifting a simple residue root. -/
@[expose] public noncomputable section

open IsLocalRing IsDiscreteValuationRing Polynomial
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Divisibility by four of a difference of squares forces divisibility
by two of the difference, in arbitrary ramification. -/
theorem dvd_sub_of_four_dvd_sq_sub_sq {a b : R}
    (h : (4:R) ∣ a^2-b^2) : (2:R) ∣ a-b := by
  by_contra hn
  let d:=a-b
  have hd:d≠0:=by intro e;apply hn;change (2:R)∣d;rw [e];exact dvd_zero _
  have hnd:¬(2:R)∣d:=hn
  have hdiv:d∣(2:R):=(ValuationRing.dvd_total d (2:R)).resolve_right hnd
  obtain ⟨k,hk⟩:=hdiv
  have hku:¬IsUnit k:=by
    intro hu
    obtain ⟨u,rfl⟩:=hu
    apply hnd
    refine ⟨↑u⁻¹,?_⟩
    rw [hk,mul_assoc,Units.mul_inv, mul_one]
  obtain ⟨q,hq⟩:=h
  have e:d^2*(1+k*b)=d^2*(k^2*q):=by
    have h4:(4:R)=(d*k)^2:=by rw [←hk];norm_num
    rw [h4] at hq
    have hh:a=d+b:=by unfold d;ring
    rw [hh] at hq
    linear_combination hq - (d*b)*hk
  have f:1+k*b=k^2*q:=mul_left_cancel₀ (pow_ne_zero _ hd) e
  have hz:residue R k=0:=(residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hku)
  have g:=congrArg (residue R) f
  simp [hz] at g

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Hensel lifting at the simple zero of the normalized quadratic.
The factor of four is essential at ramified dyadic places. -/
theorem exists_square_of_unit_mod_four_uniformizer [HenselianLocalRing R]
    {ϖ β:R}(hϖ:Irreducible ϖ)(u:Rˣ)(t:R)
    (h:β=(u:R)^2+4*ϖ*t):∃ z:R,z^2=β:=by
  let q:R:=(↑u⁻¹:R)^2*ϖ*t
  let f:R[X]:=X^2+X-C q
  have hm:f.Monic:=by
    unfold f
    rw [add_sub_assoc]
    apply monic_X_pow_add
    exact (degree_sub_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))
  have h0:residue R ϖ=0:=(residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hϖ.not_isUnit)
  have hq:residue R q=0:=by simp [q,h0]
  have e:aeval (0:ResidueField R) f=0:=by simp [f,hq]
  have der:aeval (0:ResidueField R) f.derivative≠0:=by simp [f,derivative_pow]
  obtain ⟨y,hy,_⟩:=exists_simple_lift hm 0 e der
  have hy':y^2+y=q:=by simpa [f,sub_eq_zero] using hy
  refine ⟨(u:R)*(1+2*y),?_⟩
  have eq0:(u:R)^2*q=ϖ*t:=by
    calc
      _=((u:R)*(↑u⁻¹:R))^2*ϖ*t:=by unfold q;ring
      _=_:=by rw [Units.mul_inv,one_pow,one_mul]
  rw [h]
  calc
    _=(u:R)^2+4*(u:R)^2*(y^2+y):=by ring
    _=_:=by rw [hy'];linear_combination 4*eq0

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
