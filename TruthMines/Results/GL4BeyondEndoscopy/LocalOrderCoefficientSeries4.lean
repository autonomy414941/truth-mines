-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderEulerSeries4
public import TruthMines.Results.GL4BeyondEndoscopy.RationalMonogenicGlobalCount4

/-! # Grouping the actual local Euler series by quotient cardinality -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "R" => AdjoinRoot (monogenicLocalIntegralPoly4 P v)
local notation "IType" => {I : Ideal R // Finite (R ⧸ I)}
local notation "q" => v.asIdeal.absNorm

/-- Every finite-index ideal of the genuine completed order has index
a power of the true rational residue prime. -/
theorem localOrderIdeal_index_primePower4 (hP : P.Monic) (I : IType) :
    ∃ n : ℕ, Nat.card (R ⧸ I.val) = q^n := by
  let E := localOrderIdealValuationEquiv4 P v hP
  let x := E I
  let M := x.val.1
  let k := x.val.2
  have hi := localOrderIdealValuation_card4 P v hP M k x.property
  have hEq : localOrderIdealOfLattice4 P v hP (valuationMultiplyNormalized4 P v hP M k) =
      I.val := congrArg Subtype.val (E.symm_apply_apply I)
  refine ⟨normalizedLocalOrderColength4 P v hP M +
    (∑ w : Place.Above (algebraMap ℚ (monogenicRationalAlgebra4 P)) (Place.fin v),
      localProductInertiaDegree4 P v w * k w)-monogenicLocalOrderColength4 P v hP,?_⟩
  rw [←hEq]
  exact hi.2

def localOrderIdealLogIndex4 (I : IType) : ℕ :=
  Nat.log q (Nat.card (R ⧸ I.val))

theorem localOrderIdealLogIndex4_spec (hP : P.Monic) (I : IType) :
    Nat.card (R ⧸ I.val) = q^localOrderIdealLogIndex4 P v I := by
  obtain ⟨n,hn⟩ := localOrderIdeal_index_primePower4 P v hP I
  rw [localOrderIdealLogIndex4,hn,Nat.log_pow (rationalLocalAbsNorm_prime4 v).one_lt]

/-- The exact coefficient in the local ideal series. -/
def localOrderIdealIndexCount4 (n : ℕ) : ℕ :=
  Nat.card {I : Ideal R // Nat.card (R ⧸ I) = q^n}

/-- The fibers of the true local logarithmic index are the quotient-cardinality
ideal sets, with no auxiliary finite approximating ring. -/
def localOrderIdealIndexFiberEquiv4 (hP : P.Monic) (n : ℕ) :
    {I : IType // localOrderIdealLogIndex4 P v I = n} ≃
      {I : Ideal R // Nat.card (R ⧸ I) = q^n} where
  toFun I := ⟨I.val.val,by rw [localOrderIdealLogIndex4_spec P v hP I.val,I.property]⟩
  invFun J :=
    let hfin : Finite (R ⧸ J.val) := Nat.finite_of_card_ne_zero
      (by rw [J.property]; exact pow_ne_zero _ (rationalLocalAbsNorm_prime4 v).ne_zero)
    ⟨⟨J.val,hfin⟩,by rw [localOrderIdealLogIndex4,J.property,
        Nat.log_pow (rationalLocalAbsNorm_prime4 v).one_lt]⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The actual Euler series grouped by its actual ideal-index coefficients.
Each nonzero geometric fiber is finite, as follows also from absolute
convergence. -/
theorem localOrderIdealIndexCount4_hasSum (hP : P.Monic) (z : ℂ)
    (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (localOrderIdealIndexCount4 P v n : ℂ)*z^n)
      (∑' I, localOrderIdealSeriesTerm4 P v z I) := by
  let g := localOrderIdealLogIndex4 P v
  have hs := (localOrderIdealSeries4 P v hP z hz₀ hz).1
  have hg := hs.hasSum.tsum_fiberwise g
  refine hg.congr_fun ?_
  intro n
  symm
  let S := g ⁻¹' {n}
  let E := localOrderIdealIndexFiberEquiv4 P v hP n
  have hterm (x : S) : localOrderIdealSeriesTerm4 P v z x.val = z^n := by
    change z^(g x.val) = z^n
    have hx : g x.val = n := x.property
    rw [hx]
  have hsc : Summable (fun _ : S => z^n) :=
    (hs.subtype S).congr hterm
  have hfin : Finite S := by
    by_contra! hh
    let : Infinite S := hh
    exact pow_ne_zero n hz₀ ((summable_const_iff (z^n)).mp hsc)
  let : Fintype S := Fintype.ofFinite S
  change (∑' x : S, localOrderIdealSeriesTerm4 P v z x.val) = _
  rw [tsum_congr hterm,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : Nat.card S = localOrderIdealIndexCount4 P v n := Nat.card_congr E
  rw [←Nat.card_eq_fintype_card,hc]

theorem localOrderIdealIndexCount4_euler (hP : P.Monic) (z : ℂ)
    (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (localOrderIdealIndexCount4 P v n : ℂ)*z^n) ∧
      localOrderEulerDenominator4 P v z *
        (∑' n : ℕ, (localOrderIdealIndexCount4 P v n : ℂ)*z^n) =
      (localOrderEulerNumerator4 P v hP).eval z := by
  have hs := localOrderIdealIndexCount4_hasSum P v hP z hz₀ hz
  refine ⟨hs.summable,?_⟩
  rw [hs.tsum_eq]
  exact (localOrderIdealSeries4 P v hP z hz₀ hz).2

end Local

section Quartic

variable (v : FinPlace ℚ) (a : Fin 3 → ℤ) (c : ℤ)

local notation "P" => steinbergCharPoly 4 a c
local notation "O" => integers v.place.Completion
local notation "A" => 𝓞 ℚ

/-- The exact completed-order coefficient is precisely the coefficient
used by the global integer-ideal factorization. -/
theorem quarticLocalOrderIdealCount4_eq (n : ℕ) :
    localOrderIdealIndexCount4 P v n =
      localIdealCount O 4 (fun i => v.intHom (a i : A)) (v.intHom (c : A)) n := by
  unfold localOrderIdealIndexCount4 localIdealCount
  have hq : residueCard O = v.asIdeal.absNorm := v.card_res
  rw [hq]
  have hp : monogenicLocalIntegralPoly4 P v =
      steinbergCharPoly 4 (fun i => v.intHom (a i : A)) (v.intHom (c : A)) := by
    unfold monogenicLocalIntegralPoly4
    rw [steinbergCharPoly_map]
    congr 1
    · funext i
      exact (map_intCast v.intHom (a i)).symm
    · exact (map_intCast v.intHom c).symm
  rw [hp]

end Quartic

end TruthMines.Results.GL4BeyondEndoscopy
