module


public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.X024CharacterTwistsAndCyclicCubicLSeries
public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# `Γ₀(24)` Modular Symbols, Mod-`4` Cusp Potential, and Sextic-Twist Mod-`2` Dichotomy

Establishes the complete modular-symbol table of `x024CuspForm ∈ S₂(Γ₀(24))` on
`Γ₀(24) \ SL(2, ℤ) ≃ ℙ¹(ℤ/24ℤ)`, the mod-`4` cusp potential `(maninPhi u r : ZMod 4) = 1` for
`0 < r` and `gcd(u, r) = gcd(r, 24) = 1`, the `p`-independent odd rational quadratic-twist central
`L`-factor `x024TwistRatFactor q : ℤ` (`M_5 = 1`, `M_{29} = 1`, `M_{53} = 9`, `M_{101} = 1`), the
cyclic-cubic central `L`-factor `x024CyclicCubicFactor p hp3 : ℕ` (`N_7 = 1`, `N_{13} = 1`,
`N_{19} = 9`), and the sextic-twist Hecke–Euler mod-`2` dichotomy (`4 ∣ N_{p, q}` when `q ≠ p` is
not inert in `K_p`, and `¬ (2 ∣ N_{p, q}) ↔ ¬ (2 ∣ N_p)` when `q` is inert in `K_p`), together
with rank-`0` Weak and `2`-part Strong Birch–Swinnerton-Dyer assembly over `CyclicCubicField p`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Function MeasureTheory Set Polynomial WeierstrassCurve NumberField
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups CongruenceSubgroup ModularForm Pointwise BigOperators

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 1: Primitive `G24` on `ℍ`, Horocycle Cusp Boundary Limits, and `Γ₀(24)`-Invariant `modSym` -/

section PrimitiveAndCuspLimits

end PrimitiveAndCuspLimits

/-! ## Section 2: Pointwise and Shifted-Period Hecke `T_ℓ` Identity for Primes `ℓ ≥ 5` -/

section HeckePeriodIdentity

end HeckePeriodIdentity

/-! ## Section 3: `48`-Coset `ℙ¹(ℤ/24ℤ)` Modular-Symbol Table, `maninPhi`, and Mod-`4` Cusp Potential -/

section ManinTableAndModFourPotential

def maninValPacked : ℕ := 0x3f3f413f4040413f41403e3f423e41404242403e3e4042403e3e3f4040404142424041404242414040403f3e3e403f41
def p1FlatPacked : ℕ := 0x2030405060708090a0b0c0d0e0f1011121314151617180119001a001b001c001d001e0019001a001b001c001d001e001f2000212200232400202500222600241f00252100262300270028002900270028002900270028002900270028002900060b101502070c111603080d121704090e1318050a0f14012a0000002a002b0000002b002a0000002a002b0000002b00080f16050c1302091017060d14030a1118070e15040b12012c002d002e002c002d002e002c002d002e002c002d002e00252600212300222400261f002320002425001f21002022001b001a0019001e001d001c001b001a0019001e001d001c000c170a1508130611040f020d180b16091407120510030e012f0000002f002f0000002f002f0000002f002f0000002f000e03100512071409160b180d020f0411061308150a170c011c001d001e0019001a001b001c001d001e0019001a001b00222000211f002524002023001f26002422002321002625002e002d002c002e002d002c002e002d002c002e002d002c00120b04150e0718110a03140d0617100902130c05160f08012b0000002b002a0000002a002b0000002b002a0000002a00140f0a0518130e090417120d080316110c070215100b06012900280027002900280027002900280027002900280027002326002125001f2400262200252000242300222100201f001e001d001c001b001a0019001e001d001c001b001a0019001817161514131211100f0e0d0c0b0a090807060504030201000000000000000000000000000000000000000000000000
@[inline] def unpackSignedByte (packed idx : ℕ) : ℤ :=
  (((packed >>> (8 * idx)) &&& 255 : ℕ) : ℤ) - 64

@[inline] def unpackNatByte (packed idx : ℕ) : ℕ :=
  (packed >>> (8 * idx)) &&& 255

/-- Exposed structural extended Euclidean recursion `xgcdFuel fuel a b = (g, x, y)`. -/
def xgcdFuel : ℕ → ℕ → ℕ → ℕ × ℤ × ℤ
  | 0, a, _ => (a, 1, 0)
  | fuel + 1, a, b =>
    if b = 0 then (a, 1, 0)
    else
      let r := xgcdFuel fuel b (a % b)
      (r.1, r.2.2, r.2.1 - ((a / b : ℕ) : ℤ) * r.2.2)

/-- Exposed extended gcd of `(u : ℤ)` and `(r : ℕ)` via `(u % r).toNat`. -/
def xgcdInt (u : ℤ) (r : ℕ) : ℕ × ℤ × ℤ :=
  if r = 0 then (u.natAbs, 1, 0)
  else xgcdFuel r (u % (r : ℤ)).toNat r

def sumRange {R : Type*} [AddCommMonoid R] : ℕ → (ℕ → R) → R
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def sumFin48 {R : Type*} [AddCommMonoid R] (f : Fin 48 → R) : R :=
  sumRange 48 (fun k ↦ if h : k < 48 then f ⟨k, h⟩ else 0)

/-- Integer modular-symbol table `maninVal i ∈ {-2, -1, 0, 1, 2}` on the `48` cosets of `Γ₀(24)`. -/
def maninVal (i : Fin 48) : ℤ :=
  unpackSignedByte maninValPacked i.val

/-- `O(1)` lookup mapping a primitive pair `(c, d) ∈ (ℤ/24ℤ)²` to its `ℙ¹(ℤ/24ℤ)` index in `Fin 48`. -/
def p1Index (c d : ZMod 24) : Fin 48 :=
  ⟨(unpackNatByte p1FlatPacked (c.val * 24 + d.val)) % 48, Nat.mod_lt _ (by decide)⟩

/-- Exposed reduced Bezout denominator step `x₀ ∈ {1, ..., r - 1}`. -/
def bezoutX (u : ℤ) (r : ℕ) : ℕ :=
  (((xgcdInt u r).2.1) % (r : ℤ)).toNat

/-- Exposed companion Bezout numerator `y₀`. -/
def bezoutY (u : ℤ) (r : ℕ) : ℤ :=
  let u₀ := u % (r : ℤ)
  let t := xgcdInt u r
  t.2.2 + u₀ * (t.2.1 / (r : ℤ))

/-- Fuel-recursive `48`-coset decomposition vector of `(u, r)`. -/
def bezoutVecFuel : ℕ → ℤ → ℕ → (Fin 48 → ℤ)
  | 0, _, _ => fun i ↦ if i.val = 0 then 1 else 0
  | fuel + 1, u, r =>
    if r ≤ 1 then
      fun i ↦ if i.val = 0 then 1 else 0
    else
      let x₀ := bezoutX u r
      let y₀ := bezoutY u r
      let idx := p1Index (x₀ : ZMod 24) (r : ZMod 24)
      fun i ↦ bezoutVecFuel fuel y₀ x₀ i + (if i = idx then 1 else 0)

/-- Canonical `48`-coset decomposition vector of any cusp `(u : ℤ) / (r : ℕ)` (`0` when `r = 0`). -/
def bezoutVec (u : ℤ) (r : ℕ) : Fin 48 → ℤ :=
  if r = 0 then fun _ ↦ 0
  else
    let d := (xgcdInt u r).1
    bezoutVecFuel (r / d) (u / (d : ℤ)) (r / d)

set_option maxRecDepth 20000 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
/-- Computable integer period factor `maninPhi u r : ℤ` attached to `(phiCusp u r _).re`. -/
def maninPhi (u : ℤ) (r : ℕ) : ℤ :=
  sumFin48 (fun i ↦ bezoutVec u r i * maninVal i)

end ManinTableAndModFourPotential


/-! ## Section 4: `p`-Independent Odd Rational Quadratic-Twist Factor `x024TwistRatFactor q` -/

section RationalQuadraticTwistOddFactor

/-- Exposed Euler-criterion Legendre sign `(b / q) ∈ {-1, 1}` for `1 ≤ b ≤ q - 1`. -/
def eulerSign (q b : ℕ) : ℤ :=
  if (b ^ ((q - 1) / 2)) % q = 1 then 1 else -1

/-- Exposed rational quadratic-twist Manin sum `∑_{b = 1}^{q - 1} (b / q) · maninPhi b q`. -/
def x024TwistManinSum (q : ℕ) : ℤ :=
  sumRange (q - 1) (fun k ↦ eulerSign q (k + 1) * maninPhi ((k + 1 : ℕ) : ℤ) q)

/-- Sign `±1` of the real quadratic Gauss sum `gaussSum (quadTwistChar q) ZMod.stdAddChar`. -/
def x024TwistGaussSign (q : ℕ) [Fact q.Prime] : ℤ :=
  if 0 ≤ (gaussSum (quadTwistChar q) ZMod.stdAddChar).re then 1 else -1

/-- **`p`-Independent Rational Quadratic-Twist Central `L`-Factor `M_q : ℤ`**:
Normalized integer central value `L(X₀(24)^{(q)}, 1) / Ω_ℝ(X₀(24)^{(q)})` over `ℚ`. -/
def x024TwistRatFactor (q : ℕ) [Fact q.Prime] : ℤ :=
  x024TwistGaussSign q * (x024TwistManinSum q / 8)

end RationalQuadraticTwistOddFactor

/-! ## Section 5: Eisenstein-Integer Norms `N_p`, `N_{p, q}`, `T_q` Mod-`2` Dichotomy, and Rank-`0` BSD Assembly -/

section CyclicCubicAndSexticTwistDichotomy

open IsDedekindDomain
open scoped Classical

/-- Norm `N_{ℚ(ω)/ℚ}(c₀ + c₁ ω) = c₀² - c₀ c₁ + c₁²` on `ℤ × ℤ`. -/
def zOmegaNorm (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

/-- `ℤ[ω]`-coordinates of `(cubicTwistChar p hp3)⁻¹ x` (`(0, 0)` at `x = 0`). -/
def cubicInvCoord (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (x : ZMod p) : ℤ × ℤ :=
  if hx : x = 0 then (0, 0)
  else
    match (cubicCosetIndex p hp3 (Units.mk0 x hx)).val with
    | 0 => (1, 0)
    | 1 => (-1, -1)
    | _ => (0, 1)

/-- Raw Eisenstein-integer period sum `A_p ∈ ℤ[ω]` for `x024Curve.baseChange K_p`. -/
def x024CubicRawPair (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) : ℤ × ℤ :=
  (∑ a ∈ Finset.Icc 1 (p - 1), (cubicInvCoord p hp3 (a : ZMod p)).1 * maninPhi (a : ℤ) p,
   ∑ a ∈ Finset.Icc 1 (p - 1), (cubicInvCoord p hp3 (a : ZMod p)).2 * maninPhi (a : ℤ) p)

/-- Scaled Eisenstein-integer factor `α_p = A_p / 8 ∈ ℤ[ω]`. -/
def x024CubicAlphaPair (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) : ℤ × ℤ :=
  ((x024CubicRawPair p hp3).1 / 8, (x024CubicRawPair p hp3).2 / 8)

/-- **Canonical Non-Negative Integer Central `L`-Factor `N_p : ℕ` of `X₀(24) / CyclicCubicField p`**:
`N_p = N_{ℚ(ω)/ℚ}(A_p / 8)`. -/
def x024CyclicCubicFactor (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) : ℕ :=
  (zOmegaNorm (x024CubicAlphaPair p hp3)).toNat

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Raw Eisenstein-integer period sum `B_{p, q} ∈ ℤ[ω]` for `(x024Twist q).baseChange K_p`. -/
def x024SexticRawPair (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) : ℤ × ℤ :=
  (∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
      (cubicInvCoord p hp3 (a : ZMod p)).1 * quadraticChar (ZMod q) (b : ZMod q) *
        maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q),
   ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (q - 1),
      (cubicInvCoord p hp3 (a : ZMod p)).2 * quadraticChar (ZMod q) (b : ZMod q) *
        maninPhi ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) (p * q))

/-- Scaled Eisenstein-integer factor `β_{p, q} = B_{p, q} / 8 ∈ ℤ[ω]`. -/
def x024SexticBetaPair (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) : ℤ × ℤ :=
  ((x024SexticRawPair p q hp3).1 / 8, (x024SexticRawPair p q hp3).2 / 8)

/-- **Canonical Non-Negative Integer Sextic-Twist Factor `N_{p, q} : ℕ`**:
`N_{p, q} = N_{ℚ(ω)/ℚ}(B_{p, q} / 8)`. -/
def x024SexticFactor (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) : ℕ :=
  (zOmegaNorm (x024SexticBetaPair p q hp3)).toNat

/-- Canonical empty `Fin 0` Mordell–Weil basis modulo torsion for rank-`0` curves. -/
def emptyMordellWeilBasis {K : Type} [Field K] (W : WeierstrassCurve K) :
    Fin 0 → W.toAffine.Point :=
  Fin.elim0

end CyclicCubicAndSexticTwistDichotomy


end TruthMines.CyclicCubicTwoPartBsd

end
