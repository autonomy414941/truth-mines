-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-research/symmetric-q-stability-lean (commit d891d0d792fc) for TruthMines.Core.
-- Copyright (c) 2026 Google LLC. Released under Apache 2.0 license (see TruthMines/Core/LICENSE-APACHE).
-- Modified for Truth Mines under mathematical subject namespace TruthMines.Core.BooleanAnalysis for Lean and Mathlib v4.35.0.
module

public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.Pair.Jet

@[expose] public section

/-!
# C-B1: leaves and split trees of the pair certificate (core Lean only)

The kernel-checked part of the pair certificate (target `TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairBoxCert`, (M) Lemma 9.7 and Remark 9.8,
arXiv:2612.11578, `verify_pair`, l. 187-238). No Mathlib: the data files
this library import only this file and are checked by `decide +kernel`.

* `Eval`: a case evaluator, i.e. the pair of expressions `(Z₁, E₁)`, `(Z₂, E₂)` or `(Y₃, E₃)` written once over an
  arbitrary `TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Arith`; `evB1`/`evB2`/`evB3` are the Stage B evaluators (`TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.pair1/2/3` with the
  exact rational cell parameters `α, Λ, μ` as `ofRat n d`), `evC1`/`evC2`/`evC3` the Stage C evaluators
  (`TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.ParamPair.pair1/2/3` with the splitting `(L, U, V)`).
* `DBox`: a dyadic box, given for each axis `k` by its lower end `lo k` and half-width `h k` in units of
  `2⁻⁶⁴`, i.e. the real box `∏ₖ [lo k, lo k + 2 h k] / 2⁶⁴` with centre `(lo k + h k) / 2⁶⁴`.
* `checkLeaf ev b`: evaluates `ev` at the jet arithmetic `jetArith` on the input jets of `b` (value `[c ± h]`,
  derivative `h` with respect to the normalised coordinate of its own axis, `0` for the others) and, if the value
  test fails, at the ball arithmetic `ballArith` on the exact centre balls; it accepts iff both jets are `J.ok`
  and each of the two expressions passes the value test (`B.pos` of the jet value) or the mean-value test
  (`2^128 + R_c + Σₖ sup |∂ₖ| < M_c` for the centre ball `⟨M_c, R_c, ok⟩`, `ok = true`).
* `PTree`, `checkTree`: a bisection tree (`lf` leaf, `sp a t₀ t₁` bisection of axis `a ∈ {0,1,2}`, `t₀` lower
  half, `t₁` upper half); `checkTree` recomputes every box exactly (the half-width must be even and the axis
  must be `0`, `1` or `2`; invalid data gives `false`) and runs `checkLeaf` at every leaf.
* Cell data: `cqB k` (Stage B cell `k`, (M) Table 2 / `induction.py` `ROWS`, as in `TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.cell k`) and the
  root boxes `rootB12 k`, `rootB3 k` of the three cases ((M) Sec. 9.7.1).

The soundness proofs are in this library.
-/


namespace TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert

open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting

/-! ## Case evaluators -/

/-- A case evaluator: for an arithmetic `A` and the three coordinates of a point of the case box (`(u, v, δ)`
in Cases 1-2, `(l, u, δ)` in Case 3), the pair of expressions which must be positive. -/
abbrev Eval : Type 1 := (α : Type) → Arith α → α → α → α → α × α

/-- Exact rational cell parameters `α = aN/aD`, `Λ = lN/lD`, `μ = mN/mD`. -/
structure CellQ where
  /-- numerator of `α` -/
  aN : Int
  /-- denominator of `α` -/
  aD : Nat
  /-- numerator of `Λ` -/
  lN : Int
  /-- denominator of `Λ` -/
  lD : Nat
  /-- numerator of `μ` -/
  mN : Int
  /-- denominator of `μ` -/
  mD : Nat

/-- Exact rational splitting parameters `(L, U, V)` of Stage C (`TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.ParamPair.NMR`). -/
structure SplitQ where
  /-- numerator of `L` -/
  LN : Int
  /-- denominator of `L` -/
  LD : Nat
  /-- numerator of `U` -/
  UN : Int
  /-- denominator of `U` -/
  UD : Nat
  /-- numerator of `V` -/
  VN : Int
  /-- denominator of `V` -/
  VD : Nat

/-- Stage B, Case 1: `(Z₁, E₁)` at `(u, v, δ)` (`TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.pair1`). -/
def evB1 (q : CellQ) : Eval := fun _ A x y d =>
  pair1 A (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage B, Case 2: `(Z₂, E₂)` at `(u, v, δ)` (`TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.pair2`). -/
def evB2 (q : CellQ) : Eval := fun _ A x y d =>
  pair2 A (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage B, Case 3: `(Y₃, E₃)` at `(l, u, δ)` (`TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.pair3`). -/
def evB3 (q : CellQ) : Eval := fun _ A x y d =>
  pair3 A (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage C, Case 1 (`TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.ParamPair.pair1` with splitting `(L, U, V)`). -/
def evC1 (s : SplitQ) (q : CellQ) : Eval := fun _ A x y d =>
  TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.ParamPair.pair1 A (A.ofRat s.LN s.LD) (A.ofRat s.UN s.UD) (A.ofRat s.VN s.VD)
    (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage C, Case 2 (`TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.ParamPair.pair2` with splitting `(L, U, V)`). -/
def evC2 (s : SplitQ) (q : CellQ) : Eval := fun _ A x y d =>
  TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.ParamPair.pair2 A (A.ofRat s.LN s.LD) (A.ofRat s.UN s.UD) (A.ofRat s.VN s.VD)
    (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage C, Case 3 (`TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.ParamPair.pair3` with splitting `(L, U, V)`). -/
def evC3 (s : SplitQ) (q : CellQ) : Eval := fun _ A x y d =>
  TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.ParamPair.pair3 A (A.ofRat s.LN s.LD) (A.ofRat s.UN s.UD) (A.ofRat s.VN s.VD)
    (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-! ## Dyadic boxes, input jets and centre balls -/

/-- A dyadic box: axis `k` is `[lo k, lo k + 2 h k] / 2⁶⁴` (lower end `lo k`, half-width `h k`). -/
structure DBox where
  /-- lower end of axis 0 (units `2⁻⁶⁴`) -/
  lo0 : Nat
  /-- half-width of axis 0 (units `2⁻⁶⁴`) -/
  h0 : Nat
  /-- lower end of axis 1 -/
  lo1 : Nat
  /-- half-width of axis 1 -/
  h1 : Nat
  /-- lower end of axis 2 -/
  lo2 : Nat
  /-- half-width of axis 2 -/
  h2 : Nat

/-- The ball `[lo + h ± h]` (units `2⁻⁶⁴`): the value of an input coordinate on its axis interval. -/
def valB (lo h : Nat) : B := ⟨Nat.add 340282366920938463463374607431768211456 (Nat.add lo h), h, true⟩

/-- The exact ball `{lo + h}`: the centre of an axis interval. -/
def ctrB (lo h : Nat) : B := ⟨Nat.add 340282366920938463463374607431768211456 (Nat.add lo h), 0, true⟩

/-- The exact ball `{h}`: the derivative of an input coordinate with respect to its normalised coordinate. -/
def exB (h : Nat) : B := ⟨Nat.add 340282366920938463463374607431768211456 h, 0, true⟩

/-- Input jet of axis 0 on the box. -/
def DBox.jet0 (b : DBox) : J := ⟨valB b.lo0 b.h0, exB b.h0, B.zero, B.zero⟩

/-- Input jet of axis 1 on the box. -/
def DBox.jet1 (b : DBox) : J := ⟨valB b.lo1 b.h1, B.zero, exB b.h1, B.zero⟩

/-- Input jet of axis 2 on the box. -/
def DBox.jet2 (b : DBox) : J := ⟨valB b.lo2 b.h2, B.zero, B.zero, exB b.h2⟩

/-- Centre ball of axis 0. -/
def DBox.ctr0 (b : DBox) : B := ctrB b.lo0 b.h0

/-- Centre ball of axis 1. -/
def DBox.ctr1 (b : DBox) : B := ctrB b.lo1 b.h1

/-- Centre ball of axis 2. -/
def DBox.ctr2 (b : DBox) : B := ctrB b.lo2 b.h2

/-! ## The leaf test -/

/-- One expression passes, given its box jet `j` (with `J.ok j`) and its centre ball `c`: value test (`B.pos` of
the jet value) or mean-value test (`c.ok` and `2^128 + R_c + Σₖ sup |∂ₖ| < M_c`, i.e.
`inf F(c) > Σₖ sup |∂F/∂ξₖ|`). -/
def exprOK (j : J) (c : B) : Bool :=
  B.pos j.v ||
    (c.ok && Nat.blt (Nat.add (Nat.add 340282366920938463463374607431768211456 c.R) (J.dsum j)) c.M)

/-- The leaf test: both box jets are `J.ok`, and both expressions pass the value test, or (after the centre
pass) each expression passes the value test or the mean-value test. -/
def checkLeaf (ev : Eval) (b : DBox) : Bool :=
  let r := ev J jetArith b.jet0 b.jet1 b.jet2
  J.ok r.1 && J.ok r.2 &&
    ((B.pos r.1.v && B.pos r.2.v) ||
      (let s := ev B ballArith b.ctr0 b.ctr1 b.ctr2
       exprOK r.1 s.1 && exprOK r.2 s.2))

/-! ## Split trees -/

/-- A bisection tree: `lf` is a leaf, `sp a t₀ t₁` bisects axis `a` (`t₀`: lower half, `t₁`: upper half). -/
inductive PTree where
  /-- a leaf (checked by `checkLeaf`) -/
  | lf : PTree
  /-- bisection of axis `a`: lower half `t₀`, upper half `t₁` -/
  | sp : Nat → PTree → PTree → PTree

/-- Axis `a` can be bisected exactly: `a ∈ {0, 1, 2}` and its half-width is even. -/
def DBox.splitOK (b : DBox) : Nat → Bool
  | 0 => Nat.beq (b.h0 % 2) 0
  | 1 => Nat.beq (b.h1 % 2) 0
  | 2 => Nat.beq (b.h2 % 2) 0
  | _ => false

/-- Lower half of axis `a`: `[lo, lo + h]`. -/
def DBox.lower (b : DBox) : Nat → DBox
  | 0 => ⟨b.lo0, b.h0 / 2, b.lo1, b.h1, b.lo2, b.h2⟩
  | 1 => ⟨b.lo0, b.h0, b.lo1, b.h1 / 2, b.lo2, b.h2⟩
  | _ => ⟨b.lo0, b.h0, b.lo1, b.h1, b.lo2, b.h2 / 2⟩

/-- Upper half of axis `a`: `[lo + h, lo + 2h]`. -/
def DBox.upper (b : DBox) : Nat → DBox
  | 0 => ⟨b.lo0 + b.h0, b.h0 / 2, b.lo1, b.h1, b.lo2, b.h2⟩
  | 1 => ⟨b.lo0, b.h0, b.lo1 + b.h1, b.h1 / 2, b.lo2, b.h2⟩
  | _ => ⟨b.lo0, b.h0, b.lo1, b.h1, b.lo2 + b.h2, b.h2 / 2⟩

/-- The tree checker: every split is exact and every leaf passes `checkLeaf`. -/
def checkTree (ev : Eval) : PTree → DBox → Bool
  | .lf, b => checkLeaf ev b
  | .sp a t₀ t₁, b => b.splitOK a && checkTree ev t₀ (b.lower a) && checkTree ev t₁ (b.upper a)

/-! ## Stage B cell data and root boxes -/

/-- Root box of Cases 1-2: `[0, 1] × [0, 13/16] × [lo2, lo2 + 2 h2] / 2⁶⁴` ((M) l. 2628, 2654). -/
def root12 (lo2 h2 : Nat) : DBox :=
  ⟨0, 9223372036854775808, 0, 7493989779944505344, lo2, h2⟩

/-- Root box of Case 3: `[0, 19/32]² × [lo2, lo2 + 2 h2] / 2⁶⁴` ((M) l. 2672). -/
def root3 (lo2 h2 : Nat) : DBox :=
  ⟨0, 5476377146882523136, 0, 5476377146882523136, lo2, h2⟩

/-- Stage B cell parameters `(α, Λ, μ)` of `TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.cell k` (`induction.py` `ROWS`). -/
def cqB : Nat → CellQ
  | 0 => ⟨681, 1000, 1091, 1000, 20414, 100000⟩
  | 1 => ⟨667, 1000, 1127, 1000, 20498, 100000⟩
  | 2 => ⟨634, 1000, 1248, 1000, 20755, 100000⟩
  | 3 => ⟨609, 1000, 1227, 1000, 20877, 100000⟩
  | _ => ⟨577, 1000, 1226, 1000, 20991, 100000⟩

/-- Stage B `δ`-ranges `[d₀, d₁]` of `TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.cell k` as `(d₀ · 2⁶⁴, (d₁ - d₀) · 2⁶³)` (exact: the `dᵢ` are
dyadic). -/
def dB : Nat → Nat × Nat
  | 0 => (270215977642229760, 38280596832649216)        -- [15/1024, 77/4096]
  | 1 => (342273571680157696, 94575592174780416)        -- [19/1024, 59/2048]
  | 2 => (526921156402348032, 207165582859042816)       -- [117/4096, 209/4096]
  | 3 => (936748722493063168, 412079365904400384)       -- [13/256, 391/4096]
  | _ => (1756403854674493440, 454863562364420096)      -- [195/2048, 37/256]

/-- Stage B root box of Cases 1-2 for cell `k`. -/
def rootB12 (k : Nat) : DBox := root12 (dB k).1 (dB k).2

/-- Stage B root box of Case 3 for cell `k`. -/
def rootB3 (k : Nat) : DBox := root3 (dB k).1 (dB k).2

end TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert

end
