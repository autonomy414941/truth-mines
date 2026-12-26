module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.AdicTamagawaVolume
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite

/-!
# The Birch and Swinnerton-Dyer Conjecture

Open-problem specification for the Strong Birch and Swinnerton-Dyer Conjecture for elliptic curves
over arbitrary algebraic number fields `F ⊂ ℂ` (`Claim.numberFieldStrongBSD`), formulated
exclusively in terms of `Mathlib` and `TruthMines.Core`:

* **Analytic Hasse–Weil `L`-function (`WeierstrassCurve.LSeries`)**: Mathlib's global Euler
  product over all maximal ideals `HeightOneSpectrum (𝓞 F)` of the local minimal Euler factors
  `(W.baseChange (p.adicCompletion F)).localEulerFactor (p.adicCompletionIntegers F)`, extended
  meromorphically from the Hasse absolute-convergence half-plane `{s ∈ ℂ | 3 / 2 < s.re}` to `ℂ`
  and holomorphic at the symmetry center `s = 1` (`HasMeromorphicHasseWeilL`), with Taylor
  vanishing order `meromorphicOrderAt L 1` and leading Taylor coefficient
  `meromorphicTrailingCoeffAt L 1 = L^{(r)}(1) / r!`. Following
  `google-deepmind/formal-conjectures` (`FormalConjectures/Millennium/BSD.lean` and
  `FormalConjectures/Wikipedia/HasseWeil.lean`; note that Tate 1965/66, §1, p. 416 discusses
  global analytic continuation separately and states the rank conjecture for an incomplete Euler
  product), `HasMeromorphicHasseWeilL` asserts global meromorphic continuation across all of `ℂ`
  together with holomorphicity at `s = 1`—stronger than continuation merely to a local
  neighborhood of `s = 1`, while avoiding bundling the separate global Hasse–Weil entireness
  conjecture on `ℂ \ {1}` (unlike Wiles's Clay statement over `ℚ`, where modularity already yields
  an entire `L`-function, or `CyclicCubicTwoPartBsd`'s stronger `HasEntireNumberFieldHasseWeilL`).
  Adding `AnalyticAt ℂ L 1` ensures `L` is genuinely holomorphic on a neighborhood of `s = 1`
  without removable-singularity junk values, and the germ of `L` at `s = 1` is uniquely determined
  by `W.LSeries` via the meromorphic identity principle
  (`TruthMines.Core.NumberTheory.Arith.Thesis.mero_eq`).
* **Mordell–Weil rank, torsion, and Néron–Tate regulator (`MordellWeil.Invariants`)**:
  `Module.finrank ℤ W.toAffine.Point`, `AddCommGroup.torsion W.toAffine.Point`, and the
  `F`-relative canonical height-pairing Gram determinant `mordellWeilRegulator W`
  (`⟨P, P⟩_F = 2 ĥ_F(P)`, equal to `1` in rank `0` and strictly positive in all ranks; Silverman
  VIII.9's degree-normalized height scales the regulator by `[F : ℚ]^{-r}`).
* **Tate–Shafarevich group (`EllipticArithmetic.Selmer.Finite`)**:
  `pointSha F W`, the kernel of continuous degree-`1` Galois cohomology localization
  `H¹_cont(G_F, W(ℚ̄)) → ∏_v H¹_cont(G_{F_v}, W(F̄_v))` across all finite and archimedean places
  `v : Place F` for `F : IntermediateField ℚ ℂ` `[NumberField F]` (which represents every algebraic
  number field up to isomorphism, including `ℚ` via `F = ⊥`), with `Finite (pointSha F W)` stated
  as a separate conjunct before `Nat.card (pointSha F W)`.
* **Intrinsic model-independent period–Tamagawa volume (`Adelic.AdicTamagawaVolume`)**:
  `(adelicTamagawaMeasure W Set.univ).toReal`, Tate's invariant-differential adelic Haar volume
  normalized by `|discr F|^{-1/2}` (Conrad §6, eqs. (6.1)–(6.3)). It is invariant under arbitrary
  `F`-rational Weierstrass coordinate changes (`adelicTamagawaMeasure_map_weierstrassCoordinateChange`)
  without requiring class number `1` or a global minimal Weierstrass equation, and equals
  `(|discr F|^{-1/2} · ∏_{v ∣ ∞} Ω_v(W)) · ∏_{v ∤ ∞} (c_v(W/F) · |ω_W / ω_{v,min}|_v)`
  (`adelicTamagawaVolume_eq_tamagawaProduct`), with `Ω_v = ∫_{W(ℝ)} |ω|` across all real connected
  components at real places and `Ω_v = ∫_{W(ℂ)} |ω ∧ ω̄| = 2 covol(Λ_W)` at complex places
  (matching Conrad §6 eqs. (6.1)–(6.3) for general curves over number fields, and
  Dokchitser–Evans–Wiersema 2021 eq. (†) & Notations 16–17 in the base-changed `E / ℚ` case;
  Dokchitser–Dokchitser 2010, §2.1, Conjecture 2.1 uses the same `F`-relative height pairing and
  finite differential-scale factors `c_v · |ω / ω_v°|_v` but prints an extra factor of `2` at each
  complex place).

## References

* B. J. Birch and H. P. F. Swinnerton-Dyer, *Notes on elliptic curves. II*, J. Reine Angew. Math.
  **218** (1965), 79–108.
* J. Tate, *On the conjectures of Birch and Swinnerton-Dyer and a geometric analog*, Séminaire
  Bourbaki, Vol. 9 (1965/1966), Exp. No. 306, 415–440.
* B. Conrad, *Néron models, Tamagawa factors, and Tate-Shafarevich*, §6, eqs. (6.1)–(6.3).
* T. Dokchitser and V. Dokchitser, *On the Birch–Swinnerton-Dyer quotients modulo squares*,
  Ann. of Math. **172** (2010), 567–596, §2.1.
* V. Dokchitser, R. Evans, and H. Wiersema, *On a BSD-type formula for L-values of Artin twists
  of elliptic curves*, J. Reine Angew. Math. **773** (2021), 199–230, eq. (†) and Notations 16–17.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.BirchSwinnertonDyer

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- `L : ℂ → ℂ` is a meromorphic continuation to `ℂ` of Mathlib's Hasse–Weil `L`-series
`W.LSeries` from the Hasse absolute-convergence half-plane `{s ∈ ℂ | 3 / 2 < s.re}` that is
holomorphic (`AnalyticAt ℂ L 1`) at `s = 1`. -/
def HasMeromorphicHasseWeilL {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ AnalyticAt ℂ L 1 ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L s = W.LSeries s

/-- **Model-independent arithmetic BSD leading coefficient for `W / F`**:
`(#Ш(W/F) · vol_Tam(W(𝔸_F)) · Reg(W/F)) / (#W(F)_tors)²`,
where `vol_Tam(W(𝔸_F)) = (adelicTamagawaMeasure W Set.univ).toReal` combines the discriminant
factor `|discr F|^{-1/2}`, all real and complex archimedean periods, all nonarchimedean local
Tamagawa numbers `c_v(W/F)`, and all local differential scaling factors relative to `v`-minimal
Weierstrass equations. -/
def bsdLeadingTerm (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : ℝ :=
  ((Nat.card (pointSha F W) : ℝ) *
    (adelicTamagawaMeasure W Set.univ).toReal *
    mordellWeilRegulator W) /
    ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)

/-- **Strong Birch–Swinnerton-Dyer predicate for `W / F`**:
`Ш(W/F)` is finite, and `W.LSeries` admits a meromorphic continuation `L : ℂ → ℂ` holomorphic at
`s = 1` that vanishes at `s = 1` to order `r = Module.finrank ℤ W(F)` with leading Taylor
coefficient `meromorphicTrailingCoeffAt L 1 = bsdLeadingTerm F W`. -/
def StrongBSD (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  Finite (pointSha F W) ∧
  ∃ L : ℂ → ℂ,
    HasMeromorphicHasseWeilL W L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ) ∧
    meromorphicTrailingCoeffAt L 1 = ((bsdLeadingTerm F W : ℝ) : ℂ)

/-- **The Strong Birch–Swinnerton-Dyer Conjecture over algebraic number fields**:
for every algebraic number field `F ⊂ ℂ` and every elliptic curve `W / F`, `Ш(W/F)` is finite and
`W.LSeries` extends meromorphically to `ℂ`, holomorphically at `s = 1`, with order of vanishing
`rk_ℤ W(F)` and leading Taylor coefficient equal to `bsdLeadingTerm F W` at `s = 1`. -/
def Claim.numberFieldStrongBSD : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    StrongBSD F W

end TruthMines.Results.BirchSwinnertonDyer
