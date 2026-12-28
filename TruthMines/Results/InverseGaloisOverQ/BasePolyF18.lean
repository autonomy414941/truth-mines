module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerBasis
public import TruthMines.Results.InverseGaloisOverQ.ModPIrreducibility
public import TruthMines.Results.InverseGaloisOverQ.UniformizerValuation

/-!
# Certified Degree-18 Base Polynomial `f18` and Degree-17 Quotient `g17`

This module defines the certified totally real degree-18 polynomial `f18 : ℚ[X]` (whose splitting
field has Galois group `PSL₂(𝔽₁₇)` with zero local and global `SL₂(𝔽₁₇)` lifting obstructions),
proves `Irreducible f18` over `ℚ` via two-prime Rabin modular certificates at `p₁ = 13` (`1 + 17`)
and `p₂ = 5` (`9 + 9`), constructs the stem field `K18 = AdjoinRoot f18` of degree `18`, and proves
irreducibility of the degree-17 deflated polynomial `g17 = (f18.map (algebraMap ℚ K18)) /ₘ (X - C a18)`
over `K18` (and over any degree-8 extension `E / K18`), together with root-swap symmetry of `g17`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

/-! ## Section 1: Equality-Transport Wrappers for `UniformizerValuation.adjoinRoot` -/

/-- Lift `UniformizerValuation K p` to `AdjoinRoot F` when `F₀.map V.A.subtype = F`. -/
noncomputable def UniformizerValuation.adjoinRootOfEq
    {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact (Nat.Prime p)]
    (V : UniformizerValuation K p) {F₀ : V.A[X]} {F : K[X]}
    (hF : F₀.map V.A.subtype = F) (hF₀_monic : F₀.Monic) [Fact (Irreducible F)]
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : ((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀) ≠ 0) :
    UniformizerValuation (AdjoinRoot F) p := by
  subst hF
  exact V.adjoinRoot hF₀_monic α₀ hroot hsimple

/-- The adjoined root `AdjoinRoot.root F` inside `(V.adjoinRootOfEq hF …).A`. -/
noncomputable def UniformizerValuation.adjoinRootElemOfEq
    {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact (Nat.Prime p)]
    (V : UniformizerValuation K p) {F₀ : V.A[X]} {F : K[X]}
    (hF : F₀.map V.A.subtype = F) (hF₀_monic : F₀.Monic) [Fact (Irreducible F)]
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : ((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀) ≠ 0) :
    (V.adjoinRootOfEq hF hF₀_monic α₀ hroot hsimple).A := by
  subst hF
  exact V.adjoinRootElem hF₀_monic α₀ hroot hsimple

lemma UniformizerValuation.coe_adjoinRootElemOfEq
    {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact (Nat.Prime p)]
    (V : UniformizerValuation K p) {F₀ : V.A[X]} {F : K[X]}
    (hF : F₀.map V.A.subtype = F) (hF₀_monic : F₀.Monic) [Fact (Irreducible F)]
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : ((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀) ≠ 0) :
    ((V.adjoinRootElemOfEq hF hF₀_monic α₀ hroot hsimple) : AdjoinRoot F) =
      AdjoinRoot.root F := by
  subst hF
  exact V.coe_adjoinRootElem hF₀_monic α₀ hroot hsimple

lemma UniformizerValuation.φ_adjoinRootElemOfEq
    {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact (Nat.Prime p)]
    (V : UniformizerValuation K p) {F₀ : V.A[X]} {F : K[X]}
    (hF : F₀.map V.A.subtype = F) (hF₀_monic : F₀.Monic) [Fact (Irreducible F)]
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : ((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀) ≠ 0) :
    (V.adjoinRootOfEq hF hF₀_monic α₀ hroot hsimple).φ
      (V.adjoinRootElemOfEq hF hF₀_monic α₀ hroot hsimple) = V.φ α₀ := by
  subst hF
  exact V.φ_adjoinRootElem hF₀_monic α₀ hroot hsimple

/-- Canonical subring embedding `V.A →+* (V.adjoinRootOfEq hF …).A`. -/
noncomputable def UniformizerValuation.adjoinRootBaseHomOfEq
    {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact (Nat.Prime p)]
    (V : UniformizerValuation K p) {F₀ : V.A[X]} {F : K[X]}
    (hF : F₀.map V.A.subtype = F) (hF₀_monic : F₀.Monic) [Fact (Irreducible F)]
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : ((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀) ≠ 0) :
    V.A →+* (V.adjoinRootOfEq hF hF₀_monic α₀ hroot hsimple).A := by
  subst hF
  exact V.adjoinRootBaseHom hF₀_monic α₀ hroot hsimple

lemma UniformizerValuation.coe_adjoinRootBaseHomOfEq
    {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact (Nat.Prime p)]
    (V : UniformizerValuation K p) {F₀ : V.A[X]} {F : K[X]}
    (hF : F₀.map V.A.subtype = F) (hF₀_monic : F₀.Monic) [Fact (Irreducible F)]
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : ((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀) ≠ 0)
    (c : V.A) :
    ((V.adjoinRootBaseHomOfEq hF hF₀_monic α₀ hroot hsimple c) : AdjoinRoot F) =
      AdjoinRoot.of F (c : K) := by
  subst hF
  exact V.coe_adjoinRootBaseHom hF₀_monic α₀ hroot hsimple c

lemma UniformizerValuation.φ_adjoinRootBaseHomOfEq
    {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact (Nat.Prime p)]
    (V : UniformizerValuation K p) {F₀ : V.A[X]} {F : K[X]}
    (hF : F₀.map V.A.subtype = F) (hF₀_monic : F₀.Monic) [Fact (Irreducible F)]
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : ((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀) ≠ 0)
    (c : V.A) :
    (V.adjoinRootOfEq hF hF₀_monic α₀ hroot hsimple).φ
      (V.adjoinRootBaseHomOfEq hF hF₀_monic α₀ hroot hsimple c) = V.φ c := by
  subst hF
  exact V.φ_adjoinRootBaseHom hF₀_monic α₀ hroot hsimple c

/-- Any `ℚ`-algebra domain/field has characteristic zero. -/
lemma charZero_of_algebra_rat (E : Type*) [DivisionRing E] [Algebra ℚ E] : CharZero E :=
  ⟨fun a b h => Nat.cast_injective (R := ℚ) <| (algebraMap ℚ E).injective <| by simpa using h⟩

/-- Lift an integer monic polynomial tail `tail : List ℤ` into `(UniformizerValuation.rat p).A[X]`. -/
noncomputable def ratLiftMonic (p : ℕ) [Fact (Nat.Prime p)] (tail : List ℤ) :
    (UniformizerValuation.rat p).A[X] :=
  toPoly ((tail.map (UniformizerValuation.ratInt p)) ++ [1])

lemma ratLiftMonic_monic (p : ℕ) [Fact (Nat.Prime p)] (tail : List ℤ) :
    (ratLiftMonic p tail).Monic :=
  toPoly_append_one_monic _

lemma ratLiftMonic_map_subtype (p : ℕ) [Fact (Nat.Prime p)] (tail : List ℤ) :
    (ratLiftMonic p tail).map (UniformizerValuation.rat p).A.subtype =
      toPoly ((tail.map (Int.cast : ℤ → ℚ)) ++ [1]) := by
  unfold ratLiftMonic
  rw [map_toPoly, List.map_append, List.map_map]
  have h1 : (⇑(UniformizerValuation.rat p).A.subtype ∘ UniformizerValuation.ratInt p) =
      (Int.cast : ℤ → ℚ) := by
    funext n
    exact UniformizerValuation.coe_ratInt p n
  rw [h1]
  simp

lemma ratLiftMonic_map_φ (p : ℕ) [Fact (Nat.Prime p)] (tail : List ℤ) :
    (ratLiftMonic p tail).map (UniformizerValuation.rat p).φ =
      toPoly ((tail.map (Int.cast : ℤ → ZMod p)) ++ [1]) := by
  unfold ratLiftMonic
  rw [map_toPoly, List.map_append, List.map_map]
  have h1 : (⇑(UniformizerValuation.rat p).φ ∘ UniformizerValuation.ratInt p) =
      (Int.cast : ℤ → ZMod p) := by
    funext n
    exact UniformizerValuation.φ_ratInt p n
  rw [h1]
  simp

/-! ## Section 2: Definition and Irreducibility of `f18` over `ℚ` -/

/-- The 18 lower integer coefficients `[c₀, c₁, …, c₁₇]` of the monic degree-18 polynomial `f18`. -/
def f18IntTail : List ℤ :=
  [ 118301617978911729050866299987422593789097855010660815203970358621121350823771534700310049818371750926251957077578425424048119457156352972992,
   -94468177570810763466105322288653754228839502919570231087852292811324194882640989460606222809179649669743188952761174870551623177040480,
    13819934679470271376915386349301056956997716392485370984993014854454385151026976181683937147951981522528907808322981283968501344,
    879941665831150626969973744237155413530655997433627165474976978287241516342683314030845016626113040845782248490980752640,
   -171841450854303589481617441446112023696731992767252126762081641927394077051020281693324065241053675838575562059968,
   -836986860071072090415987528036931353326006948547174487116341642968340241252983079001729263882000291617120,
    174231630201312962320187029134096776422470656005944788381721323009946712808852539100488811452247712,
    238423215940750889014089652874519686787967696605252805355080112538329005059442751230197792,
   -58747867868614953037385868353003265017099108534511056991110699832620493064750023488,
   -44761563382709023997777054118453615803027027672046014726048950080195331824,
    8775854981608706287333923949041976059283399641774779345892299536232,
    5650918450704072608275466549459097972347852391966918294672,
   -616409798891535523971896407733262522238620475194368,
   -281311353902715190408996662954979026926084,
    19934531298236761007985025554389276,
    4409122843664296225904628,
   -263019379024591448,
   -2 ]

/-- The monic degree-18 polynomial `f18 : ℚ[X]` defining the base stem field `K18`. -/
noncomputable def f18 : ℚ[X] :=
  toPoly ((f18IntTail.map (Int.cast : ℤ → ℚ)) ++ [1])

theorem f18_monic : f18.Monic :=
  toPoly_append_one_monic _

theorem f18_natDegree : f18.natDegree = 18 := by
  unfold f18
  rw [toPoly_append_one_natDegree]
  rfl

/-- Lower 17 coefficients of the irreducible degree-17 factor `Q₁₇` of `f18 mod 13`. -/
def q17Tail : List (ZMod 13) :=
  [9, 6, 6, 11, 11, 10, 3, 1, 3, 3, 6, 6, 12, 6, 12, 10, 6]

private def u17List : List (ZMod 13) :=
  [7, 11, 6, 9, 12, 10, 10, 1, 5, 7, 12, 2, 3, 5, 3, 8, 7]

private def v17List : List (ZMod 13) :=
  [3, 6, 1, 1, 6, 5, 1, 1, 1, 2, 6, 8, 6]

private def q17Chain : List (List (ZMod 13)) :=
  [ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [8, 7, 10, 1, 2, 10, 2, 5, 11, 7, 5, 8, 9, 1, 11, 3, 7],
    [11, 3, 12, 2, 7, 10, 4, 6, 5, 7, 9, 4, 1, 10, 9, 0, 3],
    [9, 6, 6, 9, 3, 10, 0, 4, 8, 1, 12, 1, 5, 8, 0, 5, 4],
    [6, 11, 4, 2, 7, 4, 3, 4, 2, 8, 7, 3, 1, 12, 10, 10, 4],
    [12, 4, 8, 9, 8, 6, 10, 6, 0, 2, 11, 9, 6, 12, 6, 12, 12],
    [8, 2, 1, 3, 1, 1, 12, 0, 10, 11, 4, 0, 10, 9, 2, 6, 12],
    [8, 3, 5, 0, 11, 11, 8, 2, 9, 3, 2, 4, 2, 3, 1, 10, 9],
    [10, 7, 8, 4, 6, 12, 7, 8, 10, 2, 9, 9, 10, 12, 11, 4, 3],
    [4, 9, 2, 10, 5, 9, 9, 5, 11, 9, 3, 3, 11, 0, 8, 7, 7],
    [3, 6, 9, 5, 7, 11, 6, 8, 5, 5, 3, 3, 6, 10, 1, 4, 3],
    [8, 3, 6, 3, 8, 8, 2, 2, 9, 1, 3, 5, 1, 4, 6, 9, 12],
    [11, 10, 0, 4, 1, 4, 5, 3, 10, 12, 5, 0, 6, 6, 5, 11, 9],
    [10, 9, 2, 10, 0, 10, 9, 11, 2, 4, 9, 5, 11, 10, 1, 5, 10],
    [9, 9, 6, 6, 6, 3, 10, 12, 8, 1, 10, 3, 7, 1, 3, 8, 8],
    [7, 1, 12, 10, 6, 8, 4, 2, 4, 5, 12, 8, 5, 5, 4, 10, 1],
    [0, 1] ]

/-- The irreducible degree-17 factor of `f18` over `𝔽₁₃`. -/
noncomputable def q17Mod13 : (ZMod 13)[X] :=
  toPoly (q17Tail ++ [1])

instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_prime_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem q17Mod13_irreducible : Irreducible q17Mod13 :=
  irreducible_toPoly_of_rabin_chain q17Tail q17Chain u17List v17List
    (q := 17) (k := 1) (by norm_num) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem q17Mod13_natDegree : q17Mod13.natDegree = 17 := by
  unfold q17Mod13
  rw [toPoly_append_one_natDegree]
  rfl

private def r9Tail1 : List (ZMod 5) := [2, 2, 2, 1, 4, 3, 2, 0, 0]
private def u9List1 : List (ZMod 5) := [4, 4, 0, 0, 3, 2, 0, 0, 3]
private def v9List1 : List (ZMod 5) := [0, 0, 3, 4, 1, 1, 4, 1]
private def r9Chain1 : List (List (ZMod 5)) :=
  [ [0, 0, 0, 0, 0, 1],
    [1, 4, 3, 2, 2, 2, 2, 2, 1],
    [4, 2, 0, 4, 4, 2, 3, 2, 3],
    [0, 0, 1, 4, 1, 3, 2, 4, 3],
    [3, 4, 3, 2, 1, 4, 4, 1],
    [3, 0, 2, 0, 1, 4, 3, 0, 3],
    [1, 4, 0, 0, 1, 2, 0, 3, 1],
    [3, 0, 1, 3, 0, 2, 1, 3, 4],
    [0, 1] ]

private def r9Tail2 : List (ZMod 5) := [1, 4, 2, 1, 4, 2, 1, 2, 3]
private def u9List2 : List (ZMod 5) := [1, 3, 1, 4, 2, 2, 3, 2, 3]
private def v9List2 : List (ZMod 5) := [0, 1, 0, 0, 3, 1, 4, 3]
private def r9Chain2 : List (List (ZMod 5)) :=
  [ [0, 0, 0, 0, 0, 1],
    [4, 3, 2, 4, 1, 0, 3, 4],
    [1, 2, 2, 2, 2, 3, 1, 3, 4],
    [2, 3, 0, 2, 4, 4, 2, 2, 1],
    [0, 0, 2, 3, 1, 2, 3, 4, 4],
    [1, 0, 0, 3, 3, 1, 0, 0, 1],
    [1, 0, 2, 2, 1, 3, 0, 3, 4],
    [3, 1, 2, 4, 3, 1, 1, 4, 1],
    [0, 1] ]

private noncomputable def r9Mod5_1 : (ZMod 5)[X] := toPoly (r9Tail1 ++ [1])
private noncomputable def r9Mod5_2 : (ZMod 5)[X] := toPoly (r9Tail2 ++ [1])

private theorem r9Mod5_1_irreducible : Irreducible r9Mod5_1 :=
  irreducible_toPoly_of_rabin_chain r9Tail1 r9Chain1 u9List1 v9List1
    (q := 3) (k := 2) (by norm_num) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem r9Mod5_2_irreducible : Irreducible r9Mod5_2 :=
  irreducible_toPoly_of_rabin_chain r9Tail2 r9Chain2 u9List2 v9List2
    (q := 3) (k := 2) (by norm_num) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)

lemma f18_lift13_map_subtype :
    (ratLiftMonic 13 f18IntTail).map (UniformizerValuation.rat 13).A.subtype = f18 :=
  ratLiftMonic_map_subtype 13 f18IntTail

theorem f18_irreducible : Irreducible f18 := by
  let V₁ := UniformizerValuation.rat 13
  let V₂ := UniformizerValuation.rat 5
  let F₁ := ratLiftMonic 13 f18IntTail
  let F₂ := ratLiftMonic 5 f18IntTail
  have hF₁ : F₁.map V₁.A.subtype = f18 := f18_lift13_map_subtype
  have hF₂ : F₂.map V₂.A.subtype = f18 := ratLiftMonic_map_subtype 5 f18IntTail
  have hmod13 : F₁.map V₁.φ = (X - C (8 : ZMod 13)) * q17Mod13 := by
    change (ratLiftMonic 13 f18IntTail).map (UniformizerValuation.rat 13).φ = _
    rw [ratLiftMonic_map_φ]
    have hlin : (X - C (8 : ZMod 13) : (ZMod 13)[X]) = toPoly ([-8, 1] : List (ZMod 13)) := by
      simp [toPoly]
      ring
    rw [hlin, q17Mod13, ← toPoly_listMul]
    exact toPoly_eq_of_listPolyEq (by decide)
  have hmod5 : F₂.map V₂.φ = r9Mod5_1 * r9Mod5_2 := by
    change (ratLiftMonic 5 f18IntTail).map (UniformizerValuation.rat 5).φ = _
    rw [ratLiftMonic_map_φ, r9Mod5_1, r9Mod5_2, ← toPoly_listMul]
    exact toPoly_eq_of_listPolyEq (by decide)
  have hr1_deg : r9Mod5_1.natDegree = 9 := by
    unfold r9Mod5_1; rw [toPoly_append_one_natDegree]; rfl
  have hr2_deg : r9Mod5_2.natDegree = 9 := by
    unfold r9Mod5_2; rw [toPoly_append_one_natDegree]; rfl
  exact UniformizerValuation.irreducible_deg18_of_two_primes V₁ V₂
    f18_monic f18_natDegree hF₁ q17Mod13_irreducible q17Mod13_natDegree hmod13
    hF₂ r9Mod5_1_irreducible hr1_deg r9Mod5_2_irreducible hr2_deg hmod5

instance fact_irreducible_f18 : Fact (Irreducible f18) := ⟨f18_irreducible⟩

/-! ## Section 3: Stem Field `K18` and Deflated Degree-17 Polynomial `g17` -/

/-- The degree-18 stem field `K18 = ℚ[a] / (f18(a))`. -/
abbrev K18 : Type := AdjoinRoot f18

instance charZero_K18 : CharZero K18 := charZero_of_algebra_rat K18

/-- The distinguished primitive generator `a ∈ K18` (`f18(a) = 0`). -/
noncomputable def a18 : K18 := AdjoinRoot.root f18

theorem aeval_a18_f18 : aeval a18 f18 = 0 :=
  AdjoinRoot.aeval_eq f18 ▸ AdjoinRoot.mk_self

theorem eval_map_f18_a18 : (f18.map (algebraMap ℚ K18)).eval a18 = 0 := by
  rw [Polynomial.eval_map_algebraMap, aeval_a18_f18]

theorem finrank_K18 : Module.finrank ℚ K18 = 18 := by
  have hpb := (AdjoinRoot.powerBasis f18_irreducible.ne_zero).finrank
  change Module.finrank ℚ K18 = f18.natDegree at hpb
  exact hpb.trans f18_natDegree

/-- The monic degree-17 deflated polynomial `g17(X) = f18(X) /ₘ (X - a18) ∈ K18[X]`. -/
noncomputable def g17 : K18[X] :=
  (f18.map (algebraMap ℚ K18)) /ₘ (X - C a18)

/-- Explicit coefficient list of `g17` obtained by synthetic division of `f18` by `a18`. -/
noncomputable def g17Coeffs : List K18 :=
  listDivXSubC a18 ((f18IntTail.map (Int.cast : ℤ → K18)) ++ [1])

lemma f18_map_K18_eq_toPoly :
    f18.map (algebraMap ℚ K18) =
      toPoly ((f18IntTail.map (Int.cast : ℤ → K18)) ++ [1]) := by
  change (toPoly ((f18IntTail.map (Int.cast : ℤ → ℚ)) ++ [1])).map (algebraMap ℚ K18) = _
  rw [map_toPoly, List.map_append, List.map_map]
  have h1 : (⇑(algebraMap ℚ K18) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → K18) := by
    funext n
    simp
  rw [h1]
  simp

theorem g17_eq_toPoly : g17 = toPoly g17Coeffs := by
  unfold g17 g17Coeffs
  rw [f18_map_K18_eq_toPoly, toPoly_divByMonic_X_sub_C]

theorem X_sub_C_a18_mul_g17 : (X - C a18) * g17 = f18.map (algebraMap ℚ K18) := by
  have h := Polynomial.modByMonic_add_div (f18.map (algebraMap ℚ K18)) (X - C a18)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, eval_map_f18_a18, C_0, zero_add] at h
  exact h

theorem g17_monic : g17.Monic := by
  rw [g17_eq_toPoly]
  unfold g17Coeffs
  have hcons : ∃ c₀ : K18, ∃ tail : List K18,
      (f18IntTail.map (Int.cast : ℤ → K18)) ++ [1] = c₀ :: (tail ++ [1]) ∧ tail.length = 17 :=
    ⟨(f18IntTail.headI : K18), f18IntTail.tail.map (Int.cast : ℤ → K18), rfl, rfl⟩
  rcases hcons with ⟨c₀, tail, hEq, _⟩
  rw [hEq]
  rcases listDivXSubC_append_one a18 c₀ tail with ⟨qTail, hq, _⟩
  rw [hq]
  exact toPoly_append_one_monic qTail

theorem g17_natDegree : g17.natDegree = 17 := by
  rw [g17_eq_toPoly]
  unfold g17Coeffs
  have hcons : ∃ c₀ : K18, ∃ tail : List K18,
      (f18IntTail.map (Int.cast : ℤ → K18)) ++ [1] = c₀ :: (tail ++ [1]) ∧ tail.length = 17 :=
    ⟨(f18IntTail.headI : K18), f18IntTail.tail.map (Int.cast : ℤ → K18), rfl, rfl⟩
  rcases hcons with ⟨c₀, tail, hEq, hlen⟩
  rw [hEq]
  rcases listDivXSubC_append_one a18 c₀ tail with ⟨qTail, hq, hqlen⟩
  rw [hq, toPoly_append_one_natDegree, hqlen, hlen]

/-! ## Section 4: Lift of `p₁ = 13` Valuation to `K18` and Irreducibility of `g17` -/

lemma f18_root13 :
    (UniformizerValuation.rat 13).φ
      ((ratLiftMonic 13 f18IntTail).eval (UniformizerValuation.ratInt 13 8)) = 0 := by
  rw [← UniformizerValuation.eval_map_apply, ratLiftMonic_map_φ, eval_toPoly,
    UniformizerValuation.φ_ratInt]
  decide

lemma f18_simple13 :
    (((ratLiftMonic 13 f18IntTail) /ₘ (X - C (UniformizerValuation.ratInt 13 8))).map
      (UniformizerValuation.rat 13).φ).eval
      ((UniformizerValuation.rat 13).φ (UniformizerValuation.ratInt 13 8)) ≠ 0 := by
  unfold ratLiftMonic
  rw [toPoly_divByMonic_X_sub_C, map_toPoly, map_listDivXSubC, eval_toPoly,
    List.map_append, List.map_map]
  have h1 : (⇑(UniformizerValuation.rat 13).φ ∘ UniformizerValuation.ratInt 13) =
      (Int.cast : ℤ → ZMod 13) := by
    funext n
    exact UniformizerValuation.φ_ratInt 13 n
  rw [h1, UniformizerValuation.φ_ratInt]
  simp only [List.map_cons, List.map_nil, map_one]
  decide

/-- Uniformizer-13 valuation on `K18` at the simple mod-13 root `a18 ≡ 8 (mod 13)`. -/
noncomputable def val13_K18 : UniformizerValuation K18 13 :=
  (UniformizerValuation.rat 13).adjoinRootOfEq
    f18_lift13_map_subtype
    (ratLiftMonic_monic 13 f18IntTail)
    (UniformizerValuation.ratInt 13 8)
    f18_root13 f18_simple13

/-- `a18` as an element of `val13_K18.A` (`a18 ≡ 8 (mod 13)`). -/
noncomputable def a18_val13 : val13_K18.A :=
  (UniformizerValuation.rat 13).adjoinRootElemOfEq
    f18_lift13_map_subtype
    (ratLiftMonic_monic 13 f18IntTail)
    (UniformizerValuation.ratInt 13 8)
    f18_root13 f18_simple13

lemma coe_a18_val13 : (a18_val13 : K18) = a18 :=
  (UniformizerValuation.rat 13).coe_adjoinRootElemOfEq
    f18_lift13_map_subtype
    (ratLiftMonic_monic 13 f18IntTail)
    (UniformizerValuation.ratInt 13 8)
    f18_root13 f18_simple13

lemma φ_a18_val13 : val13_K18.φ a18_val13 = (8 : ZMod 13) := by
  unfold a18_val13 val13_K18
  rw [(UniformizerValuation.rat 13).φ_adjoinRootElemOfEq, UniformizerValuation.φ_ratInt]
  norm_num

/-- Integer injection `ℤ → val13_K18.A`. -/
noncomputable def intVal13_K18 (n : ℤ) : val13_K18.A :=
  (UniformizerValuation.rat 13).adjoinRootBaseHomOfEq
    f18_lift13_map_subtype
    (ratLiftMonic_monic 13 f18IntTail)
    (UniformizerValuation.ratInt 13 8)
    f18_root13 f18_simple13
    (UniformizerValuation.ratInt 13 n)

lemma coe_intVal13_K18 (n : ℤ) : (intVal13_K18 n : K18) = (n : K18) := by
  unfold intVal13_K18
  rw [(UniformizerValuation.rat 13).coe_adjoinRootBaseHomOfEq, UniformizerValuation.coe_ratInt]
  simp

lemma φ_intVal13_K18 (n : ℤ) : val13_K18.φ (intVal13_K18 n) = (n : ZMod 13) := by
  unfold intVal13_K18 val13_K18
  rw [(UniformizerValuation.rat 13).φ_adjoinRootBaseHomOfEq, UniformizerValuation.φ_ratInt]

theorem g17_irreducible : Irreducible g17 := by
  let G₀ : val13_K18.A[X] :=
    toPoly (listDivXSubC a18_val13 ((f18IntTail.map intVal13_K18) ++ [1]))
  have hG₀_map : G₀.map val13_K18.A.subtype = g17 := by
    rw [g17_eq_toPoly]
    unfold G₀ g17Coeffs
    rw [map_toPoly, map_listDivXSubC]
    have ha : val13_K18.A.subtype a18_val13 = a18 := coe_a18_val13
    rw [ha, List.map_append, List.map_map]
    have h1 : (⇑val13_K18.A.subtype ∘ intVal13_K18) = (Int.cast : ℤ → K18) := by
      funext n; exact coe_intVal13_K18 n
    rw [h1]
    simp
  have hG₀_monic : G₀.Monic := by
    unfold G₀
    have hcons : ∃ c₀ : val13_K18.A, ∃ tail : List val13_K18.A,
        (f18IntTail.map intVal13_K18) ++ [1] = c₀ :: (tail ++ [1]) :=
      ⟨intVal13_K18 f18IntTail.headI, f18IntTail.tail.map intVal13_K18, rfl⟩
    rcases hcons with ⟨c₀, tail, hEq⟩
    rw [hEq]
    rcases listDivXSubC_append_one a18_val13 c₀ tail with ⟨qTail, hq, _⟩
    rw [hq]
    exact toPoly_append_one_monic qTail
  have hG₀_mod13 : G₀.map val13_K18.φ = q17Mod13 := by
    unfold G₀ q17Mod13
    rw [map_toPoly, map_listDivXSubC, φ_a18_val13, List.map_append, List.map_map]
    have h1 : (⇑val13_K18.φ ∘ intVal13_K18) = (Int.cast : ℤ → ZMod 13) := by
      funext n; exact φ_intVal13_K18 n
    rw [h1]
    simp only [List.map_cons, List.map_nil, map_one]
    exact toPoly_eq_of_listPolyEq (by decide)
  rw [← hG₀_map]
  exact val13_K18.irreducible_of_map hG₀_monic (hG₀_mod13 ▸ q17Mod13_irreducible)

/-- `g17` remains irreducible over any degree-8 extension field `E` of `K18`. -/
theorem g17_map_irreducible_of_finrank_eight
    (E : Type*) [Field E] [Algebra K18 E] [FiniteDimensional K18 E]
    (hfin : Module.finrank K18 E = 8) :
    Irreducible (g17.map (algebraMap K18 E)) := by
  apply irreducible_map_of_coprime_finrank g17_monic g17_irreducible
  rw [g17_natDegree, hfin]
  decide

/-! ## Section 5: Two-Root Swap Symmetry of `(f18, g17)` for the Automorphism `σ` -/

/-- Any root `b` of `g17.map ι` in a `ℚ`-algebra `L` (where `ι : K18 →ₐ[ℚ] L` sends `a18 ↦ u`) is
automatically a root of `f18` over `ℚ`. -/
theorem aeval_f18_eq_zero_of_eval_map_g17
    {L : Type*} [CommRing L] [Algebra ℚ L] (ι : K18 →ₐ[ℚ] L) {b : L}
    (hb : (g17.map ι.toRingHom).eval b = 0) :
    aeval b f18 = 0 := by
  have hmul := congrArg (fun P : K18[X] => (P.map ι.toRingHom).eval b) X_sub_C_a18_mul_g17
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hb, mul_zero] at hmul
  rw [Polynomial.map_map] at hmul
  have hcomp : ι.toRingHom.comp (algebraMap ℚ K18) = algebraMap ℚ L := ι.comp_algebraMap
  rw [hcomp, Polynomial.eval_map_algebraMap] at hmul
  exact hmul.symm

/-- If `b` is a root of `g17` over `K18` inside a field `L` extending `K18`, then `b ≠ algebraMap K18 L a18`
and swapping `(a18, b) ↦ (b, a18)` makes `algebraMap K18 L a18` a root of `g17` over `b`. -/
theorem eval_map_g17_swap_eq_zero
    {L : Type*} [Field L] [Algebra ℚ L] [Algebra K18 L] [IsScalarTower ℚ K18 L]
    {b : L} (hb : (g17.map (algebraMap K18 L)).eval b = 0) :
    b ≠ algebraMap K18 L a18 ∧
      (g17.map (AdjoinRoot.liftAlgHom f18 (Algebra.ofId ℚ L) b
        (aeval_f18_eq_zero_of_eval_map_g17 (IsScalarTower.toAlgHom ℚ K18 L) hb)).toRingHom).eval
        (algebraMap K18 L a18) = 0 := by
  have hne : b ≠ algebraMap K18 L a18 := by
    intro hEq
    rw [hEq, UniformizerValuation.eval_map_apply] at hb
    have hzero : g17.eval a18 = 0 :=
      (RingHom.injective (algebraMap K18 L)) (by simpa using hb)
    have hdvd : (X - C a18) ∣ g17 := Polynomial.dvd_iff_isRoot.mpr hzero
    rcases hdvd with ⟨Q, hQ⟩
    rcases g17_irreducible.isUnit_or_isUnit hQ with hu | hu
    · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hd
      omega
    · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg := congrArg Polynomial.natDegree hQ
      rw [g17_natDegree,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a18)
          (by intro h0; rw [h0, mul_zero] at hQ; exact g17_monic.ne_zero hQ),
        Polynomial.natDegree_X_sub_C, hd] at hdeg
      omega
  refine ⟨hne, ?_⟩
  let ι_b : K18 →ₐ[ℚ] L := AdjoinRoot.liftAlgHom f18 (Algebra.ofId ℚ L) b
    (aeval_f18_eq_zero_of_eval_map_g17 (IsScalarTower.toAlgHom ℚ K18 L) hb)
  have hι_a18 : ι_b.toRingHom a18 = b := by
    change ι_b a18 = b
    unfold ι_b a18
    exact AdjoinRoot.liftAlgHom_root f18 _ _ _
  have hmul := congrArg (fun P : K18[X] => (P.map ι_b.toRingHom).eval (algebraMap K18 L a18))
    X_sub_C_a18_mul_g17
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hι_a18] at hmul
  rw [Polynomial.map_map] at hmul
  have hcomp : ι_b.toRingHom.comp (algebraMap ℚ K18) = algebraMap ℚ L := ι_b.comp_algebraMap
  rw [hcomp, Polynomial.eval_map_algebraMap] at hmul
  have ha_f18 : aeval (algebraMap K18 L a18) f18 = 0 := by
    have hmap : aeval (algebraMap K18 L a18) f18 = algebraMap K18 L (aeval a18 f18) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K18 L) a18 f18)
    rw [hmap, aeval_a18_f18, map_zero]
  rw [ha_f18] at hmul
  rcases mul_eq_zero.mp hmul with hsub | hroot
  · exact absurd (sub_eq_zero.mp hsub).symm hne
  · exact hroot

end TruthMines.Results.InverseGaloisOverQ
