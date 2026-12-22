import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Non-Split `D₄` Quartic Del Pezzo Family `S_d ⊂ ℙ⁴_ℚ` (`¬ IsSquare d`) and Peyre's Constant

For any non-square integer `d : ℤ` (`¬ IsSquare d`), let `S_d ⊂ ℙ⁴_ℚ` be the quartic del Pezzo
surface defined as the complete intersection of two quadrics

`Q₁(x₀, x₁, x₂, x₃, x₄) = x₀ x₁ - x₂² = 0`,
`Q_{2,d}(x₀, x₁, x₂, x₃, x₄) = x₁ x₄ - (x₃² - d x₀²) = 0`.

Directly from local affine charts of `ℙ⁴_ℚ` for any non-square integer `d` (`¬ IsSquare d`, hence
`d ≠ 0`; note that the geometric `ℚ̄`-singularity configuration `D₄` holds for every `d ≠ 0`,
whereas when `d ≠ 0` is a rational square the two lines `ℓ_±` and all four exceptional `(-2)`-curves
are defined over `ℚ`, giving the split `D₄` surface of Picard rank `6` treated by Derenthal and
Tschinkel, 2007):
* **Unique `D₄` (arithmetic Lipman `C₃`) du Val singularity at `ξ = [0 : 0 : 0 : 0 : 1]`**:
  The `2 × 2` Jacobian minor `∂(Q₁, Q_{2,d}) / ∂(x₀, x₄) = x₁²` is nonzero wherever `x₁ ≠ 0`; on
  `S_d ∩ {x₁ = 0}` we have `x₂ = 0` and `x₃² - d x₀² = 0`, where the minor
  `∂(Q₁, Q_{2,d}) / ∂(x₁, x₃) = -2 x₀ x₃` vanishes only at `x₀ = x₃ = 0` (since `d ≠ 0`). Thus
  `ξ = [0 : 0 : 0 : 0 : 1]` is the unique singular point of `S_d` over `ℚ̄`. On the affine chart
  `x₄ = 1`, eliminating `x₁ = x₃² - d x₀²` gives the normal rational double point
  `x₂² = x₀ (x₃² - d x₀²)` of geometric type `D₄` and arithmetic type `C₃` over `ℚ` (in Lipman's
  classification of non-split rational double points, *Publ. Math. IHÉS* **36** (1969), §24).
  Furthermore, `S_d` is neither toric nor an equivariant compactification of `𝔾_a²` (U. Derenthal
  and D. Loughran, *J. Math. Sci.* **171** (2010), 714–724, `arXiv:0910.2717`; cf. U. Derenthal,
  *Math. Z.* **264** (2010), 789–802). Over `ℚ̄` it is uniquely an equivariant compactification of
  the weight-`2` semidirect product `G₂ = 𝔾_a ⋊_{φ₂} 𝔾_m` (`φ₂(t)(b) = t² b`, acting on the chart
  `x₁ = 1` via `(b, t) · (t₂, t₃) = (t t₂, t² t₃ + b)`; U. Derenthal and D. Loughran,
  *Proc. Edinb. Math. Soc.* **58** (2015), 149–168, `arXiv:1212.3518`, Theorem 1 and Lemma 15),
  whereas for `¬ IsSquare d` the boundary divisor on `S̃_d` is non-split over `ℚ` (placing `S_d`
  outside the split-boundary semidirect-product results of S. Tanimoto and Y. Tschinkel,
  *Contemp. Math.* **566** (2012), 119–157, `arXiv:1104.0266`, §5).
* **Anticanonical polarization and geometric `(-1)`-lines**: By adjunction on the normal complete
  intersection `S_d = V(Q₁, Q_{2,d}) ⊂ ℙ⁴_ℚ`, `-K_{S_d} = 𝒪_{ℙ⁴}(5 - 2 - 2)|_{S_d} = 𝒪_{S_d}(1)` is
  Cartier and very ample of degree `(-K_{S_d})² = 2 · 2 = 4`. The surface `S_{d,ℚ̄}` contains
  exactly two lines, `ℓ_+` and `ℓ_-`, given by `{x₁ = x₂ = x₃ ∓ √d x₀ = 0}`, whose scheme-theoretic
  union `ℓ_+ ∪ ℓ_- ⊂ ℙ⁴_ℚ` is cut out over `ℚ` by `x₁ = x₂ = x₃² - d x₀² = 0` and meets `S_d(ℚ)`
  solely at `ξ = [0 : 0 : 0 : 0 : 1]` whenever `¬ IsSquare d`. Consequently, the open complement
  `U_d := S_d \ (ℓ_+ ∪ ℓ_-)` satisfies `U_d = {P ∈ S_d : x₁ ≠ 0}` over `ℚ̄`, and over `ℚ` (`¬ IsSquare d`)
  `U_d(ℚ) = S_d^{\mathrm{sm}}(ℚ) = S_d(ℚ) \ {ξ}`.
* **Crepant minimal resolution `π : S̃_d → S_d` and Manin–Peyre invariants (`¬ IsSquare d`)**:
  Resolving the du Val `D₄` point `ξ` produces four `(-2)`-curves `E₁, E₂, E₃, E₄` (`E₁` central,
  meeting `E₂, E₃, E₄` transversely) together with the strict transforms `L_+, L_-` of `ℓ_+, ℓ_-`
  (meeting `E₃, E₄` respectively), with crepant pullback
  `π*(-K_{S_d}) = -K_{S̃_d} = 4 E₁ + 2 E₂ + 3 (E₃ + E₄) + 2 (L_+ + L_-)` and
  `Pic(S̃_{d,ℚ̄}) = ⨁_{i=1}^4 ℤ E_i ⊕ ℤ L_+ ⊕ ℤ L_- ≅ ℤ⁶`. For `¬ IsSquare d`, `Gal(ℚ(√d)/ℚ)` fixes
  `E₁, E₂` and swaps `E₃ ↔ E₄` and `L_+ ↔ L_-`, so `Pic(S̃_d) ≅ ℤ⁴` (`ρ(S̃_d) = 4`, exponent of
  `log B` equal to `ρ(S̃_d) - 1 = 3`), `β(S̃_d) = |H¹(ℚ, Pic(S̃_{d,ℚ̄}))| = 1`, Peyre's effective-cone
  constant is `α(S̃_d) = 1 / 288` (matching the `d = -1` calculation in R. de la Bretèche and
  T. D. Browning, *Math. Proc. Camb. Phil. Soc.* **143** (2007), 579–605, `arXiv:math/0502510`,
  §2, eq. (2.4) and §5.1, since the `Gal(ℚ(√d)/ℚ)`-permutation module `(Pic(S̃_{d,ℚ̄}), Eff(S̃_{d,ℚ̄}), -K_{S̃_d})` is
  independent of the non-square parameter `d`), and the Artin `L`-function of `Pic(S̃_{d,ℚ̄})` is
  `L(s, Pic(S̃_{d,ℚ̄})) = ζ(s)⁴ L(s, χ_{D_K})²`, where `D_K` is the fundamental discriminant of
  `K = ℚ(√d)`.

*(Formal scope note: This Lean 4 module defines `P4`, `OnSurface`, `OffLines`,
`anticanonicalHeight`, `rationalPointsBoundedHeight`, `fundamentalDisc`, `quadChar`,
`dirichletLOne`, `omegaInfty`, `omegaAdic`, `eulerProductAdic`, and `peyreConstant` from first
principles (`0 sorry`), which are proved across `Torsor.lean`, `LocalDensities.lean`,
`FiberSieve.lean`, `HyperbolaSieve.lean`, `AdicEulerProduct.lean`, `ConvolutionAsymptotic.lean`,
and `Asymptotic.lean` (`peyreConstant_pos`, `manin_peyre_error`, and `manin_peyre_asymptotic`, all
`0 sorry`). Because `manin_peyre_asymptotic` is kernel-checked with `peyreConstant d` as its limit,
`peyreConstant d` is certified in Lean as the unique true leading constant for `S_d`; the
scheme-theoretic blow-up resolution `π : S̃_d → S_d` and its identification of `ρ(S̃_d) = 4`,
`α(S̃_d) = 1 / 288`, `β(S̃_d) = 1` with Peyre's abstract formula `c = α · β · L^*(1, Pic) · τ_H`
are hand-checked mathematical exposition matching `QuinticDelPezzoManin` and
`DegreeTwoIndexTwoManin`.)*
-/

open Finset Filter MeasureTheory
open scoped Topology Classical NumberTheorySymbols

noncomputable section

namespace QuarticDelPezzoD4Manin

/-! ### Projective `4`-Space `ℙ⁴(ℚ)` as Exact `ℚˣ`-Orbits -/

/-- Nonzero rational `5`-tuples `(x₀, x₁, x₂, x₃, x₄) ∈ ℚ⁵ \ {0}` before projective quotienting. -/
abbrev P4Coord : Type :=
  { x : Fin 5 → ℚ // x ≠ 0 }

/-- Projective `ℚˣ`-scaling equivalence on `ℚ⁵ \ {0}`: `x ~ y` iff `y = c • x` for some `c ∈ ℚˣ`. -/
def P4Rel (x y : P4Coord) : Prop :=
  ∃ c : ℚˣ, ∀ i : Fin 5, y.1 i = (c : ℚ) * x.1 i

private lemma p4Rel_refl (x : P4Coord) : P4Rel x x :=
  ⟨1, fun i => by simp⟩

private lemma p4Rel_symm {x y : P4Coord} (h : P4Rel x y) : P4Rel y x := by
  rcases h with ⟨c, hc⟩
  have hne : (c : ℚ) ≠ 0 := Units.ne_zero c
  refine ⟨c⁻¹, fun i => ?_⟩
  rw [hc i, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ hne]

private lemma p4Rel_trans {x y z : P4Coord} (hxy : P4Rel x y) (hyz : P4Rel y z) : P4Rel x z := by
  rcases hxy with ⟨c₁, h₁⟩
  rcases hyz with ⟨c₂, h₂⟩
  refine ⟨c₂ * c₁, fun i => ?_⟩
  rw [h₂ i, h₁ i, Units.val_mul, mul_assoc]

/-- Setoid of projective `ℚˣ`-orbits on `ℚ⁵ \ {0}`. -/
def p4Setoid : Setoid P4Coord where
  r := P4Rel
  iseqv := ⟨p4Rel_refl, p4Rel_symm, p4Rel_trans⟩

/-- Projective `4`-space `ℙ⁴(ℚ) = (ℚ⁵ \ {0}) / ℚˣ`. -/
abbrev P4 : Type :=
  Quotient p4Setoid

/-! ### Complete-Intersection Equations `Q₁ = Q_{2,d} = 0` and Open Complement `U_d` -/

/-- First defining quadric `Q₁(x) = x₀ x₁ - x₂²` on `ℙ⁴_ℚ`. -/
def Q1 (x : Fin 5 → ℚ) : ℚ :=
  x 0 * x 1 - (x 2) ^ 2

/-- Second defining quadric `Q_{2,d}(x) = x₁ x₄ - (x₃² - d x₀²)` on `ℙ⁴_ℚ`. -/
def Q2 (d : ℤ) (x : Fin 5 → ℚ) : ℚ :=
  x 1 * x 4 - ((x 3) ^ 2 - (d : ℚ) * (x 0) ^ 2)

/-- Coordinate-level membership on the quartic del Pezzo complete intersection `S_d ⊂ ℙ⁴_ℚ`. -/
def OnSurfaceCoord (d : ℤ) (x : P4Coord) : Prop :=
  Q1 x.1 = 0 ∧ Q2 d x.1 = 0

private lemma onSurfaceCoord_congr (d : ℤ) {x y : P4Coord} (h : P4Rel x y) :
    OnSurfaceCoord d x ↔ OnSurfaceCoord d y := by
  rcases h with ⟨c, hc⟩
  have hc2 : (c : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Units.ne_zero c)
  have hQ1 : Q1 y.1 = (c : ℚ) ^ 2 * Q1 x.1 := by
    simp only [Q1, hc 0, hc 1, hc 2]
    ring
  have hQ2 : Q2 d y.1 = (c : ℚ) ^ 2 * Q2 d x.1 := by
    simp only [Q2, hc 0, hc 1, hc 3, hc 4]
    ring
  simp only [OnSurfaceCoord, hQ1, hQ2, mul_eq_zero, hc2, false_or]

/-- Surface predicate `P ∈ S_d(ℚ)` on `ℙ⁴(ℚ)`. -/
def OnSurface (d : ℤ) : P4 → Prop :=
  Quotient.lift (OnSurfaceCoord d) (fun _ _ h => propext (onSurfaceCoord_congr d h))

/-- Coordinate-level complement of the scheme-theoretic union `ℓ_+ ∪ ℓ_-` of the two geometric
`(-1)`-lines `{x₁ = x₂ = x₃ ∓ √d x₀ = 0}` on `S_d` (which also excludes their intersection
`ξ = [0 : 0 : 0 : 0 : 1]`, the unique `D₄` singular point of `S_d`). -/
def OffLinesCoord (d : ℤ) (x : P4Coord) : Prop :=
  ¬ (x.1 1 = 0 ∧ x.1 2 = 0 ∧ (x.1 3) ^ 2 - (d : ℚ) * (x.1 0) ^ 2 = 0)

private lemma offLinesCoord_congr (d : ℤ) {x y : P4Coord} (h : P4Rel x y) :
    OffLinesCoord d x ↔ OffLinesCoord d y := by
  rcases h with ⟨c, hc⟩
  have hc0 : (c : ℚ) ≠ 0 := Units.ne_zero c
  have hc2 : (c : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hnorm : (y.1 3) ^ 2 - (d : ℚ) * (y.1 0) ^ 2 =
      (c : ℚ) ^ 2 * ((x.1 3) ^ 2 - (d : ℚ) * (x.1 0) ^ 2) := by
    rw [hc 3, hc 0]
    ring
  simp only [OffLinesCoord, hc 1, hc 2, hnorm, mul_eq_zero, hc0, hc2, false_or]

/-- Open-complement predicate `P ∈ U_d(ℚ) = (S_d \ (ℓ_+ ∪ ℓ_-))(ℚ)` on `ℙ⁴(ℚ)`. -/
def OffLines (d : ℤ) : P4 → Prop :=
  Quotient.lift (OffLinesCoord d) (fun _ _ h => propext (offLinesCoord_congr d h))

/-- On `S_d`, the open complement `U_d = S_d \ (ℓ_+ ∪ ℓ_-)` is cut out identically by `x₁ ≠ 0`. -/
theorem onSurfaceCoord_and_offLinesCoord_iff (d : ℤ) (x : P4Coord) :
    (OnSurfaceCoord d x ∧ OffLinesCoord d x) ↔ (OnSurfaceCoord d x ∧ x.1 1 ≠ 0) := by
  constructor
  · rintro ⟨hS, hU⟩
    refine ⟨hS, fun hx1 => hU ?_⟩
    have hx2 : x.1 2 = 0 := by
      have h1 := hS.1
      simp only [Q1, hx1, mul_zero, zero_sub, neg_eq_zero, sq_eq_zero_iff] at h1
      exact h1
    have h30 : (x.1 3) ^ 2 - (d : ℚ) * (x.1 0) ^ 2 = 0 := by
      have h2 := hS.2
      simp only [Q2, hx1, zero_mul, zero_sub, neg_eq_zero] at h2
      exact h2
    exact ⟨hx1, hx2, h30⟩
  · rintro ⟨hS, hx1⟩
    exact ⟨hS, fun h => hx1 h.1⟩

/-! ### Anticanonical `ℓ_∞` Projective Weil Height (`-K_{S_d} = 𝒪_{S_d}(1)`) -/

/-- Least common multiple of denominators of a rational `5`-tuple `v : Fin 5 → ℚ`. -/
def projClearDen5 (v : Fin 5 → ℚ) : ℕ :=
  Finset.univ.lcm fun i : Fin 5 => (v i).den

/-- Absolute value of the `i`-th cleared integer coordinate of `v : Fin 5 → ℚ`. -/
def projClearedCoord5 (v : Fin 5 → ℚ) (i : Fin 5) : ℕ :=
  ((v i).num * ((projClearDen5 v / (v i).den : ℕ) : ℤ)).natAbs

/-- Standard `ℓ_∞` projective Weil height `H_{ℙ⁴}([v₀ : v₁ : v₂ : v₃ : v₄]) ∈ ℕ` on `ℚ⁵`. -/
def projHeight5 (v : Fin 5 → ℚ) : ℕ :=
  (Finset.univ.sup (projClearedCoord5 v)) / (Finset.univ.gcd (projClearedCoord5 v))

private lemma finset_sup_mul_left5 (a : ℕ) (s : Finset (Fin 5)) (f : Fin 5 → ℕ) :
    s.sup (fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    simp only [Finset.sup_insert, ih]
    exact Nat.mul_max_mul_left a (f j) (s.sup f)

private lemma finset_gcd_mul_left5 (a : ℕ) (s : Finset (Fin 5)) (f : Fin 5 → ℕ) :
    s.gcd (fun i => a * f i) = a * s.gcd f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    simp only [Finset.gcd_insert, ih]
    exact Nat.gcd_mul_left a (f j) (s.gcd f)

private lemma finset_gcd_dvd_sup5 (s : Finset (Fin 5)) (f : Fin 5 → ℕ) :
    s.gcd f ∣ s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    simp only [Finset.gcd_insert, Finset.sup_insert]
    change Nat.gcd (f j) (s.gcd f) ∣ max (f j) (s.sup f)
    rcases max_choice (f j) (s.sup f) with hmax | hmax <;> rw [hmax]
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans ih

private lemma projClearDen5_pos (v : Fin 5 → ℚ) : 0 < projClearDen5 v := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [projClearDen5, Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨i, _, hi⟩
  exact (v i).den_nz hi

private lemma projClearDen5_mul_eq (v : Fin 5 → ℚ) (i : Fin 5) :
    (projClearDen5 v : ℚ) * v i =
      (((v i).num * ((projClearDen5 v / (v i).den : ℕ) : ℤ) : ℤ) : ℚ) := by
  set q : ℕ := projClearDen5 v / (v i).den
  have hdvd : (v i).den ∣ projClearDen5 v := Finset.dvd_lcm (Finset.mem_univ i)
  have hmul : (projClearDen5 v : ℚ) = ((v i).den : ℚ) * (q : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
  calc (projClearDen5 v : ℚ) * v i
      = ((v i).den : ℚ) * (q : ℚ) * (((v i).num : ℚ) / ((v i).den : ℚ)) := by
          rw [hmul, Rat.num_div_den (v i)]
    _ = ((v i).num : ℚ) * (q : ℚ) := by field_simp [hden_ne]
    _ = (((v i).num * (q : ℤ) : ℤ) : ℚ) := by norm_cast

/-- `projHeight5` is invariant under uniform projective scaling by `c ∈ ℚˣ`. -/
theorem projHeight5_smul (c : ℚˣ) (v : Fin 5 → ℚ) :
    projHeight5 (fun i => (c : ℚ) * v i) = projHeight5 v := by
  set v' : Fin 5 → ℚ := fun i => (c : ℚ) * v i
  set D : ℕ := projClearDen5 v
  set D' : ℕ := projClearDen5 v'
  have hD_pos : 0 < D := projClearDen5_pos v
  have hD'_pos : 0 < D' := projClearDen5_pos v'
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD'_ne : (D' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
  set r : ℚ := ((D' : ℚ) * (c : ℚ)) / (D : ℚ)
  have hr_ne : r ≠ 0 := div_ne_zero (mul_ne_zero hD'_ne (Units.ne_zero c)) hD_ne
  have hr_num_pos : 0 < r.num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr_ne)
  have hr_den_pos : 0 < r.den := r.den_pos
  have hcoord : ∀ i : Fin 5,
      r.den * projClearedCoord5 v' i = r.num.natAbs * projClearedCoord5 v i := by
    intro i
    have hq : (((r.den : ℤ) * ((v' i).num * ((D' / (v' i).den : ℕ) : ℤ)) : ℤ) : ℚ) =
        ((r.num * ((v i).num * ((D / (v i).den : ℕ) : ℤ)) : ℤ) : ℚ) := by
      have h1 : ((D' : ℚ) * v' i) = r * ((D : ℚ) * v i) := by
        dsimp [r, v']
        field_simp [hD_ne]
      rw [projClearDen5_mul_eq v' i, projClearDen5_mul_eq v i, ← Rat.num_div_den r] at h1
      set a' : ℤ := (v' i).num * ((D' / (v' i).den : ℕ) : ℤ)
      set a : ℤ := (v i).num * ((D / (v i).den : ℕ) : ℤ)
      change (a' : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (a : ℚ) at h1
      have hrden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have h2 : (r.den : ℚ) * (a' : ℚ) = (r.num : ℚ) * (a : ℚ) := by
        field_simp [hrden_ne] at h1
        linarith
      exact_mod_cast h2
    have hint : (r.den : ℤ) * ((v' i).num * ((D' / (v' i).den : ℕ) : ℤ)) =
        r.num * ((v i).num * ((D / (v i).den : ℕ) : ℤ)) := Int.cast_injective hq
    have habs := congrArg Int.natAbs hint
    simpa [projClearedCoord5, D, D', Int.natAbs_mul, Int.natAbs_natCast] using habs
  set M : ℕ := Finset.univ.sup (projClearedCoord5 v)
  set g : ℕ := Finset.univ.gcd (projClearedCoord5 v)
  set M' : ℕ := Finset.univ.sup (projClearedCoord5 v')
  set g' : ℕ := Finset.univ.gcd (projClearedCoord5 v')
  have hM_eq : r.den * M' = r.num.natAbs * M := by
    calc r.den * M'
        = Finset.univ.sup (fun i => r.den * projClearedCoord5 v' i) :=
          (finset_sup_mul_left5 r.den Finset.univ (projClearedCoord5 v')).symm
      _ = Finset.univ.sup (fun i => r.num.natAbs * projClearedCoord5 v i) := by
          simp only [hcoord]
      _ = r.num.natAbs * M :=
          finset_sup_mul_left5 r.num.natAbs Finset.univ (projClearedCoord5 v)
  have hg_eq : r.den * g' = r.num.natAbs * g := by
    calc r.den * g'
        = Finset.univ.gcd (fun i => r.den * projClearedCoord5 v' i) :=
          (finset_gcd_mul_left5 r.den Finset.univ (projClearedCoord5 v')).symm
      _ = Finset.univ.gcd (fun i => r.num.natAbs * projClearedCoord5 v i) := by
          simp only [hcoord]
      _ = r.num.natAbs * g :=
          finset_gcd_mul_left5 r.num.natAbs Finset.univ (projClearedCoord5 v)
  unfold projHeight5
  change M' / g' = M / g
  rcases Nat.eq_zero_or_pos g with hg0 | hg_pos
  · have hg'0 : g' = 0 := by
      rw [hg0, mul_zero] at hg_eq
      exact (Nat.mul_eq_zero.mp hg_eq).resolve_left hr_den_pos.ne'
    simp [hg0, hg'0]
  · have hrg_pos : 0 < r.den * g' := by
      rw [hg_eq]
      exact Nat.mul_pos hr_num_pos hg_pos
    have hdvd : g ∣ M := finset_gcd_dvd_sup5 Finset.univ (projClearedCoord5 v)
    have hdvd' : g' ∣ M' := finset_gcd_dvd_sup5 Finset.univ (projClearedCoord5 v')
    apply Nat.eq_of_mul_eq_mul_left hrg_pos
    calc (r.den * g') * (M' / g')
        = r.den * (g' * (M' / g')) := by ring
      _ = r.den * M' := by rw [Nat.mul_div_cancel' hdvd']
      _ = r.num.natAbs * M := hM_eq
      _ = r.num.natAbs * (g * (M / g)) := by rw [Nat.mul_div_cancel' hdvd]
      _ = (r.num.natAbs * g) * (M / g) := by ring
      _ = (r.den * g') * (M / g) := by rw [hg_eq]

/-- On an integral `5`-tuple `z : Fin 5 → ℤ`, `projHeight5` equals `max_i |z_i| / gcd_i |z_i|`. -/
theorem projHeight5_intCast (z : Fin 5 → ℤ) :
    projHeight5 (fun i => (z i : ℚ)) =
      (Finset.univ.sup fun i => (z i).natAbs) / (Finset.univ.gcd fun i => (z i).natAbs) := by
  have hden : projClearDen5 (fun i => (z i : ℚ)) = 1 := by
    unfold projClearDen5
    apply Nat.eq_one_of_dvd_one
    refine Finset.lcm_dvd fun i _ => ?_
    simp
  have hcoord : projClearedCoord5 (fun i => (z i : ℚ)) = fun i => (z i).natAbs := by
    funext i
    simp [projClearedCoord5, hden]
  simp [projHeight5, hcoord]

private lemma projHeight5_congr {x y : P4Coord} (h : P4Rel x y) :
    projHeight5 x.1 = projHeight5 y.1 := by
  rcases h with ⟨c, hc⟩
  have hy : y.1 = fun i => (c : ℚ) * x.1 i := funext hc
  rw [hy]
  exact (projHeight5_smul c x.1).symm

/-- Integer-valued anticanonical Weil height `H_{-K_{S_d}}(P) = H_{ℙ⁴}(P) ∈ ℕ` on `ℙ⁴(ℚ)`. -/
def heightNat : P4 → ℕ :=
  Quotient.lift (fun x => projHeight5 x.1) (fun _ _ h => projHeight5_congr h)

/-- Anticanonical `ℓ_∞` projective Weil height `H_{-K_{S_d}}(P) : ℝ` on `S_d ⊂ ℙ⁴_ℚ`
(`-K_{S_d} = 𝒪_{S_d}(1)`). -/
def anticanonicalHeight (P : P4) : ℝ :=
  (heightNat P : ℝ)

/-- The set of `ℚ`-rational points `P ∈ U_d(ℚ) = (S_d \ (ℓ_+ ∪ ℓ_-))(ℚ)` of anticanonical
Weil height `H_{-K_{S_d}}(P) ≤ B`. -/
def rationalPointsBoundedHeight (d : ℤ) (B : ℝ) : Set P4 :=
  { P : P4 | OnSurface d P ∧ OffLines d P ∧ anticanonicalHeight P ≤ B }

/-! ### Quadratic Field Invariants `D_K`, `χ_{D_K}`, `L(1, χ_{D_K})`, and Peyre's Constant -/

/-- Peyre's effective-cone constant `α(S̃_d) = 1 / 288` on the minimal resolution `S̃_d`
(`ρ(S̃_d) = 4`, `β(S̃_d) = |H¹(ℚ, Pic(S̃_{d,ℚ̄}))| = 1`; R. de la Bretèche and T. D. Browning,
*Math. Proc. Camb. Phil. Soc.* **143** (2007), 579–605, `arXiv:math/0502510`, §2, eq. (2.4)). -/
def alphaPeyre : ℝ :=
  1 / 288

/-- Largest positive integer `s ≥ 1` whose square `s²` divides `d` (`1` when `d = 0`). -/
def squarePart (d : ℤ) : ℕ :=
  max 1 (((Finset.Icc 1 d.natAbs).filter fun s : ℕ => ((s : ℤ) ^ 2) ∣ d).sup id)

/-- Squarefree core `d_{\mathrm{sf}} = d / s_d²` of `d` (`ℚ(√d) = ℚ(√{d_{\mathrm{sf}}})`). -/
def squarefreeCore (d : ℤ) : ℤ :=
  d / ((squarePart d : ℤ) ^ 2)

/-- Fundamental discriminant `D_K` of the quadratic extension `K = ℚ(√d)` (`¬ IsSquare d`):
`D_K = d_{\mathrm{sf}}` if `d_{\mathrm{sf}} ≡ 1 (mod 4)`, and `D_K = 4 d_{\mathrm{sf}}` otherwise. -/
def fundamentalDisc (d : ℤ) : ℤ :=
  if squarefreeCore d % 4 = 1 then squarefreeCore d else 4 * squarefreeCore d

/-- Quadratic Dirichlet / Kronecker character `χ_{D_K}(n) = (D_K / n) ∈ {-1, 0, 1}` of `K = ℚ(√d)`
for `n : ℕ` (`0` at `n = 0`), expressed via `jacobiSym` and the `2`-primary quadratic characters
`ZMod.χ₄`, `ZMod.χ₈`, `ZMod.χ₈'` so that `n ↦ quadChar d n` is periodic modulo `|D_K|` and
completely multiplicative on `ℕ_{>0}`. -/
def quadChar (d : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0
  else
    let dsf := squarefreeCore d
    if dsf % 4 = 1 then
      J((n : ℤ) | dsf.natAbs)
    else if dsf % 2 ≠ 0 then
      ZMod.χ₄ n * J((n : ℤ) | dsf.natAbs)
    else
      let m := dsf / 2
      if m % 4 = 1 then
        ZMod.χ₈ n * J((n : ℤ) | m.natAbs)
      else
        ZMod.χ₈' n * J((n : ℤ) | m.natAbs)

/-- Special value `L(1, χ_{D_K}) = lim_{N → ∞} ∑_{n=1}^N χ_{D_K}(n) / n` of the quadratic
Dirichlet `L`-series attached to `K = ℚ(√d)`. -/
def dirichletLOne (d : ℤ) : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∑ n ∈ Finset.Icc 1 N, (quadChar d n : ℝ) / (n : ℝ)

/-- Archimedean Peyre Tamagawa density `ω_∞(S̃_d)` on `S_d(ℝ)` with respect to the `ℓ_∞`
anticanonical height `H_{-K_{S_d}} = H_{ℙ⁴}`. On the open dense full-Lebesgue-measure affine chart
`x₁ = 1` (`(t₂, t₃) ↦ [t₂² : 1 : t₂ : t₃ : t₃² - d t₂⁴] ∈ U_d(ℝ)`), the Jacobian determinant
`∂(Q₁, Q_{2,d}) / ∂(x₀, x₄) = x₁² = 1` is identically `1` and `|t₂| ≤ max(1, t₂²)`, giving
`ω_∞(S̃_d) = ∫_{(t₂, t₃) ∈ ℝ²} max(1, t₂², |t₃|, |t₃² - d t₂⁴|)⁻¹ dt₂ dt₃`. -/
def omegaInfty (d : ℤ) : ℝ :=
  ∫ t : ℝ × ℝ,
    (max (1 : ℝ) (max (t.1 ^ 2) (max |t.2| |t.2 ^ 2 - (d : ℝ) * t.1 ^ 4|)))⁻¹

/-- Number of solutions `N_d(q) = #{z ∈ ℤ / qℤ : z² ≡ d (mod q)}` to `z² ≡ d (mod q)`. -/
def quadRootCount (d : ℤ) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun z : ℕ => (((z : ℤ) ^ 2 - d) % (q : ℤ)) = 0).card

/-- `p`-adic Peyre Tamagawa density `ω_p(S̃_d)` on the crepant minimal resolution `S̃_d(ℚ_p)` with
respect to the pullback `ℓ_∞` anticanonical metric `π* 𝒪_{ℙ⁴}(1)`, evaluated on the open dense
full-Haar-measure affine chart `x₁ = 1`:
`∫_{ℚ_p²} max(1, |t₂|_p², |t₃|_p, |t₃² - d t₂⁴|_p)⁻¹ dt₂ dt₃`
`= 1 + 2 / p + 1 / p² + ((p - 1) / p) ∑'_{k ≥ 0} N_d(p^{k + 1}) / p^{⌈(k + 1) / 2⌉}`.
For every odd prime `p` with `p ∤ 2 d`, `N_d(p^m) = 1 + χ_{D_K}(p)` for all `m ≥ 1`, recovering
`1 + (4 + 2 χ_{D_K}(p)) / p + 1 / p²` (while retaining exact prime-power contributions at primes
dividing `squarePart d`, such as `d = 18, p = 3` where `ω₃ = 8 / 3`, and `5 / 2` at `d = -1, p = 2`;
cf. de la Bretèche and Browning, `arXiv:math/0502510`, Lemma 1 and eq. (5.3)). -/
def omegaAdic (d : ℤ) (p : ℕ) : ℝ :=
  1 + 2 / (p : ℝ) + 1 / ((p : ℝ) ^ 2) +
    (((p : ℝ) - 1) / (p : ℝ)) *
      ∑' k : ℕ, (quadRootCount d (p ^ (k + 1)) : ℝ) / ((p : ℝ) ^ ((k + 2) / 2))

/-- Local Artin-normalized Tamagawa Euler factor at prime `p` for
`L(s, Pic(S̃_{d,ℚ̄})) = ζ(s)⁴ L(s, χ_{D_K})²`:
`E_p(S_d) = (1 - p⁻¹)⁴ (1 - χ_{D_K}(p) p⁻¹)² ω_p(S̃_d)`. -/
def localEulerFactor (d : ℤ) (p : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) ^ 4 * (1 - (quadChar d p : ℝ) * (p : ℝ)⁻¹) ^ 2 * omegaAdic d p

/-- Global non-archimedean Tamagawa Euler product
`∏_p (1 - p⁻¹)⁴ (1 - χ_{D_K}(p) p⁻¹)² ω_p(S̃_d) = lim_{N → ∞} ∏_{p ≤ N, p prime} E_p(S_d)`. -/
def eulerProductAdic (d : ℤ) : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, localEulerFactor d p

/-- Peyre's leading constant for the non-split `D₄` quartic del Pezzo surface `S_d ⊂ ℙ⁴_ℚ`:
`c_{\mathrm{Peyre}}(S_d) = (1 / 288) · ω_∞(S̃_d) · L(1, χ_{D_K})² · ∏_p (1 - p⁻¹)⁴ (1 - χ_{D_K}(p) p⁻¹)² ω_p(S̃_d)`. -/
def peyreConstant (d : ℤ) : ℝ :=
  alphaPeyre * omegaInfty d * (dirichletLOne d) ^ 2 * eulerProductAdic d

end QuarticDelPezzoD4Manin

end
