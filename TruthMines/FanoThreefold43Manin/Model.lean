module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Mori–Mukai Smooth Fano Threefold No. 4-3, Anticanonical Embedding, and Peyre's Constant

Let `Y = ℙ¹_ℚ × ℙ¹_ℚ × ℙ¹_ℚ` with trihomogeneous coordinates
`([x₀ : x₁], [y₀ : y₁], [z₀ : z₁])`, and let `C ⊂ Y` be the smooth rational curve of tridegree
`(1, 1, 2)` parameterized by `[s : t] ↦ ([s : t], [s : t], [s² : t²])`. Globally on `Y`, `C` is
cut out scheme-theoretically as the smooth codimension-`2` complete intersection

`F₁(x, y) := x₀ y₁ - x₁ y₀ = 0` (tridegree `(1, 1, 0)`),
`F₂(x, y, z) := x₀ y₀ z₁ - x₁ y₁ z₀ = 0` (tridegree `(1, 1, 1)`).

Blowing up `Y` along `C` produces Mori–Mukai smooth Fano threefold **No. 4-3**:

`X = Bl_C(ℙ¹_ℚ × ℙ¹_ℚ × ℙ¹_ℚ)`,

with invariants `(-K_X)³ = 30`, `ρ(X) = ρ(X_ℚ̄) = 4`, `h^{1,2}(X) = 0`, and connected automorphism
group `Aut⁰(X_ℚ̄) ≅ 𝔾_m` of dimension `1 < 3` (complexity `2`: non-toric, non-spherical, and not an
equivariant compactification of any `3`-dimensional algebraic group).

## Global Koszul Blow-Up Presentation and Very Ample Anticanonical Embedding `Ψ : X ↪ ℙ¹⁹_ℚ`

Because `(F₁, F₂)` is a global regular sequence of tridegrees `(1, 1, 0)` and `(1, 1, 1)` cutting
out `C`, the blow-up `X = Proj(⨁_{n ≥ 0} ℐ_C^n)` embeds as the smooth divisor

`u₀ (x₀ y₀ z₁ - x₁ y₁ z₀) = u₁ (x₀ y₁ - x₁ y₀)`

inside the `ℙ¹`-bundle `ℙ_Y(𝒪_Y(-1, -1, 0) ⊕ 𝒪_Y(-1, -1, -1))`, represented globally by nonzero
pairs `(x, y, z, u) ∈ (ℚ² \ {0})⁴` modulo `(λ_x, λ_y, λ_z, μ) ∈ (ℚˣ)⁴` acting via
`(x, y, z, (u₀, u₁)) ↦ (λ_x x, λ_y y, λ_z z, (μ λ_x λ_y u₀, μ λ_x λ_y λ_z u₁))`:
* Off `C` (`(F₁, F₂) ≠ (0, 0)`), `[u₀ : u₁] = [F₁ : F₂]` is uniquely determined;
* Above `P ∈ C` (`F₁ = F₂ = 0`), `[u₀ : u₁] ∈ ℙ¹` sweeps out the full exceptional fiber of
  `E_C = ℙ(N_{C/Y}∨)`.

The `20` global sections of `-K_X = π* 𝒪_Y(2, 2, 2) - E_C` (`dim H⁰(X, -K_X) = 18`, spanned with
two Koszul syzygies `u₀ (F₂ z_a) = u₁ (F₁ z_a)`) given by
`{u₀ x_i y_j z_a z_b}_{i, j ∈ {0, 1}, 0 ≤ a ≤ b ≤ 1}` (`12` sections) together with
`{u₁ x_i y_j z_a}_{i, j, a ∈ {0, 1}}` (`8` sections) all transform with uniform weight
`μ λ_x² λ_y² λ_z²`, vanish nowhere on `X`, and define an injective closed projective embedding
`Ψ : X(ℚ) ↪ ℙ¹⁹(ℚ)` (`anticanonicalEmbedding_injective`) inducing the projective `ℓ_∞` Weil
anticanonical height `anticanonicalHeight`.

## Higher-`a` Line Locus `Z_a(X)` and Thin Geometric Exceptional Set `Z_LST(X)`

Let `D₁₂, D₁₃, D₂₃ ⊂ X` denote the strict transforms of `{x₀ y₁ - x₁ y₀ = 0}` (`~ H₁ + H₂ - E_C`),
`{z₁ x₀² - z₀ x₁² = 0}` (`~ 2 H₁ + H₃ - E_C`), and `{z₁ y₀² - z₀ y₁² = 0}` (`~ 2 H₂ + H₃ - E_C`).
Every curve `L ⊂ X_ℚ̄` not contained in `E_C ∪ D₁₂ ∪ D₁₃ ∪ D₂₃` has `d_i = H_i · L ≥ 0`
(`d₁ + d₂ + d₃ ≥ 1`) and `m = E_C · L ≤ d₁ + d₂`, hence `-K_X · L = 2(d₁ + d₂ + d₃) - m ≥ d₁ + d₂ + 2 d₃`;
equality `-K_X · L = 1` forces `d₃ = 0, d₁ + d₂ = 1, m = 1`, which forces `π(L)` to meet `C` along a
fiber with `z₁ y₀² - z₀ y₁² = 0` or `z₁ x₀² - z₀ x₁² = 0`, contradicting `L ⊄ D₁₃ ∪ D₂₃`. Thus
`Z_a(X) = E_C ∪ D₁₂ ∪ D₁₃ ∪ D₂₃` (`InHigherALocus`) contains every `-K_X`-line on `X_ℚ̄`.

By Runxuan Gao (*The geometric exceptional set for Fano threefolds*, `arXiv:2610.23024v1`, Table 1
and Theorem 6.4), the degree-`6` del Pezzo fibration `π₃ : X → ℙ¹_ℚ` acquires split toric fibers
`ρ(S_z) = 4` along the degree-`2` genus-`0` cover `[s : t] ↦ [s² : t²]`, so the thin
Lehmann–Sengupta–Tanimoto geometric exceptional set of `X` is
`Z_LST(X) = Z_a(X) ∪ { P ∈ X(ℚ) : IsSquare (z₀ z₁) }` (`InThinLST`).
-/

open Finset Filter MeasureTheory
open scoped Topology Classical

@[expose] public noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ### Global Koszul Blow-Up Coordinates and `(𝔾_m)⁴`-Orbit Quotient `Fano43Point` -/

/-- First defining polynomial `F₁(x, y) = x₀ y₁ - x₁ y₀` of `C ⊂ (ℙ¹)³` (tridegree `(1, 1, 0)`). -/
def F1Rat (x y : ℚ × ℚ) : ℚ :=
  x.1 * y.2 - x.2 * y.1

/-- Second defining polynomial `F₂(x, y, z) = x₀ y₀ z₁ - x₁ y₁ z₀` of `C ⊂ (ℙ¹)³`
(tridegree `(1, 1, 1)`). -/
def F2Rat (x y z : ℚ × ℚ) : ℚ :=
  x.1 * y.1 * z.2 - x.2 * y.2 * z.1

/-- Nonzero rational `4`-pairs `(x, y, z, u) ∈ (ℚ² \ {0})⁴` satisfying the global Koszul blow-up
equation `u₀ F₂(x, y, z) = u₁ F₁(x, y)` of `X = Bl_C((ℙ¹)³)`. -/
structure Fano43Coord where
  x : ℚ × ℚ
  y : ℚ × ℚ
  z : ℚ × ℚ
  u : ℚ × ℚ
  hx : x ≠ (0, 0)
  hy : y ≠ (0, 0)
  hz : z ≠ (0, 0)
  hu : u ≠ (0, 0)
  koszul : u.1 * F2Rat x y z = u.2 * F1Rat x y

/-- Exact `(𝔾_m(ℚ))⁴`-scaling equivalence on `Fano43Coord`:
`(x, y, z, (u₀, u₁)) ~ (λ_x x, λ_y y, λ_z z, (μ λ_x λ_y u₀, μ λ_x λ_y λ_z u₁))`. -/
def Fano43Rel (a b : Fano43Coord) : Prop :=
  ∃ lx ly lz mu : ℚˣ,
    b.x = ((lx : ℚ) * a.x.1, (lx : ℚ) * a.x.2) ∧
    b.y = ((ly : ℚ) * a.y.1, (ly : ℚ) * a.y.2) ∧
    b.z = ((lz : ℚ) * a.z.1, (lz : ℚ) * a.z.2) ∧
    b.u = ((mu : ℚ) * (lx : ℚ) * (ly : ℚ) * a.u.1,
           (mu : ℚ) * (lx : ℚ) * (ly : ℚ) * (lz : ℚ) * a.u.2)

lemma fano43Rel_refl (a : Fano43Coord) : Fano43Rel a a := by
  refine ⟨1, 1, 1, 1, ?_, ?_, ?_, ?_⟩ <;> [rcases a.x; rcases a.y; rcases a.z; rcases a.u] <;> simp

lemma fano43Rel_symm {a b : Fano43Coord} (h : Fano43Rel a b) : Fano43Rel b a := by
  rcases h with ⟨lx, ly, lz, mu, hx, hy, hz, hu⟩
  have hlx : (lx : ℚ) ≠ 0 := Units.ne_zero lx
  have hly : (ly : ℚ) ≠ 0 := Units.ne_zero ly
  have hlz : (lz : ℚ) ≠ 0 := Units.ne_zero lz
  have hmu : (mu : ℚ) ≠ 0 := Units.ne_zero mu
  refine ⟨lx⁻¹, ly⁻¹, lz⁻¹, mu⁻¹, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [hx, Units.val_inv_eq_inv_val, hlx]
  · ext <;> simp [hy, Units.val_inv_eq_inv_val, hly]
  · ext <;> simp [hz, Units.val_inv_eq_inv_val, hlz]
  · ext
    · dsimp
      rw [congrArg Prod.fst hu]
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hlx, hly, hmu]
    · dsimp
      rw [congrArg Prod.snd hu]
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hlx, hly, hlz, hmu]

lemma fano43Rel_trans {a b c : Fano43Coord}
    (hab : Fano43Rel a b) (hbc : Fano43Rel b c) : Fano43Rel a c := by
  rcases hab with ⟨lx₁, ly₁, lz₁, mu₁, hx₁, hy₁, hz₁, hu₁⟩
  rcases hbc with ⟨lx₂, ly₂, lz₂, mu₂, hx₂, hy₂, hz₂, hu₂⟩
  refine ⟨lx₂ * lx₁, ly₂ * ly₁, lz₂ * lz₁, mu₂ * mu₁, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [hx₂, hx₁, Units.val_mul, mul_assoc]
  · ext <;> simp [hy₂, hy₁, Units.val_mul, mul_assoc]
  · ext <;> simp [hz₂, hz₁, Units.val_mul, mul_assoc]
  · ext <;> simp [hu₂, hu₁, Units.val_mul] <;> ring

/-- Setoid of `(𝔾_m(ℚ))⁴`-orbits on `Fano43Coord`. -/
def fano43Setoid : Setoid Fano43Coord where
  r := Fano43Rel
  iseqv := ⟨fano43Rel_refl, fano43Rel_symm, fano43Rel_trans⟩

/-- Rational points `X(ℚ)` of smooth Mori–Mukai Fano threefold **No. 4-3**
`X = Bl_C(ℙ¹_ℚ × ℙ¹_ℚ × ℙ¹_ℚ)`. -/
abbrev Fano43Point : Type :=
  Quotient fano43Setoid

/-! ### Projective `19`-Space `ℙ¹⁹(ℚ)` and the `20`-Section Anticanonical Embedding `Ψ` -/

/-- Nonzero rational `20`-tuples `v ∈ ℚ²⁰ \ {0}` representing `ℙ¹⁹(ℚ)`. -/
abbrev P19Coord : Type :=
  { v : Fin 20 → ℚ // v ≠ 0 }

/-- Projective `ℚˣ`-scaling equivalence on `ℚ²⁰ \ {0}`. -/
def P19Rel (v w : P19Coord) : Prop :=
  ∃ c : ℚˣ, ∀ i : Fin 20, w.1 i = (c : ℚ) * v.1 i

lemma p19Rel_refl (v : P19Coord) : P19Rel v v :=
  ⟨1, fun _ => by simp⟩

lemma p19Rel_symm {v w : P19Coord} (h : P19Rel v w) : P19Rel w v := by
  rcases h with ⟨c, hc⟩
  have hne : (c : ℚ) ≠ 0 := Units.ne_zero c
  refine ⟨c⁻¹, fun i => ?_⟩
  rw [hc i, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ hne]

lemma p19Rel_trans {u v w : P19Coord} (huv : P19Rel u v) (hvw : P19Rel v w) :
    P19Rel u w := by
  rcases huv with ⟨c₁, h₁⟩
  rcases hvw with ⟨c₂, h₂⟩
  refine ⟨c₂ * c₁, fun i => ?_⟩
  rw [h₂ i, h₁ i, Units.val_mul, mul_assoc]

/-- Setoid of projective `ℚˣ`-orbits on `ℚ²⁰ \ {0}`. -/
def p19Setoid : Setoid P19Coord where
  r := P19Rel
  iseqv := ⟨p19Rel_refl, p19Rel_symm, p19Rel_trans⟩

/-- Projective `19`-space `ℙ¹⁹(ℚ) = (ℚ²⁰ \ {0}) / ℚˣ`. -/
abbrev P19 : Type :=
  Quotient p19Setoid

/-- The `20` global integral sections of `|-K_X| = |π* 𝒪(2, 2, 2) - E_C|` on `Fano43Coord`:
indices `0..11` evaluate `u₀ x_i y_j z_a z_b` (`i, j ∈ {0, 1}`, `0 ≤ a ≤ b ≤ 1`) and indices
`12..19` evaluate `u₁ x_i y_j z_a` (`i, j, a ∈ {0, 1}`). -/
def anticanonicalSection20 (a : Fano43Coord) (i : Fin 20) : ℚ :=
  match i.val with
  | 0  => a.u.1 * a.x.1 * a.y.1 * a.z.1 ^ 2
  | 1  => a.u.1 * a.x.1 * a.y.1 * a.z.1 * a.z.2
  | 2  => a.u.1 * a.x.1 * a.y.1 * a.z.2 ^ 2
  | 3  => a.u.1 * a.x.1 * a.y.2 * a.z.1 ^ 2
  | 4  => a.u.1 * a.x.1 * a.y.2 * a.z.1 * a.z.2
  | 5  => a.u.1 * a.x.1 * a.y.2 * a.z.2 ^ 2
  | 6  => a.u.1 * a.x.2 * a.y.1 * a.z.1 ^ 2
  | 7  => a.u.1 * a.x.2 * a.y.1 * a.z.1 * a.z.2
  | 8  => a.u.1 * a.x.2 * a.y.1 * a.z.2 ^ 2
  | 9  => a.u.1 * a.x.2 * a.y.2 * a.z.1 ^ 2
  | 10 => a.u.1 * a.x.2 * a.y.2 * a.z.1 * a.z.2
  | 11 => a.u.1 * a.x.2 * a.y.2 * a.z.2 ^ 2
  | 12 => a.u.2 * a.x.1 * a.y.1 * a.z.1
  | 13 => a.u.2 * a.x.1 * a.y.1 * a.z.2
  | 14 => a.u.2 * a.x.1 * a.y.2 * a.z.1
  | 15 => a.u.2 * a.x.1 * a.y.2 * a.z.2
  | 16 => a.u.2 * a.x.2 * a.y.1 * a.z.1
  | 17 => a.u.2 * a.x.2 * a.y.1 * a.z.2
  | 18 => a.u.2 * a.x.2 * a.y.2 * a.z.1
  | _  => a.u.2 * a.x.2 * a.y.2 * a.z.2

private lemma pair_ne_zero_cases {p : ℚ × ℚ} (hp : p ≠ (0, 0)) : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (Prod.ext h.1 h.2)

/-- `anticanonicalSection20 a` vanishes nowhere on `Fano43Coord`. -/
theorem anticanonicalSection20_ne_zero (a : Fano43Coord) : anticanonicalSection20 a ≠ 0 := by
  intro h0
  have hv : ∀ i : Fin 20, anticanonicalSection20 a i = 0 := fun i => congrFun h0 i
  rcases pair_ne_zero_cases a.hu with hu1 | hu2
  · rcases pair_ne_zero_cases a.hx with hx1 | hx2 <;>
    rcases pair_ne_zero_cases a.hy with hy1 | hy2 <;>
    rcases pair_ne_zero_cases a.hz with hz1 | hz2
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu1 hx1) hy1) (pow_ne_zero 2 hz1) (hv 0)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu1 hx1) hy1) (pow_ne_zero 2 hz2) (hv 2)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu1 hx1) hy2) (pow_ne_zero 2 hz1) (hv 3)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu1 hx1) hy2) (pow_ne_zero 2 hz2) (hv 5)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu1 hx2) hy1) (pow_ne_zero 2 hz1) (hv 6)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu1 hx2) hy1) (pow_ne_zero 2 hz2) (hv 8)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu1 hx2) hy2) (pow_ne_zero 2 hz1) (hv 9)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu1 hx2) hy2) (pow_ne_zero 2 hz2) (hv 11)
  · rcases pair_ne_zero_cases a.hx with hx1 | hx2 <;>
    rcases pair_ne_zero_cases a.hy with hy1 | hy2 <;>
    rcases pair_ne_zero_cases a.hz with hz1 | hz2
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu2 hx1) hy1) hz1 (hv 12)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu2 hx1) hy1) hz2 (hv 13)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu2 hx1) hy2) hz1 (hv 14)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu2 hx1) hy2) hz2 (hv 15)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu2 hx2) hy1) hz1 (hv 16)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu2 hx2) hy1) hz2 (hv 17)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu2 hx2) hy2) hz1 (hv 18)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu2 hx2) hy2) hz2 (hv 19)

/-- Under `(λ_x, λ_y, λ_z, μ) ∈ (ℚˣ)⁴`, all `20` anticanonical sections scale uniformly by
`c = μ λ_x² λ_y² λ_z² ∈ ℚˣ`. -/
lemma anticanonicalSection20_scale {a b : Fano43Coord}
    {lx ly lz mu : ℚˣ}
    (hx : b.x = ((lx : ℚ) * a.x.1, (lx : ℚ) * a.x.2))
    (hy : b.y = ((ly : ℚ) * a.y.1, (ly : ℚ) * a.y.2))
    (hz : b.z = ((lz : ℚ) * a.z.1, (lz : ℚ) * a.z.2))
    (hu : b.u = ((mu : ℚ) * (lx : ℚ) * (ly : ℚ) * a.u.1,
                 (mu : ℚ) * (lx : ℚ) * (ly : ℚ) * (lz : ℚ) * a.u.2)) :
    ∀ i : Fin 20,
      anticanonicalSection20 b i =
        (((mu * lx ^ 2 * ly ^ 2 * lz ^ 2 : ℚˣ) : ℚ)) * anticanonicalSection20 a i := by
  intro i
  fin_cases i <;>
    simp only [anticanonicalSection20, hx, hy, hz, hu, Units.val_mul, Units.val_pow_eq_pow_val] <;>
    ring

/-- Coordinate-level anticanonical embedding `Fano43Coord → P19Coord`. -/
def anticanonicalCoord (a : Fano43Coord) : P19Coord :=
  ⟨anticanonicalSection20 a, anticanonicalSection20_ne_zero a⟩

/-- Global anticanonical morphism `Ψ : X(ℚ) → ℙ¹⁹(ℚ)`. -/
def anticanonicalEmbedding : Fano43Point → P19 :=
  Quotient.lift (fun a => Quotient.mk p19Setoid (anticanonicalCoord a)) fun a b h => by
    rcases h with ⟨lx, ly, lz, mu, hx, hy, hz, hu⟩
    exact Quotient.sound ⟨mu * lx ^ 2 * ly ^ 2 * lz ^ 2, anticanonicalSection20_scale hx hy hz hu⟩

private lemma exists_unit_pair_of_cross {p q : ℚ × ℚ} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0))
    (hcross : p.1 * q.2 = p.2 * q.1) :
    ∃ l : ℚˣ, q = ((l : ℚ) * p.1, (l : ℚ) * p.2) := by
  rcases pair_ne_zero_cases hp with hp1 | hp2
  · have hq1 : q.1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hcross
      exact hq (Prod.ext h0 ((mul_eq_zero.mp hcross).resolve_left hp1))
    set lval : ℚ := q.1 / p.1
    have hl_ne : lval ≠ 0 := div_ne_zero hq1 hp1
    refine ⟨Units.mk0 lval hl_ne, Prod.ext ?_ ?_⟩
    · dsimp [lval]; exact (div_mul_cancel₀ q.1 hp1).symm
    · dsimp [lval]
      rw [div_mul_eq_mul_div, mul_comm q.1 p.2, ← hcross, mul_div_cancel_left₀ q.2 hp1]
  · have hq2 : q.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hcross
      exact hq (Prod.ext ((mul_eq_zero.mp hcross.symm).resolve_left hp2) h0)
    set lval : ℚ := q.2 / p.2
    have hl_ne : lval ≠ 0 := div_ne_zero hq2 hp2
    refine ⟨Units.mk0 lval hl_ne, Prod.ext ?_ ?_⟩
    · dsimp [lval]
      rw [div_mul_eq_mul_div, mul_comm q.2 p.1, hcross, mul_div_cancel_left₀ q.1 hp2]
    · dsimp [lval]; exact (div_mul_cancel₀ q.2 hp2).symm

private lemma cross_of_scaled_pair {A B x1 x2 y1 y2 : ℚ} (hA : A ≠ 0) (hB : B ≠ 0)
    (e0 : B * y1 = A * x1) (e1 : B * y2 = A * x2) :
    x1 * y2 = x2 * y1 := by
  have hfac : (A * B) * (x1 * y2 - x2 * y1) = 0 := by
    linear_combination (A * x1) * e1 - (A * x2) * e0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hA hB))

/-- **Faithfulness of the `20`-Section Anticanonical Embedding**:
`Ψ : X(ℚ) ↪ ℙ¹⁹(ℚ)` is globally injective across both `X \ E_C` and the exceptional divisor `E_C`. -/
theorem anticanonicalEmbedding_injective : Function.Injective anticanonicalEmbedding := by
  intro P Q hPQ
  refine Quotient.inductionOn₂ P Q (fun a b hab => ?_) hPQ
  have hrel : P19Rel (anticanonicalCoord a) (anticanonicalCoord b) := Quotient.exact hab
  rcases hrel with ⟨c, hc⟩
  have hc_ne : (c : ℚ) ≠ 0 := Units.ne_zero c
  have hsec0 : ∀ (i j : Bool),
      (b.u.1 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) * b.z.1 ^ 2 =
        (c : ℚ) * (a.u.1 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) * a.z.1 ^ 2)) ∧
      (b.u.1 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) * b.z.1 * b.z.2 =
        (c : ℚ) * (a.u.1 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) * a.z.1 * a.z.2)) ∧
      (b.u.1 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) * b.z.2 ^ 2 =
        (c : ℚ) * (a.u.1 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) * a.z.2 ^ 2)) := by
    intro i j
    cases i <;> cases j
    · exact ⟨hc 0, hc 1, hc 2⟩
    · exact ⟨hc 3, hc 4, hc 5⟩
    · exact ⟨hc 6, hc 7, hc 8⟩
    · exact ⟨hc 9, hc 10, hc 11⟩
  have hsec1 : ∀ (i j k : Bool),
      b.u.2 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) * (if k then b.z.2 else b.z.1) =
        (c : ℚ) * (a.u.2 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) * (if k then a.z.2 else a.z.1)) := by
    intro i j k
    cases i <;> cases j <;> cases k
    · exact hc 12
    · exact hc 13
    · exact hc 14
    · exact hc 15
    · exact hc 16
    · exact hc 17
    · exact hc 18
    · exact hc 19
  apply Quotient.sound
  have hu1_iff : a.u.1 = 0 ↔ b.u.1 = 0 := by
    constructor
    · intro ha0
      by_contra hb0
      obtain ⟨i₀, hi₀⟩ : ∃ i : Bool, (if i then b.x.2 else b.x.1) ≠ 0 := by
        rcases pair_ne_zero_cases b.hx with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j : Bool, (if j then b.y.2 else b.y.1) ≠ 0 := by
        rcases pair_ne_zero_cases b.hy with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
      rcases pair_ne_zero_cases b.hz with hbz | hbz
      · have h := (hsec0 i₀ j₀).1
        rw [ha0, zero_mul, zero_mul, zero_mul, mul_zero] at h
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hi₀) hj₀) (pow_ne_zero 2 hbz) h
      · have h := (hsec0 i₀ j₀).2.2
        rw [ha0, zero_mul, zero_mul, zero_mul, mul_zero] at h
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hi₀) hj₀) (pow_ne_zero 2 hbz) h
    · intro hb0
      by_contra ha0
      obtain ⟨i₀, hi₀⟩ : ∃ i : Bool, (if i then a.x.2 else a.x.1) ≠ 0 := by
        rcases pair_ne_zero_cases a.hx with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j : Bool, (if j then a.y.2 else a.y.1) ≠ 0 := by
        rcases pair_ne_zero_cases a.hy with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
      rcases pair_ne_zero_cases a.hz with haz | haz
      · have h := (hsec0 i₀ j₀).1
        rw [hb0, zero_mul, zero_mul, zero_mul] at h
        exact mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hi₀) hj₀) (pow_ne_zero 2 haz)) h.symm
      · have h := (hsec0 i₀ j₀).2.2
        rw [hb0, zero_mul, zero_mul, zero_mul] at h
        exact mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hi₀) hj₀) (pow_ne_zero 2 haz)) h.symm
  by_cases hau1 : a.u.1 = 0
  · -- Case u₀ = 0: then u₁ ≠ 0 on both sides, recover x, y, z from indices 12..19
    have hbu1 : b.u.1 = 0 := hu1_iff.mp hau1
    have hau2 : a.u.2 ≠ 0 := fun h => a.hu (Prod.ext hau1 h)
    have hbu2 : b.u.2 ≠ 0 := fun h => b.hu (Prod.ext hbu1 h)
    obtain ⟨j₀, hj₀⟩ : ∃ j : Bool, (if j then a.y.2 else a.y.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hy with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨k₀, hk₀⟩ : ∃ k : Bool, (if k then a.z.2 else a.z.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hz with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i : Bool, (if i then a.x.2 else a.x.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hx with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    have hby_ne : (if j₀ then b.y.2 else b.y.1) ≠ 0 ∧ (if k₀ then b.z.2 else b.z.1) ≠ 0 ∧
        (if i₀ then b.x.2 else b.x.1) ≠ 0 := by
      have hne_r : (c : ℚ) * (a.u.2 * (if i₀ then a.x.2 else a.x.1) *
          (if j₀ then a.y.2 else a.y.1) * (if k₀ then a.z.2 else a.z.1)) ≠ 0 :=
        mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hau2 hi₀) hj₀) hk₀)
      rw [← hsec1 i₀ j₀ k₀] at hne_r
      refine ⟨fun h => hne_r (by rw [h]; ring), fun h => hne_r (by rw [h]; ring),
        fun h => hne_r (by rw [h]; ring)⟩
    have hcross_x : a.x.1 * b.x.2 = a.x.2 * b.x.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.2 * (if j₀ then a.y.2 else a.y.1) * (if k₀ then a.z.2 else a.z.1))
        (B := b.u.2 * (if j₀ then b.y.2 else b.y.1) * (if k₀ then b.z.2 else b.z.1))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau2) hj₀) hk₀)
        (mul_ne_zero (mul_ne_zero hbu2 hby_ne.1) hby_ne.2.1) ?_ ?_
      · have h := hsec1 false j₀ k₀; dsimp at h; linear_combination h
      · have h := hsec1 true j₀ k₀; dsimp at h; linear_combination h
    have hcross_y : a.y.1 * b.y.2 = a.y.2 * b.y.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.2 * (if i₀ then a.x.2 else a.x.1) * (if k₀ then a.z.2 else a.z.1))
        (B := b.u.2 * (if i₀ then b.x.2 else b.x.1) * (if k₀ then b.z.2 else b.z.1))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau2) hi₀) hk₀)
        (mul_ne_zero (mul_ne_zero hbu2 hby_ne.2.2) hby_ne.2.1) ?_ ?_
      · have h := hsec1 i₀ false k₀; dsimp at h; linear_combination h
      · have h := hsec1 i₀ true k₀; dsimp at h; linear_combination h
    have hcross_z : a.z.1 * b.z.2 = a.z.2 * b.z.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.2 * (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1))
        (B := b.u.2 * (if i₀ then b.x.2 else b.x.1) * (if j₀ then b.y.2 else b.y.1))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau2) hi₀) hj₀)
        (mul_ne_zero (mul_ne_zero hbu2 hby_ne.2.2) hby_ne.1) ?_ ?_
      · have h := hsec1 i₀ j₀ false; dsimp at h; linear_combination h
      · have h := hsec1 i₀ j₀ true; dsimp at h; linear_combination h
    obtain ⟨lx, hlx⟩ := exists_unit_pair_of_cross a.hx b.hx hcross_x
    obtain ⟨ly, hly⟩ := exists_unit_pair_of_cross a.hy b.hy hcross_y
    obtain ⟨lz, hlz⟩ := exists_unit_pair_of_cross a.hz b.hz hcross_z
    set mu : ℚˣ := c * (lx ^ 2 * ly ^ 2 * lz ^ 2)⁻¹
    refine ⟨lx, ly, lz, mu, hlx, hly, hlz, Prod.ext ?_ ?_⟩
    · simp [hau1, hbu1]
    · have e_ref := hsec1 i₀ j₀ k₀
      have hbx_eq : (if i₀ then b.x.2 else b.x.1) = (lx : ℚ) * (if i₀ then a.x.2 else a.x.1) := by
        cases i₀ <;> simp [hlx]
      have hby_eq : (if j₀ then b.y.2 else b.y.1) = (ly : ℚ) * (if j₀ then a.y.2 else a.y.1) := by
        cases j₀ <;> simp [hly]
      have hbz_eq : (if k₀ then b.z.2 else b.z.1) = (lz : ℚ) * (if k₀ then a.z.2 else a.z.1) := by
        cases k₀ <;> simp [hlz]
      rw [hbx_eq, hby_eq, hbz_eq] at e_ref
      have hprod_ne : (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) *
          (if k₀ then a.z.2 else a.z.1) ≠ 0 := mul_ne_zero (mul_ne_zero hi₀ hj₀) hk₀
      have hlx_ne : (lx : ℚ) ≠ 0 := Units.ne_zero lx
      have hly_ne : (ly : ℚ) ≠ 0 := Units.ne_zero ly
      have hlz_ne : (lz : ℚ) ≠ 0 := Units.ne_zero lz
      have hbu2_eq : b.u.2 * ((lx : ℚ) * (ly : ℚ) * (lz : ℚ)) = (c : ℚ) * a.u.2 := by
        apply mul_right_cancel₀ hprod_ne
        linear_combination e_ref
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hlx_ne hly_ne) hlz_ne)
      dsimp [mu]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp [hlx_ne, hly_ne, hlz_ne]
      linear_combination hbu2_eq
  · -- Case u₀ ≠ 0: recover x, y, z from indices 0..11 and u₁ from indices 12..19
    have hbu1 : b.u.1 ≠ 0 := fun h => hau1 (hu1_iff.mpr h)
    obtain ⟨i₀, hi₀⟩ : ∃ i : Bool, (if i then a.x.2 else a.x.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hx with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j : Bool, (if j then a.y.2 else a.y.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hy with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨k₀, hk₀⟩ : ∃ k : Bool, (if k then a.z.2 else a.z.1) ≠ 0 := by
      rcases pair_ne_zero_cases a.hz with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    have hbz_sq_ne : (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2) ≠ 0 := by
      cases k₀ <;> exact pow_ne_zero 2 hk₀
    have hsec_zsq : ∀ (i j k : Bool),
        b.u.1 * (if i then b.x.2 else b.x.1) * (if j then b.y.2 else b.y.1) *
          (if k then b.z.2 ^ 2 else b.z.1 ^ 2) =
        (c : ℚ) * (a.u.1 * (if i then a.x.2 else a.x.1) * (if j then a.y.2 else a.y.1) *
          (if k then a.z.2 ^ 2 else a.z.1 ^ 2)) := by
      intro i j k
      cases k
      · exact (hsec0 i j).1
      · exact (hsec0 i j).2.2
    have hb_ne : (if i₀ then b.x.2 else b.x.1) ≠ 0 ∧ (if j₀ then b.y.2 else b.y.1) ≠ 0 ∧
        (if k₀ then b.z.2 ^ 2 else b.z.1 ^ 2) ≠ 0 := by
      have hne_r : (c : ℚ) * (a.u.1 * (if i₀ then a.x.2 else a.x.1) *
          (if j₀ then a.y.2 else a.y.1) * (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2)) ≠ 0 :=
        mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hau1 hi₀) hj₀) hbz_sq_ne)
      rw [← hsec_zsq i₀ j₀ k₀] at hne_r
      refine ⟨fun h => hne_r (by rw [h]; ring), fun h => hne_r (by rw [h]; ring),
        fun h => hne_r (by rw [h]; ring)⟩
    have hcross_x : a.x.1 * b.x.2 = a.x.2 * b.x.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.1 * (if j₀ then a.y.2 else a.y.1) * (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2))
        (B := b.u.1 * (if j₀ then b.y.2 else b.y.1) * (if k₀ then b.z.2 ^ 2 else b.z.1 ^ 2))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau1) hj₀) hbz_sq_ne)
        (mul_ne_zero (mul_ne_zero hbu1 hb_ne.2.1) hb_ne.2.2) ?_ ?_
      · have h := hsec_zsq false j₀ k₀; dsimp at h; linear_combination h
      · have h := hsec_zsq true j₀ k₀; dsimp at h; linear_combination h
    have hcross_y : a.y.1 * b.y.2 = a.y.2 * b.y.1 := by
      refine cross_of_scaled_pair
        (A := (c : ℚ) * a.u.1 * (if i₀ then a.x.2 else a.x.1) * (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2))
        (B := b.u.1 * (if i₀ then b.x.2 else b.x.1) * (if k₀ then b.z.2 ^ 2 else b.z.1 ^ 2))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau1) hi₀) hbz_sq_ne)
        (mul_ne_zero (mul_ne_zero hbu1 hb_ne.1) hb_ne.2.2) ?_ ?_
      · have h := hsec_zsq i₀ false k₀; dsimp at h; linear_combination h
      · have h := hsec_zsq i₀ true k₀; dsimp at h; linear_combination h
    have hcross_z : a.z.1 * b.z.2 = a.z.2 * b.z.1 := by
      cases k₀
      · have hbz1 : b.z.1 ≠ 0 := fun h => hb_ne.2.2 (by simp [h])
        refine cross_of_scaled_pair
          (A := (c : ℚ) * a.u.1 * (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) * a.z.1)
          (B := b.u.1 * (if i₀ then b.x.2 else b.x.1) * (if j₀ then b.y.2 else b.y.1) * b.z.1)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau1) hi₀) hj₀) (by simpa using hk₀))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hbu1 hb_ne.1) hb_ne.2.1) hbz1) ?_ ?_
        · linear_combination (hsec0 i₀ j₀).1
        · linear_combination (hsec0 i₀ j₀).2.1
      · have hbz2 : b.z.2 ≠ 0 := fun h => hb_ne.2.2 (by simp [h])
        refine cross_of_scaled_pair
          (A := (c : ℚ) * a.u.1 * (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) * a.z.2)
          (B := b.u.1 * (if i₀ then b.x.2 else b.x.1) * (if j₀ then b.y.2 else b.y.1) * b.z.2)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hau1) hi₀) hj₀) (by simpa using hk₀))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hbu1 hb_ne.1) hb_ne.2.1) hbz2) ?_ ?_
        · linear_combination (hsec0 i₀ j₀).2.1
        · linear_combination (hsec0 i₀ j₀).2.2
    obtain ⟨lx, hlx⟩ := exists_unit_pair_of_cross a.hx b.hx hcross_x
    obtain ⟨ly, hly⟩ := exists_unit_pair_of_cross a.hy b.hy hcross_y
    obtain ⟨lz, hlz⟩ := exists_unit_pair_of_cross a.hz b.hz hcross_z
    set mu : ℚˣ := c * (lx ^ 2 * ly ^ 2 * lz ^ 2)⁻¹
    have hlx_ne : (lx : ℚ) ≠ 0 := Units.ne_zero lx
    have hly_ne : (ly : ℚ) ≠ 0 := Units.ne_zero ly
    have hlz_ne : (lz : ℚ) ≠ 0 := Units.ne_zero lz
    have hbx_eq : (if i₀ then b.x.2 else b.x.1) = (lx : ℚ) * (if i₀ then a.x.2 else a.x.1) := by
      cases i₀ <;> simp [hlx]
    have hby_eq : (if j₀ then b.y.2 else b.y.1) = (ly : ℚ) * (if j₀ then a.y.2 else a.y.1) := by
      cases j₀ <;> simp [hly]
    have hbz_eq : (if k₀ then b.z.2 else b.z.1) = (lz : ℚ) * (if k₀ then a.z.2 else a.z.1) := by
      cases k₀ <;> simp [hlz]
    have hbz_sq_eq : (if k₀ then b.z.2 ^ 2 else b.z.1 ^ 2) =
        (lz : ℚ) ^ 2 * (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2) := by
      cases k₀ <;> simp [hlz] <;> ring
    refine ⟨lx, ly, lz, mu, hlx, hly, hlz, Prod.ext ?_ ?_⟩
    · have e_ref := hsec_zsq i₀ j₀ k₀
      rw [hbx_eq, hby_eq, hbz_sq_eq] at e_ref
      have hprod_ne : (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) *
          (if k₀ then a.z.2 ^ 2 else a.z.1 ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero hi₀ hj₀) hbz_sq_ne
      have hbu1_eq : b.u.1 * ((lx : ℚ) * (ly : ℚ) * (lz : ℚ) ^ 2) = (c : ℚ) * a.u.1 := by
        apply mul_right_cancel₀ hprod_ne
        linear_combination e_ref
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hlx_ne hly_ne) (pow_ne_zero 2 hlz_ne))
      dsimp [mu]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp [hlx_ne, hly_ne, hlz_ne]
      linear_combination hbu1_eq
    · have e_ref := hsec1 i₀ j₀ k₀
      rw [hbx_eq, hby_eq, hbz_eq] at e_ref
      have hprod_ne : (if i₀ then a.x.2 else a.x.1) * (if j₀ then a.y.2 else a.y.1) *
          (if k₀ then a.z.2 else a.z.1) ≠ 0 := mul_ne_zero (mul_ne_zero hi₀ hj₀) hk₀
      have hbu2_eq : b.u.2 * ((lx : ℚ) * (ly : ℚ) * (lz : ℚ)) = (c : ℚ) * a.u.2 := by
        apply mul_right_cancel₀ hprod_ne
        linear_combination e_ref
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hlx_ne hly_ne) hlz_ne)
      dsimp [mu]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp [hlx_ne, hly_ne, hlz_ne]
      linear_combination hbu2_eq

/-! ### Projective `ℓ_∞` Weil Height on `ℙ¹⁹(ℚ)` and Anticanonical Height on `X(ℚ)` -/

/-- Least common multiple of denominators of a rational `20`-tuple `v : Fin 20 → ℚ`. -/
def projClearDen20 (v : Fin 20 → ℚ) : ℕ :=
  Finset.univ.lcm fun i : Fin 20 => (v i).den

/-- Absolute value of the `i`-th cleared integer coordinate of `v : Fin 20 → ℚ`. -/
def projClearedCoord20 (v : Fin 20 → ℚ) (i : Fin 20) : ℕ :=
  ((v i).num * ((projClearDen20 v / (v i).den : ℕ) : ℤ)).natAbs

/-- Standard `ℓ_∞` projective Weil height `H_{ℙ¹⁹}([v₀ : … : v₁₉]) ∈ ℕ` on `ℚ²⁰`. -/
def projHeight20 (v : Fin 20 → ℚ) : ℕ :=
  (Finset.univ.sup (projClearedCoord20 v)) / (Finset.univ.gcd (projClearedCoord20 v))

private lemma finset_sup_mul_left20 (a : ℕ) (s : Finset (Fin 20)) (f : Fin 20 → ℕ) :
    s.sup (fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    simp only [Finset.sup_insert, ih]
    exact Nat.mul_max_mul_left a (f j) (s.sup f)

private lemma finset_gcd_mul_left20 (a : ℕ) (s : Finset (Fin 20)) (f : Fin 20 → ℕ) :
    s.gcd (fun i => a * f i) = a * s.gcd f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    simp only [Finset.gcd_insert, ih]
    exact Nat.gcd_mul_left a (f j) (s.gcd f)

private lemma finset_gcd_dvd_sup20 (s : Finset (Fin 20)) (f : Fin 20 → ℕ) :
    s.gcd f ∣ s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    simp only [Finset.gcd_insert, Finset.sup_insert]
    change Nat.gcd (f j) (s.gcd f) ∣ max (f j) (s.sup f)
    rcases max_choice (f j) (s.sup f) with hmax | hmax <;> rw [hmax]
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans ih

private lemma projClearDen20_pos (v : Fin 20 → ℚ) : 0 < projClearDen20 v := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [projClearDen20, Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨i, _, hi⟩
  exact (v i).den_nz hi

private lemma projClearDen20_mul_eq (v : Fin 20 → ℚ) (i : Fin 20) :
    (projClearDen20 v : ℚ) * v i =
      (((v i).num * ((projClearDen20 v / (v i).den : ℕ) : ℤ) : ℤ) : ℚ) := by
  set q : ℕ := projClearDen20 v / (v i).den
  have hdvd : (v i).den ∣ projClearDen20 v := Finset.dvd_lcm (Finset.mem_univ i)
  have hmul : (projClearDen20 v : ℚ) = ((v i).den : ℚ) * (q : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
  calc (projClearDen20 v : ℚ) * v i
      = ((v i).den : ℚ) * (q : ℚ) * (((v i).num : ℚ) / ((v i).den : ℚ)) := by
          rw [hmul, Rat.num_div_den (v i)]
    _ = ((v i).num : ℚ) * (q : ℚ) := by field_simp [hden_ne]
    _ = (((v i).num * (q : ℤ) : ℤ) : ℚ) := by norm_cast

/-- `projHeight20` is invariant under uniform projective scaling by `c ∈ ℚˣ`. -/
theorem projHeight20_smul (c : ℚˣ) (v : Fin 20 → ℚ) :
    projHeight20 (fun i => (c : ℚ) * v i) = projHeight20 v := by
  set v' : Fin 20 → ℚ := fun i => (c : ℚ) * v i
  set D : ℕ := projClearDen20 v
  set D' : ℕ := projClearDen20 v'
  have hD_pos : 0 < D := projClearDen20_pos v
  have hD'_pos : 0 < D' := projClearDen20_pos v'
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD'_ne : (D' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
  set r : ℚ := ((D' : ℚ) * (c : ℚ)) / (D : ℚ)
  have hr_ne : r ≠ 0 := div_ne_zero (mul_ne_zero hD'_ne (Units.ne_zero c)) hD_ne
  have hr_num_pos : 0 < r.num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr_ne)
  have hr_den_pos : 0 < r.den := r.den_pos
  have hcoord : ∀ i : Fin 20,
      r.den * projClearedCoord20 v' i = r.num.natAbs * projClearedCoord20 v i := by
    intro i
    have hq : (((r.den : ℤ) * ((v' i).num * ((D' / (v' i).den : ℕ) : ℤ)) : ℤ) : ℚ) =
        ((r.num * ((v i).num * ((D / (v i).den : ℕ) : ℤ)) : ℤ) : ℚ) := by
      have h1 : ((D' : ℚ) * v' i) = r * ((D : ℚ) * v i) := by
        dsimp [r, v']
        field_simp [hD_ne]
      rw [projClearDen20_mul_eq v' i, projClearDen20_mul_eq v i, ← Rat.num_div_den r] at h1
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
    simpa [projClearedCoord20, D, D', Int.natAbs_mul, Int.natAbs_natCast] using habs
  set M : ℕ := Finset.univ.sup (projClearedCoord20 v)
  set g : ℕ := Finset.univ.gcd (projClearedCoord20 v)
  set M' : ℕ := Finset.univ.sup (projClearedCoord20 v')
  set g' : ℕ := Finset.univ.gcd (projClearedCoord20 v')
  have hM_eq : r.den * M' = r.num.natAbs * M := by
    calc r.den * M'
        = Finset.univ.sup (fun i => r.den * projClearedCoord20 v' i) :=
          (finset_sup_mul_left20 r.den Finset.univ (projClearedCoord20 v')).symm
      _ = Finset.univ.sup (fun i => r.num.natAbs * projClearedCoord20 v i) := by
          simp only [hcoord]
      _ = r.num.natAbs * M :=
          finset_sup_mul_left20 r.num.natAbs Finset.univ (projClearedCoord20 v)
  have hg_eq : r.den * g' = r.num.natAbs * g := by
    calc r.den * g'
        = Finset.univ.gcd (fun i => r.den * projClearedCoord20 v' i) :=
          (finset_gcd_mul_left20 r.den Finset.univ (projClearedCoord20 v')).symm
      _ = Finset.univ.gcd (fun i => r.num.natAbs * projClearedCoord20 v i) := by
          simp only [hcoord]
      _ = r.num.natAbs * g :=
          finset_gcd_mul_left20 r.num.natAbs Finset.univ (projClearedCoord20 v)
  unfold projHeight20
  change M' / g' = M / g
  rcases Nat.eq_zero_or_pos g with hg0 | hg_pos
  · have hg'0 : g' = 0 := by
      rw [hg0, mul_zero] at hg_eq
      exact (Nat.mul_eq_zero.mp hg_eq).resolve_left hr_den_pos.ne'
    simp [hg0, hg'0]
  · have hrg_pos : 0 < r.den * g' := by
      rw [hg_eq]
      exact Nat.mul_pos hr_num_pos hg_pos
    have hdvd : g ∣ M := finset_gcd_dvd_sup20 Finset.univ (projClearedCoord20 v)
    have hdvd' : g' ∣ M' := finset_gcd_dvd_sup20 Finset.univ (projClearedCoord20 v')
    apply Nat.eq_of_mul_eq_mul_left hrg_pos
    calc (r.den * g') * (M' / g')
        = r.den * (g' * (M' / g')) := by ring
      _ = r.den * M' := by rw [Nat.mul_div_cancel' hdvd']
      _ = r.num.natAbs * M := hM_eq
      _ = r.num.natAbs * (g * (M / g)) := by rw [Nat.mul_div_cancel' hdvd]
      _ = (r.num.natAbs * g) * (M / g) := by ring
      _ = (r.den * g') * (M / g) := by rw [hg_eq]

/-- On an integral `20`-tuple `z : Fin 20 → ℤ`, `projHeight20` reduces directly to
`max_i |z_i| / gcd_i |z_i|`. -/
theorem projHeight20_intCast (z : Fin 20 → ℤ) :
    projHeight20 (fun i => (z i : ℚ)) =
      (Finset.univ.sup fun i => (z i).natAbs) / (Finset.univ.gcd fun i => (z i).natAbs) := by
  have hden : projClearDen20 (fun i => (z i : ℚ)) = 1 := by
    unfold projClearDen20
    apply Nat.eq_one_of_dvd_one
    refine Finset.lcm_dvd fun i _ => ?_
    simp
  have hcoord : projClearedCoord20 (fun i => (z i : ℚ)) = fun i => (z i).natAbs := by
    funext i
    simp [projClearedCoord20, hden]
  simp [projHeight20, hcoord]

lemma projHeight20_p19_congr {v w : P19Coord} (h : P19Rel v w) :
    projHeight20 v.1 = projHeight20 w.1 := by
  rcases h with ⟨c, hc⟩
  have hw : w.1 = fun i => (c : ℚ) * v.1 i := funext hc
  rw [hw]
  exact (projHeight20_smul c v.1).symm

/-- Projective `ℓ_∞` Weil height `H_{ℙ¹⁹} : ℙ¹⁹(ℚ) → ℕ`. -/
def heightP19 : P19 → ℕ :=
  Quotient.lift (fun v => projHeight20 v.1) (fun _ _ h => projHeight20_p19_congr h)

/-- Integer-valued anticanonical projective Weil height `H_{-K_X}(P) = H_{ℙ¹⁹}(Ψ(P)) ∈ ℕ`. -/
def anticanonicalHeightNat (P : Fano43Point) : ℕ :=
  heightP19 (anticanonicalEmbedding P)

/-- Real-valued anticanonical projective Weil height `H_{-K_X}(P) : ℝ` on `X(ℚ)`. -/
def anticanonicalHeight (P : Fano43Point) : ℝ :=
  (anticanonicalHeightNat P : ℝ)

/-! ### Exceptional Divisor `E_C`, Higher-`a` Locus `Z_a(X)`, and Thin Set `Z_LST(X)` -/

/-- Coordinate predicate for the blow-up exceptional divisor `E_C = π⁻¹(C) ⊂ X`. -/
def InExceptionalDivisorCoord (a : Fano43Coord) : Prop :=
  F1Rat a.x a.y = 0 ∧ F2Rat a.x a.y a.z = 0

lemma inExceptionalDivisorCoord_congr {a b : Fano43Coord} (h : Fano43Rel a b) :
    InExceptionalDivisorCoord a ↔ InExceptionalDivisorCoord b := by
  rcases h with ⟨lx, ly, lz, _, hx, hy, hz, _⟩
  have hlx : (lx : ℚ) ≠ 0 := Units.ne_zero lx
  have hly : (ly : ℚ) ≠ 0 := Units.ne_zero ly
  have hlz : (lz : ℚ) ≠ 0 := Units.ne_zero lz
  have h1 : F1Rat b.x b.y = ((lx : ℚ) * (ly : ℚ)) * F1Rat a.x a.y := by
    simp only [F1Rat, hx, hy]; ring
  have h2 : F2Rat b.x b.y b.z = ((lx : ℚ) * (ly : ℚ) * (lz : ℚ)) * F2Rat a.x a.y a.z := by
    simp only [F2Rat, hx, hy, hz]; ring
  simp only [InExceptionalDivisorCoord, h1, h2, mul_eq_zero, hlx, hly, hlz, false_or]

/-- Membership in the exceptional divisor `E_C ⊂ X`. -/
def InExceptionalDivisor : Fano43Point → Prop :=
  Quotient.lift InExceptionalDivisorCoord
    (fun _ _ h => propext (inExceptionalDivisorCoord_congr h))

/-- Coordinate predicate for the higher-`a` accumulating line locus
`Z_a(X) = E_C ∪ D₁₂ ∪ D₁₃ ∪ D₂₃` (note `E_C ⊆ {x₀ y₁ - x₁ y₀ = 0}`). -/
def InHigherALocusCoord (a : Fano43Coord) : Prop :=
  F1Rat a.x a.y = 0 ∨
  (a.z.2 * a.x.1 ^ 2 - a.z.1 * a.x.2 ^ 2 = 0) ∨
  (a.z.2 * a.y.1 ^ 2 - a.z.1 * a.y.2 ^ 2 = 0)

lemma inHigherALocusCoord_congr {a b : Fano43Coord} (h : Fano43Rel a b) :
    InHigherALocusCoord a ↔ InHigherALocusCoord b := by
  rcases h with ⟨lx, ly, lz, _, hx, hy, hz, _⟩
  have hlx : (lx : ℚ) ≠ 0 := Units.ne_zero lx
  have hly : (ly : ℚ) ≠ 0 := Units.ne_zero ly
  have hlz : (lz : ℚ) ≠ 0 := Units.ne_zero lz
  have h1 : F1Rat b.x b.y = ((lx : ℚ) * (ly : ℚ)) * F1Rat a.x a.y := by
    simp only [F1Rat, hx, hy]; ring
  have h2 : b.z.2 * b.x.1 ^ 2 - b.z.1 * b.x.2 ^ 2 =
      ((lz : ℚ) * (lx : ℚ) ^ 2) * (a.z.2 * a.x.1 ^ 2 - a.z.1 * a.x.2 ^ 2) := by
    simp only [hx, hz]; ring
  have h3 : b.z.2 * b.y.1 ^ 2 - b.z.1 * b.y.2 ^ 2 =
      ((lz : ℚ) * (ly : ℚ) ^ 2) * (a.z.2 * a.y.1 ^ 2 - a.z.1 * a.y.2 ^ 2) := by
    simp only [hy, hz]; ring
  have hlx2 : (lx : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hlx
  have hly2 : (ly : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hly
  simp only [InHigherALocusCoord, h1, h2, h3, mul_eq_zero, hlx, hly, hlz, hlx2, hly2, false_or]

/-- Membership in the higher-`a` line locus `Z_a(X) = E_C ∪ D₁₂ ∪ D₁₃ ∪ D₂₃` (containing every
`-K_X`-line on `X_ℚ̄`). -/
def InHigherALocus : Fano43Point → Prop :=
  Quotient.lift InHigherALocusCoord (fun _ _ h => propext (inHigherALocusCoord_congr h))

/-- Every point of the exceptional divisor `E_C` lies in `Z_a(X)`. -/
lemma inHigherALocus_of_inExceptionalDivisor {P : Fano43Point} (h : InExceptionalDivisor P) :
    InHigherALocus P := by
  refine Quotient.inductionOn P (fun a ha => ?_) h
  exact Or.inl ha.1

/-- Coordinate predicate for the Lehmann–Sengupta–Tanimoto thin geometric exceptional set
`Z_LST(X) = Z_a(X) ∪ { P ∈ X(ℚ) : IsSquare (z₀ z₁) }` (Gao, `arXiv:2610.23024v1`, Table 1 and
Theorem 6.4), where `[z₀ : z₁]` belongs to the image `{[s² : t²] : [s : t] ∈ ℙ¹(ℚ)}` of the
genus-`0` cover `C → ℙ¹_ℚ` iff `IsSquare (z₀ * z₁)` in `ℚ`. -/
def InThinLSTCoord (a : Fano43Coord) : Prop :=
  InHigherALocusCoord a ∨ IsSquare (a.z.1 * a.z.2)

lemma isSquare_z_prod_congr {a b : Fano43Coord} (h : Fano43Rel a b) :
    IsSquare (a.z.1 * a.z.2) ↔ IsSquare (b.z.1 * b.z.2) := by
  rcases h with ⟨_, _, lz, _, _, _, hz, _⟩
  have hlz : (lz : ℚ) ≠ 0 := Units.ne_zero lz
  rw [hz]
  dsimp
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(lz : ℚ) * r, ?_⟩
    calc ((lz : ℚ) * a.z.1) * ((lz : ℚ) * a.z.2)
        = (lz : ℚ) ^ 2 * (a.z.1 * a.z.2) := by ring
      _ = (lz : ℚ) ^ 2 * (r * r) := by rw [hr]
      _ = ((lz : ℚ) * r) * ((lz : ℚ) * r) := by ring
  · rintro ⟨r, hr⟩
    refine ⟨r / (lz : ℚ), ?_⟩
    have h1 : (lz : ℚ) ^ 2 * (a.z.1 * a.z.2) = r * r := by
      calc (lz : ℚ) ^ 2 * (a.z.1 * a.z.2)
          = ((lz : ℚ) * a.z.1) * ((lz : ℚ) * a.z.2) := by ring
        _ = r * r := hr
    have hlz2 : (lz : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hlz
    field_simp [hlz]
    linear_combination h1

lemma inThinLSTCoord_congr {a b : Fano43Coord} (h : Fano43Rel a b) :
    InThinLSTCoord a ↔ InThinLSTCoord b :=
  or_congr (inHigherALocusCoord_congr h) (isSquare_z_prod_congr h)

/-- Membership in the thin geometric exceptional set `Z_LST(X) ⊂ X(ℚ)`. -/
def InThinLST : Fano43Point → Prop :=
  Quotient.lift InThinLSTCoord (fun _ _ h => propext (inThinLSTCoord_congr h))

/-- Rational points `P ∈ X(ℚ) \ Z_LST(X)` outside the thin geometric exceptional set of
anticanonical Weil height `H_{-K_X}(P) ≤ B`. -/
def thinComplementBoundedHeight (B : ℝ) : Set Fano43Point :=
  { P : Fano43Point | ¬ InThinLST P ∧ anticanonicalHeight P ≤ B }

/-! ### Non-Empty Zariski-Open Subsets of `X ↪ ℙ¹⁹_ℚ` -/

private lemma eval_homogeneous_smul {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg) (c : ℚ) (v : Fin 20 → ℚ) :
    MvPolynomial.eval (fun i => c * v i) G = c ^ deg * MvPolynomial.eval v G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : deg = ∑ i ∈ s.support, s i := hG.degree_eq_sum_deg_support hs
  have hprod : (∏ i ∈ s.support, (c * v i) ^ s i) =
      c ^ (∑ i ∈ s.support, s i) * ∏ i ∈ s.support, (v i) ^ s i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← hdeg]
  ring

/-- Non-vanishing of a homogeneous polynomial `G ∈ ℚ[T₀, …, T₁₉]` of degree `deg` along `Ψ(P)` is
well-defined on `X(ℚ) = Fano43Point`. -/
lemma eval_homogeneous_anticanonical_ne_zero_congr {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg) {a b : Fano43Coord} (hab : Fano43Rel a b) :
    MvPolynomial.eval (anticanonicalSection20 a) G ≠ 0 ↔
      MvPolynomial.eval (anticanonicalSection20 b) G ≠ 0 := by
  rcases hab with ⟨lx, ly, lz, mu, hx, hy, hz, hu⟩
  set c : ℚˣ := mu * lx ^ 2 * ly ^ 2 * lz ^ 2
  have hscale : anticanonicalSection20 b = fun i => (c : ℚ) * anticanonicalSection20 a i :=
    funext (anticanonicalSection20_scale hx hy hz hu)
  rw [hscale, eval_homogeneous_smul hG (c : ℚ) (anticanonicalSection20 a)]
  have hc_pow : (c : ℚ) ^ deg ≠ 0 := pow_ne_zero deg (Units.ne_zero c)
  exact ⟨fun h => mul_ne_zero hc_pow h, fun h => right_ne_zero_of_mul h⟩

/-- Well-defined basic projective open `D_+(G) ∩ X(ℚ) ⊂ X(ℚ)` attached to a homogeneous polynomial
`G ∈ ℚ[T₀, …, T₁₉]` of degree `deg`. -/
def basicProjectiveOpen (G : MvPolynomial (Fin 20) ℚ) (deg : ℕ)
    (hG : G.IsHomogeneous deg) : Set Fano43Point :=
  { P : Fano43Point |
      Quotient.lift (fun a => MvPolynomial.eval (anticanonicalSection20 a) G ≠ 0)
        (fun _ _ h => propext (eval_homogeneous_anticanonical_ne_zero_congr hG h)) P }

/-- A subset `U ⊆ X(ℚ)` is a non-empty Zariski-open subset of `X ↪ ℙ¹⁹_ℚ` if `U` contains a
non-empty principal projective open `D_+(G) ∩ X(ℚ)` for some homogeneous polynomial
`G ∈ ℚ[T₀, …, T₁₉]` not vanishing identically on `X(ℚ)` (since `X` is rational over `ℚ`,
`X(ℚ)` is Zariski-dense in `X_ℚ̄`, so every scheme-theoretic non-empty Zariski-open subscheme
`𝒰 ⊆ X` satisfies `IsNonemptyZariskiOpen 𝒰(ℚ)`). -/
def IsNonemptyZariskiOpen (U : Set Fano43Point) : Prop :=
  ∃ (deg : ℕ) (G : MvPolynomial (Fin 20) ℚ) (hG : G.IsHomogeneous deg),
    (∃ P₀ : Fano43Point, P₀ ∈ basicProjectiveOpen G deg hG) ∧
    basicProjectiveOpen G deg hG ⊆ U

/-- Rational points `P ∈ U` in a Zariski-open subset `U ⊆ X(ℚ)` of anticanonical Weil height
`H_{-K_X}(P) ≤ B`. -/
def zariskiOpenBoundedHeight (U : Set Fano43Point) (B : ℝ) : Set Fano43Point :=
  { P : Fano43Point | P ∈ U ∧ anticanonicalHeight P ≤ B }

/-! ### Peyre's Constant `c_Peyre(X)` for Smooth Fano Threefold No. 4-3 -/

/-- Peyre's effective-cone constant `α(X) = 5 / 24` for `X = Bl_C((ℙ¹)³)` (`ρ(X) = 4`, so the
monomial factor dividing `(log B)^{ρ(X) - 1} = (log B)³` is `α(X) / (ρ(X) - 1)! = (5 / 24) / 6 = 5 / 144`). -/
def alphaPeyre : ℝ :=
  5 / 24

/-- Archimedean Peyre Tamagawa density `ω_∞(X(ℝ))` with respect to the `20`-section `ℓ_∞`
anticanonical metric `anticanonicalHeight`, evaluated on the open dense full-Lebesgue-measure
affine chart `([u : 1], [v : 1], [w : 1]) ∈ (ℙ¹(ℝ))³`:
`ω_∞(X(ℝ)) = ∫_{(u, v, w) ∈ ℝ³} (max(|u|, 1) max(|v|, 1) max(|w|, 1) max(|u - v| max(|w|, 1), |u v - w|))⁻¹ du dv dw`. -/
def omegaInfty : ℝ :=
  ∫ p : ℝ × ℝ × ℝ,
    (max |p.1| 1 * max |p.2.1| 1 * max |p.2.2| 1 *
      max (|p.1 - p.2.1| * max |p.2.2| 1) |p.1 * p.2.1 - p.2.2|)⁻¹

/-- Local `p`-adic Peyre Tamagawa factor at prime `p`:
`τ_p(X) = (1 - p⁻¹)^{ρ(X)} · (#X(𝔽_p) / p^{dim X}) = (1 - p⁻¹)⁴ · (p + 1)(p² + 3 p + 1) / p³`,
since `X` is smooth over `ℤ` (`#X(𝔽_p) = #(ℙ¹(𝔽_p))³ + p · #C(𝔽_p) = (p + 1)³ + p (p + 1) = (p + 1)(p² + 3 p + 1)`)
and the `20`-section integral anticanonical linear system is `ℤ`-saturated at every prime `p`. -/
def localEulerFactor (p : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) ^ 4 *
    ((((p : ℝ) + 1) * ((p : ℝ) ^ 2 + 3 * (p : ℝ) + 1)) / ((p : ℝ) ^ 3))

/-- Global non-archimedean Tamagawa Euler product
`∏_p τ_p(X) = lim_{N → ∞} ∏_{p ≤ N, p prime} (1 - p⁻¹)⁴ (p + 1)(p² + 3 p + 1) / p³`
(absolutely convergent since `τ_p(X) = 1 - 6 p⁻² + O(p⁻³)`). -/
def eulerProductAdic : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, localEulerFactor p

/-- Peyre's leading constant for smooth Fano threefold **No. 4-3** (`β(X) = #H¹(ℚ, Pic X_ℚ̄) = 1`
since `Pic(X_ℚ̄) = Pic(X) ≅ ℤ⁴` is split):
`c_Peyre(X) = (α(X) / 3!) · ω_∞(X(ℝ)) · ∏_p τ_p(X) = (5 / 144) · ω_∞(X(ℝ)) · ∏_p τ_p(X)`. -/
def peyreConstant : ℝ :=
  (alphaPeyre / 6) * omegaInfty * eulerProductAdic

end TruthMines.FanoThreefold43Manin

end
