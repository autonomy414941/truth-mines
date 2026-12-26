module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TruthMines.Results.QuarticDelPezzoD4Manin.Torsor
public import TruthMines.Results.QuarticDelPezzoD4Manin.LocalDensities

/-!
# Two-Dimensional `(y₀, y₃)` Congruence-Lattice Sieve on Sub-Torsor Fibers

For any non-square integer `d : ℤ` (`¬ IsSquare d`) and height bound `B ≥ 2`, `Torsor.lean`
bijects `interiorPoints d B` onto `torsorPoints d B`. Grouping `torsorPoints d B` by the five
outer positive integer coordinates `(g, w₁, v₂, y₁, y₂)` with
`n = x₁ = g² w₁⁴ v₂³ y₁² y₂² ≤ ⌊B⌋₊` and sign `ε₂ ∈ {-1, 1}`:

1. **Exact real fiber domain & diagonal Haar scaling**:
   On each valid outer fiber, the height condition `int5Max (torsorToInt5 d t) ≤ B` is equivalent
   to `((y₀ : ℝ), (y₃ : ℝ)) ∈ fiberDomain d B g w₁ v₂ y₁ y₂`, whose `2`-fold area equals
   `(g w₁ v₂ y₁) (g w₁² v₂² y₁² y₂) · volume.real { t : ℝ × ℝ | archHeightDenom d t ≤ B / n }`.
2. **`OrdConnected` 1D slice geometry**:
   Every horizontal `y₃`-slice of `fiberDomain` decomposes into `≤ 2` disjoint `OrdConnected`
   intervals in `[-R₃, R₃]` (`R₃ = B / (g w₁² v₂ y₂)`), and every vertical `y₀`-slice is a single
   `OrdConnected` interval in `(0, √B]` (`⊆ [-B, B]`).
3. **CRT decoupling, Möbius–Fubini `y₀` sieve, & prime-power multiplicativity of `torsorCoeff`**:
   Proves `y₀`-independence of the `y₃` congruence count modulo `k₄ v₂ y₁²` whenever
   `Squarefree k₄`, `k₄ ∣ v₂ w₁ y₂`, and `Coprime y₀ (g w₁ v₂ y₁)`, executes the decoupled
   two-interval `y₃` congruence sieve and Möbius–Fubini `y₀` coprime interval sieve across all
   outer fibers (each contributing `O_d(B (1 + log B))` aggregated error, hence `O_d(B log B)` for
   `B ≥ 2`), and proves coprime multiplicativity of `resCountY3`, `coprimeDensity`,
   `sieveFactorX4`, `outerTupleWeight`, and `torsorCoeff d`.
-/

@[expose] public section

open Filter MeasureTheory Set Finset Real ArithmeticFunction
open scoped Topology ENNReal Classical ArithmeticFunction.Moebius ArithmeticFunction.omega

noncomputable section

namespace QuarticDelPezzoD4Manin

/-! ### Section 1: Outer Sub-Torsor Fibers, `torsorCoeff`, and 2D Haar Volume Scaling -/

/-- Arithmetic validity conditions on the outer `5`-tuple `(g, w₁, v₂, y₁, y₂)`. -/
def IsValidOuter (d : ℤ) (g w₁ v₂ y₁ y₂ : ℕ) : Prop :=
  1 ≤ g ∧ g ∣ squarePart d ∧
  1 ≤ w₁ ∧ Nat.Coprime w₁ (squarePart d / g) ∧
  1 ≤ v₂ ∧ Squarefree v₂ ∧
  1 ≤ y₁ ∧ 1 ≤ y₂

/-- Reconstructed `x₁ = g² w₁⁴ v₂³ y₁² y₂²` coordinate as a natural number. -/
def torsorX1Nat (g w₁ v₂ y₁ y₂ : ℕ) : ℕ :=
  g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2

lemma torsorX1Nat_pos {g w₁ v₂ y₁ y₂ : ℕ} (hg : 1 ≤ g) (hw1 : 1 ≤ w₁) (hv2 : 1 ≤ v₂)
    (hy1 : 1 ≤ y₁) (hy2 : 1 ≤ y₂) :
    1 ≤ torsorX1Nat g w₁ v₂ y₁ y₂ := by
  unfold torsorX1Nat
  have : 0 < g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 := by positivity
  omega

/-- Number of `y₃`-residues `r ∈ ZMod (k₄ v₂ y₁²)` satisfying `gcd(y₁, r.val) = 1` and
`r² ≡ (d / g²) y₂² (mod k₄ v₂ y₁²)`. -/
def resCountY3 (d : ℤ) (g v₂ y₁ y₂ k₄ : ℕ) : ℕ :=
  let q : ℕ := k₄ * v₂ * y₁ ^ 2
  if hq : q = 0 then 0
  else
    let _ : NeZero q := ⟨hq⟩
    ((Finset.univ : Finset (ZMod q)).filter fun r : ZMod q =>
      Nat.Coprime y₁ r.val ∧
      r ^ 2 = ((dEff d g * (y₂ : ℤ) ^ 2 : ℤ) : ZMod q)).card

/-- Local Euler density `∑_{d₀ ∣ M} μ(d₀) / d₀ = φ(M) / M`. -/
def coprimeDensity (M : ℕ) : ℝ :=
  ∑ d₀ ∈ M.divisors, (μ d₀ : ℝ) / (d₀ : ℝ)

/-- Möbius-weighted `x₄`-coprimality sieve factor over `k₄ ∣ v₂ w₁ y₂`. -/
def sieveFactorX4 (d : ℤ) (g w₁ v₂ y₁ y₂ : ℕ) : ℝ :=
  ∑ k₄ ∈ (v₂ * w₁ * y₂).divisors,
    (μ k₄ : ℝ) * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ)

/-- Normalized local-global weight of an outer `5`-tuple `(g, w₁, v₂, y₁, y₂)`. -/
def outerTupleWeight (d : ℤ) (g w₁ v₂ y₁ y₂ : ℕ) : ℝ :=
  (1 / ((w₁ * v₂ * y₁ * y₂ : ℕ) : ℝ)) *
    coprimeDensity (g * w₁ * v₂ * y₁) *
    sieveFactorX4 d g w₁ v₂ y₁ y₂

/-- Valid outer `5`-tuples `(g, w₁, v₂, y₁, y₂)` with `g² w₁⁴ v₂³ y₁² y₂² = n`. -/
def outerDivisorTuples (d : ℤ) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let D := n.divisors
  (D ×ˢ (D ×ˢ (D ×ˢ (D ×ˢ D)))).filter fun u =>
    IsValidOuter d u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 ∧
    torsorX1Nat u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 = n

/-- Aggregated multiplicative sub-torsor coefficient `C_d(n)` at `x₁ = n`. -/
def torsorCoeff (d : ℤ) (n : ℕ) : ℝ :=
  ∑ u ∈ outerDivisorTuples d n,
    outerTupleWeight d u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2

/-- Real `(u₀, u₃)` domain on `(0, ∞) × ℝ` encoding `max(|x₀|, |x₂|, |x₃|, |x₄|) ≤ B`
once `x₁ = torsorX1Nat g w₁ v₂ y₁ y₂ ≤ B`. -/
def fiberDomain (d : ℤ) (B : ℝ) (g w₁ v₂ y₁ y₂ : ℕ) : Set (ℝ × ℝ) :=
  { u : ℝ × ℝ |
    0 < u.1 ∧
    ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * u.1 ^ 2 ≤ B ∧
    ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) * |u.2| ≤ B ∧
    |u.2 ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * u.1 ^ 4| ≤ B * ((v₂ * y₁ ^ 2 : ℕ) : ℝ) }

/-- Integer `(y₀, y₃)` sub-torsor fiber above `(g, w₁, v₂, y₁, y₂)`. -/
def innerFiber (d : ℤ) (B : ℝ) (g w₁ v₂ y₁ y₂ : ℕ) : Finset (ℕ × ℤ) :=
  let N : ℕ := Nat.floor B
  (Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p : ℕ × ℤ =>
    Nat.Coprime p.1 (g * w₁ * v₂ * y₁) ∧
    Nat.Coprime y₁ p.2.natAbs ∧
    ((v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ (p.2 ^ 2 - dEff d g * (p.1 : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) ∧
    Nat.Coprime
      (((p.2 ^ 2 - dEff d g * (p.1 : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) /
        ((v₂ * y₁ ^ 2 : ℕ) : ℤ)).natAbs)
      (v₂ * w₁ * y₂) ∧
    ((p.1 : ℝ), (p.2 : ℝ)) ∈ fiberDomain d B g w₁ v₂ y₁ y₂

lemma mem_outerDivisorTuples_iff {d : ℤ} {n : ℕ} {u : ℕ × ℕ × ℕ × ℕ × ℕ} :
    u ∈ outerDivisorTuples d n ↔
      (1 ≤ n ∧
        IsValidOuter d u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 ∧
        torsorX1Nat u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 = n) := by
  rcases u with ⟨g, w₁, v₂, y₁, y₂⟩
  unfold outerDivisorTuples
  simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨_, hn0⟩, _⟩, hval, hxn⟩
    exact ⟨Nat.pos_of_ne_zero hn0, hval, hxn⟩
  · rintro ⟨hn1, hval, hxn⟩
    have hn0 : n ≠ 0 := by omega
    rcases hval with ⟨hg1, hg_dvd, hw1, hcop_w1, hv2, hsf_v2, hy1, hy2⟩
    have hdg : g ∣ n := ⟨g * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2, by rw [← hxn]; unfold torsorX1Nat; ring⟩
    have hdw1 : w₁ ∣ n := ⟨g ^ 2 * w₁ ^ 3 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2, by rw [← hxn]; unfold torsorX1Nat; ring⟩
    have hdv2 : v₂ ∣ n := ⟨g ^ 2 * w₁ ^ 4 * v₂ ^ 2 * y₁ ^ 2 * y₂ ^ 2, by rw [← hxn]; unfold torsorX1Nat; ring⟩
    have hdy1 : y₁ ∣ n := ⟨g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ * y₂ ^ 2, by rw [← hxn]; unfold torsorX1Nat; ring⟩
    have hdy2 : y₂ ∣ n := ⟨g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂, by rw [← hxn]; unfold torsorX1Nat; ring⟩
    exact ⟨⟨⟨hdg, hn0⟩, ⟨hdw1, hn0⟩, ⟨hdv2, hn0⟩, ⟨hdy1, hn0⟩, ⟨hdy2, hn0⟩⟩,
      ⟨hg1, hg_dvd, hw1, hcop_w1, hv2, hsf_v2, hy1, hy2⟩, hxn⟩

private lemma real_cast_natAbs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  simp

private lemma int5Max_le_iff_mem_fiberDomain {d : ℤ} {B : ℝ} (hB0 : 0 ≤ B)
    {g w₁ v₂ y₁ y₂ y₀ : ℕ} {y₃ ε₂ : ℤ}
    (hy0 : 1 ≤ y₀) (hv2 : 1 ≤ v₂) (hy1 : 1 ≤ y₁) (hε2 : ε₂ = 1 ∨ ε₂ = -1)
    (hx1_le : (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) ≤ B)
    (hdvd : ((v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2)) :
    (int5Max (torsorToInt5 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)) : ℝ) ≤ B ↔
      ((y₀ : ℝ), (y₃ : ℝ)) ∈ fiberDomain d B g w₁ v₂ y₁ y₂ := by
  set t : TorsorTuple := (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)
  set Z : Int5 := torsorToInt5 d t
  have hmax_iff : (int5Max Z : ℝ) ≤ B ↔ ∀ i : Fin 5, ((int5Coord Z i).natAbs : ℝ) ≤ B := by
    constructor
    · intro h i
      have hi : (int5Coord Z i).natAbs ≤ int5Max Z :=
        Finset.le_sup (f := fun j : Fin 5 => (int5Coord Z j).natAbs) (Finset.mem_univ i)
      exact le_trans (by exact_mod_cast hi) h
    · intro h
      by_cases hM0 : int5Max Z = 0
      · rw [hM0, Nat.cast_zero]; exact hB0
      · obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun j : Fin 5 => (int5Coord Z j).natAbs)
        have hsup : int5Max Z = (int5Coord Z i).natAbs := hi_eq
        rw [hsup]; exact h i
  rw [hmax_iff]
  have hc0 : ((int5Coord Z 0).natAbs : ℝ) = ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * (y₀ : ℝ) ^ 2 := by
    dsimp [Z, t, torsorToInt5, int5Coord]
    rw [real_cast_natAbs]; push_cast
    rw [abs_of_nonneg (by positivity)]
  have hc1 : ((int5Coord Z 1).natAbs : ℝ) = (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) := by
    dsimp [Z, t, torsorToInt5, int5Coord, torsorX1Nat]
    rw [real_cast_natAbs]; push_cast
    rw [abs_of_nonneg (by positivity)]
  have hc2 : ((int5Coord Z 2).natAbs : ℝ) =
      ((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 : ℕ) : ℝ) * (y₀ : ℝ) := by
    dsimp [Z, t, torsorToInt5, int5Coord]
    have hε_abs : |(ε₂ : ℝ)| = 1 := by rcases hε2 with rfl | rfl <;> norm_num
    rw [real_cast_natAbs]; push_cast
    rw [abs_mul, hε_abs, one_mul, abs_of_nonneg (by positivity)]
  have hc3 : ((int5Coord Z 3).natAbs : ℝ) =
      ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) * |(y₃ : ℝ)| := by
    dsimp [Z, t, torsorToInt5, int5Coord]
    rw [real_cast_natAbs]; push_cast
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have hden_pos : (0 : ℝ) < ((v₂ * y₁ ^ 2 : ℕ) : ℝ) := by positivity
  have hc4 : ((int5Coord Z 4).natAbs : ℝ) * ((v₂ * y₁ ^ 2 : ℕ) : ℝ) =
      |(y₃ : ℝ) ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * (y₀ : ℝ) ^ 4| := by
    dsimp [Z, t, torsorToInt5, int5Coord, torsorX4, torsorX4Num, torsorX4Den]
    have hmul : ((v₂ * y₁ ^ 2 : ℕ) : ℤ) *
        ((y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) / ((v₂ * y₁ ^ 2 : ℕ) : ℤ)) =
        y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2 :=
      Int.mul_ediv_cancel' hdvd
    have habs := congr_arg (fun z : ℤ => |(z : ℝ)|) hmul
    rw [real_cast_natAbs]
    push_cast at habs ⊢
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (v₂ : ℝ) * (y₁ : ℝ) ^ 2)] at habs
    have hrhs : |(y₃ : ℝ) ^ 2 - (dEff d g : ℝ) * (y₀ : ℝ) ^ 4 * (y₂ : ℝ) ^ 2| =
        |(y₃ : ℝ) ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * (y₀ : ℝ) ^ 4| := by
      congr 1; ring
    linarith
  constructor
  · intro hall
    refine ⟨by dsimp; exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hy0), ?_, ?_, ?_⟩
    · have h0 := hall 0; dsimp; rwa [hc0] at h0
    · have h3 := hall 3; dsimp; rwa [hc3] at h3
    · have h4 := hall 4; dsimp
      rw [← hc4]
      exact mul_le_mul_of_nonneg_right h4 hden_pos.le
  · rintro ⟨_, h0, h3, h4⟩ i
    dsimp at h0 h3 h4
    fin_cases i
    · dsimp; rwa [hc0]
    · dsimp; rwa [hc1]
    · dsimp; rw [hc2]
      have hsq : (((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 : ℕ) : ℝ) * (y₀ : ℝ)) ^ 2 ≤ B ^ 2 := by
        have hid : (((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 : ℕ) : ℝ) * (y₀ : ℝ)) ^ 2 =
            (((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * (y₀ : ℝ) ^ 2) *
              (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) := by
          unfold torsorX1Nat; push_cast; ring
        rw [hid, sq B]
        exact mul_le_mul h0 hx1_le (by positivity) hB0
      nlinarith [show 0 ≤ ((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 : ℕ) : ℝ) * (y₀ : ℝ) by positivity]
    · dsimp; rwa [hc3]
    · dsimp
      have h4' : ((int5Coord Z 4).natAbs : ℝ) * ((v₂ * y₁ ^ 2 : ℕ) : ℝ) ≤
          B * ((v₂ * y₁ ^ 2 : ℕ) : ℝ) := by linarith [hc4, h4]
      exact le_of_mul_le_mul_right h4' hden_pos

/-- Exact fiber partition of `(torsorPoints d B).card` across `1 ≤ n ≤ ⌊B⌋₊` and
`u ∈ outerDivisorTuples d n` (with factor `2` from `ε₂ ∈ {-1, 1}`). -/
theorem card_torsorPoints_eq_sum_innerFiber (d : ℤ) {B : ℝ} (hB : 0 ≤ B) :
    ((torsorPoints d B).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 (Nat.floor B),
        ∑ u ∈ outerDivisorTuples d n,
          2 * ((innerFiber d B u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2).card : ℝ) := by
  let E : Finset ℤ := {(-1 : ℤ), (1 : ℤ)}
  have hE_card : E.card = 2 := by decide
  let mkTuple : (ℕ × ℕ × ℕ × ℕ × ℕ) → (ℕ × ℤ) → ℤ → TorsorTuple :=
    fun u p ε₂ => (u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2, p.1, p.2, ε₂)
  let fiberSet : (ℕ × ℕ × ℕ × ℕ × ℕ) → Finset TorsorTuple := fun u =>
    ((innerFiber d B u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) ×ˢ E).image
      (fun pe => mkTuple u pe.1 pe.2)
  let levelSet : ℕ → Finset TorsorTuple := fun n =>
    (outerDivisorTuples d n).biUnion fiberSet
  have hpart : torsorPoints d B = (Finset.Icc 1 (Nat.floor B)).biUnion levelSet := by
    ext t
    rcases t with ⟨g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂⟩
    simp only [levelSet, fiberSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
    rw [mem_torsorPoints]
    constructor
    · rintro ⟨_, ht, hmax⟩
      rcases ht with ⟨hg1, hg_dvd, hw1, hcop_w1, hv2, hsf_v2, hy1, hy2, hy0, hε2,
        hcop_y0, hcop_y1, hdvd_x4, hcop_x4⟩
      set n : ℕ := torsorX1Nat g w₁ v₂ y₁ y₂
      have hn1 : 1 ≤ n := torsorX1Nat_pos hg1 hw1 hv2 hy1 hy2
      have hn_le_B : (n : ℝ) ≤ B := by
        have h1 : (int5Coord (torsorToInt5 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)) 1).natAbs ≤
            int5Max (torsorToInt5 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)) :=
          Finset.le_sup (f := fun j : Fin 5 => (int5Coord _ j).natAbs) (Finset.mem_univ 1)
        have h2 : (int5Coord (torsorToInt5 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)) 1).natAbs = n := by
          dsimp [torsorToInt5, int5Coord, n, torsorX1Nat]
          exact_mod_cast (Int.natAbs_natCast n)
        rw [h2] at h1
        exact le_trans (by exact_mod_cast h1) hmax
      have hn_fl : n ≤ Nat.floor B := Nat.le_floor hn_le_B
      have hdom : ((y₀ : ℝ), (y₃ : ℝ)) ∈ fiberDomain d B g w₁ v₂ y₁ y₂ :=
        (int5Max_le_iff_mem_fiberDomain hB hy0 hv2 hy1 hε2 hn_le_B hdvd_x4).mp hmax
      have hy0_le : y₀ ≤ Nat.floor B := by
        have h0 := hdom.2.1
        have hy0_ge1 : (1 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy0
        have h1 : (y₀ : ℝ) ≤ (y₀ : ℝ) ^ 2 := by nlinarith
        have h2 : (y₀ : ℝ) ^ 2 ≤ ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * (y₀ : ℝ) ^ 2 := by
          have hpos_nat : 0 < v₂ * (w₁ * y₂) ^ 2 :=
            Nat.mul_pos hv2 (pow_pos (Nat.mul_pos hw1 hy2) 2)
          have : (1 : ℝ) ≤ ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hpos_nat
          exact le_mul_of_one_le_left (sq_nonneg _) this
        exact Nat.le_floor (le_trans h1 (le_trans h2 h0))
      have hy3_le : y₃.natAbs ≤ Nat.floor B := by
        have h3 := hdom.2.2.1
        have h1 : |(y₃ : ℝ)| ≤ ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) * |(y₃ : ℝ)| := by
          have hpos_nat : 0 < g * w₁ ^ 2 * v₂ * y₂ := by positivity
          have : (1 : ℝ) ≤ ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hpos_nat
          exact le_mul_of_one_le_left (abs_nonneg _) this
        have h2 : (y₃.natAbs : ℝ) ≤ B := by
          have habs : (y₃.natAbs : ℝ) = |(y₃ : ℝ)| := real_cast_natAbs y₃
          linarith
        exact Nat.le_floor h2
      have hy3_Icc : y₃ ∈ Finset.Icc (-(Nat.floor B : ℤ)) (Nat.floor B : ℤ) :=
        Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hy3_le))
      refine ⟨n, Finset.mem_Icc.mpr ⟨hn1, hn_fl⟩, (g, w₁, v₂, y₁, y₂), ?_,
        ((y₀, y₃), ε₂), ⟨?_, ?_⟩, rfl⟩
      · exact mem_outerDivisorTuples_iff.mpr
          ⟨hn1, ⟨hg1, hg_dvd, hw1, hcop_w1, hv2, hsf_v2, hy1, hy2⟩, rfl⟩
      · unfold innerFiber
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hy0, hy0_le⟩, hy3_Icc⟩,
          hcop_y0, hcop_y1, hdvd_x4, hcop_x4, hdom⟩
      · dsimp [E]; rcases hε2 with rfl | rfl <;> simp
    · rintro ⟨n, hn_mem, ⟨g', w₁', v₂', y₁', y₂'⟩, hu_mem, ⟨⟨y₀', y₃'⟩, ε₂'⟩, ⟨hp_mem, hε_mem⟩, heq⟩
      dsimp only [mkTuple] at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hg_eq, hw1_eq, hv2_eq, hy1_eq, hy2_eq, hy0_eq, hy3_eq, hε_eq⟩
      subst hg_eq; subst hw1_eq; subst hv2_eq; subst hy1_eq; subst hy2_eq
      subst hy0_eq; subst hy3_eq; subst hε_eq
      rcases mem_outerDivisorTuples_iff.mp hu_mem with ⟨_, hval, hxn⟩
      rcases hval with ⟨hg1, hg_dvd, hw1, hcop_w1, hv2, hsf_v2, hy1, hy2⟩
      unfold innerFiber at hp_mem
      rcases Finset.mem_filter.mp hp_mem with
        ⟨hp_box, hcop_y0, hcop_y1, hdvd_x4, hcop_x4, hdom⟩
      have hy0 : 1 ≤ y₀' := (Finset.mem_Icc.mp (Finset.mem_product.mp hp_box).1).1
      have hε2 : ε₂' = 1 ∨ ε₂' = -1 := by
        dsimp [E] at hε_mem
        rcases Finset.mem_insert.mp hε_mem with rfl | h1
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_singleton.mp h1)
      have hn_le_B : (torsorX1Nat g' w₁' v₂' y₁' y₂' : ℝ) ≤ B := by
        rw [hxn]
        exact le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_mem).2) (Nat.floor_le hB)
      have hmax : (int5Max (torsorToInt5 d (g', w₁', v₂', y₁', y₂', y₀', y₃', ε₂')) : ℝ) ≤ B :=
        (int5Max_le_iff_mem_fiberDomain hB hy0 hv2 hy1 hε2 hn_le_B hdvd_x4).mpr hdom
      exact ⟨hB, ⟨hg1, hg_dvd, hw1, hcop_w1, hv2, hsf_v2, hy1, hy2, hy0, hε2,
        hcop_y0, hcop_y1, hdvd_x4, hcop_x4⟩, hmax⟩
  have hdisj_n : ((Finset.Icc 1 (Nat.floor B)) : Set ℕ).PairwiseDisjoint levelSet := by
    intro n1 _ n2 _ hne
    refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
    rcases Finset.mem_biUnion.mp ht1 with ⟨u1, hu1, htu1⟩
    rcases Finset.mem_biUnion.mp ht2 with ⟨u2, hu2, htu2⟩
    rcases Finset.mem_image.mp htu1 with ⟨⟨p1, ε1⟩, _, heq1⟩
    rcases Finset.mem_image.mp htu2 with ⟨⟨p2, ε2⟩, _, heq2⟩
    have hu_eq : u1 = u2 := by
      rcases u1 with ⟨a1, b1, c1, d1, e1⟩
      rcases u2 with ⟨a2, b2, c2, d2, e2⟩
      have h12 : mkTuple (a1, b1, c1, d1, e1) p1 ε1 = mkTuple (a2, b2, c2, d2, e2) p2 ε2 :=
        heq1.trans heq2.symm
      dsimp [mkTuple] at h12
      simp only [Prod.mk.injEq] at h12
      exact Prod.ext h12.1 (Prod.ext h12.2.1 (Prod.ext h12.2.2.1 (Prod.ext h12.2.2.2.1 h12.2.2.2.2.1)))
    subst hu_eq
    have hn1_eq := (mem_outerDivisorTuples_iff.mp hu1).2.2
    have hn2_eq := (mem_outerDivisorTuples_iff.mp hu2).2.2
    exact hne (hn1_eq.symm.trans hn2_eq)
  rw [hpart, Finset.card_biUnion hdisj_n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hdisj_u : ((outerDivisorTuples d n) : Set (ℕ × ℕ × ℕ × ℕ × ℕ)).PairwiseDisjoint fiberSet := by
    intro u1 _ u2 _ hne
    refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
    rcases Finset.mem_image.mp ht1 with ⟨⟨p1, ε1⟩, _, heq1⟩
    rcases Finset.mem_image.mp ht2 with ⟨⟨p2, ε2⟩, _, heq2⟩
    apply hne
    rcases u1 with ⟨a1, b1, c1, d1, e1⟩
    rcases u2 with ⟨a2, b2, c2, d2, e2⟩
    have h12 := heq1.trans heq2.symm
    dsimp [mkTuple] at h12
    simp only [Prod.mk.injEq] at h12
    exact Prod.ext h12.1 (Prod.ext h12.2.1 (Prod.ext h12.2.2.1 (Prod.ext h12.2.2.2.1 h12.2.2.2.2.1)))
  dsimp only [levelSet]
  rw [Finset.card_biUnion hdisj_u, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only [fiberSet]
  have hinj : Set.InjOn (fun pe : (ℕ × ℤ) × ℤ => mkTuple u pe.1 pe.2)
      (((innerFiber d B u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 ×ˢ E : Finset ((ℕ × ℤ) × ℤ))) :
        Set ((ℕ × ℤ) × ℤ)) := by
    rintro ⟨⟨a1, b1⟩, c1⟩ _ ⟨⟨a2, b2⟩, c2⟩ _ h
    dsimp [mkTuple] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.2.2.2.2.2.1 h.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, hE_card, Nat.cast_mul]
  ring

lemma measurableSet_fiberDomain (d : ℤ) (B : ℝ) (g w₁ v₂ y₁ y₂ : ℕ) :
    MeasurableSet (fiberDomain d B g w₁ v₂ y₁ y₂) := by
  have hm1 : MeasurableSet { u : ℝ × ℝ | 0 < u.1 } :=
    measurableSet_Ioi.preimage measurable_fst
  have hm2 : MeasurableSet { u : ℝ × ℝ | ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * u.1 ^ 2 ≤ B } :=
    measurableSet_Iic.preimage
      ((continuous_const.mul (continuous_fst.pow 2)).measurable)
  have hm3 : MeasurableSet { u : ℝ × ℝ | ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) * |u.2| ≤ B } :=
    measurableSet_Iic.preimage
      ((continuous_const.mul (continuous_abs.comp continuous_snd)).measurable)
  have hm4 : MeasurableSet
      { u : ℝ × ℝ |
        |u.2 ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * u.1 ^ 4| ≤ B * ((v₂ * y₁ ^ 2 : ℕ) : ℝ) } :=
    measurableSet_Iic.preimage
      ((continuous_abs.comp
        ((continuous_snd.pow 2).sub
          (continuous_const.mul (continuous_fst.pow 4)))).measurable)
  exact hm1.inter (hm2.inter (hm3.inter hm4))

private lemma volume_preimage_prod_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    volume (Prod.map (a * ·) (b * ·) ⁻¹' s) =
      ENNReal.ofReal |a⁻¹| * ENNReal.ofReal |b⁻¹| * volume s := by
  have hmeas : Measurable (Prod.map (a * ·) (b * ·)) :=
    (measurable_const_mul a).prodMap (measurable_const_mul b)
  rw [← Measure.map_apply hmeas hs, Measure.volume_eq_prod,
    ← Measure.map_prod_map volume volume (measurable_const_mul a) (measurable_const_mul b),
    Real.map_volume_mul_left ha, Real.map_volume_mul_left hb,
    Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul, Measure.prod_apply hs]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [MeasureTheory.lintegral_const_mul _ (measurable_measure_prodMk_left hs),
    ← Measure.prod_apply hs, ← mul_assoc]

/-- Exact diagonal Haar scaling identity relating `2 · volume.real (fiberDomain ...)` to
`volume.real { t : ℝ × ℝ | archHeightDenom d t ≤ B / n }`. -/
theorem two_mul_volume_fiberDomain_eq {d : ℤ} {B : ℝ} {g w₁ v₂ y₁ y₂ : ℕ}
    (hval : IsValidOuter d g w₁ v₂ y₁ y₂)
    (hx1_le : (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) ≤ B) :
    2 * volume.real (fiberDomain d B g w₁ v₂ y₁ y₂) =
      ((g * w₁ * v₂ * y₁ : ℕ) : ℝ) * ((g * w₁ ^ 2 * v₂ ^ 2 * y₁ ^ 2 * y₂ : ℕ) : ℝ) *
        volume.real { t : ℝ × ℝ |
          archHeightDenom d t ≤ B / (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) } := by
  rcases hval with ⟨hg1, hg_dvd, hw1, _, hv2, _, hy1, hy2⟩
  set α : ℝ := ((g * w₁ * v₂ * y₁ : ℕ) : ℝ)
  set β : ℝ := ((g * w₁ ^ 2 * v₂ ^ 2 * y₁ ^ 2 * y₂ : ℕ) : ℝ)
  set n : ℝ := (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hn_pos : 0 < n := by
    dsimp [n]; exact_mod_cast (torsorX1Nat_pos hg1 hw1 hv2 hy1 hy2)
  have hd_eq : ((g : ℤ) ^ 2) * dEff d g = d := by
    unfold dEff
    apply Int.mul_ediv_cancel'
    rcases hg_dvd with ⟨k, hk⟩
    exact dvd_trans ⟨(k : ℤ) ^ 2, by push_cast [hk]; ring⟩ (sq_squarePart_dvd d)
  have hd_real : (d : ℝ) = ((g : ℝ) ^ 2) * (dEff d g : ℝ) := by exact_mod_cast hd_eq.symm
  set Apos : Set (ℝ × ℝ) := { t : ℝ × ℝ | 0 < t.1 ∧ archHeightDenom d t ≤ B / n }
  set Aneg : Set (ℝ × ℝ) := { t : ℝ × ℝ | t.1 < 0 ∧ archHeightDenom d t ≤ B / n }
  set Azero : Set (ℝ × ℝ) := { t : ℝ × ℝ | t.1 = 0 ∧ archHeightDenom d t ≤ B / n }
  set Aall : Set (ℝ × ℝ) := { t : ℝ × ℝ | archHeightDenom d t ≤ B / n }
  have hAall_meas : MeasurableSet Aall :=
    measurableSet_Iic.preimage (measurable_archHeightDenom d)
  have hApos_meas : MeasurableSet Apos :=
    (measurableSet_Ioi.preimage measurable_fst).inter hAall_meas
  have hAneg_meas : MeasurableSet Aneg :=
    (measurableSet_Iio.preimage measurable_fst).inter hAall_meas
  have hpre_pos : Prod.map (α⁻¹ * ·) (β⁻¹ * ·) ⁻¹' Apos =
      fiberDomain d B g w₁ v₂ y₁ y₂ := by
    ext ⟨u₀, u₃⟩
    simp only [Set.mem_preimage, Prod.map_apply, Apos, Set.mem_ofPred,
      archHeightDenom, fiberDomain, max_le_iff]
    have h0_iff : 0 < α⁻¹ * u₀ ↔ 0 < u₀ :=
      ⟨fun h => by have := mul_pos hα_pos h; rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at this,
       fun h => mul_pos (inv_pos.mpr hα_pos) h⟩
    have h1_le : (1 : ℝ) ≤ B / n := (one_le_div hn_pos).mpr hx1_le
    have h2_iff : (α⁻¹ * u₀) ^ 2 ≤ B / n ↔
        ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * u₀ ^ 2 ≤ B := by
      rw [le_div_iff₀ hn_pos]
      have hid : (α⁻¹ * u₀) ^ 2 * n = ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * u₀ ^ 2 := by
        dsimp [α, n, torsorX1Nat]; push_cast
        field_simp [hα_pos.ne']
      rw [hid]
    have h3_iff : |β⁻¹ * u₃| ≤ B / n ↔
        ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) * |u₃| ≤ B := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hβ_pos), le_div_iff₀ hn_pos]
      have hid : β⁻¹ * |u₃| * n = ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) * |u₃| := by
        dsimp [β, n, torsorX1Nat]; push_cast
        field_simp [hβ_pos.ne']
      rw [hid]
    have h4_iff : |(β⁻¹ * u₃) ^ 2 - (d : ℝ) * (α⁻¹ * u₀) ^ 4| ≤ B / n ↔
        |u₃ ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * u₀ ^ 4| ≤ B * ((v₂ * y₁ ^ 2 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hid_in : (β⁻¹ * u₃) ^ 2 - (d : ℝ) * (α⁻¹ * u₀) ^ 4 =
          ((n * ((v₂ * y₁ ^ 2 : ℕ) : ℝ))⁻¹) *
            (u₃ ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * u₀ ^ 4) := by
        rw [hd_real]
        dsimp [α, β, n, torsorX1Nat]; push_cast
        have hden_ne : ((v₂ * y₁ ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hα_pos.ne', hβ_pos.ne', hn_pos.ne', hden_ne]
      have hnv_pos : 0 < n * ((v₂ * y₁ ^ 2 : ℕ) : ℝ) := by positivity
      rw [hid_in, abs_mul, abs_of_pos (inv_pos.mpr hnv_pos)]
      have hden_pos : (0 : ℝ) < ((v₂ * y₁ ^ 2 : ℕ) : ℝ) := by positivity
      constructor
      · intro h
        have hm := mul_le_mul_of_nonneg_right h hden_pos.le
        have hsimp : (n * ((v₂ * y₁ ^ 2 : ℕ) : ℝ))⁻¹ *
            |u₃ ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * u₀ ^ 4| * n * ((v₂ * y₁ ^ 2 : ℕ) : ℝ) =
            |u₃ ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * u₀ ^ 4| := by
          field_simp [hnv_pos.ne']
        linarith
      · intro h
        have hm := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hden_pos.le)
        have hsimp1 : B * ((v₂ * y₁ ^ 2 : ℕ) : ℝ) * ((v₂ * y₁ ^ 2 : ℕ) : ℝ)⁻¹ = B := by
          field_simp [hden_pos.ne']
        have hsimp2 : (n * ((v₂ * y₁ ^ 2 : ℕ) : ℝ))⁻¹ *
            |u₃ ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * u₀ ^ 4| * n =
            |u₃ ^ 2 - (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * u₀ ^ 4| * ((v₂ * y₁ ^ 2 : ℕ) : ℝ)⁻¹ := by
          field_simp [hn_pos.ne', hden_pos.ne']
        linarith
    rw [h0_iff, h2_iff, h3_iff, h4_iff]
    exact ⟨fun ⟨h0, _, h2, h3, h4⟩ => ⟨h0, h2, h3, h4⟩,
      fun ⟨h0, h2, h3, h4⟩ => ⟨h0, h1_le, h2, h3, h4⟩⟩
  have hvol_fib : volume (fiberDomain d B g w₁ v₂ y₁ y₂) =
      ENNReal.ofReal α * ENNReal.ofReal β * volume Apos := by
    rw [← hpre_pos,
      volume_preimage_prod_mul (inv_ne_zero hα_pos.ne') (inv_ne_zero hβ_pos.ne') hApos_meas,
      inv_inv, inv_inv, abs_of_pos hα_pos, abs_of_pos hβ_pos]
  have hpre_neg : Prod.map ((-1 : ℝ) * ·) ((1 : ℝ) * ·) ⁻¹' Apos = Aneg := by
    ext ⟨t₂, t₃⟩
    simp only [Set.mem_preimage, Prod.map_apply, one_mul, neg_one_mul, Apos, Aneg,
      Set.mem_ofPred, archHeightDenom]
    have hneg1 : (-t₂) ^ 2 = t₂ ^ 2 := by ring
    have hneg2 : (-t₂) ^ 4 = t₂ ^ 4 := by ring
    rw [hneg1, hneg2]
    exact ⟨fun ⟨h, hm⟩ => ⟨by linarith, hm⟩, fun ⟨h, hm⟩ => ⟨by linarith, hm⟩⟩
  have hvol_neg : volume Aneg = volume Apos := by
    rw [← hpre_neg, volume_preimage_prod_mul (by norm_num) (by norm_num) hApos_meas]
    norm_num
  have hvol_zero : volume Azero = 0 := by
    have hsub : Azero ⊆ ({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      rintro ⟨t₂, t₃⟩ ⟨ht0, _⟩
      exact ⟨Set.mem_singleton_iff.mpr ht0, trivial⟩
    have h0 : volume (({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact nonpos_iff_eq_zero.mp (h0 ▸ measure_mono hsub)
  have hAall_fin : volume Aall < ⊤ := by
    set R : ℝ := B / n
    have hR_ge1 : 1 ≤ R := (one_le_div hn_pos).mpr hx1_le
    have hsub : Aall ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
      rintro ⟨t₂, t₃⟩ ht
      have ht2 : t₂ ^ 2 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
      have ht3 : |t₃| ≤ R :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht))
      have ht2_abs : |t₂| ≤ R := by
        have : t₂ ^ 2 ≤ R ^ 2 := by nlinarith
        exact abs_le.mpr (abs_le_of_sq_le_sq' this (by linarith))
      exact ⟨abs_le.mp ht2_abs, abs_le.mp ht3⟩
    have hbox_fin : volume (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (measure_mono hsub) hbox_fin
  have hApos_fin : volume Apos < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) hAall_fin
  have hvol_all : volume Aall = 2 * volume Apos := by
    have hunion : Aall = (Apos ∪ Aneg) ∪ Azero := by
      ext ⟨t₂, t₃⟩
      simp only [Aall, Apos, Aneg, Azero, Set.mem_union, Set.mem_ofPred]
      constructor
      · intro h
        rcases lt_trichotomy 0 t₂ with hp | hz | hn'
        · exact Or.inl (Or.inl ⟨hp, h⟩)
        · exact Or.inr ⟨hz.symm, h⟩
        · exact Or.inl (Or.inr ⟨hn', h⟩)
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
    have hdisj1 : Disjoint Apos Aneg :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_gt h1.1 h2.1
    have hdisj2 : Disjoint (Apos ∪ Aneg) Azero :=
      Set.disjoint_left.mpr fun _ h1 h2 => by
        rcases h1 with h | h <;> linarith [h.1, h2.1]
    have hAzero_meas : MeasurableSet Azero :=
      ((measurableSet_singleton 0).preimage measurable_fst).inter hAall_meas
    rw [hunion, measure_union hdisj2 hAzero_meas, hvol_zero, add_zero,
      measure_union hdisj1 hAneg_meas, hvol_neg, two_mul]
  rw [Measure.real, Measure.real, hvol_fib, hvol_all]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hα_pos.le, ENNReal.toReal_ofReal hβ_pos.le, ENNReal.toReal_ofNat]
  ring

/-! ### Section 2: `DecompOrdConnected` Slices and 1D Arithmetic-Progression Approximation -/

/-- Decomposition of a `1D` real set into `m` pairwise disjoint `OrdConnected` pieces. -/
def DecompOrdConnected (m : ℕ) (S : Set ℝ) : Prop :=
  ∃ I : Fin m → Set ℝ,
    (∀ i, (I i).OrdConnected) ∧
    Pairwise (fun i j => Disjoint (I i) (I j)) ∧
    S = ⋃ i, I i

private lemma ordConnected_inter_preimage_monoOn {J T : Set ℝ} {f : ℝ → ℝ}
    (hJ : J.OrdConnected) (hT : T.OrdConnected) (hf : MonotoneOn f J) :
    (J ∩ f ⁻¹' T).OrdConnected := by
  refine ⟨fun x hx z hz y hy => ⟨hJ.out hx.1 hz.1 hy, ?_⟩⟩
  exact hT.out hx.2 hz.2 ⟨hf hx.1 (hJ.out hx.1 hz.1 hy) hy.1, hf (hJ.out hx.1 hz.1 hy) hz.1 hy.2⟩

private lemma ordConnected_inter_preimage_antitoneOn {J T : Set ℝ} {f : ℝ → ℝ}
    (hJ : J.OrdConnected) (hT : T.OrdConnected) (hf : AntitoneOn f J) :
    (J ∩ f ⁻¹' T).OrdConnected := by
  refine ⟨fun x hx z hz y hy => ⟨hJ.out hx.1 hz.1 hy, ?_⟩⟩
  exact hT.out hz.2 hx.2 ⟨hf (hJ.out hx.1 hz.1 hy) hz.1 hy.2, hf hx.1 (hJ.out hx.1 hz.1 hy) hy.1⟩

private lemma decompOrdConnected_two_of_split {S A B : Set ℝ}
    (hdisj : Disjoint A B) (hcov : S ⊆ A ∪ B)
    (hA : (S ∩ A).OrdConnected) (hB : (S ∩ B).OrdConnected) :
    DecompOrdConnected 2 S := by
  refine ⟨![S ∩ A, S ∩ B], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdisj.mono Set.inter_subset_right Set.inter_subset_right
    · exact hdisj.symm.mono Set.inter_subset_right Set.inter_subset_right
    · exact (hij rfl).elim
  · ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_inter_iff]
    exact ⟨fun hx => (hcov hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩),
      fun h => h.elim And.left And.left⟩

lemma fiberDomain_subset_box {B : ℝ} (hB : 1 ≤ B) {g w₁ v₂ y₁ y₂ : ℕ}
    (hg : 1 ≤ g) (hw1 : 1 ≤ w₁) (hv2 : 1 ≤ v₂) (hy2 : 1 ≤ y₂) (d : ℤ) :
    let R₃ : ℝ := B / ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ)
    fiberDomain d B g w₁ v₂ y₁ y₂ ⊆ Set.Icc (-B) B ×ˢ Set.Icc (-R₃) R₃ := by
  intro R₃ ⟨u₀, u₃⟩ ⟨hu0_pos, hu0_sq, hu3_le, _⟩
  have hden1 : (1 : ℝ) ≤ ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hv2 (pow_pos (Nat.mul_pos hw1 hy2) 2))
  have hu0_sq_le : u₀ ^ 2 ≤ B ^ 2 := by
    have h1 : u₀ ^ 2 ≤ B := le_trans (le_mul_of_one_le_left (sq_nonneg u₀) hden1) hu0_sq
    nlinarith
  have hu0_abs : |u₀| ≤ B := abs_le.mpr (abs_le_of_sq_le_sq' hu0_sq_le (by linarith))
  have hc3_pos : (0 : ℝ) < ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) := by positivity
  have hu3_abs : |u₃| ≤ R₃ := by
    dsimp [R₃]
    rw [le_div_iff₀ hc3_pos, mul_comm]
    exact hu3_le
  exact ⟨abs_le.mp hu0_abs, abs_le.mp hu3_abs⟩

/-- Every `y₃`-slice `{ u₃ : ℝ | (u₀, u₃) ∈ fiberDomain ... }` decomposes into `≤ 2` disjoint
`OrdConnected` intervals. -/
lemma decompOrdConnected_fiberDomain_u3 (d : ℤ) (B : ℝ) (g w₁ v₂ y₁ y₂ : ℕ) (u₀ : ℝ) :
    DecompOrdConnected 2 { u₃ : ℝ | (u₀, u₃) ∈ fiberDomain d B g w₁ v₂ y₁ y₂ } := by
  set S : Set ℝ := { u₃ : ℝ | (u₀, u₃) ∈ fiberDomain d B g w₁ v₂ y₁ y₂ }
  by_cases hbase : 0 < u₀ ∧ ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * u₀ ^ 2 ≤ B
  · rcases hbase with ⟨hu0_pos, hu0_sq⟩
    have hdisj : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
      Set.disjoint_left.mpr fun z hz1 hz2 =>
        not_lt_of_ge (Set.mem_Ici.mp hz1) (Set.mem_Iio.mp hz2)
    have hcov : S ⊆ Set.Ici 0 ∪ Set.Iio 0 := fun z _ => le_or_gt 0 z
    set c₃ : ℝ := ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ)
    set R₄ : ℝ := B * ((v₂ * y₁ ^ 2 : ℕ) : ℝ)
    set A₀ : ℝ := (dEff d g : ℝ) * (y₂ : ℝ) ^ 2 * u₀ ^ 4
    refine decompOrdConnected_two_of_split hdisj hcov ?_ ?_
    · let f1 : ℝ → ℝ := fun z => c₃ * z
      let f2 : ℝ → ℝ := fun z => z ^ 2 - A₀
      have hf1 : MonotoneOn f1 (Set.Ici 0) := fun a _ b _ hab =>
        mul_le_mul_of_nonneg_left hab (by dsimp [c₃]; positivity)
      have hf2 : MonotoneOn f2 (Set.Ici 0) := fun a ha b _ hab => by
        dsimp [f2]; have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2; linarith
      have hEq : S ∩ Set.Ici 0 =
          (Set.Ici 0 ∩ f1 ⁻¹' Set.Iic B) ∩ (Set.Ici 0 ∩ f2 ⁻¹' Set.Icc (-R₄) R₄) := by
        ext z
        simp only [S, fiberDomain, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_Ici,
          Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, f1, f2, c₃, R₄, A₀]
        constructor
        · rintro ⟨⟨_, _, h3, h4⟩, hz0⟩
          rw [abs_of_nonneg hz0] at h3
          exact ⟨⟨hz0, h3⟩, ⟨hz0, abs_le.mp h4⟩⟩
        · rintro ⟨⟨hz0, h3⟩, ⟨_, h4⟩⟩
          rw [← abs_of_nonneg hz0] at h3
          exact ⟨⟨hu0_pos, hu0_sq, h3, abs_le.mpr h4⟩, hz0⟩
      rw [hEq]
      exact (ordConnected_inter_preimage_monoOn Set.ordConnected_Ici Set.ordConnected_Iic hf1).inter
        (ordConnected_inter_preimage_monoOn Set.ordConnected_Ici Set.ordConnected_Icc hf2)
    · let f1 : ℝ → ℝ := fun z => c₃ * (-z)
      let f2 : ℝ → ℝ := fun z => z ^ 2 - A₀
      have hf1 : AntitoneOn f1 (Set.Iio 0) := fun a _ b _ hab =>
        mul_le_mul_of_nonneg_left (neg_le_neg hab) (by dsimp [c₃]; positivity)
      have hf2 : AntitoneOn f2 (Set.Iio 0) := fun a _ b hb hab => by
        dsimp [f2]
        have : (-b) ^ 2 ≤ (-a) ^ 2 :=
          pow_le_pow_left₀ (by linarith [Set.mem_Iio.mp hb]) (neg_le_neg hab) 2
        nlinarith
      have hEq : S ∩ Set.Iio 0 =
          (Set.Iio 0 ∩ f1 ⁻¹' Set.Iic B) ∩ (Set.Iio 0 ∩ f2 ⁻¹' Set.Icc (-R₄) R₄) := by
        ext z
        simp only [S, fiberDomain, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_Iio,
          Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, f1, f2, c₃, R₄, A₀]
        constructor
        · rintro ⟨⟨_, _, h3, h4⟩, hz0⟩
          rw [abs_of_neg hz0] at h3
          exact ⟨⟨hz0, h3⟩, ⟨hz0, abs_le.mp h4⟩⟩
        · rintro ⟨⟨hz0, h3⟩, ⟨_, h4⟩⟩
          rw [← abs_of_neg hz0] at h3
          exact ⟨⟨hu0_pos, hu0_sq, h3, abs_le.mpr h4⟩, hz0⟩
      rw [hEq]
      exact (ordConnected_inter_preimage_antitoneOn Set.ordConnected_Iio Set.ordConnected_Iic hf1).inter
        (ordConnected_inter_preimage_antitoneOn Set.ordConnected_Iio Set.ordConnected_Icc hf2)
  · have hemp : S = ∅ := by
      ext z
      simp only [S, fiberDomain, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h0, h2, _, _⟩
      exact hbase ⟨h0, h2⟩
    rw [hemp]
    exact ⟨fun _ => ∅, fun _ => Set.ordConnected_empty,
      fun _ _ _ => disjoint_bot_left, by simp⟩

/-- Every `y₀`-slice `{ u₀ : ℝ | (u₀, u₃) ∈ fiberDomain ... }` is a single `OrdConnected` interval. -/
lemma decompOrdConnected_fiberDomain_u0 (d : ℤ) (B : ℝ) (g w₁ v₂ y₁ y₂ : ℕ) (u₃ : ℝ) :
    DecompOrdConnected 1 { u₀ : ℝ | (u₀, u₃) ∈ fiberDomain d B g w₁ v₂ y₁ y₂ } := by
  set S : Set ℝ := { u₀ : ℝ | (u₀, u₃) ∈ fiberDomain d B g w₁ v₂ y₁ y₂ }
  have hord : S.OrdConnected := by
    by_cases h3 : ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) * |u₃| ≤ B
    · set c₀ : ℝ := ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ)
      set R₄ : ℝ := B * ((v₂ * y₁ ^ 2 : ℕ) : ℝ)
      set K₄ : ℝ := (dEff d g : ℝ) * (y₂ : ℝ) ^ 2
      let f0 : ℝ → ℝ := fun z => c₀ * z ^ 2
      let f4 : ℝ → ℝ := fun z => u₃ ^ 2 - K₄ * z ^ 4
      have hf0 : MonotoneOn f0 (Set.Ioi 0) := fun a ha b _ hab =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Set.mem_Ioi.mp ha).le hab 2)
          (by dsimp [c₀]; positivity)
      have h1 : (Set.Ioi 0 ∩ f0 ⁻¹' Set.Iic B).OrdConnected :=
        ordConnected_inter_preimage_monoOn Set.ordConnected_Ioi Set.ordConnected_Iic hf0
      have h2 : (Set.Ioi 0 ∩ f4 ⁻¹' Set.Icc (-R₄) R₄).OrdConnected := by
        rcases le_or_gt 0 K₄ with hK_nn | hK_neg
        · refine ordConnected_inter_preimage_antitoneOn Set.ordConnected_Ioi Set.ordConnected_Icc ?_
          intro a ha b _ hab
          dsimp [f4]
          have : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (Set.mem_Ioi.mp ha).le hab 4
          nlinarith
        · refine ordConnected_inter_preimage_monoOn Set.ordConnected_Ioi Set.ordConnected_Icc ?_
          intro a ha b _ hab
          dsimp [f4]
          have : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (Set.mem_Ioi.mp ha).le hab 4
          nlinarith
      have hEq : S = (Set.Ioi 0 ∩ f0 ⁻¹' Set.Iic B) ∩ (Set.Ioi 0 ∩ f4 ⁻¹' Set.Icc (-R₄) R₄) := by
        ext z
        simp only [S, fiberDomain, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_Ioi,
          Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, f0, f4, c₀, R₄, K₄]
        exact ⟨fun ⟨hz, h0, _, h4⟩ => ⟨⟨hz, h0⟩, ⟨hz, abs_le.mp h4⟩⟩,
          fun ⟨⟨hz, h0⟩, ⟨_, h4⟩⟩ => ⟨hz, h0, h3, abs_le.mpr h4⟩⟩
      rw [hEq]
      exact h1.inter h2
    · have hemp : S = ∅ := by
        ext z
        simp only [S, fiberDomain, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, h3', _⟩
        exact h3 h3'
      rw [hemp]
      exact Set.ordConnected_empty
  refine ⟨fun _ => S, fun _ => hord, fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
  ext x; simp

private lemma ordConnected_measurable_and_lattice_approx {J : Set ℝ} {R : ℝ}
    (_hR : 0 ≤ R) (hJ_ord : J.OrdConnected) (hJ_sub : J ⊆ Set.Icc (-R) R) :
    MeasurableSet J ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (θ : ℝ) (B_int : Finset ℤ),
        (∀ n : ℤ, θ + (n : ℝ) * δ ∈ J → n ∈ B_int) →
          |δ * (((B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ J)).card : ℕ) : ℝ) -
            volume.real J| ≤ δ := by
  by_cases hJ_ne : J.Nonempty
  · have hJ_bddB : BddBelow J := ⟨-R, fun x hx => (hJ_sub hx).1⟩
    have hJ_bddA : BddAbove J := ⟨R, fun x hx => (hJ_sub hx).2⟩
    set a : ℝ := sInf J
    set b : ℝ := sSup J
    have hab : a ≤ b :=
      le_trans (csInf_le hJ_bddB hJ_ne.some_mem) (le_csSup hJ_bddA hJ_ne.some_mem)
    have hJ_le_Icc : J ⊆ Set.Icc a b := fun x hx => ⟨csInf_le hJ_bddB hx, le_csSup hJ_bddA hx⟩
    have hIoo_sub : Set.Ioo a b ⊆ J := by
      intro y hy
      obtain ⟨x, hxJ, hxy⟩ := (csInf_lt_iff hJ_bddB hJ_ne).mp hy.1
      obtain ⟨z, hzJ, hyz⟩ := (lt_csSup_iff hJ_bddA hJ_ne).mp hy.2
      exact hJ_ord.out hxJ hzJ ⟨hxy.le, hyz.le⟩
    have hJ_decomp : J = Set.Ioo a b ∪ (J ∩ ({a} ∪ {b})) := by
      ext y
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hy
        have ⟨hay, hyb⟩ := hJ_le_Icc hy
        rcases eq_or_lt_of_le hay with rfl | hlt1
        · exact Or.inr ⟨hy, Or.inl rfl⟩
        · rcases eq_or_lt_of_le hyb with rfl | hlt2
          · exact Or.inr ⟨hy, Or.inr rfl⟩
          · exact Or.inl ⟨hlt1, hlt2⟩
      · rintro (hy | ⟨hy, _⟩)
        · exact hIoo_sub hy
        · exact hy
    have hJa_meas : MeasurableSet (J ∩ {a}) := by
      by_cases ha : a ∈ J
      · have : J ∩ {a} = {a} := by ext y; simp [ha]
        rw [this]; exact measurableSet_singleton a
      · have : J ∩ {a} = ∅ := by ext y; simp; rintro hy rfl; exact ha hy
        rw [this]; exact MeasurableSet.empty
    have hJb_meas : MeasurableSet (J ∩ {b}) := by
      by_cases hb : b ∈ J
      · have : J ∩ {b} = {b} := by ext y; simp [hb]
        rw [this]; exact measurableSet_singleton b
      · have : J ∩ {b} = ∅ := by ext y; simp; rintro hy rfl; exact hb hy
        rw [this]; exact MeasurableSet.empty
    have hJ_meas : MeasurableSet J := by
      rw [hJ_decomp, Set.inter_union_distrib_left]
      exact measurableSet_Ioo.union (hJa_meas.union hJb_meas)
    have hJ_vol : volume J = ENNReal.ofReal (b - a) := by
      have h1 : ENNReal.ofReal (b - a) ≤ volume J := by
        rw [← Real.volume_Ioo]; exact measure_mono hIoo_sub
      have h2 : volume J ≤ ENNReal.ofReal (b - a) := by
        rw [← Real.volume_Icc]; exact measure_mono hJ_le_Icc
      exact le_antisymm h2 h1
    have hJ_vol_real : volume.real J = b - a := by
      rw [Measure.real, hJ_vol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    refine ⟨hJ_meas, fun {δ} hδ θ B_int hB_cov => ?_⟩
    rw [hJ_vol_real]
    set S_Z := B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ J)
    have hhi : δ * (S_Z.card : ℝ) ≤ (b - a) + δ := by
      by_cases hS_ne : S_Z.Nonempty
      · set nmin := S_Z.min' hS_ne
        set nmax := S_Z.max' hS_ne
        have hnmin_J : θ + (nmin : ℝ) * δ ∈ J :=
          (Finset.mem_filter.mp (Finset.min'_mem S_Z hS_ne)).2
        have hnmax_J : θ + (nmax : ℝ) * δ ∈ J :=
          (Finset.mem_filter.mp (Finset.max'_mem S_Z hS_ne)).2
        have ha_le : a ≤ θ + (nmin : ℝ) * δ := (hJ_le_Icc hnmin_J).1
        have hle_b : θ + (nmax : ℝ) * δ ≤ b := (hJ_le_Icc hnmax_J).2
        have hsub_Icc : S_Z ⊆ Finset.Icc nmin nmax := fun n hn =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S_Z n hn, Finset.le_max' S_Z n hn⟩
        have hcard_Icc : ((Finset.Icc nmin nmax).card : ℝ) = (nmax : ℝ) - (nmin : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ nmax + 1 - nmin := by
            have := Finset.min'_le S_Z nmax (Finset.max'_mem S_Z hS_ne); omega
          have hcast : ((nmax + 1 - nmin).toNat : ℤ) = nmax + 1 - nmin := Int.toNat_of_nonneg hnn
          have hr : (((nmax + 1 - nmin).toNat : ℕ) : ℝ) = ((nmax + 1 - nmin : ℤ) : ℝ) := by
            exact_mod_cast hcast
          rw [hr]; push_cast; ring
        have hcard_le : (S_Z.card : ℝ) ≤ (nmax : ℝ) - (nmin : ℝ) + 1 :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub_Icc) (le_of_eq hcard_Icc)
        calc δ * (S_Z.card : ℝ) ≤ δ * ((nmax : ℝ) - (nmin : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hcard_le hδ.le
          _ = (θ + (nmax : ℝ) * δ) - (θ + (nmin : ℝ) * δ) + δ := by ring
          _ ≤ (b - a) + δ := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.card_empty, Nat.cast_zero, mul_zero]
        linarith
    have hlo : (b - a) - δ ≤ δ * (S_Z.card : ℝ) := by
      rcases le_or_gt (b - a) δ with hsmall | hlarge
      · have : 0 ≤ δ * (S_Z.card : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
        linarith
      · set n1 : ℤ := ⌊(a - θ) / δ⌋ + 1
        set n2 : ℤ := ⌈(b - θ) / δ⌉ - 1
        have hn1_gt : (a - θ) / δ < (n1 : ℝ) := by
          dsimp [n1]; push_cast; exact Int.lt_floor_add_one _
        have hn1_le : (n1 : ℝ) ≤ (a - θ) / δ + 1 := by
          dsimp [n1]; push_cast; linarith [Int.floor_le ((a - θ) / δ)]
        have hn2_lt : (n2 : ℝ) < (b - θ) / δ := by
          dsimp [n2]; push_cast; linarith [Int.ceil_lt_add_one ((b - θ) / δ)]
        have hn2_ge : (b - θ) / δ - 1 ≤ (n2 : ℝ) := by
          dsimp [n2]; push_cast; linarith [Int.le_ceil ((b - θ) / δ)]
        have hIcc_sub : Finset.Icc n1 n2 ⊆ S_Z := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          have hn_ge : (n1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hn_le : (n : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn.2
          have ha_lt : a < θ + (n : ℝ) * δ := by
            have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hn1_gt hn_ge); linarith
          have hlt_b : θ + (n : ℝ) * δ < b := by
            have := (lt_div_iff₀ hδ).mp (lt_of_le_of_lt hn_le hn2_lt); linarith
          have hmemJ : θ + (n : ℝ) * δ ∈ J := hIoo_sub ⟨ha_lt, hlt_b⟩
          exact Finset.mem_filter.mpr ⟨hB_cov n hmemJ, hmemJ⟩
        have hn1_lt_n2 : (n1 : ℝ) - 1 < (n2 : ℝ) := by
          have hdiff_div : 1 < (b - θ) / δ - (a - θ) / δ := by
            rw [← sub_div, show (b - θ) - (a - θ) = b - a by ring]
            exact (one_lt_div hδ).mpr hlarge
          linarith
        have hn12 : n1 ≤ n2 := by
          have : n1 - 1 < n2 := by exact_mod_cast hn1_lt_n2
          omega
        have hcard_ge : (n2 : ℝ) - (n1 : ℝ) + 1 ≤ (S_Z.card : ℝ) := by
          have hcard_Icc : ((Finset.Icc n1 n2).card : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
            rw [Int.card_Icc]
            have hnn : 0 ≤ n2 + 1 - n1 := by omega
            have hcast : ((n2 + 1 - n1).toNat : ℤ) = n2 + 1 - n1 := Int.toNat_of_nonneg hnn
            have hr : (((n2 + 1 - n1).toNat : ℕ) : ℝ) = ((n2 + 1 - n1 : ℤ) : ℝ) := by
              exact_mod_cast hcast
            rw [hr]; push_cast; ring
          exact le_trans (le_of_eq hcard_Icc.symm) (by exact_mod_cast Finset.card_le_card hIcc_sub)
        have hspan : (b - a) / δ - 1 ≤ (n2 : ℝ) - (n1 : ℝ) + 1 := by
          have : (b - θ) / δ - (a - θ) / δ = (b - a) / δ := by
            rw [← sub_div, show (b - θ) - (a - θ) = b - a by ring]
          linarith
        calc (b - a) - δ = δ * ((b - a) / δ - 1) := by
              rw [mul_sub, mul_div_cancel₀ _ hδ.ne', mul_one]
          _ ≤ δ * ((n2 : ℝ) - (n1 : ℝ) + 1) := mul_le_mul_of_nonneg_left hspan hδ.le
          _ ≤ δ * (S_Z.card : ℝ) := mul_le_mul_of_nonneg_left hcard_ge hδ.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hJ_emp : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hJ_ne
    subst hJ_emp
    refine ⟨MeasurableSet.empty, fun {δ} hδ _ _ _ => ?_⟩
    simp only [Set.notMem_empty, Finset.filter_false, Finset.card_empty,
      Nat.cast_zero, mul_zero, Measure.real, measure_empty, ENNReal.toReal_zero, sub_zero, abs_zero]
    exact hδ.le

private lemma decompOrdConnected_lattice_approx {m : ℕ} {S : Set ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hS_dec : DecompOrdConnected m S) (hS_sub : S ⊆ Set.Icc (-R) R) :
    MeasurableSet S ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (θ : ℝ) (B_int : Finset ℤ),
        (∀ n : ℤ, θ + (n : ℝ) * δ ∈ S → n ∈ B_int) →
          |δ * (((B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ S)).card : ℕ) : ℝ) -
            volume.real S| ≤ (m : ℝ) * δ := by
  rcases hS_dec with ⟨I, hord, hdisj, hEq⟩
  have hI_sub : ∀ i, I i ⊆ Set.Icc (-R) R := fun i =>
    Set.Subset.trans (by rw [hEq]; exact Set.subset_iUnion I i) hS_sub
  have hI_spec := fun i => ordConnected_measurable_and_lattice_approx hR (hord i) (hI_sub i)
  have hI_meas : ∀ i, MeasurableSet (I i) := fun i => (hI_spec i).1
  have hS_meas : MeasurableSet S := by
    rw [hEq]; exact MeasurableSet.iUnion hI_meas
  have hBox_fin : volume (Set.Icc (-R) R) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hI_fin : ∀ i, volume (I i) < ⊤ := fun i =>
    lt_of_le_of_lt (measure_mono (hI_sub i)) hBox_fin
  have hvol_sum : volume.real S = ∑ i : Fin m, volume.real (I i) := by
    rw [hEq, Measure.real, measure_iUnion hdisj hI_meas,
      tsum_fintype, ENNReal.toReal_sum (fun i _ => (hI_fin i).ne)]
    rfl
  refine ⟨hS_meas, fun {δ} hδ θ B_int hB_cov => ?_⟩
  have hcard_sum :
      (((B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ S)).card : ℕ) : ℝ) =
        ∑ i : Fin m, (((B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)).card : ℕ) : ℝ) := by
    have hunion_fin :
        B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ S) =
          Finset.univ.biUnion
            (fun i : Fin m => B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, hEq,
        Set.mem_iUnion]
      exact ⟨fun ⟨hb, i, hi⟩ => ⟨i, hb, hi⟩, fun ⟨i, hb, hi⟩ => ⟨hb, i, hi⟩⟩
    have hpdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun i => B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact Set.disjoint_left.mp (hdisj hij)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hunion_fin, Finset.card_biUnion hpdisj, Nat.cast_sum]
  rw [hcard_sum, hvol_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin m, (δ * (((B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)).card : ℕ) : ℝ) -
          volume.real (I i))|
      ≤ ∑ i : Fin m, |δ * (((B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)).card : ℕ) : ℝ) -
          volume.real (I i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, δ := by
        refine Finset.sum_le_sum fun i _ => (hI_spec i).2 hδ θ B_int fun n hn =>
          hB_cov n (by rw [hEq]; exact Set.mem_iUnion.mpr ⟨i, hn⟩)
    _ = (m : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- 1D arithmetic-progression lattice approximation on a `DecompOrdConnected m` set `S ⊆ [-R, R]`. -/
lemma decompOrdConnected_ap_approx {m q : ℕ} (hq : 1 ≤ q) [NeZero q] (r : ZMod q)
    {R : ℝ} (hR : 0 ≤ R) {S : Set ℝ} (hS_dec : DecompOrdConnected m S)
    (hS_sub : S ⊆ Set.Icc (-R) R)
    (B_int : Finset ℤ) (hB_cov : ∀ n : ℤ, (n : ℝ) ∈ S → n ∈ B_int) :
    |(((B_int.filter (fun n : ℤ => (n : ZMod q) = r ∧ (n : ℝ) ∈ S)).card : ℕ) : ℝ) -
        (1 / (q : ℝ)) * volume.real S| ≤ (m : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set θ : ℝ := (r.val : ℝ)
  let Q_box : Finset ℤ := B_int.image (fun n : ℤ => (n - (r.val : ℤ)) / (q : ℤ))
  have hbij : (B_int.filter (fun n : ℤ => (n : ZMod q) = r ∧ (n : ℝ) ∈ S)).card =
      (Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)).card := by
    refine Finset.card_bij (fun n _ => (n - (r.val : ℤ)) / (q : ℤ)) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnB, hmod, hnS⟩
      have hdvd : (q : ℤ) ∣ (n - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmod, ZMod.natCast_zmod_val, sub_self]
      set t := (n - (r.val : ℤ)) / (q : ℤ)
      have hnt : n = (r.val : ℤ) + (q : ℤ) * t := by
        linarith [Int.mul_ediv_cancel' hdvd]
      have hcoord : θ + (t : ℝ) * (q : ℝ) = (n : ℝ) := by
        dsimp [θ]; rw [hnt]; push_cast; ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hnB, hcoord.symm ▸ hnS⟩
    · intro n1 hn1 n2 hn2 heq
      have hmod1 := (Finset.mem_filter.mp hn1).2.1
      have hmod2 := (Finset.mem_filter.mp hn2).2.1
      have hd1 : (q : ℤ) ∣ (n1 - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmod1, ZMod.natCast_zmod_val, sub_self]
      have hd2 : (q : ℤ) ∣ (n2 - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmod2, ZMod.natCast_zmod_val, sub_self]
      have h1 := Int.mul_ediv_cancel' hd1
      have h2 := Int.mul_ediv_cancel' hd2
      have heq' : (n1 - (r.val : ℤ)) / (q : ℤ) = (n2 - (r.val : ℤ)) / (q : ℤ) := heq
      rw [heq'] at h1
      linarith
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨_, htS⟩
      set n : ℤ := (r.val : ℤ) + (q : ℤ) * t
      have hn_real : (n : ℝ) = θ + (t : ℝ) * (q : ℝ) := by dsimp [n, θ]; push_cast; ring
      have hnS : (n : ℝ) ∈ S := hn_real.symm ▸ htS
      have hn_mod : (n : ZMod q) = r := by
        dsimp [n]; push_cast
        rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      have hn_div : (n - (r.val : ℤ)) / (q : ℤ) = t := by
        have hsub : n - (r.val : ℤ) = t * (q : ℤ) := by dsimp [n]; ring
        rw [hsub]
        exact Int.mul_ediv_cancel t (by omega : (q : ℤ) ≠ 0)
      exact ⟨n, Finset.mem_filter.mpr ⟨hB_cov n hnS, hn_mod, hnS⟩, hn_div⟩
  have hQ_cov : ∀ t : ℤ, θ + (t : ℝ) * (q : ℝ) ∈ S → t ∈ Q_box := by
    intro t htS
    set n : ℤ := (r.val : ℤ) + (q : ℤ) * t
    have hn_real : (n : ℝ) = θ + (t : ℝ) * (q : ℝ) := by dsimp [n, θ]; push_cast; ring
    have hnB : n ∈ B_int := hB_cov n (hn_real.symm ▸ htS)
    have hn_div : (n - (r.val : ℤ)) / (q : ℤ) = t := by
      have hsub : n - (r.val : ℤ) = t * (q : ℤ) := by dsimp [n]; ring
      rw [hsub]
      exact Int.mul_ediv_cancel t (by omega : (q : ℤ) ≠ 0)
    exact Finset.mem_image.mpr ⟨n, hnB, hn_div⟩
  have hlat := (decompOrdConnected_lattice_approx hR hS_dec hS_sub).2 hq_pos θ Q_box hQ_cov
  rw [hbij]
  have hmul : (q : ℝ) * (|(((Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)).card : ℕ) : ℝ) -
      (1 / (q : ℝ)) * volume.real S|) ≤ (q : ℝ) * (m : ℝ) := by
    have hsimp : (q : ℝ) * ((1 / (q : ℝ)) * volume.real S) = volume.real S := by
      field_simp [hq_pos.ne']
    calc (q : ℝ) * (|(((Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)).card : ℕ) : ℝ) -
            (1 / (q : ℝ)) * volume.real S|)
        = |(q : ℝ)| * (|(((Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)).card : ℕ) : ℝ) -
            (1 / (q : ℝ)) * volume.real S|) := by rw [abs_of_pos hq_pos]
      _ = |(q : ℝ) * (((Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)).card : ℕ) : ℝ) -
            volume.real S| := by rw [← abs_mul, mul_sub, hsimp]
      _ ≤ (m : ℝ) * (q : ℝ) := hlat
      _ = (q : ℝ) * (m : ℝ) := mul_comm _ _
  exact le_of_mul_le_mul_left hmul hq_pos

/-! ### Section 3: CRT Decoupling, Multiplicativity, and Uniform Bound of `resCountY3` -/

lemma coprime_val_iff_of_dvd {y q : ℕ} [NeZero q] (hyq : y ∣ q) (r : ZMod q) :
    Nat.Coprime y r.val ↔ ∀ z : ℤ, (z : ZMod q) = r → Nat.Coprime y z.natAbs := by
  constructor
  · intro hcop z hz
    have hdvd_q : (q : ℤ) ∣ (z - (r.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [hz, ZMod.natCast_zmod_val, sub_self]
    have hdvd_y : (y : ℤ) ∣ (z - (r.val : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hyq) hdvd_q
    refine Nat.coprime_of_dvd' fun p hp hpy hpz => ?_
    have hpz_int : (p : ℤ) ∣ z := Int.ofNat_dvd_left.mpr hpz
    have hpr_int : (p : ℤ) ∣ (r.val : ℤ) := by
      have h1 : (p : ℤ) ∣ (z - (r.val : ℤ)) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpy) hdvd_y
      have h2 := dvd_sub hpz_int h1
      simpa using h2
    have hpr : p ∣ r.val := Int.natCast_dvd_natCast.mp hpr_int
    exact hcop ▸ Nat.dvd_gcd hpy hpr
  · intro h
    have h1 := h (r.val : ℤ) (by push_cast; exact ZMod.natCast_zmod_val r)
    rwa [Int.natAbs_natCast] at h1

private lemma coprime_val_castHom {y q₁ q : ℕ} [NeZero q] [NeZero q₁]
    (hy : y ∣ q₁) (hq : q₁ ∣ q) (r : ZMod q) :
    Nat.Coprime y r.val ↔ Nat.Coprime y (ZMod.castHom hq (ZMod q₁) r).val := by
  set r₁ := ZMod.castHom hq (ZMod q₁) r
  have hr₁ : (r.val : ZMod q₁) = r₁ := by
    dsimp [r₁]; simp only [ZMod.cast_eq_val]
  constructor
  · intro h
    have hdvd : (q₁ : ℤ) ∣ ((r.val : ℤ) - (r₁.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [hr₁, ZMod.natCast_zmod_val, sub_self]
    refine Nat.coprime_of_dvd' fun p _ hpy hpr1 => ?_
    have h1 : (p : ℤ) ∣ ((r.val : ℤ) - (r₁.val : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans hpy hy)) hdvd
    have h2 : (p : ℤ) ∣ (r.val : ℤ) := by
      have := dvd_add h1 (Int.natCast_dvd_natCast.mpr hpr1)
      simpa using this
    exact h ▸ Nat.dvd_gcd hpy (Int.natCast_dvd_natCast.mp h2)
  · intro h
    have h1 := (coprime_val_iff_of_dvd hy r₁).mp h (r.val : ℤ) (by push_cast; exact hr₁)
    rwa [Int.natAbs_natCast] at h1

private lemma coprime_val_unit_mul {y q : ℕ} [NeZero q] (hyq : y ∣ q)
    (u : (ZMod q)ˣ) (r : ZMod q) :
    Nat.Coprime y ((u : ZMod q) * r).val ↔ Nat.Coprime y r.val := by
  have hstep : ∀ (v : (ZMod q)ˣ) (x : ZMod q),
      Nat.Coprime y x.val → Nat.Coprime y ((v : ZMod q) * x).val := by
    intro v x hx
    have hcop_vq : Nat.Coprime (v : ZMod q).val q :=
      (ZMod.isUnit_iff_coprime (v : ZMod q).val q).mp
        ((ZMod.natCast_zmod_val (v : ZMod q)).symm ▸ v.isUnit)
    have hcop_vy : Nat.Coprime y (v : ZMod q).val :=
      (hcop_vq.coprime_dvd_right hyq).symm
    have hcop_prod : Nat.Coprime y (((v : ZMod q).val * x.val : ℕ)) := hcop_vy.mul_right hx
    have hdvd_q : (q : ℤ) ∣ ((((v : ZMod q).val * x.val : ℕ) : ℤ) - (((v : ZMod q) * x).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
    refine Nat.coprime_of_dvd' fun p _ hpy hp_ux => ?_
    have h1 : (p : ℤ) ∣ ((((v : ZMod q).val * x.val : ℕ) : ℤ) - (((v : ZMod q) * x).val : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans hpy hyq)) hdvd_q
    have h2 : (p : ℤ) ∣ (((v : ZMod q).val * x.val : ℕ) : ℤ) := by
      have := dvd_add h1 (Int.natCast_dvd_natCast.mpr hp_ux)
      simpa using this
    exact hcop_prod ▸ Nat.dvd_gcd hpy (Int.natCast_dvd_natCast.mp h2)
  exact ⟨fun h => by simpa [← mul_assoc] using hstep u⁻¹ ((u : ZMod q) * r) h,
    hstep u r⟩

private lemma val_ringEquivCongr {a b : ℕ} (h : a = b) (r : ZMod a) :
    (ZMod.ringEquivCongr h r).val = r.val := by
  subst h
  rcases a with _ | m <;> rfl

private lemma squarefree_eq_prod_primeFactors {k : ℕ} (hk1 : 1 ≤ k) (hsf : Squarefree k) :
    ∏ p ∈ k.primeFactors, p = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk_one : k = 1
    · subst hk_one; simp
    · set p : ℕ := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk_one
      have hpk : p ∣ k := Nat.minFac_dvd k
      rcases hpk with ⟨m, hm_eq⟩
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; omega
      have hpm : ¬ (p ∣ m) := by
        rintro ⟨c, rfl⟩
        exact hp.not_isUnit (hsf p ⟨c, by rw [hm_eq]; ring⟩)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
      have hsf_m : Squarefree m := hsf.squarefree_of_dvd ⟨p, by rw [hm_eq, mul_comm]⟩
      have hm_lt : m < k := by
        rw [hm_eq]
        calc m = 1 * m := (one_mul m).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt hm_pos
      have hpf : k.primeFactors = insert p m.primeFactors := by
        rw [hm_eq, hcop.primeFactors_mul, hp.primeFactors]
        ext q; simp [Finset.mem_insert]
      have hp_notMem : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
      rw [hpf, Finset.prod_insert hp_notMem, ih m hm_lt hm_pos hsf_m, hm_eq]

private lemma prod_primes_dvd_of_forall_dvd (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ m) :
    (∏ p ∈ S, p) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT]
    have hp : p.Prime := (hS p (Finset.mem_insert_self p T)).1
    have hpm : p ∣ m := (hS p (Finset.mem_insert_self p T)).2
    have hTm : (∏ q ∈ T, q) ∣ m := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine hp.coprime_iff_not_dvd.mpr fun hdiv => ?_
      obtain ⟨q, hqT, hpq⟩ := hp.prime.exists_mem_finset_dvd hdiv
      have hq_pr : q.Prime := (hS q (Finset.mem_insert_of_mem hqT)).1
      have heq : p = q := (Nat.dvd_prime hq_pr).mp hpq |>.resolve_left hp.ne_one
      exact hpT (heq ▸ hqT)
    exact hcop.mul_dvd_of_dvd_of_dvd hpm hTm

/-- **`y₀`-Independence of the `y₃` Congruence Count**:
Whenever `Squarefree k₄`, `k₄ ∣ v₂ * w₁ * y₂`, `1 ≤ v₂`, `1 ≤ y₁`, and
`Nat.Coprime y₀ (g * w₁ * v₂ * y₁)`, the number of `r ∈ ZMod (k₄ v₂ y₁²)` with
`Nat.Coprime y₁ r.val` and `r² = dEff d g * y₀⁴ * y₂²` equals `resCountY3 d g v₂ y₁ y₂ k₄`. -/
theorem card_y3Residues_eq_resCountY3 (d : ℤ) {g w₁ v₂ y₁ y₂ y₀ k₄ : ℕ}
    (hv2 : 1 ≤ v₂) (hy1 : 1 ≤ y₁) (hk4_pos : 1 ≤ k₄) (hsf_k4 : Squarefree k₄)
    (hk4_dvd : k₄ ∣ v₂ * w₁ * y₂)
    (hcop_y0 : Nat.Coprime y₀ (g * w₁ * v₂ * y₁)) :
    let q : ℕ := k₄ * v₂ * y₁ ^ 2
    let _ : NeZero q := ⟨by positivity⟩
    ((Finset.univ : Finset (ZMod q)).filter fun r : ZMod q =>
      Nat.Coprime y₁ r.val ∧
      r ^ 2 = ((dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2 : ℤ) : ZMod q)).card =
      resCountY3 d g v₂ y₁ y₂ k₄ := by
  set M₀ : ℕ := g * w₁ * v₂ * y₁
  set Pa := k₄.primeFactors.filter (fun p => p ∣ M₀)
  set Pb := k₄.primeFactors.filter (fun p => ¬ (p ∣ M₀))
  set ka : ℕ := ∏ p ∈ Pa, p
  set kb : ℕ := ∏ p ∈ Pb, p
  have hka_kb : ka * kb = k₄ := by
    dsimp [ka, kb, Pa, Pb]
    rw [Finset.prod_filter_mul_prod_filter_not, squarefree_eq_prod_primeFactors hk4_pos hsf_k4]
  set qa : ℕ := ka * v₂ * y₁ ^ 2
  set qb : ℕ := kb
  have hqa_pos : 0 < qa := by
    have hka_pos : 0 < ka := Finset.prod_pos fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
    dsimp [qa]; positivity
  have hqb_pos : 0 < qb := Finset.prod_pos fun p hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
  set q : ℕ := k₄ * v₂ * y₁ ^ 2
  have hq_eq : q = qa * qb := by dsimp [q, qa, qb]; rw [← hka_kb]; ring
  have hq_ne : q ≠ 0 := by rw [hq_eq]; exact mul_ne_zero hqa_pos.ne' hqb_pos.ne'
  let _ : NeZero q := ⟨hq_ne⟩
  let _ : NeZero qa := ⟨hqa_pos.ne'⟩
  let _ : NeZero qb := ⟨hqb_pos.ne'⟩
  have hcop_ab : Nat.Coprime qa qb := by
    refine Nat.coprime_of_dvd' fun p hp hp_qa hp_qb => ?_
    have hp_mem_Pb : p ∈ Pb := by
      obtain ⟨x, hxPb, hpx⟩ := hp.prime.exists_mem_finset_dvd hp_qb
      have hx_pr : x.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hxPb).1).1
      have hpeq : p = x := (Nat.dvd_prime hx_pr).mp hpx |>.resolve_left hp.ne_one
      rwa [hpeq]
    have hp_not_M0 : ¬ (p ∣ M₀) := (Finset.mem_filter.mp hp_mem_Pb).2
    have hp_M0 : p ∣ M₀ := by
      rcases hp.dvd_mul.mp hp_qa with hp_kav | hp_y12
      · rcases hp.dvd_mul.mp hp_kav with hp_ka | hp_v2
        · obtain ⟨x, hxPa, hpx⟩ := hp.prime.exists_mem_finset_dvd hp_ka
          have hx_pr : x.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hxPa).1).1
          have hpeq : p = x := (Nat.dvd_prime hx_pr).mp hpx |>.resolve_left hp.ne_one
          rw [hpeq]; exact (Finset.mem_filter.mp hxPa).2
        · dsimp [M₀]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_v2 _) _
      · have hp_y1 : p ∣ y₁ := hp.dvd_of_dvd_pow hp_y12
        dsimp [M₀]; exact dvd_mul_of_dvd_right hp_y1 _
    exact (hp_not_M0 hp_M0).elim
  have hcop_y0_qa : Nat.Coprime y₀ qa := by
    refine Nat.coprime_of_dvd' fun p hp hp_y0 hp_qa => ?_
    have hp_M0 : p ∣ M₀ := by
      rcases hp.dvd_mul.mp hp_qa with hp_kav | hp_y12
      · rcases hp.dvd_mul.mp hp_kav with hp_ka | hp_v2
        · obtain ⟨x, hxPa, hpx⟩ := hp.prime.exists_mem_finset_dvd hp_ka
          have hx_pr : x.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hxPa).1).1
          have hpeq : p = x := (Nat.dvd_prime hx_pr).mp hpx |>.resolve_left hp.ne_one
          rw [hpeq]; exact (Finset.mem_filter.mp hxPa).2
        · dsimp [M₀]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_v2 _) _
      · have hp_y1 : p ∣ y₁ := hp.dvd_of_dvd_pow hp_y12
        dsimp [M₀]; exact dvd_mul_of_dvd_right hp_y1 _
    exact hcop_y0 ▸ Nat.dvd_gcd hp_y0 hp_M0
  have hqb_dvd_y2 : qb ∣ y₂ := by
    dsimp [qb, kb]
    refine prod_primes_dvd_of_forall_dvd Pb y₂ fun p hpPb => ?_
    have hp_pf := (Finset.mem_filter.mp hpPb).1
    have hp : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
    have hp_k4 : p ∣ k₄ := (Nat.mem_primeFactors.mp hp_pf).2.1
    have hp_not_M0 : ¬ (p ∣ M₀) := (Finset.mem_filter.mp hpPb).2
    have hp_prod : p ∣ v₂ * w₁ * y₂ := dvd_trans hp_k4 hk4_dvd
    have hp_not_vw : ¬ (p ∣ v₂ * w₁) := by
      intro hvw
      rcases hp.dvd_mul.mp hvw with hv | hw
      · exact hp_not_M0 (by dsimp [M₀]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _)
      · exact hp_not_M0
          (by dsimp [M₀]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw _) _) _)
    exact ⟨hp, (hp.dvd_mul.mp hp_prod).resolve_left hp_not_vw⟩
  have hy2_zero_qb : (y₂ : ZMod qb) = 0 :=
    (ZMod.natCast_eq_zero_iff y₂ qb).mpr hqb_dvd_y2
  have hu_unit : IsUnit ((y₀ ^ 2 : ℕ) : ZMod qa) :=
    (ZMod.isUnit_iff_coprime (y₀ ^ 2) qa).mpr (hcop_y0_qa.pow_left 2)
  set u : (ZMod qa)ˣ := hu_unit.unit
  have hu_coe : (u : ZMod qa) = ((y₀ : ℤ) ^ 2 : ZMod qa) := by
    have : (u : ZMod qa) = ((y₀ ^ 2 : ℕ) : ZMod qa) := IsUnit.unit_spec hu_unit
    rw [this]; push_cast; rfl
  let _ : NeZero (qa * qb) := ⟨mul_ne_zero hqa_pos.ne' hqb_pos.ne'⟩
  let e0 : ZMod q ≃+* ZMod (qa * qb) := ZMod.ringEquivCongr hq_eq
  let e1 : ZMod (qa * qb) ≃+* ZMod qa × ZMod qb := ZMod.chineseRemainder hcop_ab
  let e : ZMod q ≃+* ZMod qa × ZMod qb := e0.trans e1
  have hy1_qa : y₁ ∣ qa := ⟨ka * v₂ * y₁, by dsimp [qa]; ring⟩
  have hqa_q : qa ∣ q := ⟨qb, hq_eq⟩
  have he_fst : ∀ r : ZMod q, (e r).1 = ZMod.castHom hqa_q (ZMod qa) r := by
    intro r
    have hval_eq : (e0 r).val = r.val := val_ringEquivCongr hq_eq r
    have hcast : ((r.val : ℕ) : ZMod (qa * qb)) = e0 r := by
      rw [← hval_eq, ZMod.natCast_zmod_val]
    have h1 : (e1 (e0 r)).1 = ((r.val : ℕ) : ZMod qa) := by
      rw [← hcast]
      exact congr_arg Prod.fst (map_natCast e1 r.val)
    have h2 : ZMod.castHom hqa_q (ZMod qa) r = ((r.val : ℕ) : ZMod qa) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    exact h1.trans h2.symm
  have hq_ne' : k₄ * v₂ * y₁ ^ 2 ≠ 0 := hq_ne
  unfold resCountY3
  dsimp only
  simp only [hq_ne', ↓reduceDIte]
  symm
  let Φ : ZMod q → ZMod q := fun r =>
    e.symm ((u : ZMod qa) * (e r).1, (e r).2)
  let Ψ : ZMod q → ZMod q := fun r =>
    e.symm (((u⁻¹ : (ZMod qa)ˣ) : ZMod qa) * (e r).1, (e r).2)
  have hΨΦ : ∀ r : ZMod q, Ψ (Φ r) = r := fun r => by
    dsimp [Φ, Ψ]
    rw [e.apply_symm_apply, ← mul_assoc, Units.inv_mul, one_mul, Prod.mk.eta, e.symm_apply_apply]
  have hΦΨ : ∀ r : ZMod q, Φ (Ψ r) = r := fun r => by
    dsimp [Φ, Ψ]
    rw [e.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul, Prod.mk.eta, e.symm_apply_apply]
  refine Finset.card_bij (fun r _ => Φ r) ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hcop_r, hsq_r⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [coprime_val_castHom hy1_qa hqa_q (Φ r), ← he_fst (Φ r)]
      dsimp [Φ]; rw [e.apply_symm_apply, coprime_val_unit_mul hy1_qa u, he_fst r,
        ← coprime_val_castHom hy1_qa hqa_q r]
      exact hcop_r
    · apply e.injective
      rw [map_pow]
      dsimp [Φ]; rw [e.apply_symm_apply]
      have hmap_r := congr_arg e hsq_r
      rw [map_pow, map_intCast] at hmap_r
      have hr1 : ((e r).1) ^ 2 = ((dEff d g * (y₂ : ℤ) ^ 2 : ℤ) : ZMod qa) := by
        simpa using congr_arg Prod.fst hmap_r
      have hr2 : ((e r).2) ^ 2 = 0 := by
        have h := congr_arg Prod.snd hmap_r
        dsimp at h
        push_cast at h
        rw [hy2_zero_qb, zero_pow two_ne_zero, mul_zero] at h
        exact h
      rw [map_intCast]
      ext
      · dsimp
        calc ((u : ZMod qa) * (e r).1) ^ 2
            = (u : ZMod qa) ^ 2 * ((e r).1) ^ 2 := by ring
          _ = (((y₀ : ℤ) ^ 2 : ZMod qa)) ^ 2 * ((dEff d g * (y₂ : ℤ) ^ 2 : ℤ) : ZMod qa) := by
                rw [hu_coe, hr1]
          _ = ((dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2 : ℤ) : ZMod qa) := by
                push_cast; ring
      · dsimp
        rw [hr2]
        push_cast
        rw [hy2_zero_qb, zero_pow two_ne_zero, mul_zero]
  · intro r1 _ r2 _ heq
    have := congr_arg Ψ heq
    rwa [hΨΦ, hΨΦ] at this
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hcop_r, hsq_r⟩
    refine ⟨Ψ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hΦΨ r⟩
    · rw [coprime_val_castHom hy1_qa hqa_q (Ψ r), ← he_fst (Ψ r)]
      dsimp [Ψ]; rw [e.apply_symm_apply, coprime_val_unit_mul hy1_qa u⁻¹, he_fst r,
        ← coprime_val_castHom hy1_qa hqa_q r]
      exact hcop_r
    · apply e.injective
      rw [map_pow]
      dsimp [Ψ]; rw [e.apply_symm_apply]
      have hmap_r := congr_arg e hsq_r
      rw [map_pow, map_intCast] at hmap_r
      have hr1 : ((e r).1) ^ 2 = ((dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2 : ℤ) : ZMod qa) := by
        simpa using congr_arg Prod.fst hmap_r
      have hr2 : ((e r).2) ^ 2 = 0 := by
        have h := congr_arg Prod.snd hmap_r
        dsimp at h; push_cast at h
        rw [hy2_zero_qb, zero_pow two_ne_zero, mul_zero] at h
        exact h
      rw [map_intCast]
      ext
      · dsimp
        have hu2 : (u : ZMod qa) ^ 2 = ((y₀ : ℤ) ^ 4 : ZMod qa) := by
          rw [hu_coe]; ring
        have hinv2 : (((u⁻¹ : (ZMod qa)ˣ) : ZMod qa)) ^ 2 * ((y₀ : ℤ) ^ 4 : ZMod qa) = 1 := by
          rw [← hu2, ← mul_pow, Units.inv_mul, one_pow]
        calc (((u⁻¹ : (ZMod qa)ˣ) : ZMod qa) * (e r).1) ^ 2
            = (((u⁻¹ : (ZMod qa)ˣ) : ZMod qa)) ^ 2 * ((e r).1) ^ 2 := by ring
          _ = (((u⁻¹ : (ZMod qa)ˣ) : ZMod qa)) ^ 2 *
                ((dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2 : ℤ) : ZMod qa) := by rw [hr1]
          _ = ((((u⁻¹ : (ZMod qa)ˣ) : ZMod qa)) ^ 2 * ((y₀ : ℤ) ^ 4 : ZMod qa)) *
                ((dEff d g * (y₂ : ℤ) ^ 2 : ℤ) : ZMod qa) := by push_cast; ring
          _ = ((dEff d g * (y₂ : ℤ) ^ 2 : ℤ) : ZMod qa) := by rw [hinv2, one_mul]
      · dsimp
        rw [hr2]; push_cast
        rw [hy2_zero_qb, zero_pow two_ne_zero, mul_zero]

/-- Coprime multiplicativity of `resCountY3` across pairwise coprime parameter blocks. -/
theorem resCountY3_mul_of_coprime (d : ℤ)
    {g₁ v₂₁ y₁₁ y₂₁ k₄₁ g₂ v₂₂ y₁₂ y₂₂ k₄₂ : ℕ}
    (hg12 : g₁ * g₂ ∣ squarePart d)
    (hcop : Nat.Coprime (g₁ * v₂₁ * y₁₁ * y₂₁ * k₄₁) (g₂ * v₂₂ * y₁₂ * y₂₂ * k₄₂)) :
    resCountY3 d (g₁ * g₂) (v₂₁ * v₂₂) (y₁₁ * y₁₂) (y₂₁ * y₂₂) (k₄₁ * k₄₂) =
      resCountY3 d g₁ v₂₁ y₁₁ y₂₁ k₄₁ * resCountY3 d g₂ v₂₂ y₁₂ y₂₂ k₄₂ := by
  set q₁ : ℕ := k₄₁ * v₂₁ * y₁₁ ^ 2
  set q₂ : ℕ := k₄₂ * v₂₂ * y₁₂ ^ 2
  by_cases hq1 : q₁ = 0
  · have hq1' : k₄₁ * v₂₁ * y₁₁ ^ 2 = 0 := hq1
    have hq12 : (k₄₁ * k₄₂) * (v₂₁ * v₂₂) * (y₁₁ * y₁₂) ^ 2 = 0 := by
      have : (k₄₁ * k₄₂) * (v₂₁ * v₂₂) * (y₁₁ * y₁₂) ^ 2 = q₁ * q₂ := by dsimp [q₁, q₂]; ring
      rw [this, hq1, zero_mul]
    unfold resCountY3; dsimp only; simp only [hq12, hq1', ↓reduceDIte, zero_mul]
  by_cases hq2 : q₂ = 0
  · have hq2' : k₄₂ * v₂₂ * y₁₂ ^ 2 = 0 := hq2
    have hq12 : (k₄₁ * k₄₂) * (v₂₁ * v₂₂) * (y₁₁ * y₁₂) ^ 2 = 0 := by
      have : (k₄₁ * k₄₂) * (v₂₁ * v₂₂) * (y₁₁ * y₁₂) ^ 2 = q₁ * q₂ := by dsimp [q₁, q₂]; ring
      rw [this, hq2, mul_zero]
    unfold resCountY3; dsimp only; simp only [hq12, hq2', ↓reduceDIte, mul_zero]
  set q : ℕ := (k₄₁ * k₄₂) * (v₂₁ * v₂₂) * (y₁₁ * y₁₂) ^ 2
  have hq_eq : q = q₁ * q₂ := by dsimp [q, q₁, q₂]; ring
  have hq_ne : q ≠ 0 := hq_eq ▸ mul_ne_zero hq1 hq2
  let _ : NeZero q₁ := ⟨hq1⟩
  let _ : NeZero q₂ := ⟨hq2⟩
  let _ : NeZero q := ⟨hq_ne⟩
  let _ : NeZero (q₁ * q₂) := ⟨mul_ne_zero hq1 hq2⟩
  have hdvd_A1 : q₁ ∣ (g₁ * v₂₁ * y₁₁ * y₂₁ * k₄₁) ^ 2 :=
    ⟨g₁ ^ 2 * v₂₁ * y₂₁ ^ 2 * k₄₁, by dsimp [q₁]; ring⟩
  have hdvd_A2 : q₂ ∣ (g₂ * v₂₂ * y₁₂ * y₂₂ * k₄₂) ^ 2 :=
    ⟨g₂ ^ 2 * v₂₂ * y₂₂ ^ 2 * k₄₂, by dsimp [q₂]; ring⟩
  have hcop_A2 : Nat.Coprime ((g₁ * v₂₁ * y₁₁ * y₂₁ * k₄₁) ^ 2)
      ((g₂ * v₂₂ * y₁₂ * y₂₂ * k₄₂) ^ 2) := hcop.pow 2 2
  have hcop_q : Nat.Coprime q₁ q₂ :=
    (hcop_A2.coprime_dvd_left hdvd_A1).coprime_dvd_right hdvd_A2
  have hcop_g2_q1 : Nat.Coprime g₂ q₁ :=
    ((hcop.coprime_dvd_right (by exact ⟨v₂₂ * y₁₂ * y₂₂ * k₄₂, by ring⟩)).pow_left 2
      |>.coprime_dvd_left hdvd_A1).symm
  have hcop_y22_q1 : Nat.Coprime y₂₂ q₁ :=
    ((hcop.coprime_dvd_right (by exact ⟨g₂ * v₂₂ * y₁₂ * k₄₂, by ring⟩)).pow_left 2
      |>.coprime_dvd_left hdvd_A1).symm
  have hcop_g1_q2 : Nat.Coprime g₁ q₂ :=
    (hcop.coprime_dvd_left (by exact ⟨v₂₁ * y₁₁ * y₂₁ * k₄₁, by ring⟩)).pow_right 2
      |>.coprime_dvd_right hdvd_A2
  have hcop_y21_q2 : Nat.Coprime y₂₁ q₂ :=
    (hcop.coprime_dvd_left (by exact ⟨g₁ * v₂₁ * y₁₁ * k₄₁, by ring⟩)).pow_right 2
      |>.coprime_dvd_right hdvd_A2
  have hug2 : IsUnit (g₂ : ZMod q₁) := (ZMod.isUnit_iff_coprime g₂ q₁).mpr hcop_g2_q1
  have huy22 : IsUnit (y₂₂ : ZMod q₁) := (ZMod.isUnit_iff_coprime y₂₂ q₁).mpr hcop_y22_q1
  have hug1 : IsUnit (g₁ : ZMod q₂) := (ZMod.isUnit_iff_coprime g₁ q₂).mpr hcop_g1_q2
  have huy21 : IsUnit (y₂₁ : ZMod q₂) := (ZMod.isUnit_iff_coprime y₂₁ q₂).mpr hcop_y21_q2
  set u₁ : (ZMod q₁)ˣ := hug2.unit * (huy22.unit)⁻¹
  set u₂ : (ZMod q₂)ˣ := hug1.unit * (huy21.unit)⁻¹
  have hd_g12 : ((g₁ * g₂ : ℕ) : ℤ) ^ 2 * dEff d (g₁ * g₂) = d := by
    unfold dEff
    apply Int.mul_ediv_cancel'
    rcases hg12 with ⟨k, hk⟩
    exact dvd_trans ⟨(k : ℤ) ^ 2, by push_cast [hk]; ring⟩ (sq_squarePart_dvd d)
  have hdEff1 : dEff d g₁ = (g₂ : ℤ) ^ 2 * dEff d (g₁ * g₂) := by
    unfold dEff
    have hg10 : g₁ ≠ 0 := by
      intro h0
      have hd0 : 0 ∣ squarePart d := by rw [h0, zero_mul] at hg12; exact hg12
      have hsp := squarePart_pos d
      rw [zero_dvd_iff] at hd0; omega
    have hg1_ne : ((g₁ : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg10)
    have hrew : d = ((g₁ : ℤ) ^ 2) * ((g₂ : ℤ) ^ 2 * (d / (((g₁ * g₂ : ℕ) : ℤ) ^ 2))) := by
      calc d = ((g₁ * g₂ : ℕ) : ℤ) ^ 2 * dEff d (g₁ * g₂) := hd_g12.symm
        _ = ((g₁ : ℤ) ^ 2) * ((g₂ : ℤ) ^ 2 * (d / (((g₁ * g₂ : ℕ) : ℤ) ^ 2))) := by
            unfold dEff; push_cast; ring
    conv_lhs => rw [hrew]
    exact Int.mul_ediv_cancel_left _ hg1_ne
  have hdEff2 : dEff d g₂ = (g₁ : ℤ) ^ 2 * dEff d (g₁ * g₂) := by
    unfold dEff
    have hg20 : g₂ ≠ 0 := by
      intro h0
      have hd0 : 0 ∣ squarePart d := by rw [h0, mul_zero] at hg12; exact hg12
      have hsp := squarePart_pos d
      rw [zero_dvd_iff] at hd0; omega
    have hg2_ne : ((g₂ : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg20)
    have hrew : d = ((g₂ : ℤ) ^ 2) * ((g₁ : ℤ) ^ 2 * (d / (((g₁ * g₂ : ℕ) : ℤ) ^ 2))) := by
      calc d = ((g₁ * g₂ : ℕ) : ℤ) ^ 2 * dEff d (g₁ * g₂) := hd_g12.symm
        _ = ((g₂ : ℤ) ^ 2) * ((g₁ : ℤ) ^ 2 * (d / (((g₁ * g₂ : ℕ) : ℤ) ^ 2))) := by
            unfold dEff; push_cast; ring
    conv_lhs => rw [hrew]
    exact Int.mul_ediv_cancel_left _ hg2_ne
  let e : ZMod q ≃+* ZMod q₁ × ZMod q₂ :=
    (ZMod.ringEquivCongr hq_eq).trans (ZMod.chineseRemainder hcop_q)
  have hy11_q1 : y₁₁ ∣ q₁ := ⟨k₄₁ * v₂₁ * y₁₁, by dsimp [q₁]; ring⟩
  have hy12_q2 : y₁₂ ∣ q₂ := ⟨k₄₂ * v₂₂ * y₁₂, by dsimp [q₂]; ring⟩
  have hq1_q : q₁ ∣ q := ⟨q₂, hq_eq⟩
  have hq2_q : q₂ ∣ q := ⟨q₁, by rw [hq_eq, mul_comm]⟩
  have he_fst : ∀ r : ZMod q, (e r).1 = ZMod.castHom hq1_q (ZMod q₁) r := by
    intro r
    have hval_eq : (ZMod.ringEquivCongr hq_eq r).val = r.val := val_ringEquivCongr hq_eq r
    have hcast : ((r.val : ℕ) : ZMod (q₁ * q₂)) = ZMod.ringEquivCongr hq_eq r := by
      rw [← hval_eq, ZMod.natCast_zmod_val]
    have h1 : ((ZMod.chineseRemainder hcop_q) (ZMod.ringEquivCongr hq_eq r)).1 =
        ((r.val : ℕ) : ZMod q₁) := by
      rw [← hcast]; exact congr_arg Prod.fst (map_natCast (ZMod.chineseRemainder hcop_q) r.val)
    exact h1.trans (by rw [ZMod.castHom_apply, ZMod.cast_eq_val])
  have he_snd : ∀ r : ZMod q, (e r).2 = ZMod.castHom hq2_q (ZMod q₂) r := by
    intro r
    have hval_eq : (ZMod.ringEquivCongr hq_eq r).val = r.val := val_ringEquivCongr hq_eq r
    have hcast : ((r.val : ℕ) : ZMod (q₁ * q₂)) = ZMod.ringEquivCongr hq_eq r := by
      rw [← hval_eq, ZMod.natCast_zmod_val]
    have h1 : ((ZMod.chineseRemainder hcop_q) (ZMod.ringEquivCongr hq_eq r)).2 =
        ((r.val : ℕ) : ZMod q₂) := by
      rw [← hcast]; exact congr_arg Prod.snd (map_natCast (ZMod.chineseRemainder hcop_q) r.val)
    exact h1.trans (by rw [ZMod.castHom_apply, ZMod.cast_eq_val])
  have hq_ne' : (k₄₁ * k₄₂) * (v₂₁ * v₂₂) * (y₁₁ * y₁₂) ^ 2 ≠ 0 := hq_ne
  have hq1' : k₄₁ * v₂₁ * y₁₁ ^ 2 ≠ 0 := hq1
  have hq2' : k₄₂ * v₂₂ * y₁₂ ^ 2 ≠ 0 := hq2
  unfold resCountY3; dsimp only
  simp only [hq_ne', hq1', hq2', ↓reduceDIte, ← Finset.card_product]
  refine Finset.card_bij (fun r _ => ((u₁ : ZMod q₁) * (e r).1, (u₂ : ZMod q₂) * (e r).2)) ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hcop_r, hsq_r⟩
    rw [Nat.coprime_mul_iff_left] at hcop_r
    have hc1 : Nat.Coprime y₁₁ (e r).1.val := by
      rw [he_fst r, ← coprime_val_castHom hy11_q1 hq1_q r]; exact hcop_r.1
    have hc2 : Nat.Coprime y₁₂ (e r).2.val := by
      rw [he_snd r, ← coprime_val_castHom hy12_q2 hq2_q r]; exact hcop_r.2
    have hmap := congr_arg e hsq_r
    rw [map_pow, map_intCast] at hmap
    have hs1 : ((e r).1) ^ 2 = ((dEff d (g₁ * g₂) * ((y₂₁ * y₂₂ : ℕ) : ℤ) ^ 2 : ℤ) : ZMod q₁) := by
      simpa using congr_arg Prod.fst hmap
    have hs2 : ((e r).2) ^ 2 = ((dEff d (g₁ * g₂) * ((y₂₁ * y₂₂ : ℕ) : ℤ) ^ 2 : ℤ) : ZMod q₂) := by
      simpa using congr_arg Prod.snd hmap
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rwa [coprime_val_unit_mul hy11_q1 u₁]
    · have hu1_coe : (u₁ : ZMod q₁) = (g₂ : ZMod q₁) * ((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) := rfl
      have hy22_cancel : (((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) ^ 2 * ((y₂₂ : ZMod q₁) ^ 2) = 1 := by
        have hmul : (((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) * (y₂₂ : ZMod q₁) = 1 :=
          (congr_arg (((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * ·)
            (IsUnit.unit_spec huy22).symm).trans (Units.inv_mul _)
        calc (((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) ^ 2 * ((y₂₂ : ZMod q₁) ^ 2)
            = ((((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) * (y₂₂ : ZMod q₁)) ^ 2 := by ring
          _ = 1 := by rw [hmul, one_pow]
      calc ((u₁ : ZMod q₁) * (e r).1) ^ 2
          = (u₁ : ZMod q₁) ^ 2 * ((e r).1) ^ 2 := by ring
        _ = (g₂ : ZMod q₁) ^ 2 * ((((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) ^ 2 *
              ((y₂₂ : ZMod q₁) ^ 2)) *
              ((dEff d (g₁ * g₂) * (y₂₁ : ℤ) ^ 2 : ℤ) : ZMod q₁) := by
              rw [hu1_coe, hs1]; push_cast; ring
        _ = ((dEff d g₁ * (y₂₁ : ℤ) ^ 2 : ℤ) : ZMod q₁) := by
              rw [hy22_cancel, mul_one, hdEff1]; push_cast; ring
    · rwa [coprime_val_unit_mul hy12_q2 u₂]
    · have hu2_coe : (u₂ : ZMod q₂) = (g₁ : ZMod q₂) * ((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) := rfl
      have hy21_cancel : (((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) ^ 2 * ((y₂₁ : ZMod q₂) ^ 2) = 1 := by
        have hmul : (((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) * (y₂₁ : ZMod q₂) = 1 :=
          (congr_arg (((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * ·)
            (IsUnit.unit_spec huy21).symm).trans (Units.inv_mul _)
        calc (((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) ^ 2 * ((y₂₁ : ZMod q₂) ^ 2)
            = ((((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) * (y₂₁ : ZMod q₂)) ^ 2 := by ring
          _ = 1 := by rw [hmul, one_pow]
      calc ((u₂ : ZMod q₂) * (e r).2) ^ 2
          = (u₂ : ZMod q₂) ^ 2 * ((e r).2) ^ 2 := by ring
        _ = (g₁ : ZMod q₂) ^ 2 * ((((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) ^ 2 *
              ((y₂₁ : ZMod q₂) ^ 2)) *
              ((dEff d (g₁ * g₂) * (y₂₂ : ℤ) ^ 2 : ℤ) : ZMod q₂) := by
              rw [hu2_coe, hs2]; push_cast; ring
        _ = ((dEff d g₂ * (y₂₂ : ℤ) ^ 2 : ℤ) : ZMod q₂) := by
              rw [hy21_cancel, mul_one, hdEff2]; push_cast; ring
  · intro r1 _ r2 _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    apply e.injective
    exact Prod.ext (u₁.isUnit.mul_left_cancel h1) (u₂.isUnit.mul_left_cancel h2)
  · rintro ⟨s₁, s₂⟩ hs
    rcases Finset.mem_product.mp hs with ⟨hs1, hs2⟩
    rcases Finset.mem_filter.mp hs1 with ⟨_, hc1, hsq1⟩
    rcases Finset.mem_filter.mp hs2 with ⟨_, hc2, hsq2⟩
    set r : ZMod q := e.symm (((u₁⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * s₁,
      ((u₂⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * s₂)
    have her : e r = (((u₁⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * s₁,
        ((u₂⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * s₂) := e.apply_symm_apply _
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [Nat.coprime_mul_iff_left]
      have h1 : Nat.Coprime y₁₁ r.val := by
        rw [coprime_val_castHom hy11_q1 hq1_q r, ← he_fst r, her]
        dsimp; rwa [coprime_val_unit_mul hy11_q1 u₁⁻¹]
      have h2 : Nat.Coprime y₁₂ r.val := by
        rw [coprime_val_castHom hy12_q2 hq2_q r, ← he_snd r, her]
        dsimp; rwa [coprime_val_unit_mul hy12_q2 u₂⁻¹]
      exact ⟨h1, h2⟩
    · apply e.injective
      rw [map_pow, her, map_intCast]
      ext
      · dsimp
        have hu1_inv : ((u₁⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) =
            (((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) * (y₂₂ : ZMod q₁) := by
          have hmul : (u₁ : ZMod q₁) * ((((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) * (y₂₂ : ZMod q₁)) = 1 := by
            dsimp [u₁]
            have h1 : (hug2.unit : ZMod q₁) * ((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) = 1 := Units.mul_inv _
            have h2 : (((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) * (y₂₂ : ZMod q₁) = 1 :=
              (congr_arg (((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * ·)
                (IsUnit.unit_spec huy22).symm).trans (Units.inv_mul _)
            calc (((hug2.unit * huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) *
                    (((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * (y₂₂ : ZMod q₁))
                = ((hug2.unit : ZMod q₁) * ((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) *
                    ((((huy22.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) * (y₂₂ : ZMod q₁)) := by
                    rw [Units.val_mul]; ring
              _ = 1 := by rw [h1, h2, one_mul]
          exact u₁.isUnit.mul_left_cancel (by rw [Units.mul_inv, hmul])
        have hg2_cancel : (((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) ^ 2 * ((g₂ : ZMod q₁) ^ 2) = 1 := by
          have hmul : (((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) * (g₂ : ZMod q₁) = 1 :=
            (congr_arg (((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * ·)
              (IsUnit.unit_spec hug2).symm).trans (Units.inv_mul _)
          calc (((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) ^ 2 * ((g₂ : ZMod q₁) ^ 2)
              = ((((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) * (g₂ : ZMod q₁)) ^ 2 := by ring
            _ = 1 := by rw [hmul, one_pow]
        calc (((u₁⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * s₁) ^ 2
            = (((u₁⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) ^ 2 * s₁ ^ 2 := by ring
          _ = ((((hug2.unit⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) ^ 2 * ((g₂ : ZMod q₁) ^ 2)) *
                ((dEff d (g₁ * g₂) * ((y₂₁ * y₂₂ : ℕ) : ℤ) ^ 2 : ℤ) : ZMod q₁) := by
                rw [hu1_inv, hsq1, hdEff1]; push_cast; ring
          _ = ((dEff d (g₁ * g₂) * ((y₂₁ * y₂₂ : ℕ) : ℤ) ^ 2 : ℤ) : ZMod q₁) := by
                rw [hg2_cancel, one_mul]
      · dsimp
        have hu2_inv : ((u₂⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) =
            (((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) * (y₂₁ : ZMod q₂) := by
          have hmul : (u₂ : ZMod q₂) * ((((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) * (y₂₁ : ZMod q₂)) = 1 := by
            dsimp [u₂]
            have h1 : (hug1.unit : ZMod q₂) * ((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) = 1 := Units.mul_inv _
            have h2 : (((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) * (y₂₁ : ZMod q₂) = 1 :=
              (congr_arg (((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * ·)
                (IsUnit.unit_spec huy21).symm).trans (Units.inv_mul _)
            calc (((hug1.unit * huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) *
                    (((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * (y₂₁ : ZMod q₂))
                = ((hug1.unit : ZMod q₂) * ((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) *
                    ((((huy21.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) * (y₂₁ : ZMod q₂)) := by
                    rw [Units.val_mul]; ring
              _ = 1 := by rw [h1, h2, one_mul]
          exact u₂.isUnit.mul_left_cancel (by rw [Units.mul_inv, hmul])
        have hg1_cancel : (((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) ^ 2 * ((g₁ : ZMod q₂) ^ 2) = 1 := by
          have hmul : (((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) * (g₁ : ZMod q₂) = 1 :=
            (congr_arg (((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * ·)
              (IsUnit.unit_spec hug1).symm).trans (Units.inv_mul _)
          calc (((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) ^ 2 * ((g₁ : ZMod q₂) ^ 2)
              = ((((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) * (g₁ : ZMod q₂)) ^ 2 := by ring
            _ = 1 := by rw [hmul, one_pow]
        calc (((u₂⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * s₂) ^ 2
            = (((u₂⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) ^ 2 * s₂ ^ 2 := by ring
          _ = ((((hug1.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) ^ 2 * ((g₁ : ZMod q₂) ^ 2)) *
                ((dEff d (g₁ * g₂) * ((y₂₁ * y₂₂ : ℕ) : ℤ) ^ 2 : ℤ) : ZMod q₂) := by
                rw [hu2_inv, hsq2, hdEff2]; push_cast; ring
          _ = ((dEff d (g₁ * g₂) * ((y₂₁ * y₂₂ : ℕ) : ℤ) ^ 2 : ℤ) : ZMod q₂) := by
                rw [hg1_cancel, one_mul]
    · rw [her]
      dsimp
      rw [← mul_assoc, Units.mul_inv, one_mul, ← mul_assoc, Units.mul_inv, one_mul]

/-- General bijection `(m.divisors ×ˢ n.divisors) ≃ (m * n).divisors` for coprime `m, n`. -/
lemma sum_divisors_coprime_mul {m n : ℕ} (hcop : Nat.Coprime m n) (F : ℕ → ℝ) :
    ∑ k ∈ (m * n).divisors, F k =
      ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, F (a * b) := by
  by_cases hm0 : m = 0
  · simp [hm0]
  by_cases hn0 : n = 0
  · simp [hn0]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun ab _ => ab.1 * ab.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Nat.mem_divisors] at ha hb ⊢
    exact ⟨mul_dvd_mul ha.1 hb.1, mul_ne_zero hm0 hn0⟩
  · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
    rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
    rw [Nat.mem_divisors] at ha1 hb1 ha2 hb2
    have hcop_b1_m : Nat.Coprime b1 m := (hcop.coprime_dvd_right hb1.1).symm
    have hcop_b2_m : Nat.Coprime b2 m := (hcop.coprime_dvd_right hb2.1).symm
    have hgcd1 : Nat.gcd (a1 * b1) m = a1 := by
      rw [mul_comm, hcop_b1_m.gcd_mul_left_cancel a1, Nat.gcd_eq_left ha1.1]
    have hgcd2 : Nat.gcd (a2 * b2) m = a2 := by
      rw [mul_comm, hcop_b2_m.gcd_mul_left_cancel a2, Nat.gcd_eq_left ha2.1]
    have ha_eq : a1 = a2 := by dsimp at heq; rw [← hgcd1, heq, hgcd2]
    subst ha_eq
    have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos ha1.1 (Nat.pos_of_ne_zero hm0)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha1_pos heq)
  · intro k hk
    rw [Nat.mem_divisors] at hk
    refine ⟨(Nat.gcd k m, Nat.gcd k n),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k m, hm0⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn0⟩⟩, ?_⟩
    rw [← hcop.gcd_mul k, Nat.gcd_eq_left hk.1]
  · rintro ⟨a, b⟩ _; rfl

lemma coprimeDensity_one : coprimeDensity 1 = 1 := by
  simp [coprimeDensity]

lemma coprimeDensity_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    coprimeDensity (m * n) = coprimeDensity m * coprimeDensity n := by
  unfold coprimeDensity
  rw [sum_divisors_coprime_mul hcop, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hcop_ab : Nat.Coprime a b :=
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hb)
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop_ab]
  push_cast; ring

lemma coprimeDensity_prime_pow {p k : ℕ} (hp : p.Prime) :
    coprimeDensity (p ^ k) = if k = 0 then 1 else 1 - (p : ℝ)⁻¹ := by
  unfold coprimeDensity
  rw [Nat.sum_divisors_prime_pow hp]
  rcases k with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, moebius_apply_one, Int.cast_one, Nat.cast_one, div_one]
    rcases k with _ | k
    · rw [Finset.sum_range_one, zero_add, pow_one, moebius_apply_prime hp]; push_cast; ring
    · rw [Finset.sum_range_succ']
      simp only [zero_add, pow_one, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
      have hzero : ∑ x ∈ Finset.range (k + 1),
          (μ (p ^ (x + 1 + 1)) : ℝ) / ((p ^ (x + 1 + 1) : ℕ) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hmu0 : μ (p ^ (x + 1 + 1)) = 0 :=
          moebius_apply_prime_pow hp (by omega)
        rw [hmu0, Int.cast_zero, zero_div]
      rw [hzero, zero_add]
      ring

lemma sieveFactorX4_mul_of_coprime (d : ℤ)
    {g₁ w₁₁ v₂₁ y₁₁ y₂₁ g₂ w₁₂ v₂₂ y₁₂ y₂₂ : ℕ}
    (hg12 : g₁ * g₂ ∣ squarePart d)
    (hcop : Nat.Coprime (g₁ * w₁₁ * v₂₁ * y₁₁ * y₂₁) (g₂ * w₁₂ * v₂₂ * y₁₂ * y₂₂)) :
    sieveFactorX4 d (g₁ * g₂) (w₁₁ * w₁₂) (v₂₁ * v₂₂) (y₁₁ * y₁₂) (y₂₁ * y₂₂) =
      sieveFactorX4 d g₁ w₁₁ v₂₁ y₁₁ y₂₁ * sieveFactorX4 d g₂ w₁₂ v₂₂ y₁₂ y₂₂ := by
  unfold sieveFactorX4
  have hrew : (v₂₁ * v₂₂) * (w₁₁ * w₁₂) * (y₂₁ * y₂₂) =
      (v₂₁ * w₁₁ * y₂₁) * (v₂₂ * w₁₂ * y₂₂) := by ring
  have hcop_vwy : Nat.Coprime (v₂₁ * w₁₁ * y₂₁) (v₂₂ * w₁₂ * y₂₂) :=
    (hcop.coprime_dvd_left ⟨g₁ * y₁₁, by ring⟩).coprime_dvd_right ⟨g₂ * y₁₂, by ring⟩
  rw [hrew, sum_divisors_coprime_mul hcop_vwy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 hk1 => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 hk2 => ?_
  have hk1_dvd : k1 ∣ g₁ * w₁₁ * v₂₁ * y₁₁ * y₂₁ :=
    dvd_trans (Nat.dvd_of_mem_divisors hk1) ⟨g₁ * y₁₁, by ring⟩
  have hk2_dvd : k2 ∣ g₂ * w₁₂ * v₂₂ * y₁₂ * y₂₂ :=
    dvd_trans (Nat.dvd_of_mem_divisors hk2) ⟨g₂ * y₁₂, by ring⟩
  have hcop_k : Nat.Coprime k1 k2 :=
    (hcop.coprime_dvd_left hk1_dvd).coprime_dvd_right hk2_dvd
  have hcop_res : Nat.Coprime (g₁ * v₂₁ * y₁₁ * y₂₁ * k1) (g₂ * v₂₂ * y₁₂ * y₂₂ * k2) := by
    have h1 : g₁ * v₂₁ * y₁₁ * y₂₁ * k1 ∣ (g₁ * w₁₁ * v₂₁ * y₁₁ * y₂₁) ^ 2 := by
      rcases hk1_dvd with ⟨c1, hc1⟩
      refine ⟨w₁₁ * c1, ?_⟩
      calc (g₁ * w₁₁ * v₂₁ * y₁₁ * y₂₁) ^ 2
          = (g₁ * v₂₁ * y₁₁ * y₂₁) * w₁₁ * (g₁ * w₁₁ * v₂₁ * y₁₁ * y₂₁) := by ring
        _ = (g₁ * v₂₁ * y₁₁ * y₂₁) * w₁₁ * (k1 * c1) := by rw [hc1]
        _ = (g₁ * v₂₁ * y₁₁ * y₂₁ * k1) * (w₁₁ * c1) := by ring
    have h2 : g₂ * v₂₂ * y₁₂ * y₂₂ * k2 ∣ (g₂ * w₁₂ * v₂₂ * y₁₂ * y₂₂) ^ 2 := by
      rcases hk2_dvd with ⟨c2, hc2⟩
      refine ⟨w₁₂ * c2, ?_⟩
      calc (g₂ * w₁₂ * v₂₂ * y₁₂ * y₂₂) ^ 2
          = (g₂ * v₂₂ * y₁₂ * y₂₂) * w₁₂ * (g₂ * w₁₂ * v₂₂ * y₁₂ * y₂₂) := by ring
        _ = (g₂ * v₂₂ * y₁₂ * y₂₂) * w₁₂ * (k2 * c2) := by rw [hc2]
        _ = (g₂ * v₂₂ * y₁₂ * y₂₂ * k2) * (w₁₂ * c2) := by ring
    exact ((hcop.pow 2 2).coprime_dvd_left h1).coprime_dvd_right h2
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop_k,
    resCountY3_mul_of_coprime d hg12 hcop_res]
  push_cast; ring

lemma outerTupleWeight_mul_of_coprime (d : ℤ)
    {g₁ w₁₁ v₂₁ y₁₁ y₂₁ g₂ w₁₂ v₂₂ y₁₂ y₂₂ : ℕ}
    (hg12 : g₁ * g₂ ∣ squarePart d)
    (hcop : Nat.Coprime (g₁ * w₁₁ * v₂₁ * y₁₁ * y₂₁) (g₂ * w₁₂ * v₂₂ * y₁₂ * y₂₂)) :
    outerTupleWeight d (g₁ * g₂) (w₁₁ * w₁₂) (v₂₁ * v₂₂) (y₁₁ * y₁₂) (y₂₁ * y₂₂) =
      outerTupleWeight d g₁ w₁₁ v₂₁ y₁₁ y₂₁ * outerTupleWeight d g₂ w₁₂ v₂₂ y₁₂ y₂₂ := by
  unfold outerTupleWeight
  have hrew0 : (g₁ * g₂) * (w₁₁ * w₁₂) * (v₂₁ * v₂₂) * (y₁₁ * y₁₂) =
      (g₁ * w₁₁ * v₂₁ * y₁₁) * (g₂ * w₁₂ * v₂₂ * y₁₂) := by ring
  have hcop0 : Nat.Coprime (g₁ * w₁₁ * v₂₁ * y₁₁) (g₂ * w₁₂ * v₂₂ * y₁₂) :=
    (hcop.coprime_dvd_left ⟨y₂₁, by ring⟩).coprime_dvd_right ⟨y₂₂, by ring⟩
  rw [hrew0, coprimeDensity_mul_of_coprime hcop0,
    sieveFactorX4_mul_of_coprime d hg12 hcop]
  push_cast; ring

theorem torsorCoeff_one (d : ℤ) : torsorCoeff d 1 = 1 := by
  have hset : outerDivisorTuples d 1 = {(1, 1, 1, 1, 1)} := by
    ext ⟨g, w₁, v₂, y₁, y₂⟩
    rw [mem_outerDivisorTuples_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨hg1, _, hw1, _, hv2, _, hy1, hy2⟩, hxn⟩
      dsimp only at hg1 hw1 hv2 hy1 hy2 hxn
      unfold torsorX1Nat at hxn
      have hg_eq : g = 1 := by
        have : g ^ 2 ∣ 1 := ⟨w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2, by rw [← hxn]; ring⟩
        have := Nat.eq_one_of_dvd_one this; nlinarith
      have hw_eq : w₁ = 1 := by
        have : w₁ ^ 4 ∣ 1 := ⟨g ^ 2 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2, by rw [← hxn]; ring⟩
        have h1 := Nat.eq_one_of_dvd_one this
        by_contra hne; have : 2 ≤ w₁ := by omega
        have : 16 ≤ w₁ ^ 4 := Nat.pow_le_pow_left this 4; omega
      have hv_eq : v₂ = 1 := by
        have : v₂ ^ 3 ∣ 1 := ⟨g ^ 2 * w₁ ^ 4 * y₁ ^ 2 * y₂ ^ 2, by rw [← hxn]; ring⟩
        have h1 := Nat.eq_one_of_dvd_one this
        by_contra hne; have : 2 ≤ v₂ := by omega
        have : 8 ≤ v₂ ^ 3 := Nat.pow_le_pow_left this 3; omega
      have hy1_eq : y₁ = 1 := by
        have : y₁ ^ 2 ∣ 1 := ⟨g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₂ ^ 2, by rw [← hxn]; ring⟩
        have := Nat.eq_one_of_dvd_one this; nlinarith
      have hy2_eq : y₂ = 1 := by
        have : y₂ ^ 2 ∣ 1 := ⟨g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2, by rw [← hxn]; ring⟩
        have := Nat.eq_one_of_dvd_one this; nlinarith
      simp [hg_eq, hw_eq, hv_eq, hy1_eq, hy2_eq]
    · intro h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨le_rfl, ⟨le_rfl, one_dvd _, le_rfl, Nat.coprime_one_left _, le_rfl,
        squarefree_one, le_rfl, le_rfl⟩, ?_⟩
      simp [torsorX1Nat]
  unfold torsorCoeff
  rw [hset, Finset.sum_singleton]
  have hres1 : resCountY3 d 1 1 1 1 1 = 1 := by
    unfold resCountY3; dsimp only
    have hne : 1 * 1 * 1 ^ 2 ≠ 0 := by norm_num
    simp only [hne, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · refine le_trans (Finset.card_filter_le _ _) ?_
      rw [Finset.card_univ, ZMod.card]; norm_num
    · refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.coprime_one_left _, ?_⟩⟩
      rw [zero_pow two_ne_zero]
      symm
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
  unfold outerTupleWeight sieveFactorX4
  simp only [mul_one, Nat.divisors_one, Finset.sum_singleton, coprimeDensity_one,
    hres1, Nat.cast_one, div_one, moebius_apply_one, Int.cast_one]

/-- Coprime multiplicativity of `torsorCoeff d` (`C_d(m₁ m₂) = C_d(m₁) C_d(m₂)` for `gcd(m₁, m₂) = 1`). -/
theorem torsorCoeff_mul_of_coprime (d : ℤ) {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) :
    torsorCoeff d (m₁ * m₂) = torsorCoeff d m₁ * torsorCoeff d m₂ := by
  by_cases hm1 : m₁ = 0
  · simp [hm1, torsorCoeff, outerDivisorTuples]
  by_cases hm2 : m₂ = 0
  · simp [hm2, torsorCoeff, outerDivisorTuples]
  have hm1_pos : 1 ≤ m₁ := Nat.pos_of_ne_zero hm1
  have hm2_pos : 1 ≤ m₂ := Nat.pos_of_ne_zero hm2
  unfold torsorCoeff
  rw [Finset.sum_mul]
  calc ∑ u ∈ outerDivisorTuples d (m₁ * m₂),
          outerTupleWeight d u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2
      = ∑ u1 ∈ outerDivisorTuples d m₁,
          ∑ u2 ∈ outerDivisorTuples d m₂,
            outerTupleWeight d u1.1 u1.2.1 u1.2.2.1 u1.2.2.2.1 u1.2.2.2.2 *
              outerTupleWeight d u2.1 u2.2.1 u2.2.2.1 u2.2.2.2.1 u2.2.2.2.2 := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij
          (fun p _ => (p.1.1 * p.2.1, p.1.2.1 * p.2.2.1, p.1.2.2.1 * p.2.2.2.1,
            p.1.2.2.2.1 * p.2.2.2.2.1, p.1.2.2.2.2 * p.2.2.2.2.2)) ?_ ?_ ?_ ?_
        · rintro ⟨⟨g1, w11, v21, y11, y21⟩, ⟨g2, w12, v22, y12, y22⟩⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hu1, hu2⟩
          rcases mem_outerDivisorTuples_iff.mp hu1 with
            ⟨_, ⟨hg1_1, hg1_d, hw11_1, hcw11, hv21_1, hsf1, hy11_1, hy21_1⟩, hxn1⟩
          rcases mem_outerDivisorTuples_iff.mp hu2 with
            ⟨_, ⟨hg2_1, hg2_d, hw12_1, hcw12, hv22_1, hsf2, hy12_1, hy22_1⟩, hxn2⟩
          have hdg1 : g1 ∣ m₁ := ⟨g1 * w11 ^ 4 * v21 ^ 3 * y11 ^ 2 * y21 ^ 2, by rw [← hxn1]; unfold torsorX1Nat; ring⟩
          have hdg2 : g2 ∣ m₂ := ⟨g2 * w12 ^ 4 * v22 ^ 3 * y12 ^ 2 * y22 ^ 2, by rw [← hxn2]; unfold torsorX1Nat; ring⟩
          have hdv21 : v21 ∣ m₁ := ⟨g1 ^ 2 * w11 ^ 4 * v21 ^ 2 * y11 ^ 2 * y21 ^ 2, by rw [← hxn1]; unfold torsorX1Nat; ring⟩
          have hdv22 : v22 ∣ m₂ := ⟨g2 ^ 2 * w12 ^ 4 * v22 ^ 2 * y12 ^ 2 * y22 ^ 2, by rw [← hxn2]; unfold torsorX1Nat; ring⟩
          have hcop_g : Nat.Coprime g1 g2 := (hcop.coprime_dvd_left hdg1).coprime_dvd_right hdg2
          have hcop_v : Nat.Coprime v21 v22 := (hcop.coprime_dvd_left hdv21).coprime_dvd_right hdv22
          have hg12_dvd : g1 * g2 ∣ squarePart d := hcop_g.mul_dvd_of_dvd_of_dvd hg1_d hg2_d
          set qsd : ℕ := squarePart d / (g1 * g2)
          have hsd_eq : squarePart d = g1 * g2 * qsd := (Nat.mul_div_cancel' hg12_dvd).symm
          have hsd_g1 : squarePart d / g1 = g2 * qsd := by
            rw [hsd_eq, mul_assoc, Nat.mul_div_cancel_left _ hg1_1]
          have hsd_g2 : squarePart d / g2 = g1 * qsd := by
            have : g1 * g2 * qsd = g2 * (g1 * qsd) := by ring
            rw [hsd_eq, this, Nat.mul_div_cancel_left _ hg2_1]
          rw [hsd_g1] at hcw11
          rw [hsd_g2] at hcw12
          have hcw12_all : Nat.Coprime (w11 * w12) qsd :=
            (hcw11.coprime_dvd_right (dvd_mul_left qsd g2)).mul_left
              (hcw12.coprime_dvd_right (dvd_mul_left qsd g1))
          refine mem_outerDivisorTuples_iff.mpr ⟨Nat.mul_pos hm1_pos hm2_pos,
            ⟨Nat.mul_pos hg1_1 hg2_1, hg12_dvd, Nat.mul_pos hw11_1 hw12_1, hcw12_all,
             Nat.mul_pos hv21_1 hv22_1, (Nat.squarefree_mul hcop_v).mpr ⟨hsf1, hsf2⟩,
             Nat.mul_pos hy11_1 hy12_1, Nat.mul_pos hy21_1 hy22_1⟩, ?_⟩
          calc torsorX1Nat (g1 * g2) (w11 * w12) (v21 * v22) (y11 * y12) (y21 * y22)
              = torsorX1Nat g1 w11 v21 y11 y21 * torsorX1Nat g2 w12 v22 y12 y22 := by
                unfold torsorX1Nat; ring
            _ = m₁ * m₂ := by rw [hxn1, hxn2]
        · rintro ⟨⟨g1, w11, v21, y11, y21⟩, ⟨g2, w12, v22, y12, y22⟩⟩ h1
            ⟨⟨g1', w11', v21', y11', y21'⟩, ⟨g2', w12', v22', y12', y22'⟩⟩ h2 heq
          dsimp only at heq
          simp only [Prod.mk.injEq] at heq
          rcases Finset.mem_product.mp h1 with ⟨hu1, hu2⟩
          rcases Finset.mem_product.mp h2 with ⟨hu1', hu2'⟩
          have hrecover : ∀ {a1 a2 b1 b2 : ℕ}, a1 ∣ m₁ → a2 ∣ m₂ → b1 ∣ m₁ → b2 ∣ m₂ →
              a1 * a2 = b1 * b2 → a1 = b1 ∧ a2 = b2 := by
            intro a1 a2 b1 b2 ha1 ha2 hb1 hb2 hab
            have hc_a2 : Nat.Coprime a2 m₁ := (hcop.coprime_dvd_right ha2).symm
            have hc_b2 : Nat.Coprime b2 m₁ := (hcop.coprime_dvd_right hb2).symm
            have hg_a : Nat.gcd (a1 * a2) m₁ = a1 := by
              rw [mul_comm, hc_a2.gcd_mul_left_cancel a1, Nat.gcd_eq_left ha1]
            have hg_b : Nat.gcd (b1 * b2) m₁ = b1 := by
              rw [mul_comm, hc_b2.gcd_mul_left_cancel b1, Nat.gcd_eq_left hb1]
            have ha_eq : a1 = b1 := by rw [← hg_a, hab, hg_b]
            subst ha_eq
            have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos ha1 hm1_pos
            exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha1_pos hab⟩
          unfold outerDivisorTuples at hu1 hu2 hu1' hu2'
          simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hu1 hu2 hu1' hu2'
          rcases hrecover hu1.1.1.1 hu2.1.1.1 hu1'.1.1.1 hu2'.1.1.1 heq.1 with ⟨rfl, rfl⟩
          rcases hrecover hu1.1.2.1.1 hu2.1.2.1.1 hu1'.1.2.1.1 hu2'.1.2.1.1 heq.2.1 with ⟨rfl, rfl⟩
          rcases hrecover hu1.1.2.2.1.1 hu2.1.2.2.1.1 hu1'.1.2.2.1.1 hu2'.1.2.2.1.1 heq.2.2.1 with ⟨rfl, rfl⟩
          rcases hrecover hu1.1.2.2.2.1.1 hu2.1.2.2.2.1.1 hu1'.1.2.2.2.1.1 hu2'.1.2.2.2.1.1 heq.2.2.2.1 with ⟨rfl, rfl⟩
          rcases hrecover hu1.1.2.2.2.2.1 hu2.1.2.2.2.2.1 hu1'.1.2.2.2.2.1 hu2'.1.2.2.2.2.1 heq.2.2.2.2 with ⟨rfl, rfl⟩
          rfl
        · rintro ⟨g, w₁, v₂, y₁, y₂⟩ hu
          rcases mem_outerDivisorTuples_iff.mp hu with
            ⟨_, ⟨hg_1, hg_d, hw1_1, hcw1, hv2_1, hsf_v2, hy1_1, hy2_1⟩, hxn⟩
          have hdg : g ∣ m₁ * m₂ := ⟨g * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2, by rw [← hxn]; unfold torsorX1Nat; ring⟩
          have hdw1 : w₁ ∣ m₁ * m₂ := ⟨g ^ 2 * w₁ ^ 3 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2, by rw [← hxn]; unfold torsorX1Nat; ring⟩
          have hdv2 : v₂ ∣ m₁ * m₂ := ⟨g ^ 2 * w₁ ^ 4 * v₂ ^ 2 * y₁ ^ 2 * y₂ ^ 2, by rw [← hxn]; unfold torsorX1Nat; ring⟩
          have hdy1 : y₁ ∣ m₁ * m₂ := ⟨g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ * y₂ ^ 2, by rw [← hxn]; unfold torsorX1Nat; ring⟩
          have hdy2 : y₂ ∣ m₁ * m₂ := ⟨g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂, by rw [← hxn]; unfold torsorX1Nat; ring⟩
          set g1 := Nat.gcd g m₁; set g2 := Nat.gcd g m₂
          set w11 := Nat.gcd w₁ m₁; set w12 := Nat.gcd w₁ m₂
          set v21 := Nat.gcd v₂ m₁; set v22 := Nat.gcd v₂ m₂
          set y11 := Nat.gcd y₁ m₁; set y12 := Nat.gcd y₁ m₂
          set y21 := Nat.gcd y₂ m₁; set y22 := Nat.gcd y₂ m₂
          have hg_eq : g1 * g2 = g := by dsimp [g1, g2]; rw [← hcop.gcd_mul g, Nat.gcd_eq_left hdg]
          have hw_eq : w11 * w12 = w₁ := by dsimp [w11, w12]; rw [← hcop.gcd_mul w₁, Nat.gcd_eq_left hdw1]
          have hv_eq : v21 * v22 = v₂ := by dsimp [v21, v22]; rw [← hcop.gcd_mul v₂, Nat.gcd_eq_left hdv2]
          have hy1_eq : y11 * y12 = y₁ := by dsimp [y11, y12]; rw [← hcop.gcd_mul y₁, Nat.gcd_eq_left hdy1]
          have hy2_eq : y21 * y22 = y₂ := by dsimp [y21, y22]; rw [← hcop.gcd_mul y₂, Nat.gcd_eq_left hdy2]
          have hcop_v : Nat.Coprime v21 v22 :=
            (hcop.coprime_dvd_left (Nat.gcd_dvd_right v₂ m₁)).coprime_dvd_right (Nat.gcd_dvd_right v₂ m₂)
          rcases (Nat.squarefree_mul hcop_v).mp (hv_eq ▸ hsf_v2) with ⟨hsf1, hsf2⟩
          set qsd : ℕ := squarePart d / g
          have hsd_eq : squarePart d = g1 * g2 * qsd := by
            rw [hg_eq]; exact (Nat.mul_div_cancel' hg_d).symm
          have hg1_pos : 1 ≤ g1 := Nat.gcd_pos_of_pos_left m₁ hg_1
          have hg2_pos : 1 ≤ g2 := Nat.gcd_pos_of_pos_left m₂ hg_1
          have hsd_g1 : squarePart d / g1 = g2 * qsd := by
            rw [hsd_eq, mul_assoc, Nat.mul_div_cancel_left _ hg1_pos]
          have hsd_g2 : squarePart d / g2 = g1 * qsd := by
            have : g1 * g2 * qsd = g2 * (g1 * qsd) := by ring
            rw [hsd_eq, this, Nat.mul_div_cancel_left _ hg2_pos]
          have hcw11 : Nat.Coprime w11 (squarePart d / g1) := by
            rw [hsd_g1]
            have hc1 : Nat.Coprime w11 g2 :=
              (hcop.coprime_dvd_left (Nat.gcd_dvd_right w₁ m₁)).coprime_dvd_right (Nat.gcd_dvd_right g m₂)
            have hc2 : Nat.Coprime w11 qsd :=
              hcw1.coprime_dvd_left (hw_eq ▸ dvd_mul_right w11 w12)
            exact hc1.mul_right hc2
          have hcw12 : Nat.Coprime w12 (squarePart d / g2) := by
            rw [hsd_g2]
            have hc1 : Nat.Coprime w12 g1 :=
              ((hcop.coprime_dvd_left (Nat.gcd_dvd_right g m₁)).coprime_dvd_right (Nat.gcd_dvd_right w₁ m₂)).symm
            have hc2 : Nat.Coprime w12 qsd :=
              hcw1.coprime_dvd_left (hw_eq ▸ dvd_mul_left w12 w11)
            exact hc1.mul_right hc2
          have hX1_1_dvd : torsorX1Nat g1 w11 v21 y11 y21 ∣ m₁ := by
            have hprod : torsorX1Nat g1 w11 v21 y11 y21 * torsorX1Nat g2 w12 v22 y12 y22 = m₁ * m₂ := by
              calc torsorX1Nat g1 w11 v21 y11 y21 * torsorX1Nat g2 w12 v22 y12 y22
                  = torsorX1Nat (g1 * g2) (w11 * w12) (v21 * v22) (y11 * y12) (y21 * y22) := by
                    unfold torsorX1Nat; ring
                _ = m₁ * m₂ := by rw [hg_eq, hw_eq, hv_eq, hy1_eq, hy2_eq, hxn]
            have hd12 : torsorX1Nat g1 w11 v21 y11 y21 ∣ m₁ * m₂ := ⟨_, hprod.symm⟩
            have hc_X1_m2 : Nat.Coprime (torsorX1Nat g1 w11 v21 y11 y21) m₂ := by
              unfold torsorX1Nat
              have c1 : Nat.Coprime g1 m₂ := hcop.coprime_dvd_left (Nat.gcd_dvd_right g m₁)
              have c2 : Nat.Coprime w11 m₂ := hcop.coprime_dvd_left (Nat.gcd_dvd_right w₁ m₁)
              have c3 : Nat.Coprime v21 m₂ := hcop.coprime_dvd_left (Nat.gcd_dvd_right v₂ m₁)
              have c4 : Nat.Coprime y11 m₂ := hcop.coprime_dvd_left (Nat.gcd_dvd_right y₁ m₁)
              have c5 : Nat.Coprime y21 m₂ := hcop.coprime_dvd_left (Nat.gcd_dvd_right y₂ m₁)
              exact ((((c1.pow_left 2).mul_left (c2.pow_left 4)).mul_left (c3.pow_left 3)).mul_left
                (c4.pow_left 2)).mul_left (c5.pow_left 2)
            exact hc_X1_m2.dvd_of_dvd_mul_right hd12
          have hX1_2_dvd : torsorX1Nat g2 w12 v22 y12 y22 ∣ m₂ := by
            have hprod : torsorX1Nat g1 w11 v21 y11 y21 * torsorX1Nat g2 w12 v22 y12 y22 = m₁ * m₂ := by
              calc torsorX1Nat g1 w11 v21 y11 y21 * torsorX1Nat g2 w12 v22 y12 y22
                  = torsorX1Nat (g1 * g2) (w11 * w12) (v21 * v22) (y11 * y12) (y21 * y22) := by
                    unfold torsorX1Nat; ring
                _ = m₁ * m₂ := by rw [hg_eq, hw_eq, hv_eq, hy1_eq, hy2_eq, hxn]
            have hd12 : torsorX1Nat g2 w12 v22 y12 y22 ∣ m₁ * m₂ :=
              ⟨torsorX1Nat g1 w11 v21 y11 y21, by rw [← hprod, mul_comm]⟩
            have hc_X2_m1 : Nat.Coprime (torsorX1Nat g2 w12 v22 y12 y22) m₁ := by
              unfold torsorX1Nat
              have c1 : Nat.Coprime g2 m₁ := (hcop.coprime_dvd_right (Nat.gcd_dvd_right g m₂)).symm
              have c2 : Nat.Coprime w12 m₁ := (hcop.coprime_dvd_right (Nat.gcd_dvd_right w₁ m₂)).symm
              have c3 : Nat.Coprime v22 m₁ := (hcop.coprime_dvd_right (Nat.gcd_dvd_right v₂ m₂)).symm
              have c4 : Nat.Coprime y12 m₁ := (hcop.coprime_dvd_right (Nat.gcd_dvd_right y₁ m₂)).symm
              have c5 : Nat.Coprime y22 m₁ := (hcop.coprime_dvd_right (Nat.gcd_dvd_right y₂ m₂)).symm
              exact ((((c1.pow_left 2).mul_left (c2.pow_left 4)).mul_left (c3.pow_left 3)).mul_left
                (c4.pow_left 2)).mul_left (c5.pow_left 2)
            exact hc_X2_m1.dvd_of_dvd_mul_left hd12
          have hX1_eqs : torsorX1Nat g1 w11 v21 y11 y21 = m₁ ∧
              torsorX1Nat g2 w12 v22 y12 y22 = m₂ := by
            have hprod : torsorX1Nat g1 w11 v21 y11 y21 * torsorX1Nat g2 w12 v22 y12 y22 = m₁ * m₂ := by
              calc torsorX1Nat g1 w11 v21 y11 y21 * torsorX1Nat g2 w12 v22 y12 y22
                  = torsorX1Nat (g1 * g2) (w11 * w12) (v21 * v22) (y11 * y12) (y21 * y22) := by
                    unfold torsorX1Nat; ring
                _ = m₁ * m₂ := by rw [hg_eq, hw_eq, hv_eq, hy1_eq, hy2_eq, hxn]
            have hle1 : torsorX1Nat g1 w11 v21 y11 y21 ≤ m₁ := Nat.le_of_dvd hm1_pos hX1_1_dvd
            have hle2 : torsorX1Nat g2 w12 v22 y12 y22 ≤ m₂ := Nat.le_of_dvd hm2_pos hX1_2_dvd
            have h1 : torsorX1Nat g1 w11 v21 y11 y21 = m₁ := by
              by_contra hne
              have hlt : torsorX1Nat g1 w11 v21 y11 y21 < m₁ := lt_of_le_of_ne hle1 hne
              have : torsorX1Nat g1 w11 v21 y11 y21 * torsorX1Nat g2 w12 v22 y12 y22 < m₁ * m₂ :=
                lt_of_le_of_lt (Nat.mul_le_mul_left _ hle2) (Nat.mul_lt_mul_of_pos_right hlt hm2_pos)
              omega
            have h2 : torsorX1Nat g2 w12 v22 y12 y22 = m₂ := by
              rw [h1] at hprod; exact Nat.eq_of_mul_eq_mul_left hm1_pos hprod
            exact ⟨h1, h2⟩
          refine ⟨((g1, w11, v21, y11, y21), (g2, w12, v22, y12, y22)),
            Finset.mem_product.mpr ⟨mem_outerDivisorTuples_iff.mpr ⟨hm1_pos,
              ⟨hg1_pos, dvd_trans (Nat.gcd_dvd_left g m₁) hg_d,
               Nat.gcd_pos_of_pos_left m₁ hw1_1, hcw11,
               Nat.gcd_pos_of_pos_left m₁ hv2_1, hsf1,
               Nat.gcd_pos_of_pos_left m₁ hy1_1, Nat.gcd_pos_of_pos_left m₁ hy2_1⟩, hX1_eqs.1⟩,
            mem_outerDivisorTuples_iff.mpr ⟨hm2_pos,
              ⟨hg2_pos, dvd_trans (Nat.gcd_dvd_left g m₂) hg_d,
               Nat.gcd_pos_of_pos_left m₂ hw1_1, hcw12,
               Nat.gcd_pos_of_pos_left m₂ hv2_1, hsf2,
               Nat.gcd_pos_of_pos_left m₂ hy1_1, Nat.gcd_pos_of_pos_left m₂ hy2_1⟩, hX1_eqs.2⟩⟩, ?_⟩
          dsimp
          rw [hg_eq, hw_eq, hv_eq, hy1_eq, hy2_eq]
        · rintro ⟨⟨g1, w11, v21, y11, y21⟩, ⟨g2, w12, v22, y12, y22⟩⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hu1, hu2⟩
          rcases mem_outerDivisorTuples_iff.mp hu1 with ⟨_, hval1, _⟩
          rcases mem_outerDivisorTuples_iff.mp hu2 with ⟨_, hval2, _⟩
          unfold outerDivisorTuples at hu1 hu2
          simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hu1 hu2
          have h1 : g1 * w11 * v21 * y11 * y21 ∣ m₁ ^ 5 := by
            have : m₁ ^ 5 = m₁ * m₁ * m₁ * m₁ * m₁ := by ring
            rw [this]
            exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hu1.1.1.1 hu1.1.2.1.1)
              hu1.1.2.2.1.1) hu1.1.2.2.2.1.1) hu1.1.2.2.2.2.1
          have h2 : g2 * w12 * v22 * y12 * y22 ∣ m₂ ^ 5 := by
            have : m₂ ^ 5 = m₂ * m₂ * m₂ * m₂ * m₂ := by ring
            rw [this]
            exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hu2.1.1.1 hu2.1.2.1.1)
              hu2.1.2.2.1.1) hu2.1.2.2.2.1.1) hu2.1.2.2.2.2.1
          have hcop_u : Nat.Coprime (g1 * w11 * v21 * y11 * y21) (g2 * w12 * v22 * y12 * y22) :=
            ((hcop.pow 5 5).coprime_dvd_left h1).coprime_dvd_right h2
          have hcop_g : Nat.Coprime g1 g2 :=
            (hcop.coprime_dvd_left hu1.1.1.1).coprime_dvd_right hu2.1.1.1
          dsimp only
          exact (outerTupleWeight_mul_of_coprime d
            (hcop_g.mul_dvd_of_dvd_of_dvd hval1.2.1 hval2.2.1) hcop_u).symm
    _ = ∑ u1 ∈ outerDivisorTuples d m₁,
          outerTupleWeight d u1.1 u1.2.1 u1.2.2.1 u1.2.2.2.1 u1.2.2.2.2 *
            ∑ u2 ∈ outerDivisorTuples d m₂,
              outerTupleWeight d u2.1 u2.2.1 u2.2.2.1 u2.2.2.2.1 u2.2.2.2.2 := by
        refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

/-- Local prime-exponent weight matching `outerTupleWeight d (p^eg) (p^ew1) (p^ev2) (p^ey1) (p^ey2)`
for `ev2 ≤ 1`. -/
def localExponentWeight (d : ℤ) (p eg ew1 ev2 ey1 ey2 : ℕ) : ℝ :=
  (1 / ((p : ℝ) ^ (ew1 + ev2 + ey1 + ey2))) *
    (if eg + ew1 + ev2 + ey1 = 0 then 1 else 1 - (p : ℝ)⁻¹) *
    ((resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) 1 : ℝ) -
      if ew1 + ev2 + ey2 = 0 then 0
      else (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) p : ℝ) / (p : ℝ))

lemma outerTupleWeight_prime_pow_eq (d : ℤ) {p : ℕ} (hp : p.Prime)
    (eg ew1 ev2 ey1 ey2 : ℕ) :
    outerTupleWeight d (p ^ eg) (p ^ ew1) (p ^ ev2) (p ^ ey1) (p ^ ey2) =
      localExponentWeight d p eg ew1 ev2 ey1 ey2 := by
  unfold outerTupleWeight localExponentWeight
  have h1 : ((p ^ ew1 * p ^ ev2 * p ^ ey1 * p ^ ey2 : ℕ) : ℝ) =
      (p : ℝ) ^ (ew1 + ev2 + ey1 + ey2) := by
    push_cast; simp [pow_add, mul_assoc]
  have h2 : p ^ eg * p ^ ew1 * p ^ ev2 * p ^ ey1 = p ^ (eg + ew1 + ev2 + ey1) := by
    simp [pow_add, mul_assoc]
  have h3 : p ^ ev2 * p ^ ew1 * p ^ ey2 = p ^ (ew1 + ev2 + ey2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h1, h2, coprimeDensity_prime_pow hp]
  congr 1
  unfold sieveFactorX4
  rw [h3, Nat.sum_divisors_prime_pow hp]
  rcases hsum : ew1 + ev2 + ey2 with _ | m
  · simp
  · rw [Finset.sum_range_succ']
    simp only [pow_zero, moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one, div_one,
      Nat.succ_ne_zero, ↓reduceIte]
    rcases m with _ | m
    · rw [Finset.sum_range_one, zero_add, pow_one, moebius_apply_prime hp]; push_cast; ring
    · rw [Finset.sum_range_succ']
      simp only [zero_add, pow_one, moebius_apply_prime hp, Int.cast_neg, Int.cast_one, neg_one_mul]
      have hz : ∑ x ∈ Finset.range (m + 1),
          (μ (p ^ (x + 1 + 1)) : ℝ) *
            (resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) (p ^ (x + 1 + 1)) : ℝ) /
            ((p ^ (x + 1 + 1) : ℕ) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hmu0 : μ (p ^ (x + 1 + 1)) = 0 :=
          moebius_apply_prime_pow hp (by omega)
        rw [hmu0, Int.cast_zero, zero_mul, zero_div]
      rw [hz, zero_add]
      ring

/-- Exact prime-power evaluation of `torsorCoeff d (p ^ k)` as a finite sum over exponent
`5`-tuples `(eg, ew1, ev2, ey1, ey2)`. -/
theorem torsorCoeff_prime_pow_eq (d : ℤ) {p r m : ℕ} (hp : p.Prime)
    (hpm : ¬ (p ∣ m)) (hsp : squarePart d = p ^ r * m) (k : ℕ) :
    let R := Finset.range (k + 1)
    let E5 := (R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ R)))).filter fun e : ℕ × ℕ × ℕ × ℕ × ℕ =>
      e.1 ≤ r ∧ (e.1 < r → e.2.1 = 0) ∧ e.2.2.1 ≤ 1 ∧
      2 * e.1 + 4 * e.2.1 + 3 * e.2.2.1 + 2 * e.2.2.2.1 + 2 * e.2.2.2.2 = k
    torsorCoeff d (p ^ k) =
      ∑ e ∈ E5, localExponentWeight d p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 := by
  intro R E5
  unfold torsorCoeff
  have hm_pos : 1 ≤ m := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hsp_pos := squarePart_pos d
    rw [hsp, h0, mul_zero] at hsp_pos; omega
  have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  have hsf_pow_iff : ∀ e : ℕ, Squarefree (p ^ e) ↔ e ≤ 1 := by
    intro e
    constructor
    · intro hsf
      by_contra hgt
      have h2 : p ^ 2 ∣ p ^ e := pow_dvd_pow p (by omega)
      exact hp.not_isUnit (hsf p (by simpa [sq] using h2))
    · intro he
      have hcases : e = 0 ∨ e = 1 := by omega
      rcases hcases with rfl | rfl
      · simp
      · simpa using hp.squarefree
  refine Finset.sum_bij
    (fun u _ => (Nat.log p u.1, Nat.log p u.2.1, Nat.log p u.2.2.1,
      Nat.log p u.2.2.2.1, Nat.log p u.2.2.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨g, w₁, v₂, y₁, y₂⟩ hu
    unfold outerDivisorTuples at hu
    rcases Finset.mem_filter.mp hu with ⟨hd_all, hval, hxn⟩
    simp only [Finset.mem_product, Nat.mem_divisors_prime_pow hp] at hd_all
    rcases hd_all with ⟨⟨eg, heg_le, rfl⟩, ⟨ew1, hew1_le, rfl⟩, ⟨ev2, hev2_le, rfl⟩,
      ⟨ey1, hey1_le, rfl⟩, ⟨ey2, hey2_le, rfl⟩⟩
    dsimp only at hval hxn ⊢
    simp only [Nat.log_pow hp.one_lt]
    rcases hval with ⟨_, hg_dvd, _, hcw1, _, hsf_v2, _, _⟩
    have heg_r : eg ≤ r := by
      rw [hsp] at hg_dvd
      have h1 : p ^ eg ∣ p ^ r := ((hcop_pm.pow_left eg).dvd_of_dvd_mul_right hg_dvd)
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
    have hew1_cond : eg < r → ew1 = 0 := by
      intro hlt
      by_contra hne
      have hsp_div : squarePart d / p ^ eg = p ^ (r - eg) * m := by
        rw [hsp]
        have hr_split : p ^ r * m = p ^ eg * (p ^ (r - eg) * m) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le heg_r]
        rw [hr_split, Nat.mul_div_cancel_left _ (pow_pos hp.pos eg)]
      rw [hsp_div] at hcw1
      have hp_w1 : p ∣ p ^ ew1 := dvd_pow_self p hne
      have hp_rhs : p ∣ p ^ (r - eg) * m :=
        dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
      exact hp.not_dvd_one (hcw1 ▸ Nat.dvd_gcd hp_w1 hp_rhs)
    have hev2_le1 : ev2 ≤ 1 := (hsf_pow_iff ev2).mp hsf_v2
    have hexp_eq : 2 * eg + 4 * ew1 + 3 * ev2 + 2 * ey1 + 2 * ey2 = k := by
      unfold torsorX1Nat at hxn
      have hpow : (p ^ eg) ^ 2 * (p ^ ew1) ^ 4 * (p ^ ev2) ^ 3 * (p ^ ey1) ^ 2 * (p ^ ey2) ^ 2 =
          p ^ (2 * eg + 4 * ew1 + 3 * ev2 + 2 * ey1 + 2 * ey2) := by
        simp only [← pow_mul, ← pow_add]; congr 1; ring
      rw [hpow] at hxn
      exact Nat.pow_right_injective hp.two_le hxn
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le heg_le),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hew1_le),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hev2_le),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hey1_le),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hey2_le)⟩⟩⟩⟩, heg_r, hew1_cond, hev2_le1, hexp_eq⟩
  · rintro ⟨g1, w11, v21, y11, y21⟩ h1 ⟨g2, w12, v22, y12, y22⟩ h2 heq
    unfold outerDivisorTuples at h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨hd1, _⟩
    rcases Finset.mem_filter.mp h2 with ⟨hd2, _⟩
    simp only [Finset.mem_product, Nat.mem_divisors_prime_pow hp] at hd1 hd2
    rcases hd1 with ⟨⟨a1, _, rfl⟩, ⟨b1, _, rfl⟩, ⟨c1, _, rfl⟩, ⟨d1, _, rfl⟩, ⟨e1, _, rfl⟩⟩
    rcases hd2 with ⟨⟨a2, _, rfl⟩, ⟨b2, _, rfl⟩, ⟨c2, _, rfl⟩, ⟨d2, _, rfl⟩, ⟨e2, _, rfl⟩⟩
    simp only [Nat.log_pow hp.one_lt, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  · rintro ⟨eg, ew1, ev2, ey1, ey2⟩ he
    rcases Finset.mem_filter.mp he with ⟨hR_all, heg_r, hew1_cond, hev2_le1, hexp_eq⟩
    dsimp only at heg_r hew1_cond hev2_le1 hexp_eq ⊢
    simp only [R, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hR_all
    rcases hR_all with ⟨heg_k, hew1_k, hev2_k, hey1_k, hey2_k⟩
    refine ⟨(p ^ eg, p ^ ew1, p ^ ev2, p ^ ey1, p ^ ey2), ?_, ?_⟩
    · unfold outerDivisorTuples
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors_prime_pow hp]
        exact ⟨⟨eg, heg_k, rfl⟩, ⟨ew1, hew1_k, rfl⟩, ⟨ev2, hev2_k, rfl⟩,
          ⟨ey1, hey1_k, rfl⟩, ⟨ey2, hey2_k, rfl⟩⟩
      · refine ⟨Nat.one_le_pow _ _ hp.pos, ?_, Nat.one_le_pow _ _ hp.pos, ?_,
          Nat.one_le_pow _ _ hp.pos, (hsf_pow_iff ev2).mpr hev2_le1,
          Nat.one_le_pow _ _ hp.pos, Nat.one_le_pow _ _ hp.pos⟩
        · rw [hsp]; exact dvd_mul_of_dvd_left (pow_dvd_pow p heg_r) m
        · have hsp_div : squarePart d / p ^ eg = p ^ (r - eg) * m := by
            rw [hsp]
            have hr_split : p ^ r * m = p ^ eg * (p ^ (r - eg) * m) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le heg_r]
            rw [hr_split, Nat.mul_div_cancel_left _ (pow_pos hp.pos eg)]
          rw [hsp_div]
          rcases eq_or_lt_of_le heg_r with rfl | hlt
          · rw [Nat.sub_self, pow_zero, one_mul]; exact hcop_pm.pow_left ew1
          · rw [hew1_cond hlt, pow_zero]; exact Nat.coprime_one_left _
      · unfold torsorX1Nat
        rw [← hexp_eq]
        simp only [← pow_mul, ← pow_add]; congr 1; ring
    · simp [Nat.log_pow hp.one_lt]
  · rintro ⟨g, w₁, v₂, y₁, y₂⟩ hu
    unfold outerDivisorTuples at hu
    rcases Finset.mem_filter.mp hu with ⟨hd_all, _⟩
    simp only [Finset.mem_product, Nat.mem_divisors_prime_pow hp] at hd_all
    rcases hd_all with ⟨⟨eg, _, rfl⟩, ⟨ew1, _, rfl⟩, ⟨ev2, _, rfl⟩, ⟨ey1, _, rfl⟩, ⟨ey2, _, rfl⟩⟩
    simp only [Nat.log_pow hp.one_lt]
    exact outerTupleWeight_prime_pow_eq d hp eg ew1 ev2 ey1 ey2

private lemma resCountY3_prime_pow_le {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    {eg ev2 ey1 ey2 ek4 : ℕ} (heg : p ^ eg ∣ squarePart d)
    (hev2 : ev2 ≤ 1) (hek4 : ek4 ≤ 1) (ha_pos : 1 ≤ ek4 + ev2 + 2 * ey1) :
    resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) (p ^ ek4) ≤
      (if p ∣ 2 * d.natAbs then 4 * d.natAbs ^ 2 else 1) * 2 *
        p ^ (min ek4 (min ev2 ey2)) := by
  set a : ℕ := ek4 + ev2 + 2 * ey1
  have hq_eq : p ^ ek4 * p ^ ev2 * (p ^ ey1) ^ 2 = p ^ a := by
    dsimp [a]; rw [← pow_mul, mul_comm ey1 2, ← pow_add, ← pow_add]
  have hq_ne : p ^ ek4 * p ^ ev2 * (p ^ ey1) ^ 2 ≠ 0 :=
    hq_eq ▸ pow_ne_zero a hp.ne_zero
  unfold resCountY3; dsimp only
  simp only [hq_ne, ↓reduceDIte]
  let _ : NeZero (p ^ ek4 * p ^ ev2 * (p ^ ey1) ^ 2) := ⟨hq_ne⟩
  let _ : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hcard_eq :
      ((Finset.univ : Finset (ZMod (p ^ ek4 * p ^ ev2 * (p ^ ey1) ^ 2))).filter fun r =>
        Nat.Coprime (p ^ ey1) r.val ∧
        r ^ 2 = ((dEff d (p ^ eg) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod _)).card =
      ((Finset.univ : Finset (ZMod (p ^ a))).filter fun r =>
        Nat.Coprime (p ^ ey1) r.val ∧
        r ^ 2 = ((dEff d (p ^ eg) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ a))).card := by
    let e := ZMod.ringEquivCongr hq_eq
    refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hc, hs⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rwa [val_ringEquivCongr hq_eq r]
      · have hm := congr_arg e hs
        rwa [map_pow, map_intCast] at hm
    · intro r1 _ r2 _ h; exact e.injective h
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hc, hs⟩
      refine ⟨e.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply r⟩
      · have hv : (e.symm r).val = r.val := by
          have h := val_ringEquivCongr hq_eq (e.symm r)
          rw [e.apply_symm_apply] at h
          exact h.symm
        rwa [hv]
      · apply e.injective
        rw [map_pow, e.apply_symm_apply, map_intCast]; exact hs
  rw [hcard_eq]
  have hd_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
  have hmin_pos : 1 ≤ p ^ (min ek4 (min ev2 ey2)) := Nat.one_le_pow _ _ hp.pos
  by_cases hpd2 : p ∣ 2 * d.natAbs
  · simp only [hpd2, ↓reduceIte]
    by_cases hey1 : ey1 = 0
    · have ha_le2 : a ≤ 2 := by dsimp [a]; omega
      have hp_le : p ≤ 2 * d.natAbs := Nat.le_of_dvd (by omega) hpd2
      calc ((Finset.univ : Finset (ZMod (p ^ a))).filter _).card
          ≤ (Finset.univ : Finset (ZMod (p ^ a))).card := Finset.card_filter_le _ _
        _ = p ^ a := by rw [Finset.card_univ, ZMod.card]
        _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos ha_le2
        _ ≤ (2 * d.natAbs) ^ 2 := Nat.pow_le_pow_left hp_le 2
        _ ≤ 4 * d.natAbs ^ 2 * 2 * p ^ (min ek4 (min ev2 ey2)) := by
            have : (2 * d.natAbs) ^ 2 = 4 * d.natAbs ^ 2 := by ring
            nlinarith
    · by_cases hey2 : ey2 = 0
      · subst hey2
        have hdEff_ne : dEff d (p ^ eg) ≠ 0 := by
          intro h0
          have hmul : (((p ^ eg : ℕ) : ℤ) ^ 2) * dEff d (p ^ eg) = d := by
            unfold dEff; apply Int.mul_ediv_cancel'
            rcases heg with ⟨k, hk⟩
            exact dvd_trans ⟨(k : ℤ) ^ 2, by push_cast [hk]; ring⟩ (sq_squarePart_dvd d)
          rw [h0, mul_zero] at hmul; exact hd hmul.symm
        have hdEff_le : (dEff d (p ^ eg)).natAbs ≤ d.natAbs := by
          have hmul : (((p ^ eg : ℕ) : ℤ) ^ 2) * dEff d (p ^ eg) = d := by
            unfold dEff; apply Int.mul_ediv_cancel'
            rcases heg with ⟨k, hk⟩
            exact dvd_trans ⟨(k : ℤ) ^ 2, by push_cast [hk]; ring⟩ (sq_squarePart_dvd d)
          have habs := congr_arg Int.natAbs hmul
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
          have hp_pow_pos : 1 ≤ (p ^ eg) ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hp.pos)
          nlinarith
        have hsub_card :
            ((Finset.univ : Finset (ZMod (p ^ a))).filter fun r =>
              Nat.Coprime (p ^ ey1) r.val ∧
              r ^ 2 = ((dEff d (p ^ eg) * ((p ^ 0 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ a))).card ≤
            quadRootCount (dEff d (p ^ eg)) (p ^ a) := by
          rw [quadRootCount_eq_card_zmod (dEff d (p ^ eg)) (p ^ a)]
          refine Finset.card_le_card fun r hr => ?_
          rcases Finset.mem_filter.mp hr with ⟨hu, _, hs⟩
          exact Finset.mem_filter.mpr ⟨hu, by simpa using hs⟩
        calc ((Finset.univ : Finset (ZMod (p ^ a))).filter _).card
            ≤ quadRootCount (dEff d (p ^ eg)) (p ^ a) := hsub_card
          _ ≤ 4 * (dEff d (p ^ eg)).natAbs := quadRootCount_prime_pow_le hdEff_ne hp a
          _ ≤ 4 * d.natAbs := by omega
          _ ≤ 4 * d.natAbs ^ 2 * 2 * p ^ (min ek4 (min ev2 0)) := by nlinarith
      · have hemp :
            ((Finset.univ : Finset (ZMod (p ^ a))).filter fun r =>
              Nat.Coprime (p ^ ey1) r.val ∧
              r ^ 2 = ((dEff d (p ^ eg) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ a))) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r _ ⟨hc, hs⟩
          have hp_dvd_a : (p : ℤ) ∣ ((p ^ a : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))
          have hp_dvd_rhs : (p : ℤ) ∣ dEff d (p ^ eg) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 := by
            refine dvd_mul_of_dvd_right ?_ _
            rw [sq]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_pow_self p hey2)) _
          have hqa_dvd : ((p ^ a : ℕ) : ℤ) ∣
              ((r.val : ℤ) ^ 2 - dEff d (p ^ eg) * ((p ^ ey2 : ℕ) : ℤ) ^ 2) := by
            have hs' : r ^ 2 =
                (dEff d (p ^ eg) : ZMod (p ^ a)) * (((p : ZMod (p ^ a)) ^ ey2) ^ 2) := by
              simpa using hs
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [ZMod.natCast_zmod_val, hs', sub_self]
          have hp_rsq : (p : ℤ) ∣ (r.val : ℤ) ^ 2 := by
            have := dvd_add (dvd_trans hp_dvd_a hqa_dvd) hp_dvd_rhs
            simpa using this
          have hp_r : p ∣ r.val :=
            hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_pow] using hp_rsq))
          exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_pow_self p hey1) hp_r)
        rw [hemp, Finset.card_empty]
        omega
  · simp only [hpd2, ↓reduceIte, one_mul]
    have hp2 : p ≠ 2 := fun h2 => hpd2 (h2 ▸ dvd_mul_right 2 d.natAbs)
    have hpd : ¬ ((p : ℤ) ∣ d) := by
      intro hdvd
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_natCast] at h1
      exact hpd2 (dvd_mul_of_dvd_right h1 2)
    have heg0 : eg = 0 := by
      by_contra hne
      have hp_sp : p ∣ squarePart d := dvd_trans (dvd_pow_self p hne) heg
      have hp_d : (p : ℤ) ∣ d :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans hp_sp (dvd_pow_self _ two_ne_zero)))
          (sq_squarePart_dvd d)
      exact hpd hp_d
    subst heg0
    have hdEff1 : dEff d 1 = d := by unfold dEff; simp
    by_cases hey2 : ey2 = 0
    · subst hey2
      have hsub_card :
          ((Finset.univ : Finset (ZMod (p ^ a))).filter fun r =>
            Nat.Coprime (p ^ ey1) r.val ∧
            r ^ 2 = ((dEff d (p ^ 0) * ((p ^ 0 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ a))).card ≤
          quadRootCount d (p ^ a) := by
        rw [quadRootCount_eq_card_zmod d (p ^ a)]
        refine Finset.card_le_card fun r hr => ?_
        rcases Finset.mem_filter.mp hr with ⟨hu, _, hs⟩
        exact Finset.mem_filter.mpr ⟨hu, by simpa [hdEff1] using hs⟩
      have hqr_eq : quadRootCount d (p ^ a) = quadRootCount d p :=
        quadRootCount_prime_pow_of_odd_not_dvd hp hp2 hpd ha_pos
      have hqr_le2 : quadRootCount d p ≤ 2 := by
        have hr := quadRootCount_prime_of_odd_not_dvd hp hp2 hpd
        have hJ : (jacobiSym d p : ℝ) ≤ 1 := by
          rcases jacobiSym.trichotomy d p with h | h | h <;> rw [h] <;> norm_num
        have hr2 : (quadRootCount d p : ℝ) ≤ 2 := by linarith
        exact_mod_cast hr2
      calc ((Finset.univ : Finset (ZMod (p ^ a))).filter _).card
          ≤ quadRootCount d (p ^ a) := hsub_card
        _ = quadRootCount d p := hqr_eq
        _ ≤ 2 := hqr_le2
        _ ≤ 2 * p ^ (min ek4 (min ev2 0)) := by simp
    · by_cases hey1 : ey1 = 0
      · subst hey1
        have ha_cases : a = 1 ∨ a = 2 := by dsimp [a] at ha_pos ⊢; omega
        rcases ha_cases with ha1 | ha2
        · have hrhs0 : ((dEff d (p ^ 0) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ a)) = 0 := by
            rw [ha1, pow_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
            refine dvd_mul_of_dvd_right ?_ _
            rw [sq]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_pow_self p hey2)) _
          have hsub0 :
              ((Finset.univ : Finset (ZMod (p ^ a))).filter fun r =>
                Nat.Coprime (p ^ 0) r.val ∧
                r ^ 2 = ((dEff d (p ^ 0) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ a))) ⊆
              {(0 : ZMod (p ^ a))} := by
            intro r hr
            rcases Finset.mem_filter.mp hr with ⟨_, _, hs⟩
            rw [hrhs0] at hs
            set n : ℕ := r.val
            have hn_lt : n < p ^ a := ZMod.val_lt r
            have hdiv : p ^ a ∣ n ^ 2 := by
              have hz : (((n ^ 2 : ℕ) : ℤ) : ZMod (p ^ a)) = 0 := by
                dsimp [n]; push_cast; rwa [ZMod.natCast_zmod_val]
              exact Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
            rw [ha1, pow_one] at hdiv hn_lt
            have hpr : p ∣ n := hp.dvd_of_dvd_pow hdiv
            have hr0 : r.val = 0 := Nat.eq_zero_of_dvd_of_lt hpr hn_lt
            rw [Finset.mem_singleton]
            exact ZMod.val_injective _ (by simpa using hr0)
          calc ((Finset.univ : Finset (ZMod (p ^ a))).filter _).card
              ≤ ({(0 : ZMod (p ^ a))} : Finset _).card := Finset.card_le_card hsub0
            _ = 1 := Finset.card_singleton _
            _ ≤ 2 * p ^ (min ek4 (min ev2 ey2)) := by omega
        · have hek4_1 : ek4 = 1 := by dsimp [a] at ha2; omega
          have hev2_1 : ev2 = 1 := by dsimp [a] at ha2; omega
          have hmin1 : min ek4 (min ev2 ey2) = 1 := by omega
          rw [hmin1, pow_one]
          have hrhs0 : ((dEff d (p ^ 0) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ a)) = 0 := by
            rw [ha2, ZMod.intCast_zmod_eq_zero_iff_dvd]
            refine dvd_mul_of_dvd_right ?_ _
            have h2ey2 : p ^ 2 ∣ (p ^ ey2) ^ 2 := by
              rw [← pow_mul]; exact pow_dvd_pow p (by omega)
            exact_mod_cast h2ey2
          let imgP : Finset (ZMod (p ^ a)) :=
            (Finset.range p).image fun t : ℕ => ((p * t : ℕ) : ZMod (p ^ a))
          have hsub_p :
              ((Finset.univ : Finset (ZMod (p ^ a))).filter fun r =>
                Nat.Coprime (p ^ 0) r.val ∧
                r ^ 2 = ((dEff d (p ^ 0) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ a))) ⊆
              imgP := by
            intro r hr
            rcases Finset.mem_filter.mp hr with ⟨_, _, hs⟩
            rw [hrhs0] at hs
            have hdiv : p ^ a ∣ r.val ^ 2 := by
              have hz : (((r.val ^ 2 : ℕ) : ℤ) : ZMod (p ^ a)) = 0 := by
                push_cast; rwa [ZMod.natCast_zmod_val]
              exact Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
            have hp_r : p ∣ r.val :=
              hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by omega : a ≠ 0)) hdiv)
            obtain ⟨t, ht⟩ := hp_r
            have ht_lt : t < p := by
              set n : ℕ := r.val
              have hn_lt : n < p ^ a := ZMod.val_lt r
              rw [ha2, sq] at hn_lt
              have hlt : p * t < p * p := ht ▸ hn_lt
              exact Nat.lt_of_mul_lt_mul_left hlt
            refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
            rw [← ht, ZMod.natCast_zmod_val]
          calc ((Finset.univ : Finset (ZMod (p ^ a))).filter _).card
              ≤ imgP.card := Finset.card_le_card hsub_p
            _ ≤ (Finset.range p).card := Finset.card_image_le
            _ = p := Finset.card_range p
            _ ≤ 2 * p := by omega
      · have hemp :
            ((Finset.univ : Finset (ZMod (p ^ a))).filter fun r =>
              Nat.Coprime (p ^ ey1) r.val ∧
              r ^ 2 = ((dEff d (p ^ 0) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ a))) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r _ ⟨hc, hs⟩
          have hp_dvd_a : (p : ℤ) ∣ ((p ^ a : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))
          have hp_dvd_rhs : (p : ℤ) ∣ dEff d (p ^ 0) * ((p ^ ey2 : ℕ) : ℤ) ^ 2 := by
            refine dvd_mul_of_dvd_right ?_ _
            rw [sq]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_pow_self p hey2)) _
          have hqa_dvd : ((p ^ a : ℕ) : ℤ) ∣
              ((r.val : ℤ) ^ 2 - dEff d (p ^ 0) * ((p ^ ey2 : ℕ) : ℤ) ^ 2) := by
            have hs' : r ^ 2 =
                (dEff d (p ^ 0) : ZMod (p ^ a)) * (((p : ZMod (p ^ a)) ^ ey2) ^ 2) := by
              simpa using hs
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [ZMod.natCast_zmod_val, hs', sub_self]
          have hp_rsq : (p : ℤ) ∣ (r.val : ℤ) ^ 2 := by
            have := dvd_add (dvd_trans hp_dvd_a hqa_dvd) hp_dvd_rhs
            simpa using this
          have hp_r : p ∣ r.val :=
            hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_pow] using hp_rsq))
          exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_pow_self p hey1) hp_r)
        rw [hemp, Finset.card_empty]
        omega

private lemma gcd_mul_coprime_blocks {a₁ b₁ a₂ b₂ : ℕ}
    (h_a1_b2 : Nat.Coprime a₁ b₂) (h_b1_a2 : Nat.Coprime b₁ a₂) (h_a2_b2 : Nat.Coprime a₂ b₂) :
    Nat.gcd (a₁ * b₁) (a₂ * b₂) = Nat.gcd a₁ a₂ * Nat.gcd b₁ b₂ := by
  have h1 : Nat.gcd (a₁ * b₁) a₂ = Nat.gcd a₁ a₂ := by
    rw [mul_comm a₁ b₁, h_b1_a2.gcd_mul_left_cancel a₁]
  have h2 : Nat.gcd (a₁ * b₁) b₂ = Nat.gcd b₁ b₂ := by
    rw [h_a1_b2.gcd_mul_left_cancel b₁]
  rw [h_a2_b2.gcd_mul (a₁ * b₁), h1, h2]

private lemma resCountY3_one_le (d : ℤ) (g y₂ : ℕ) :
    resCountY3 d g 1 1 y₂ 1 ≤ 1 := by
  unfold resCountY3; dsimp only
  have hne : 1 * 1 * 1 ^ 2 ≠ 0 := by norm_num
  simp only [hne, ↓reduceDIte]
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_univ, ZMod.card]
  norm_num

private lemma gcd_prime_pow_min (p a b : ℕ) :
    Nat.gcd (p ^ a) (p ^ b) = p ^ (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow p h)]

/-- Uniform global upper bound on `resCountY3 d g v₂ y₁ y₂ k₄` for `Squarefree v₂` and
`Squarefree k₄`. -/
theorem resCountY3_le {d : ℤ} (hd : d ≠ 0) {g v₂ y₁ y₂ k₄ : ℕ}
    (hg1 : 1 ≤ g) (hg_dvd : g ∣ squarePart d)
    (hv2 : 1 ≤ v₂) (hsf_v2 : Squarefree v₂)
    (hy1 : 1 ≤ y₁) (hy2 : 1 ≤ y₂)
    (hk4 : 1 ≤ k₄) (hsf_k4 : Squarefree k₄) :
    resCountY3 d g v₂ y₁ y₂ k₄ ≤
      (4 * d.natAbs ^ 2) ^ (2 * d.natAbs) *
        2 ^ (ω (k₄ * v₂ * y₁)) *
        Nat.gcd k₄ (Nat.gcd v₂ y₂) := by
  set Sbad : ℕ → Finset ℕ := fun K => K.primeFactors.filter (· ∣ 2 * d.natAbs)
  have hd_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
  have hbase_ge1 : 1 ≤ 4 * d.natAbs ^ 2 := by nlinarith
  have hind : ∀ N : ℕ, ∀ g' v₂' y₁' y₂' k₄' : ℕ,
      1 ≤ g' → g' ∣ squarePart d →
      1 ≤ v₂' → Squarefree v₂' →
      1 ≤ y₁' → 1 ≤ y₂' →
      1 ≤ k₄' → Squarefree k₄' →
      g' * v₂' * y₁' * y₂' * k₄' = N →
      resCountY3 d g' v₂' y₁' y₂' k₄' ≤
        (4 * d.natAbs ^ 2) ^ (Sbad (k₄' * v₂' * y₁')).card *
          2 ^ (ω (k₄' * v₂' * y₁')) *
          Nat.gcd k₄' (Nat.gcd v₂' y₂') := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro g' v₂' y₁' y₂' k₄' hg' hgd' hv2' hsf2' hy1' hy2' hk4' hsf4' hprodN
      by_cases hN1 : N = 1
      · subst hN1
        have h1 : g' = 1 := Nat.eq_one_of_dvd_one ⟨v₂' * y₁' * y₂' * k₄', by rw [← hprodN]; ring⟩
        have h2 : v₂' = 1 := Nat.eq_one_of_dvd_one ⟨g' * y₁' * y₂' * k₄', by rw [← hprodN]; ring⟩
        have h3 : y₁' = 1 := Nat.eq_one_of_dvd_one ⟨g' * v₂' * y₂' * k₄', by rw [← hprodN]; ring⟩
        have h4 : y₂' = 1 := Nat.eq_one_of_dvd_one ⟨g' * v₂' * y₁' * k₄', by rw [← hprodN]; ring⟩
        have h5 : k₄' = 1 := Nat.eq_one_of_dvd_one ⟨g' * v₂' * y₁' * y₂', by rw [← hprodN]; ring⟩
        subst h1; subst h2; subst h3; subst h4; subst h5
        simp only [mul_one, Sbad, Nat.primeFactors_one, Finset.filter_empty, Finset.card_empty,
          pow_zero, cardDistinctFactors_one, Nat.gcd_self]
        exact resCountY3_one_le d 1 1
      set p : ℕ := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      obtain ⟨eg, g0, hpg0, hg_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : g' ≠ 0) p hp.ne_one
      obtain ⟨ev2, v20, hpv20, hv2_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : v₂' ≠ 0) p hp.ne_one
      obtain ⟨ey1, y10, hpy10, hy1_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : y₁' ≠ 0) p hp.ne_one
      obtain ⟨ey2, y20, hpy20, hy2_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : y₂' ≠ 0) p hp.ne_one
      obtain ⟨ek4, k40, hpk40, hk4_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k₄' ≠ 0) p hp.ne_one
      have hg0_pos : 1 ≤ g0 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hg_eq; omega
      have hv20_pos : 1 ≤ v20 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hv2_eq; omega
      have hy10_pos : 1 ≤ y10 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy1_eq; omega
      have hy20_pos : 1 ≤ y20 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy2_eq; omega
      have hk40_pos : 1 ≤ k40 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk4_eq; omega
      have hev2_le1 : ev2 ≤ 1 := by
        by_contra hgt
        have h2 : p ^ 2 ∣ v₂' :=
          dvd_trans (pow_dvd_pow p (by omega : 2 ≤ ev2)) ⟨v20, hv2_eq⟩
        exact hp.not_isUnit (hsf2' p (by simpa [sq] using h2))
      have hek4_le1 : ek4 ≤ 1 := by
        by_contra hgt
        have h2 : p ^ 2 ∣ k₄' :=
          dvd_trans (pow_dvd_pow p (by omega : 2 ≤ ek4)) ⟨k40, hk4_eq⟩
        exact hp.not_isUnit (hsf4' p (by simpa [sq] using h2))
      set esum : ℕ := eg + ev2 + ey1 + ey2 + ek4
      have hesum_pos : 1 ≤ esum := by
        by_contra h0
        have hz : esum = 0 := by omega
        have he0 : eg = 0 ∧ ev2 = 0 ∧ ey1 = 0 ∧ ey2 = 0 ∧ ek4 = 0 := by dsimp [esum] at hz; omega
        rcases he0 with ⟨rfl, rfl, rfl, rfl, rfl⟩
        simp only [pow_zero, one_mul] at hg_eq hv2_eq hy1_eq hy2_eq hk4_eq
        have hpN : p ∣ g0 * v20 * y10 * y20 * k40 := by
          rw [← hg_eq, ← hv2_eq, ← hy1_eq, ← hy2_eq, ← hk4_eq, hprodN]
          exact Nat.minFac_dvd N
        rcases hp.dvd_mul.mp hpN with h1234 | h5
        · rcases hp.dvd_mul.mp h1234 with h123 | h4
          · rcases hp.dvd_mul.mp h123 with h12 | h3
            · rcases hp.dvd_mul.mp h12 with h1 | h2
              · exact hpg0 h1
              · exact hpv20 h2
            · exact hpy10 h3
          · exact hpy20 h4
        · exact hpk40 h5
      set N0 : ℕ := g0 * v20 * y10 * y20 * k40
      have hN_split : N = p ^ esum * N0 := by
        rw [← hprodN, hg_eq, hv2_eq, hy1_eq, hy2_eq, hk4_eq]
        dsimp [esum, N0]; simp [pow_add]; ring
      have hN0_pos : 1 ≤ N0 := by
        dsimp [N0]
        exact Nat.succ_le_of_lt (by positivity)
      have hN0_lt : N0 < N := by
        rw [hN_split]
        calc N0 = 1 * N0 := (one_mul N0).symm
          _ < p ^ esum * N0 :=
              Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by omega)) hN0_pos
      have hp_ndvd_N0 : ¬ (p ∣ N0) := by
        intro hdiv
        rcases hp.dvd_mul.mp hdiv with h1234 | h5
        · rcases hp.dvd_mul.mp h1234 with h123 | h4
          · rcases hp.dvd_mul.mp h123 with h12 | h3
            · rcases hp.dvd_mul.mp h12 with h1 | h2
              · exact hpg0 h1
              · exact hpv20 h2
            · exact hpy10 h3
          · exact hpy20 h4
        · exact hpk40 h5
      have hcop_block : Nat.Coprime
          (p ^ eg * p ^ ev2 * p ^ ey1 * p ^ ey2 * p ^ ek4) N0 := by
        have hpe : p ^ eg * p ^ ev2 * p ^ ey1 * p ^ ey2 * p ^ ek4 = p ^ esum := by
          dsimp [esum]; simp [pow_add]
        rw [hpe]
        exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_N0).pow_left esum
      have hg_split_dvd : p ^ eg * g0 ∣ squarePart d := hg_eq ▸ hgd'
      have hres_split : resCountY3 d g' v₂' y₁' y₂' k₄' =
          resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) (p ^ ek4) *
            resCountY3 d g0 v20 y10 y20 k40 := by
        rw [hg_eq, hv2_eq, hy1_eq, hy2_eq, hk4_eq]
        exact resCountY3_mul_of_coprime d hg_split_dvd hcop_block
      have hih := ih N0 hN0_lt g0 v20 y10 y20 k40
        hg0_pos (dvd_trans ⟨p ^ eg, by rw [hg_eq, mul_comm]⟩ hgd')
        hv20_pos (hsf2'.squarefree_of_dvd ⟨p ^ ev2, by rw [hv2_eq, mul_comm]⟩)
        hy10_pos hy20_pos
        hk40_pos (hsf4'.squarefree_of_dvd ⟨p ^ ek4, by rw [hk4_eq, mul_comm]⟩) rfl
      have hgcd_split :
          Nat.gcd k₄' (Nat.gcd v₂' y₂') =
            p ^ (min ek4 (min ev2 ey2)) * Nat.gcd k40 (Nat.gcd v20 y20) := by
        have hg23 : Nat.gcd v₂' y₂' = p ^ (min ev2 ey2) * Nat.gcd v20 y20 := by
          rw [hv2_eq, hy2_eq,
            gcd_mul_coprime_blocks
              (hp.coprime_iff_not_dvd.mpr hpy20 |>.pow_left ev2)
              ((hp.coprime_iff_not_dvd.mpr hpv20 |>.pow_left ey2).symm)
              (hp.coprime_iff_not_dvd.mpr hpy20 |>.pow_left ey2),
            gcd_prime_pow_min]
        rw [hg23, hk4_eq]
        have hp_not_g23 : ¬ (p ∣ Nat.gcd v20 y20) :=
          fun h => hpv20 (dvd_trans h (Nat.gcd_dvd_left _ _))
        rw [gcd_mul_coprime_blocks
          (hp.coprime_iff_not_dvd.mpr hp_not_g23 |>.pow_left ek4)
          ((hp.coprime_iff_not_dvd.mpr hpk40 |>.pow_left (min ev2 ey2)).symm)
          (hp.coprime_iff_not_dvd.mpr hp_not_g23 |>.pow_left (min ev2 ey2)),
          gcd_prime_pow_min]
      set K0 : ℕ := k40 * v20 * y10
      have hp_not_K0 : ¬ (p ∣ K0) := by
        intro h
        rcases hp.dvd_mul.mp h with h12 | h3
        · rcases hp.dvd_mul.mp h12 with h1 | h2
          · exact hpk40 h1
          · exact hpv20 h2
        · exact hpy10 h3
      have hK_split : k₄' * v₂' * y₁' = p ^ (ek4 + ev2 + ey1) * K0 := by
        rw [hk4_eq, hv2_eq, hy1_eq]; dsimp [K0]; simp [pow_add]; ring
      by_cases ha0 : ek4 + ev2 + 2 * ey1 = 0
      · have he0 : ek4 = 0 ∧ ev2 = 0 ∧ ey1 = 0 := by omega
        rcases he0 with ⟨rfl, rfl, rfl⟩
        have hK_eq : k₄' * v₂' * y₁' = K0 := by rw [hK_split]; simp
        have hmin0 : min 0 (min 0 ey2) = 0 := by simp
        have hres1 : resCountY3 d (p ^ eg) (p ^ 0) (p ^ 0) (p ^ ey2) (p ^ 0) ≤ 1 := by
          simpa only [pow_zero] using resCountY3_one_le d (p ^ eg) (p ^ ey2)
        rw [hres_split, hgcd_split, hK_eq, hmin0, pow_zero, one_mul]
        calc resCountY3 d (p ^ eg) 1 1 (p ^ ey2) 1 * resCountY3 d g0 v20 y10 y20 k40
            ≤ 1 * ((4 * d.natAbs ^ 2) ^ (Sbad K0).card * 2 ^ (ω K0) *
                Nat.gcd k40 (Nat.gcd v20 y20)) := Nat.mul_le_mul hres1 hih
          _ = (4 * d.natAbs ^ 2) ^ (Sbad K0).card * 2 ^ (ω K0) *
                Nat.gcd k40 (Nat.gcd v20 y20) := one_mul _
      · have ha_pos : 1 ≤ ek4 + ev2 + 2 * ey1 := by omega
        have he123_pos : ek4 + ev2 + ey1 ≠ 0 := by omega
        have hcop_pK0 : Nat.Coprime (p ^ (ek4 + ev2 + ey1)) K0 :=
          (hp.coprime_iff_not_dvd.mpr hp_not_K0).pow_left _
        have homega_split : ω (k₄' * v₂' * y₁') = 1 + ω K0 := by
          rw [hK_split, cardDistinctFactors_mul hcop_pK0,
            cardDistinctFactors_apply_prime_pow hp he123_pos]
        have hp_not_Sbad0 : p ∉ Sbad K0 := by
          dsimp [Sbad]; rw [Finset.mem_filter, Nat.mem_primeFactors]
          rintro ⟨⟨_, hpd, _⟩, _⟩; exact hp_not_K0 hpd
        have hSbad_eq : Sbad (k₄' * v₂' * y₁') =
            if p ∣ 2 * d.natAbs then insert p (Sbad K0) else Sbad K0 := by
          ext q
          dsimp [Sbad]
          rw [hK_split, hcop_pK0.primeFactors_mul, Nat.primeFactors_prime_pow he123_pos hp]
          split_ifs with hpd
          · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
            exact ⟨fun ⟨h, hq⟩ => h.elim (fun hqp => Or.inl hqp) (fun h2 => Or.inr ⟨h2, hq⟩),
              fun h => h.elim (fun hqp => ⟨Or.inl hqp, hqp.symm ▸ hpd⟩) (fun ⟨h2, hq⟩ => ⟨Or.inr h2, hq⟩)⟩
          · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
            exact ⟨fun ⟨h, hq⟩ => h.elim (fun hqp => (hpd (hqp ▸ hq)).elim) (fun h2 => ⟨h2, hq⟩),
              fun ⟨h2, hq⟩ => ⟨Or.inr h2, hq⟩⟩
        have hpow_bad : (4 * d.natAbs ^ 2) ^ (Sbad (k₄' * v₂' * y₁')).card =
            (if p ∣ 2 * d.natAbs then 4 * d.natAbs ^ 2 else 1) *
              (4 * d.natAbs ^ 2) ^ (Sbad K0).card := by
          rw [hSbad_eq]
          split_ifs with hpd
          · rw [Finset.card_insert_of_notMem hp_not_Sbad0, pow_succ']
          · rw [one_mul]
        have hp_step := resCountY3_prime_pow_le (ey2 := ey2) hd hp
          (dvd_trans ⟨g0, hg_eq⟩ hgd') hev2_le1 hek4_le1 ha_pos
        rw [hres_split, hgcd_split, homega_split, pow_add, pow_one, hpow_bad]
        calc resCountY3 d (p ^ eg) (p ^ ev2) (p ^ ey1) (p ^ ey2) (p ^ ek4) *
                resCountY3 d g0 v20 y10 y20 k40
            ≤ ((if p ∣ 2 * d.natAbs then 4 * d.natAbs ^ 2 else 1) * 2 *
                  p ^ (min ek4 (min ev2 ey2))) *
                ((4 * d.natAbs ^ 2) ^ (Sbad K0).card * 2 ^ (ω K0) *
                  Nat.gcd k40 (Nat.gcd v20 y20)) :=
              Nat.mul_le_mul hp_step hih
          _ = (if p ∣ 2 * d.natAbs then 4 * d.natAbs ^ 2 else 1) *
                (4 * d.natAbs ^ 2) ^ (Sbad K0).card * (2 * 2 ^ (ω K0)) *
                (p ^ (min ek4 (min ev2 ey2)) * Nat.gcd k40 (Nat.gcd v20 y20)) := by ring
  have hcard_le : (Sbad (k₄ * v₂ * y₁)).card ≤ 2 * d.natAbs := by
    have hsub : Sbad (k₄ * v₂ * y₁) ⊆ Finset.Icc 1 (2 * d.natAbs) := by
      intro q hq
      dsimp [Sbad] at hq
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
      exact Finset.mem_Icc.mpr ⟨hq.1.1.pos, Nat.le_of_dvd (by omega) hq.2⟩
    simpa using Finset.card_le_card hsub
  calc resCountY3 d g v₂ y₁ y₂ k₄
      ≤ (4 * d.natAbs ^ 2) ^ (Sbad (k₄ * v₂ * y₁)).card *
          2 ^ (ω (k₄ * v₂ * y₁)) * Nat.gcd k₄ (Nat.gcd v₂ y₂) :=
        hind (g * v₂ * y₁ * y₂ * k₄) g v₂ y₁ y₂ k₄ hg1 hg_dvd hv2 hsf_v2 hy1 hy2 hk4 hsf_k4 rfl
    _ ≤ (4 * d.natAbs ^ 2) ^ (2 * d.natAbs) *
          2 ^ (ω (k₄ * v₂ * y₁)) * Nat.gcd k₄ (Nat.gcd v₂ y₂) :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hbase_ge1 hcard_le))

/-! ### Section 4: Cutoff-Free 2-Axis Möbius–Fubini Sieve (`O_d(B log B)` Total Error) -/

private lemma omega_eq_card_primeFactors (n : ℕ) :
    ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

private lemma omega_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ω (a * b) ≤ ω a + ω b := by
  rw [omega_eq_card_primeFactors, omega_eq_card_primeFactors, omega_eq_card_primeFactors,
    Nat.primeFactors_mul ha hb]
  exact Finset.card_union_le _ _

private lemma pow_omega_mul_le {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    x ^ (ω (a * b)) ≤ x ^ (ω a) * x ^ (ω b) := by
  rw [← pow_add]
  exact pow_le_pow_right₀ hx (omega_mul_le ha hb)

private lemma sum_pow_card_powerset (P : Finset ℕ) (x : ℝ) :
    ∑ S ∈ P.powerset, x ^ S.card = (x + 1) ^ P.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    rw [Finset.powerset_insert, Finset.card_insert_of_notMem hpT, pow_succ']
    have hdisj : Disjoint T.powerset (T.powerset.image (insert p)) := by
      refine Finset.disjoint_left.mpr fun S hS1 hS2 => ?_
      rcases Finset.mem_image.mp hS2 with ⟨U, _, rfl⟩
      exact hpT (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self p U))
    rw [Finset.sum_union hdisj]
    have himg : ∑ S ∈ T.powerset.image (insert p), x ^ S.card =
        x * ∑ S ∈ T.powerset, x ^ S.card := by
      have hinj : Set.InjOn (insert p) (T.powerset : Set (Finset ℕ)) := by
        intro A hA B hB heq
        have hpA : p ∉ A := fun h => hpT (Finset.mem_powerset.mp hA h)
        have hpB : p ∉ B := fun h => hpT (Finset.mem_powerset.mp hB h)
        ext q
        by_cases hqp : q = p
        · subst hqp; simp [hpA, hpB]
        · have h1 : q ∈ insert p A ↔ q ∈ insert p B := by rw [heq]
          simpa [Finset.mem_insert, hqp] using h1
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hpS : p ∉ S := fun h => hpT (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem hpS, pow_succ']
    rw [himg, ih]
    ring

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT]
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine hp.coprime_iff_not_dvd.mpr fun hdiv => ?_
      obtain ⟨q, hqT, hpq⟩ := hp.prime.exists_mem_finset_dvd hdiv
      have hpeq : p = q := (Nat.dvd_prime (hT q hqT)).mp hpq |>.resolve_left hp.ne_one
      exact hpT (hpeq ▸ hqT)
    rw [hcop.primeFactors_mul, hp.primeFactors, ih hT]
    ext q; simp [Finset.mem_insert]

private lemma pow_succ_omega_le_sum_divisors {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) ^ (ω m) ≤ ∑ u ∈ m.divisors, x ^ (ω u) := by
  have hm0 : m ≠ 0 := by omega
  set P := m.primeFactors
  have hP_primes : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hP_dvd : ∀ p ∈ P, p ∣ m := fun p hp => (Nat.mem_primeFactors.mp hp).2.1
  let prodMap : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  have hinj : Set.InjOn prodMap (P.powerset : Set (Finset ℕ)) := by
    intro A hA B hB heq
    have hA_pr : ∀ p ∈ A, p.Prime := fun p hp => hP_primes p (Finset.mem_powerset.mp hA hp)
    have hB_pr : ∀ p ∈ B, p.Prime := fun p hp => hP_primes p (Finset.mem_powerset.mp hB hp)
    have hpf := congr_arg Nat.primeFactors heq
    dsimp [prodMap] at hpf
    rwa [primeFactors_prod_primes hA_pr, primeFactors_prod_primes hB_pr] at hpf
  have hsub : P.powerset.image prodMap ⊆ m.divisors := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨S, hS, rfl⟩
    refine Nat.mem_divisors.mpr ⟨?_, hm0⟩
    exact prod_primes_dvd_of_forall_dvd S m fun p hp =>
      ⟨hP_primes p (Finset.mem_powerset.mp hS hp), hP_dvd p (Finset.mem_powerset.mp hS hp)⟩
  rw [omega_eq_card_primeFactors m, ← sum_pow_card_powerset P x]
  calc ∑ S ∈ P.powerset, x ^ S.card
      = ∑ S ∈ P.powerset, x ^ (ω (prodMap S)) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => hP_primes p (Finset.mem_powerset.mp hS hp)
          rw [omega_eq_card_primeFactors, primeFactors_prod_primes hS_pr]
    _ = ∑ u ∈ P.powerset.image prodMap, x ^ (ω u) := by rw [Finset.sum_image hinj]
    _ ≤ ∑ u ∈ m.divisors, x ^ (ω u) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hx _

private lemma sum_divisors_squarefree_pow_omega_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ m.divisors.filter Squarefree, x ^ (ω k) ≤ (x + 1) ^ (ω m) := by
  have hm0 : m ≠ 0 := by omega
  set P := m.primeFactors
  have hinj : Set.InjOn Nat.primeFactors ((m.divisors.filter Squarefree) : Set ℕ) := by
    intro a ha b hb heq
    rcases Finset.mem_filter.mp ha with ⟨ha_div, ha_sf⟩
    rcases Finset.mem_filter.mp hb with ⟨hb_div, hb_sf⟩
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha_div
    have hb1 : 1 ≤ b := Nat.pos_of_mem_divisors hb_div
    rw [← squarefree_eq_prod_primeFactors ha1 ha_sf, ← squarefree_eq_prod_primeFactors hb1 hb_sf,
      heq]
  have hsub : (m.divisors.filter Squarefree).image Nat.primeFactors ⊆ P.powerset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨hk_div, _⟩
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hk_div) hm0)
  rw [omega_eq_card_primeFactors m, ← sum_pow_card_powerset P x]
  calc ∑ k ∈ m.divisors.filter Squarefree, x ^ (ω k)
      = ∑ k ∈ m.divisors.filter Squarefree, x ^ (k.primeFactors.card) := by
          refine Finset.sum_congr rfl fun k _ => by rw [omega_eq_card_primeFactors]
    _ = ∑ S ∈ (m.divisors.filter Squarefree).image Nat.primeFactors, x ^ S.card := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑ S ∈ P.powerset, x ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hx _

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 / ((m : ℝ) ^ 2)) ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp
    · have htele : ∀ k : ℕ, 1 ≤ k →
          ∑ m ∈ Finset.Icc 1 (k + 1), (1 / ((m : ℝ) ^ 2)) ≤ 2 - 1 / ((k + 1 : ℕ) : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base =>
          have hset : Finset.Icc 1 2 = {1, 2} := by decide
          rw [hset]; norm_num
        | succ j hj ihj =>
          have hsplit : Finset.Icc 1 (j + 1 + 1) = insert (j + 1 + 1) (Finset.Icc 1 (j + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : j + 1 + 1 ∉ Finset.Icc 1 (j + 1) := by simp
          rw [hsplit, Finset.sum_insert hnot]
          have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hj2_pos : (0 : ℝ) < ((j + 1 + 1 : ℕ) : ℝ) := by positivity
          have hstep : 1 / (((j + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
              1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 1 + 1 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ hj1_pos.ne' hj2_pos.ne', one_mul, mul_one]
            have hnum : ((j + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
            rw [hnum]
            refine one_div_le_one_div_of_le (mul_pos hj1_pos hj2_pos) ?_
            push_cast; nlinarith
          linarith
      have h1 := htele n hn_pos
      have hnn : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma sum_Icc_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      set x : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
      have h1x : 1 - x = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        dsimp [x]; field_simp [hk1_pos.ne']; push_cast; ring
      have hexp : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-x) := by
        have := Real.add_one_le_exp (-x)
        linarith
      have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
      rw [Real.log_exp, Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      linarith
    linarith

private lemma sum_Icc_divisors_le_prod {N : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ a ∈ Finset.Icc 1 N, 0 ≤ f a) (hg : ∀ b ∈ Finset.Icc 1 N, 0 ≤ g b) :
    ∑ m ∈ Finset.Icc 1 N, (∑ u ∈ m.divisors, f u * g (m / u)) ≤
      (∑ a ∈ Finset.Icc 1 N, f a) * (∑ b ∈ Finset.Icc 1 N, g b) := by
  rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
  let φ : (Σ m : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hinj : Set.InjOn φ (((Finset.Icc 1 N).sigma Nat.divisors : Finset _) : Set _) := by
    rintro ⟨m1, u1⟩ h1 ⟨m2, u2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at h1 h2
    dsimp [φ] at heq
    rcases Prod.mk.inj heq with ⟨rfl, hq_eq⟩
    have hm1 : u1 * (m1 / u1) = m1 := Nat.mul_div_cancel' h1.2.1
    have hm2 : u1 * (m2 / u1) = m2 := Nat.mul_div_cancel' h2.2.1
    have hm_eq : m1 = m2 := by rw [← hm1, hq_eq, hm2]
    subst hm_eq; rfl
  have hsub : ((Finset.Icc 1 N).sigma Nat.divisors).image φ ⊆
      Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨⟨m, u⟩, hmu, rfl⟩
    rcases Finset.mem_sigma.mp hmu with ⟨hm_Icc, hu_div⟩
    rcases Finset.mem_Icc.mp hm_Icc with ⟨hm1, hmN⟩
    have hu_pos : 1 ≤ u := Nat.pos_of_mem_divisors hu_div
    have hu_le : u ≤ m := Nat.le_of_dvd hm1 (Nat.dvd_of_mem_divisors hu_div)
    have hq_mul : u * (m / u) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu_div)
    have hq_pos : 1 ≤ m / u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq_mul; omega
    have hq_le : m / u ≤ m := Nat.div_le_self m u
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, le_trans hu_le hmN⟩,
      Finset.mem_Icc.mpr ⟨hq_pos, le_trans hq_le hmN⟩⟩
  calc ∑ p ∈ (Finset.Icc 1 N).sigma Nat.divisors, f p.2 * g (p.1 / p.2)
      = ∑ ab ∈ ((Finset.Icc 1 N).sigma Nat.divisors).image φ, f ab.1 * g ab.2 := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, f ab.1 * g ab.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ab hab _ =>
            mul_nonneg (hf ab.1 (Finset.mem_product.mp hab).1)
              (hg ab.2 (Finset.mem_product.mp hab).2)

private lemma sum_Icc_pow_omega_div_sq_le {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (((k : ℝ) ^ (ω m)) / ((m : ℝ) ^ 2)) ≤ (2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, one_pow, pow_one]
    exact sum_Icc_inv_sq_le_two N
  | succ j hj ih =>
    calc ∑ m ∈ Finset.Icc 1 N, ((((j + 1 : ℕ) : ℝ) ^ (ω m)) / ((m : ℝ) ^ 2))
        ≤ ∑ m ∈ Finset.Icc 1 N,
            (∑ u ∈ m.divisors,
              (((j : ℝ) ^ (ω u)) / ((u : ℝ) ^ 2)) * (1 / (((m / u : ℕ) : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hstep := pow_succ_omega_le_sum_divisors hm1 (Nat.cast_nonneg j)
          have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          calc (((j : ℝ) + 1) ^ (ω m)) / ((m : ℝ) ^ 2)
              ≤ (∑ u ∈ m.divisors, (j : ℝ) ^ (ω u)) / ((m : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_right hstep (sq_nonneg _)
            _ = ∑ u ∈ m.divisors, ((j : ℝ) ^ (ω u)) / ((m : ℝ) ^ 2) := Finset.sum_div _ _ _
            _ = ∑ u ∈ m.divisors,
                  (((j : ℝ) ^ (ω u)) / ((u : ℝ) ^ 2)) * (1 / (((m / u : ℕ) : ℝ) ^ 2)) := by
                  refine Finset.sum_congr rfl fun u hu => ?_
                  have hm_eq : (m : ℝ) = (u : ℝ) * ((m / u : ℕ) : ℝ) := by
                    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)).symm
                  rw [hm_eq]; ring
      _ ≤ (∑ a ∈ Finset.Icc 1 N, (((j : ℝ) ^ (ω a)) / ((a : ℝ) ^ 2))) *
            (∑ b ∈ Finset.Icc 1 N, (1 / ((b : ℝ) ^ 2))) :=
          sum_Icc_divisors_le_prod (f := fun a => ((j : ℝ) ^ (ω a)) / ((a : ℝ) ^ 2)) (g := fun b => 1 / ((b : ℝ) ^ 2)) (fun _ _ => by positivity) (fun _ _ => by positivity)
      _ ≤ (2 : ℝ) ^ j * 2 :=
          mul_le_mul ih (sum_Icc_inv_sq_le_two N)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (2 : ℝ) ^ (j + 1) := by rw [pow_succ]

private lemma sum_Icc_two_pow_omega_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, ((2 : ℝ) ^ (ω m)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  calc ∑ m ∈ Finset.Icc 1 N, ((2 : ℝ) ^ (ω m))
      ≤ ∑ m ∈ Finset.Icc 1 N, (∑ u ∈ m.divisors, (1 : ℝ) * (1 : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have h := pow_succ_omega_le_sum_divisors (Finset.mem_Icc.mp hm).1 zero_le_one
          simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
    _ = ∑ a ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun m => a ∣ m)).card : ℝ) := by
          have hswap : ∑ m ∈ Finset.Icc 1 N, ∑ u ∈ m.divisors, (1 : ℝ) * 1 =
              ∑ m ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 N, if a ∣ m then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
            have hflt : (Finset.Icc 1 N).filter (fun a => a ∣ m) = m.divisors := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
              exact ⟨fun ⟨_, hd⟩ => ⟨hd, by omega⟩,
                fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hm1, le_trans (Nat.le_of_dvd hm1 hd) hmN⟩, hd⟩⟩
            rw [← Finset.sum_filter, hflt]
            simp
          rw [hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter]; simp
    _ ≤ ∑ a ∈ Finset.Icc 1 N, ((N : ℝ) * (1 / (a : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have hinj : Set.InjOn (fun m => m / a)
              (((Finset.Icc 1 N).filter (fun m => a ∣ m)) : Set ℕ) := by
            intro m1 h1 m2 h2 heq
            have hd1 := (Finset.mem_filter.mp h1).2
            have hd2 := (Finset.mem_filter.mp h2).2
            dsimp at heq
            rw [← Nat.mul_div_cancel' hd1, heq, Nat.mul_div_cancel' hd2]
          have hsub : ((Finset.Icc 1 N).filter (fun m => a ∣ m)).image (· / a) ⊆
              Finset.Icc 1 (N / a) := by
            intro q hq
            rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
            rcases Finset.mem_filter.mp hm with ⟨hm_Icc, hd⟩
            rcases Finset.mem_Icc.mp hm_Icc with ⟨hm1, hmN⟩
            have hmul : a * (m / a) = m := Nat.mul_div_cancel' hd
            have hq1 : 1 ≤ m / a := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
            exact Finset.mem_Icc.mpr ⟨hq1, Nat.div_le_div_right hmN⟩
          have hcard : ((Finset.Icc 1 N).filter (fun m => a ∣ m)).card ≤ N / a := by
            calc ((Finset.Icc 1 N).filter (fun m => a ∣ m)).card
                = (((Finset.Icc 1 N).filter (fun m => a ∣ m)).image (· / a)).card :=
                    (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.Icc 1 (N / a)).card := Finset.card_le_card hsub
              _ = N / a := by simp
          have hdiv_le : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) * (1 / (a : ℝ)) := by
            have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
            rw [mul_one_div, le_div_iff₀ ha_r]
            exact_mod_cast Nat.div_mul_le_self N a
          exact le_trans (by exact_mod_cast hcard) hdiv_le
    _ = (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 / (a : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hN) (Nat.cast_nonneg N)

private lemma squarefree_dvd_mul_split {k u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hsf : Squarefree k) (hdvd : k ∣ u * v) :
    let a := Nat.gcd k u
    let b := k / a
    a * b = k ∧
    (a ∈ u.divisors ∧ Squarefree a) ∧
    (b ∈ v.divisors ∧ Squarefree b) := by
  intro a b
  have ha_k : a ∣ k := Nat.gcd_dvd_left k u
  have hab : a * b = k := Nat.mul_div_cancel' ha_k
  have ha_u : a ∣ u := Nat.gcd_dvd_right k u
  have hsf_a : Squarefree a := hsf.squarefree_of_dvd ha_k
  have hb_k : b ∣ k := ⟨a, by rw [mul_comm, hab]⟩
  have hsf_b : Squarefree b := hsf.squarefree_of_dvd hb_k
  have hcop_bu : Nat.Coprime b u := by
    refine Nat.coprime_of_dvd' fun p hp hpb hpu => ?_
    have hpk : p ∣ k := dvd_trans hpb hb_k
    have hpa : p ∣ a := Nat.dvd_gcd hpk hpu
    have hp2k : p * p ∣ k := hab ▸ mul_dvd_mul hpa hpb
    exact (hp.not_isUnit (hsf p hp2k)).elim
  have hb_v : b ∣ v := hcop_bu.dvd_of_dvd_mul_left (dvd_trans hb_k hdvd)
  exact ⟨hab, ⟨Nat.mem_divisors.mpr ⟨ha_u, hu⟩, hsf_a⟩,
    ⟨Nat.mem_divisors.mpr ⟨hb_v, hv⟩, hsf_b⟩⟩


private lemma sum_divisors_moebius_dvd_eq_ite_coprime (a : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (if Nat.Coprime a M then (1 : ℝ) else 0) =
      ∑ k ∈ M.divisors, if k ∣ a then (μ k : ℝ) else 0 := by
  have hM0 : M ≠ 0 := by omega
  have hg0 : Nat.gcd a M ≠ 0 := fun h => hM0 (Nat.gcd_eq_zero_iff.mp h).2
  have hflt : M.divisors.filter (· ∣ a) = (Nat.gcd a M).divisors := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hkM, _⟩, hka⟩ => ⟨Nat.dvd_gcd hka hkM, hg0⟩,
      fun ⟨hkg, _⟩ => ⟨⟨dvd_trans hkg (Nat.gcd_dvd_right a M), hM0⟩,
        dvd_trans hkg (Nat.gcd_dvd_left a M)⟩⟩
  rw [← Finset.sum_filter, hflt]
  have hid := congr_arg (fun f : ArithmeticFunction ℤ => (f (Nat.gcd a M) : ℝ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hid
  simp only [Int.cast_sum] at hid
  rw [hid]
  change (if Nat.gcd a M = 1 then (1 : ℝ) else 0) = _
  split_ifs <;> simp

private lemma dvd_and_dvd_natAbs_ediv_iff {k₄ v₂ y₁ : ℕ} (hv2 : 1 ≤ v₂) (hy1 : 1 ≤ y₁)
    (Δ : ℤ) :
    (((v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ Δ ∧
      k₄ ∣ (Δ / ((v₂ * y₁ ^ 2 : ℕ) : ℤ)).natAbs) ↔
      ((k₄ * v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ Δ := by
  set D : ℤ := ((v₂ * y₁ ^ 2 : ℕ) : ℤ)
  have hD_ne : D ≠ 0 := by dsimp [D]; positivity
  constructor
  · rintro ⟨hd1, hk⟩
    have hk_int : (k₄ : ℤ) ∣ (Δ / D) := Int.ofNat_dvd_left.mpr hk
    rcases hk_int with ⟨r, hr⟩
    have hmul : D * (Δ / D) = Δ := Int.mul_ediv_cancel' hd1
    refine ⟨r, ?_⟩
    calc Δ = D * (Δ / D) := hmul.symm
      _ = D * ((k₄ : ℤ) * r) := by rw [hr]
      _ = ((k₄ * v₂ * y₁ ^ 2 : ℕ) : ℤ) * r := by dsimp [D]; ring
  · rintro ⟨r, hr⟩
    have hrew : Δ = D * ((k₄ : ℤ) * r) := by
      rw [hr]; dsimp [D]; ring
    refine ⟨⟨(k₄ : ℤ) * r, hrew⟩, ?_⟩
    rw [hrew, Int.mul_ediv_cancel_left _ hD_ne, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right k₄ r.natAbs

private lemma coprime_zmod_val_iff_natAbs {y q : ℕ} [NeZero q] (hyq : y ∣ q) (z : ℤ) :
    Nat.Coprime y ((z : ZMod q).val) ↔ Nat.Coprime y z.natAbs := by
  constructor
  · intro h
    exact (coprime_val_iff_of_dvd hyq (z : ZMod q)).mp h z rfl
  · intro h
    set r : ZMod q := (z : ZMod q)
    have hdvd_q : (q : ℤ) ∣ (z - (r.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [ZMod.natCast_zmod_val]; dsimp [r]; rw [sub_self]
    have hdvd_y : (y : ℤ) ∣ (z - (r.val : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hyq) hdvd_q
    refine Nat.coprime_of_dvd' fun p _ hpy hpr => ?_
    have h1 : (p : ℤ) ∣ (z - (r.val : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpy) hdvd_y
    have h2 : (p : ℤ) ∣ z := by
      have := dvd_add h1 (Int.natCast_dvd_natCast.mpr hpr)
      simpa using this
    exact h ▸ Nat.dvd_gcd hpy (Int.ofNat_dvd_left.mp h2)

private lemma integrable_indicator_one_of_lt_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {E : Set α} (hE : MeasurableSet E) (hfin : ν E < ⊤) :
    Integrable (E.indicator (fun _ : α => (1 : ℝ))) ν ∧
      (∫ x, E.indicator (fun _ : α => (1 : ℝ)) x ∂ν) = ν.real E := by
  have hintOn : IntegrableOn (fun _ : α => (1 : ℝ)) E ν :=
    integrableOn_const (hs := hfin.ne)
  have hint : Integrable (E.indicator (fun _ : α => (1 : ℝ))) ν :=
    (integrable_indicator_iff hE).mpr hintOn
  have hval : (∫ x, E.indicator (fun _ : α => (1 : ℝ)) x ∂ν) = ν.real E := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  exact ⟨hint, hval⟩

private lemma abs_integral_le_of_support_subset {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {Box : Set α} (hBox : MeasurableSet Box) (hfin : ν Box < ⊤)
    {f : α → ℝ} (hf : Integrable f ν) {ε : ℝ} (_hε : 0 ≤ ε)
    (hsupp : ∀ x, x ∉ Box → f x = 0)
    (hbound : ∀ x ∈ Box, |f x| ≤ ε) :
    |∫ x, f x ∂ν| ≤ ν.real Box * ε := by
  have hBox_int : Integrable (Box.indicator (fun _ : α => ε)) ν :=
    (integrable_indicator_iff hBox).mpr (integrableOn_const (hs := hfin.ne))
  have hpt : ∀ x, |f x| ≤ Box.indicator (fun _ : α => ε) x := fun x => by
    by_cases hx : x ∈ Box
    · rw [Set.indicator_of_mem hx]; exact hbound x hx
    · rw [Set.indicator_of_notMem hx, hsupp x hx, abs_zero]
  calc |∫ x, f x ∂ν| = ‖∫ x, f x ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm f
    _ = ∫ x, |f x| ∂ν := by simp_rw [Real.norm_eq_abs]
    _ ≤ ∫ x, Box.indicator (fun _ : α => ε) x ∂ν :=
        integral_mono hf.abs hBox_int hpt
    _ = ν.real Box * ε := by
        rw [integral_indicator hBox, setIntegral_const, smul_eq_mul]

/-- Global upper bound on `|sieveFactorX4|` via the 3-way squarefree divisor split
`k₄ = a * b₁ * b₂` (`a ∣ v₂`, `b₁ ∣ w₁`, `b₂ ∣ y₂`). -/
lemma abs_sieveFactorX4_le {d : ℤ} (hd : d ≠ 0) {g w₁ v₂ y₁ y₂ : ℕ}
    (hval : IsValidOuter d g w₁ v₂ y₁ y₂) :
    |sieveFactorX4 d g w₁ v₂ y₁ y₂| ≤
      (((4 * d.natAbs ^ 2) ^ (2 * d.natAbs) : ℕ) : ℝ) *
        (6 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω y₁) *
        ∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ) := by
  rcases hval with ⟨hg1, hg_dvd, hw1, _, hv2, hsf_v2, hy1, hy2⟩
  set Cbad : ℝ := (((4 * d.natAbs ^ 2) ^ (2 * d.natAbs) : ℕ) : ℝ)
  have hCbad_nn : 0 ≤ Cbad := Nat.cast_nonneg _
  unfold sieveFactorX4
  set M₄ : ℕ := v₂ * w₁ * y₂
  have h1 : |∑ k₄ ∈ M₄.divisors,
      (μ k₄ : ℝ) * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ)| ≤
      ∑ k₄ ∈ M₄.divisors.filter Squarefree,
        (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ) := by
    calc |∑ k₄ ∈ M₄.divisors, (μ k₄ : ℝ) * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ)|
        ≤ ∑ k₄ ∈ M₄.divisors,
            |(μ k₄ : ℝ) * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k₄ ∈ M₄.divisors,
            if Squarefree k₄ then (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ) else 0 := by
          refine Finset.sum_le_sum fun k₄ _ => ?_
          by_cases hsf : Squarefree k₄
          · simp only [hsf, ↓reduceIte, abs_div, abs_mul, Nat.abs_cast]
            have hmu_le : |(μ k₄ : ℝ)| ≤ 1 := by
              rcases moebius_eq_or k₄ with h | h | h <;> simp [h]
            calc |(μ k₄ : ℝ)| * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ)
                ≤ 1 * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hmu_le (Nat.cast_nonneg _))
                    (Nat.cast_nonneg _)
              _ = (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ) := by ring
          · simp [hsf, moebius_eq_zero_of_not_squarefree hsf]
      _ = ∑ k₄ ∈ M₄.divisors.filter Squarefree,
            (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ) := by
          rw [← Finset.sum_filter]
  let ψ : ℕ → ℕ × (ℕ × ℕ) := fun k₄ =>
    let a := Nat.gcd k₄ v₂
    let b := k₄ / a
    let b₂ := Nat.gcd b y₂
    let b₁ := b / b₂
    (a, (b₁, b₂))
  have hψ_spec : ∀ k₄ ∈ M₄.divisors.filter Squarefree,
      (ψ k₄).1 * ((ψ k₄).2.1 * (ψ k₄).2.2) = k₄ ∧
      (ψ k₄) ∈ (v₂.divisors.filter Squarefree) ×ˢ
        ((w₁.divisors.filter Squarefree) ×ˢ y₂.divisors) := by
    intro k₄ hk₄
    rcases Finset.mem_filter.mp hk₄ with ⟨hk_div, hsf_k4⟩
    have hd1 : k₄ ∣ v₂ * (w₁ * y₂) := by
      have h := Nat.dvd_of_mem_divisors hk_div
      rwa [show v₂ * (w₁ * y₂) = M₄ by dsimp [M₄]; ring]
    obtain ⟨hab, ⟨ha_div, ha_sf⟩, ⟨hb_div, hb_sf⟩⟩ :=
      squarefree_dvd_mul_split (by omega) (by positivity) hsf_k4 hd1
    have hd2 : (k₄ / Nat.gcd k₄ v₂) ∣ y₂ * w₁ := by
      have h := Nat.dvd_of_mem_divisors hb_div
      rwa [mul_comm w₁ y₂] at h
    obtain ⟨hbb, ⟨hb2_div, _⟩, ⟨hb1_div, hb1_sf⟩⟩ :=
      squarefree_dvd_mul_split (by omega) (by omega) hb_sf hd2
    refine ⟨?_, ?_⟩
    · dsimp [ψ]
      calc Nat.gcd k₄ v₂ * ((k₄ / Nat.gcd k₄ v₂) / Nat.gcd (k₄ / Nat.gcd k₄ v₂) y₂ *
              Nat.gcd (k₄ / Nat.gcd k₄ v₂) y₂)
          = Nat.gcd k₄ v₂ * (Nat.gcd (k₄ / Nat.gcd k₄ v₂) y₂ *
              ((k₄ / Nat.gcd k₄ v₂) / Nat.gcd (k₄ / Nat.gcd k₄ v₂) y₂)) := by ring
        _ = Nat.gcd k₄ v₂ * (k₄ / Nat.gcd k₄ v₂) := by rw [hbb]
        _ = k₄ := hab
    · dsimp [ψ]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha_div, ha_sf⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hb1_div, hb1_sf⟩, hb2_div⟩⟩
  have hψ_inj : Set.InjOn ψ ((M₄.divisors.filter Squarefree) : Set ℕ) := by
    intro k1 h1 k2 h2 heq
    have hp1 := (hψ_spec k1 h1).1
    have hp2 := (hψ_spec k2 h2).1
    rw [← hp1, ← hp2, heq]
  have hstep2 :
      ∑ k₄ ∈ M₄.divisors.filter Squarefree,
        (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ) ≤
      ∑ k₄ ∈ M₄.divisors.filter Squarefree,
        (Cbad * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) *
          ((2 : ℝ) ^ (ω (ψ k₄).1) * (2 : ℝ) ^ (ω (ψ k₄).2.1) *
            (((2 : ℝ) ^ (ω (ψ k₄).2.2)) / ((ψ k₄).2.2 : ℝ))) := by
    refine Finset.sum_le_sum fun k₄ hk₄ => ?_
    rcases Finset.mem_filter.mp hk₄ with ⟨hk_div, hsf_k4⟩
    have hk4_pos : 1 ≤ k₄ := Nat.pos_of_mem_divisors hk_div
    have hres_le := resCountY3_le hd hg1 hg_dvd hv2 hsf_v2 hy1 hy2 hk4_pos hsf_k4
    obtain ⟨hprod_k4, hmem_prod⟩ := hψ_spec k₄ hk₄
    rcases Finset.mem_product.mp hmem_prod with ⟨ha_f, hb_f⟩
    rcases Finset.mem_product.mp hb_f with ⟨hb1_f, hb2_div⟩
    set a := (ψ k₄).1
    set b₁ := (ψ k₄).2.1
    set b₂ := (ψ k₄).2.2
    have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha_f).1
    have hb1_pos : 1 ≤ b₁ := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb1_f).1
    have hb2_pos : 1 ≤ b₂ := Nat.pos_of_mem_divisors hb2_div
    have hgcd_le_a : Nat.gcd k₄ (Nat.gcd v₂ y₂) ≤ a := by
      dsimp [a, ψ]
      refine Nat.le_of_dvd ha_pos (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
      exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hdiv_le : (Nat.gcd k₄ (Nat.gcd v₂ y₂) : ℝ) / (k₄ : ℝ) ≤ 1 / (b₂ : ℝ) := by
      have hk4_r : (k₄ : ℝ) = (a : ℝ) * ((b₁ : ℝ) * (b₂ : ℝ)) := by exact_mod_cast hprod_k4.symm
      have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
      have hb1_r : (1 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb1_pos
      have hb2_r : (0 : ℝ) < (b₂ : ℝ) := Nat.cast_pos.mpr hb2_pos
      calc (Nat.gcd k₄ (Nat.gcd v₂ y₂) : ℝ) / (k₄ : ℝ)
          ≤ (a : ℝ) / ((a : ℝ) * ((b₁ : ℝ) * (b₂ : ℝ))) := by
            rw [hk4_r]; exact div_le_div_of_nonneg_right (by exact_mod_cast hgcd_le_a) (by positivity)
        _ = 1 / ((b₁ : ℝ) * (b₂ : ℝ)) := by field_simp [ha_r.ne']
        _ ≤ 1 / (1 * (b₂ : ℝ)) :=
            one_div_le_one_div_of_le (by linarith) (mul_le_mul_of_nonneg_right hb1_r hb2_r.le)
        _ = 1 / (b₂ : ℝ) := by rw [one_mul]
    have homega_le : (2 : ℝ) ^ (ω (k₄ * v₂ * y₁)) ≤
        (2 : ℝ) ^ (ω a) * (2 : ℝ) ^ (ω b₁) * (2 : ℝ) ^ (ω b₂) *
          (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) := by
      have h12 : (2 : ℝ) ^ (ω (k₄ * v₂ * y₁)) ≤
          (2 : ℝ) ^ (ω k₄) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) := by
        calc (2 : ℝ) ^ (ω (k₄ * v₂ * y₁))
            ≤ (2 : ℝ) ^ (ω (k₄ * v₂)) * (2 : ℝ) ^ (ω y₁) :=
              pow_omega_mul_le (by norm_num) (by positivity) (by omega)
          _ ≤ ((2 : ℝ) ^ (ω k₄) * (2 : ℝ) ^ (ω v₂)) * (2 : ℝ) ^ (ω y₁) :=
              mul_le_mul_of_nonneg_right
                (pow_omega_mul_le (by norm_num) (by omega) (by omega)) (by positivity)
          _ = (2 : ℝ) ^ (ω k₄) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) := by ring
      have hk_om : (2 : ℝ) ^ (ω k₄) ≤ (2 : ℝ) ^ (ω a) * (2 : ℝ) ^ (ω b₁) * (2 : ℝ) ^ (ω b₂) := by
        rw [← hprod_k4]
        calc (2 : ℝ) ^ (ω (a * (b₁ * b₂)))
            ≤ (2 : ℝ) ^ (ω a) * (2 : ℝ) ^ (ω (b₁ * b₂)) :=
              pow_omega_mul_le (by norm_num) (by omega) (by positivity)
          _ ≤ (2 : ℝ) ^ (ω a) * ((2 : ℝ) ^ (ω b₁) * (2 : ℝ) ^ (ω b₂)) :=
              mul_le_mul_of_nonneg_left
                (pow_omega_mul_le (by norm_num) (by omega) (by omega)) (by positivity)
          _ = (2 : ℝ) ^ (ω a) * (2 : ℝ) ^ (ω b₁) * (2 : ℝ) ^ (ω b₂) := by ring
      calc (2 : ℝ) ^ (ω (k₄ * v₂ * y₁))
          ≤ ((2 : ℝ) ^ (ω a) * (2 : ℝ) ^ (ω b₁) * (2 : ℝ) ^ (ω b₂)) *
              (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) := by
              nlinarith [h12, hk_om, show (0 : ℝ) ≤ (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) by positivity]
        _ = (2 : ℝ) ^ (ω a) * (2 : ℝ) ^ (ω b₁) * (2 : ℝ) ^ (ω b₂) *
              (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) := by ring
    have hres_r : (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) ≤
        Cbad * (2 : ℝ) ^ (ω (k₄ * v₂ * y₁)) * (Nat.gcd k₄ (Nat.gcd v₂ y₂) : ℝ) := by
      dsimp [Cbad]; exact_mod_cast hres_le
    calc (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ)
        ≤ (Cbad * (2 : ℝ) ^ (ω (k₄ * v₂ * y₁)) * (Nat.gcd k₄ (Nat.gcd v₂ y₂) : ℝ)) / (k₄ : ℝ) :=
          div_le_div_of_nonneg_right hres_r (Nat.cast_nonneg _)
      _ = Cbad * (2 : ℝ) ^ (ω (k₄ * v₂ * y₁)) *
            ((Nat.gcd k₄ (Nat.gcd v₂ y₂) : ℝ) / (k₄ : ℝ)) := by ring
      _ ≤ Cbad * ((2 : ℝ) ^ (ω a) * (2 : ℝ) ^ (ω b₁) * (2 : ℝ) ^ (ω b₂) *
            (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) * (1 / (b₂ : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left homega_le hCbad_nn) hdiv_le
            (by positivity) (by positivity)
      _ = (Cbad * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) *
            ((2 : ℝ) ^ (ω a) * (2 : ℝ) ^ (ω b₁) * (((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ))) := by ring
  set Target := (v₂.divisors.filter Squarefree) ×ˢ
    ((w₁.divisors.filter Squarefree) ×ˢ y₂.divisors)
  have hsub : (M₄.divisors.filter Squarefree).image ψ ⊆ Target := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k₄, hk₄, rfl⟩
    exact (hψ_spec k₄ hk₄).2
  have hstep3 :
      ∑ k₄ ∈ M₄.divisors.filter Squarefree,
        ((2 : ℝ) ^ (ω (ψ k₄).1) * (2 : ℝ) ^ (ω (ψ k₄).2.1) *
          (((2 : ℝ) ^ (ω (ψ k₄).2.2)) / ((ψ k₄).2.2 : ℝ))) ≤
      (3 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) *
        ∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ) := by
    calc ∑ k₄ ∈ M₄.divisors.filter Squarefree,
            ((2 : ℝ) ^ (ω (ψ k₄).1) * (2 : ℝ) ^ (ω (ψ k₄).2.1) *
              (((2 : ℝ) ^ (ω (ψ k₄).2.2)) / ((ψ k₄).2.2 : ℝ)))
        = ∑ p ∈ (M₄.divisors.filter Squarefree).image ψ,
            ((2 : ℝ) ^ (ω p.1) * (2 : ℝ) ^ (ω p.2.1) *
              (((2 : ℝ) ^ (ω p.2.2)) / (p.2.2 : ℝ))) := by
            rw [Finset.sum_image hψ_inj]
      _ ≤ ∑ p ∈ Target,
            ((2 : ℝ) ^ (ω p.1) * ((2 : ℝ) ^ (ω p.2.1) *
              (((2 : ℝ) ^ (ω p.2.2)) / (p.2.2 : ℝ)))) := by
            have heq : ∀ p : ℕ × (ℕ × ℕ),
                (2 : ℝ) ^ (ω p.1) * (2 : ℝ) ^ (ω p.2.1) * (((2 : ℝ) ^ (ω p.2.2)) / (p.2.2 : ℝ)) =
                (2 : ℝ) ^ (ω p.1) * ((2 : ℝ) ^ (ω p.2.1) * (((2 : ℝ) ^ (ω p.2.2)) / (p.2.2 : ℝ))) :=
              fun _ => by ring
            simp_rw [heq]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ a ∈ v₂.divisors.filter Squarefree, (2 : ℝ) ^ (ω a)) *
            ((∑ b₁ ∈ w₁.divisors.filter Squarefree, (2 : ℝ) ^ (ω b₁)) *
              (∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ))) := by
            dsimp [Target]
            rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
            congr 1
            rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
      _ ≤ (3 : ℝ) ^ (ω v₂) * ((3 : ℝ) ^ (ω w₁) *
            ∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ)) := by
            have hv_bd : ∑ a ∈ v₂.divisors.filter Squarefree, (2 : ℝ) ^ (ω a) ≤ (3 : ℝ) ^ (ω v₂) := by
              simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
                sum_divisors_squarefree_pow_omega_le hv2 (by norm_num : (0 : ℝ) ≤ 2)
            have hw_bd : ∑ b₁ ∈ w₁.divisors.filter Squarefree, (2 : ℝ) ^ (ω b₁) ≤ (3 : ℝ) ^ (ω w₁) := by
              simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
                sum_divisors_squarefree_pow_omega_le hw1 (by norm_num : (0 : ℝ) ≤ 2)
            refine mul_le_mul hv_bd
              (mul_le_mul_of_nonneg_right hw_bd (Finset.sum_nonneg fun _ _ => by positivity))
              (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) *
            ∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ) := by ring
  have h23 : (2 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω v₂) = (6 : ℝ) ^ (ω v₂) := by
    rw [← mul_pow]; norm_num
  calc |∑ k₄ ∈ M₄.divisors, (μ k₄ : ℝ) * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ)|
      ≤ (Cbad * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) *
          ((3 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) *
            ∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ)) := by
          refine le_trans h1 (le_trans hstep2 ?_)
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ = Cbad * ((2 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω v₂)) *
          (3 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω y₁) *
          ∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ) := by ring
    _ = Cbad * (6 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω y₁) *
          ∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ) := by rw [h23]

/-- **Step A (Per-Fiber `y₃` Congruence-Interval Sieve)**:
Approximates `(innerFiber d B g w₁ v₂ y₁ y₂).card` by the `x₄`-sieved horizontal slice-volume sum
over `y₀ ∈ Icc 1 ⌊B⌋₊` with `Coprime y₀ (g w₁ v₂ y₁)`. -/
private lemma ite_and_four (P Q R S : Prop)
    [Decidable P] [Decidable Q] [Decidable R] [Decidable S] :
    (((if P ∧ Q ∧ R ∧ S then (1 : ℕ) else 0) : ℕ) : ℝ) =
      if P ∧ Q ∧ S then (if R then (1 : ℝ) else 0) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;>
    simp [hP, hQ, hR, hS]

private lemma ite_congr_prop {α : Type*} (P Q : Prop) [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P
  · have hQ : Q := h.mp hP; simp [hP, hQ]
  · have hQ : ¬ Q := fun hq => hP (h.mpr hq); simp [hP, hQ]

lemma abs_card_innerFiber_sub_y0SliceSum_le {d : ℤ} (hd : d ≠ 0) {B : ℝ} (hB : 1 ≤ B)
    {g w₁ v₂ y₁ y₂ : ℕ} (hval : IsValidOuter d g w₁ v₂ y₁ y₂) :
    let N := Nat.floor B
    let M₀ := g * w₁ * v₂ * y₁
    let K := fiberDomain d B g w₁ v₂ y₁ y₂
    |((innerFiber d B g w₁ v₂ y₁ y₂).card : ℝ) -
      (sieveFactorX4 d g w₁ v₂ y₁ y₂ / (((v₂ * y₁ ^ 2 : ℕ) : ℝ))) *
        ∑ y₀ ∈ (Finset.Icc 1 N).filter (fun y₀ => Nat.Coprime y₀ M₀),
          volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K }| ≤
      2 * (((4 * d.natAbs ^ 2) ^ (2 * d.natAbs) : ℕ) : ℝ) *
        (Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) *
        (Nat.gcd v₂ y₂ : ℝ) *
        (6 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) * (3 : ℝ) ^ (ω y₂) * (2 : ℝ) ^ (ω y₁) := by
  intro N M₀ K
  rcases hval with ⟨hg1, hg_dvd, hw1, hcw1, hv2, hsf_v2, hy1, hy2⟩
  have hval' : IsValidOuter d g w₁ v₂ y₁ y₂ :=
    ⟨hg1, hg_dvd, hw1, hcw1, hv2, hsf_v2, hy1, hy2⟩
  set M₄ : ℕ := v₂ * w₁ * y₂
  have hM4_pos : 1 ≤ M₄ := by dsimp [M₄]; exact Nat.succ_le_of_lt (by positivity)
  set B3 : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  set Y0_all : Finset ℕ := (Finset.Icc 1 N).filter (fun y₀ => Nat.Coprime y₀ M₀)
  set Y0_act : Finset ℕ := Y0_all.filter
    (fun y₀ => ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * (y₀ : ℝ) ^ 2 ≤ B)
  set R₃ : ℝ := B / ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ)
  have hR3_nn : 0 ≤ R₃ := by dsimp [R₃]; positivity
  have hK_box := fiberDomain_subset_box (y₁ := y₁) hB hg1 hw1 hv2 hy2 d
  have hB3_cov : ∀ (y₀ : ℕ) (z : ℤ), ((y₀ : ℝ), (z : ℝ)) ∈ K → z ∈ B3 := by
    intro y₀ z hzK
    have hz_Icc : (z : ℝ) ∈ Set.Icc (-R₃) R₃ := (hK_box hzK).2
    have hR3_le_B : R₃ ≤ B := by
      dsimp [R₃]
      refine div_le_self (le_trans zero_le_one hB) ?_
      exact_mod_cast (Nat.succ_le_of_lt (by positivity : 0 < g * w₁ ^ 2 * v₂ * y₂))
    have habs : |(z : ℝ)| ≤ B := le_trans (abs_le.mpr hz_Icc) hR3_le_B
    have hnat_le : z.natAbs ≤ N := Nat.le_floor (by rwa [real_cast_natAbs])
    exact Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hnat_le))
  let y3Set : ℕ → Finset ℤ := fun y₀ =>
    B3.filter fun y₃ : ℤ =>
      Nat.Coprime y₁ y₃.natAbs ∧
      ((v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) ∧
      Nat.Coprime
        (((y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) /
          ((v₂ * y₁ ^ 2 : ℕ) : ℤ)).natAbs) M₄ ∧
      ((y₀ : ℝ), (y₃ : ℝ)) ∈ K
  have hcard_split : ((innerFiber d B g w₁ v₂ y₁ y₂).card : ℝ) =
      ∑ y₀ ∈ Y0_act, ((y3Set y₀).card : ℝ) := by
    have h1 : ((innerFiber d B g w₁ v₂ y₁ y₂).card : ℝ) =
        ∑ y₀ ∈ Y0_all, ((y3Set y₀).card : ℝ) := by
      have hbij : innerFiber d B g w₁ v₂ y₁ y₂ =
          Y0_all.biUnion (fun y₀ => (y3Set y₀).image (fun y₃ => (y₀, y₃))) := by
        ext ⟨y₀, y₃⟩
        simp only [innerFiber, Y0_all, y3Set, B3, N, M₀, M₄, K,
          Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hy0I, hy3I⟩, hc0, hc1, hdv, hc4, hK⟩
          exact ⟨y₀, ⟨hy0I, hc0⟩, y₃, ⟨hy3I, hc1, hdv, hc4, hK⟩, rfl, rfl⟩
        · rintro ⟨y₀', ⟨hy0I, hc0⟩, y₃', ⟨hy3I, hc1, hdv, hc4, hK⟩, rfl, rfl⟩
          exact ⟨⟨hy0I, hy3I⟩, hc0, hc1, hdv, hc4, hK⟩
      have hdisj : (Y0_all : Set ℕ).PairwiseDisjoint
          (fun y₀ => (y3Set y₀).image (fun y₃ => (y₀, y₃))) := by
        intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hab (Prod.mk.inj heq).1.symm
      rw [hbij, Finset.card_biUnion hdisj, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y₀ _ => ?_
      have hinj : Set.InjOn (fun y₃ : ℤ => (y₀, y₃)) ((y3Set y₀) : Set ℤ) :=
        fun _ _ _ _ h => (Prod.mk.inj h).2
      rw [Finset.card_image_of_injOn hinj]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y₀ hy0 hnot => ?_
    have hgt : ¬ (((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * (y₀ : ℝ) ^ 2 ≤ B) :=
      fun hle => hnot (Finset.mem_filter.mpr ⟨hy0, hle⟩)
    have hemp : y3Set y₀ = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro y₃ _ ⟨_, _, _, hKm⟩
      exact hgt hKm.2.1
    simp [hemp]
  have hvol_split :
      ∑ y₀ ∈ Y0_all, volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K } =
      ∑ y₀ ∈ Y0_act, volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K } := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y₀ hy0 hnot => ?_
    have hgt : ¬ (((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * (y₀ : ℝ) ^ 2 ≤ B) :=
      fun hle => hnot (Finset.mem_filter.mpr ⟨hy0, hle⟩)
    have hemp : { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K } = ∅ := by
      ext u₃
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      intro hKm; exact hgt hKm.2.1
    simp [hemp, Measure.real]
  rw [hcard_split, hvol_split, Finset.mul_sum, ← Finset.sum_sub_distrib]
  set Cbad : ℝ := (((4 * d.natAbs ^ 2) ^ (2 * d.natAbs) : ℕ) : ℝ)
  set perY0Err : ℝ :=
    2 * Cbad * (Nat.gcd v₂ y₂ : ℝ) *
      (6 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) * (3 : ℝ) ^ (ω y₂) * (2 : ℝ) ^ (ω y₁)
  have hper_y0 : ∀ y₀ ∈ Y0_act,
      |((y3Set y₀).card : ℝ) -
        (sieveFactorX4 d g w₁ v₂ y₁ y₂ / (((v₂ * y₁ ^ 2 : ℕ) : ℝ))) *
          volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K }| ≤ perY0Err := by
    intro y₀ hy0_act
    have hy0_all := (Finset.mem_filter.mp hy0_act).1
    have hcop_y0 : Nat.Coprime y₀ M₀ := (Finset.mem_filter.mp hy0_all).2
    set S₃ : Set ℝ := { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K }
    have hS3_dec : DecompOrdConnected 2 S₃ :=
      decompOrdConnected_fiberDomain_u3 d B g w₁ v₂ y₁ y₂ (y₀ : ℝ)
    have hS3_sub : S₃ ⊆ Set.Icc (-R₃) R₃ := fun u₃ hu₃ => (hK_box hu₃).2
    let y3DivSet : ℕ → Finset ℤ := fun k₄ =>
      B3.filter fun y₃ : ℤ =>
        Nat.Coprime y₁ y₃.natAbs ∧
        ((k₄ * v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) ∧
        ((y₀ : ℝ), (y₃ : ℝ)) ∈ K
    have hmoeb : ((y3Set y₀).card : ℝ) =
        ∑ k₄ ∈ M₄.divisors, (μ k₄ : ℝ) * ((y3DivSet k₄).card : ℝ) := by
      have h1 : ((y3Set y₀).card : ℝ) =
          ∑ y₃ ∈ B3,
            if (Nat.Coprime y₁ y₃.natAbs ∧
                ((v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) ∧
                ((y₀ : ℝ), (y₃ : ℝ)) ∈ K) then
              (if Nat.Coprime
                  (((y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) /
                    ((v₂ * y₁ ^ 2 : ℕ) : ℤ)).natAbs) M₄ then (1 : ℝ) else 0)
            else 0 := by
        dsimp [y3Set]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun y₃ _ => ?_
        exact ite_and_four _ _ _ _
      rw [h1]
      have h2 : ∀ y₃ ∈ B3,
          (if (Nat.Coprime y₁ y₃.natAbs ∧
              ((v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) ∧
              ((y₀ : ℝ), (y₃ : ℝ)) ∈ K) then
            (if Nat.Coprime
                (((y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) /
                  ((v₂ * y₁ ^ 2 : ℕ) : ℤ)).natAbs) M₄ then (1 : ℝ) else 0)
          else 0) =
          ∑ k₄ ∈ M₄.divisors,
            if (Nat.Coprime y₁ y₃.natAbs ∧
                ((k₄ * v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) ∧
                ((y₀ : ℝ), (y₃ : ℝ)) ∈ K) then (μ k₄ : ℝ) else 0 := by
        intro y₃ _
        rw [sum_divisors_moebius_dvd_eq_ite_coprime _ hM4_pos]
        split_ifs with hP
        · refine Finset.sum_congr rfl fun k₄ _ => ?_
          rcases hP with ⟨hc1, hdv, hKm⟩
          have heq_dvd : k₄ ∣
              ((y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) /
                ((v₂ * y₁ ^ 2 : ℕ) : ℤ)).natAbs ↔
              (Nat.Coprime y₁ y₃.natAbs ∧
                ((k₄ * v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣
                  (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) ∧
                ((y₀ : ℝ), (y₃ : ℝ)) ∈ K) := by
            have := dvd_and_dvd_natAbs_ediv_iff (k₄ := k₄) hv2 hy1
              (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2)
            exact ⟨fun hk => ⟨hc1, this.mp ⟨hdv, hk⟩, hKm⟩, fun ⟨_, h, _⟩ => (this.mpr h).2⟩
          exact ite_congr_prop _ _ heq_dvd _ _
        · symm
          refine Finset.sum_eq_zero fun k₄ _ => ?_
          have hnot : ¬ (Nat.Coprime y₁ y₃.natAbs ∧
              ((k₄ * v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) ∧
              ((y₀ : ℝ), (y₃ : ℝ)) ∈ K) := by
            rintro ⟨hc1, hdv_k, hKm⟩
            have hdv := ((dvd_and_dvd_natAbs_ediv_iff (k₄ := k₄) hv2 hy1 _).mpr hdv_k).1
            exact hP ⟨hc1, hdv, hKm⟩
          simp only [hnot, ↓reduceIte]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₄ _ => ?_
      dsimp [y3DivSet]
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₃ _ => ?_
      split_ifs <;> simp
    have hmain_rew :
        (sieveFactorX4 d g w₁ v₂ y₁ y₂ / (((v₂ * y₁ ^ 2 : ℕ) : ℝ))) * volume.real S₃ =
        ∑ k₄ ∈ M₄.divisors,
          (μ k₄ : ℝ) * (((resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (((k₄ * v₂ * y₁ ^ 2 : ℕ) : ℝ))) *
            volume.real S₃) := by
      unfold sieveFactorX4
      change ((∑ k₄ ∈ M₄.divisors,
          (μ k₄ : ℝ) * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (k₄ : ℝ)) /
          (((v₂ * y₁ ^ 2 : ℕ) : ℝ))) * volume.real S₃ = _
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₄ _ => ?_
      push_cast; ring
    rw [hmoeb, hmain_rew, ← Finset.sum_sub_distrib]
    have hk4_err : ∀ k₄ ∈ M₄.divisors,
        |(μ k₄ : ℝ) * ((y3DivSet k₄).card : ℝ) -
          (μ k₄ : ℝ) * (((resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (((k₄ * v₂ * y₁ ^ 2 : ℕ) : ℝ))) *
            volume.real S₃)| ≤
        if Squarefree k₄ then 2 * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) else 0 := by
      intro k₄ hk₄
      by_cases hsf_k4 : Squarefree k₄
      · simp only [hsf_k4, ↓reduceIte, ← mul_sub, abs_mul]
        have hmu_le : |(μ k₄ : ℝ)| ≤ 1 := by
          rcases moebius_eq_or k₄ with h | h | h <;> simp [h]
        have hk4_pos : 1 ≤ k₄ := Nat.pos_of_mem_divisors hk₄
        set q : ℕ := k₄ * v₂ * y₁ ^ 2
        have hq_pos : 1 ≤ q := by dsimp [q]; exact Nat.succ_le_of_lt (by positivity)
        let _ : NeZero q := ⟨by omega⟩
        have hy1_q : y₁ ∣ q := ⟨k₄ * v₂ * y₁, by dsimp [q]; ring⟩
        set C₀ : ℤ := dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2
        let Res : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).filter fun r : ZMod q =>
          Nat.Coprime y₁ r.val ∧ r ^ 2 = (C₀ : ZMod q)
        have hRes_card : Res.card = resCountY3 d g v₂ y₁ y₂ k₄ :=
          card_y3Residues_eq_resCountY3 d hv2 hy1 hk4_pos hsf_k4
            (Nat.dvd_of_mem_divisors hk₄) hcop_y0
        have hy3_part : y3DivSet k₄ =
            Res.biUnion (fun r => B3.filter (fun y₃ : ℤ => (y₃ : ZMod q) = r ∧ (y₃ : ℝ) ∈ S₃)) := by
          ext y₃
          simp only [y3DivSet, Res, S₃, q, C₀, Finset.mem_filter, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Set.mem_ofPred]
          constructor
          · rintro ⟨hy3B, hc1, hdv, hKm⟩
            refine ⟨(y₃ : ZMod q), ⟨(coprime_zmod_val_iff_natAbs hy1_q y₃).mpr hc1, ?_⟩,
              hy3B, rfl, hKm⟩
            have hz : (((y₃ ^ 2 - C₀ : ℤ)) : ZMod q) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdv
            push_cast at hz
            exact sub_eq_zero.mp hz
          · rintro ⟨r, ⟨hcr, hsqr⟩, hy3B, rfl, hKm⟩
            refine ⟨hy3B, (coprime_zmod_val_iff_natAbs hy1_q y₃).mp hcr, ?_, hKm⟩
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast at hsqr ⊢
            rw [hsqr, sub_self]
        have hdisj_r : (Res : Set (ZMod q)).PairwiseDisjoint
            (fun r => B3.filter (fun y₃ : ℤ => (y₃ : ZMod q) = r ∧ (y₃ : ℝ) ∈ S₃)) := by
          intro r1 _ r2 _ hne
          refine Finset.disjoint_left.mpr fun y₃ h1 h2 => ?_
          exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        have hcard_r : ((y3DivSet k₄).card : ℝ) =
            ∑ r ∈ Res, ((B3.filter (fun y₃ : ℤ => (y₃ : ZMod q) = r ∧ (y₃ : ℝ) ∈ S₃)).card : ℝ) := by
          rw [hy3_part, Finset.card_biUnion hdisj_r, Nat.cast_sum]
        have hvol_r :
            ((resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (q : ℝ)) * volume.real S₃ =
            ∑ _r ∈ Res, (1 / (q : ℝ)) * volume.real S₃ := by
          rw [← hRes_card, Finset.sum_const, nsmul_eq_mul]; ring
        have hap_sum :
            |((y3DivSet k₄).card : ℝ) -
              ((resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (q : ℝ)) * volume.real S₃| ≤
            2 * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) := by
          rw [hcard_r, hvol_r, ← Finset.sum_sub_distrib]
          calc |∑ r ∈ Res, (((B3.filter (fun y₃ : ℤ => (y₃ : ZMod q) = r ∧ (y₃ : ℝ) ∈ S₃)).card : ℝ) -
                  (1 / (q : ℝ)) * volume.real S₃)|
              ≤ ∑ r ∈ Res, |((B3.filter (fun y₃ : ℤ => (y₃ : ZMod q) = r ∧ (y₃ : ℝ) ∈ S₃)).card : ℝ) -
                  (1 / (q : ℝ)) * volume.real S₃| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _r ∈ Res, (2 : ℝ) := by
                refine Finset.sum_le_sum fun r _ => ?_
                have hap := decompOrdConnected_ap_approx hq_pos r hR3_nn hS3_dec hS3_sub B3
                  (fun z hz => hB3_cov y₀ z hz)
                simpa using hap
            _ = 2 * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, hRes_card]; ring
        calc |(μ k₄ : ℝ)| * |((y3DivSet k₄).card : ℝ) -
                ((resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (q : ℝ)) * volume.real S₃|
            ≤ 1 * (2 * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ)) :=
              mul_le_mul hmu_le hap_sum (abs_nonneg _) zero_le_one
          _ = 2 * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) := one_mul _
      · simp only [hsf_k4, ↓reduceIte, moebius_eq_zero_of_not_squarefree hsf_k4,
          Int.cast_zero, zero_mul, sub_zero, abs_zero, le_rfl]
    calc |∑ k₄ ∈ M₄.divisors,
            ((μ k₄ : ℝ) * ((y3DivSet k₄).card : ℝ) -
              (μ k₄ : ℝ) * (((resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) / (((k₄ * v₂ * y₁ ^ 2 : ℕ) : ℝ))) *
                volume.real S₃))|
        ≤ ∑ k₄ ∈ M₄.divisors,
            if Squarefree k₄ then 2 * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) else 0 :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hk4_err)
      _ = ∑ k₄ ∈ M₄.divisors.filter Squarefree, 2 * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) := by
          rw [← Finset.sum_filter]
      _ ≤ ∑ k₄ ∈ M₄.divisors.filter Squarefree,
            (2 * Cbad * (Nat.gcd v₂ y₂ : ℝ) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) *
              (2 : ℝ) ^ (ω k₄) := by
          refine Finset.sum_le_sum fun k₄ hk₄ => ?_
          rcases Finset.mem_filter.mp hk₄ with ⟨hk_div, hsf_k4⟩
          have hk4_pos : 1 ≤ k₄ := Nat.pos_of_mem_divisors hk_div
          have hres := resCountY3_le hd hg1 hg_dvd hv2 hsf_v2 hy1 hy2 hk4_pos hsf_k4
          have hgcd : Nat.gcd k₄ (Nat.gcd v₂ y₂) ≤ Nat.gcd v₂ y₂ :=
            Nat.gcd_le_right _ (Nat.gcd_pos_of_pos_left y₂ hv2)
          have hom : (2 : ℝ) ^ (ω (k₄ * v₂ * y₁)) ≤
              (2 : ℝ) ^ (ω k₄) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) := by
            calc (2 : ℝ) ^ (ω (k₄ * v₂ * y₁))
                ≤ (2 : ℝ) ^ (ω (k₄ * v₂)) * (2 : ℝ) ^ (ω y₁) :=
                  pow_omega_mul_le (by norm_num) (by positivity) (by omega)
              _ ≤ ((2 : ℝ) ^ (ω k₄) * (2 : ℝ) ^ (ω v₂)) * (2 : ℝ) ^ (ω y₁) :=
                  mul_le_mul_of_nonneg_right
                    (pow_omega_mul_le (by norm_num) (by omega) (by omega)) (by positivity)
              _ = (2 : ℝ) ^ (ω k₄) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) := by ring
          have hres_r : (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ) ≤
              Cbad * (2 : ℝ) ^ (ω (k₄ * v₂ * y₁)) * (Nat.gcd v₂ y₂ : ℝ) := by
            calc (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ)
                ≤ Cbad * (2 : ℝ) ^ (ω (k₄ * v₂ * y₁)) * (Nat.gcd k₄ (Nat.gcd v₂ y₂) : ℝ) := by
                  dsimp [Cbad]; exact_mod_cast hres
              _ ≤ Cbad * (2 : ℝ) ^ (ω (k₄ * v₂ * y₁)) * (Nat.gcd v₂ y₂ : ℝ) :=
                  mul_le_mul_of_nonneg_left (by exact_mod_cast hgcd) (by positivity)
          calc 2 * (resCountY3 d g v₂ y₁ y₂ k₄ : ℝ)
              ≤ 2 * (Cbad * ((2 : ℝ) ^ (ω k₄) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) *
                  (Nat.gcd v₂ y₂ : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left
                    (le_trans hres_r (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hom (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
                    zero_le_two
            _ = (2 * Cbad * (Nat.gcd v₂ y₂ : ℝ) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) *
                  (2 : ℝ) ^ (ω k₄) := by ring
      _ ≤ (2 * Cbad * (Nat.gcd v₂ y₂ : ℝ) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) *
            ((3 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) * (3 : ℝ) ^ (ω y₂)) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsf_sum : ∑ k₄ ∈ M₄.divisors.filter Squarefree, (2 : ℝ) ^ (ω k₄) ≤
              (3 : ℝ) ^ (ω M₄) := by
            simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
              sum_divisors_squarefree_pow_omega_le hM4_pos (by norm_num : (0 : ℝ) ≤ 2)
          refine le_trans hsf_sum ?_
          dsimp [M₄]
          calc (3 : ℝ) ^ (ω (v₂ * w₁ * y₂))
              ≤ (3 : ℝ) ^ (ω (v₂ * w₁)) * (3 : ℝ) ^ (ω y₂) :=
                pow_omega_mul_le (by norm_num) (by positivity) (by omega)
            _ ≤ ((3 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁)) * (3 : ℝ) ^ (ω y₂) :=
                mul_le_mul_of_nonneg_right
                  (pow_omega_mul_le (by norm_num) (by omega) (by omega)) (by positivity)
            _ = (3 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) * (3 : ℝ) ^ (ω y₂) := by ring
      _ = perY0Err := by
          dsimp [perY0Err]
          have h23 : (2 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω v₂) = (6 : ℝ) ^ (ω v₂) := by
            rw [← mul_pow]; norm_num
          calc (2 * Cbad * (Nat.gcd v₂ y₂ : ℝ) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) *
                  ((3 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) * (3 : ℝ) ^ (ω y₂))
              = 2 * Cbad * (Nat.gcd v₂ y₂ : ℝ) *
                  ((2 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω v₂)) *
                  (3 : ℝ) ^ (ω w₁) * (3 : ℝ) ^ (ω y₂) * (2 : ℝ) ^ (ω y₁) := by ring
            _ = _ := by rw [h23]
  have hY0_card : (Y0_act.card : ℝ) ≤
      Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ)) := by
    set L : ℝ := Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))
    have hL_nn : 0 ≤ L := by dsimp [L]; positivity
    have hsub : Y0_act ⊆ Finset.Icc 1 (Nat.floor L) := by
      intro y₀ hy0
      rcases Finset.mem_filter.mp hy0 with ⟨hy0_all, hsq_le⟩
      have hy0_1 : 1 ≤ y₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy0_all).1).1
      refine Finset.mem_Icc.mpr ⟨hy0_1, Nat.le_floor ?_⟩
      dsimp [L]
      have hden_pos : (0 : ℝ) < Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ) := by
        have hv_pos : (0 : ℝ) < (v₂ : ℝ) := Nat.cast_pos.mpr hv2
        positivity
      rw [le_div_iff₀ hden_pos]
      have hprod_nn : 0 ≤ (y₀ : ℝ) * (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ)) := by positivity
      rw [← Real.sqrt_sq hprod_nn]
      refine Real.sqrt_le_sqrt ?_
      have hid : ((y₀ : ℝ) * (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) ^ 2 =
          ((v₂ * (w₁ * y₂) ^ 2 : ℕ) : ℝ) * (y₀ : ℝ) ^ 2 := by
        push_cast
        have hv_sq : Real.sqrt (v₂ : ℝ) ^ 2 = (v₂ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg v₂)
        calc ((y₀ : ℝ) * (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) ^ 2
            = (Real.sqrt (v₂ : ℝ) ^ 2) * ((w₁ : ℝ) * (y₂ : ℝ)) ^ 2 * (y₀ : ℝ) ^ 2 := by ring
          _ = (v₂ : ℝ) * ((w₁ : ℝ) * (y₂ : ℝ)) ^ 2 * (y₀ : ℝ) ^ 2 := by rw [hv_sq]
      rw [hid]; exact hsq_le
    calc (Y0_act.card : ℝ)
        ≤ ((Finset.Icc 1 (Nat.floor L)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (Nat.floor L : ℝ) := by simp
      _ ≤ L := Nat.floor_le hL_nn
  calc |∑ y₀ ∈ Y0_act,
          (((y3Set y₀).card : ℝ) -
            (sieveFactorX4 d g w₁ v₂ y₁ y₂ / (((v₂ * y₁ ^ 2 : ℕ) : ℝ))) *
              volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K })|
      ≤ ∑ y₀ ∈ Y0_act, perY0Err :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hper_y0)
    _ = (Y0_act.card : ℝ) * perY0Err := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) * perY0Err :=
        mul_le_mul_of_nonneg_right hY0_card (by dsimp [perY0Err, Cbad]; positivity)
    _ = 2 * Cbad *
          (Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) *
          (Nat.gcd v₂ y₂ : ℝ) *
          (6 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) * (3 : ℝ) ^ (ω y₂) * (2 : ℝ) ^ (ω y₁) := by
        dsimp [perY0Err]; ring

/-- **Step B (Per-Fiber `y₀` Möbius + Fubini Indicator Sieve)**:
Approximates the `y₀`-coprime horizontal slice-volume sum by
`coprimeDensity (g w₁ v₂ y₁) · volume.real (fiberDomain ...)`. -/
lemma abs_y0SliceSum_sub_fiberDomain_le (d : ℤ) {B : ℝ} (hB : 1 ≤ B)
    {g w₁ v₂ y₁ y₂ : ℕ} (hval : IsValidOuter d g w₁ v₂ y₁ y₂) :
    let N := Nat.floor B
    let M₀ := g * w₁ * v₂ * y₁
    let K := fiberDomain d B g w₁ v₂ y₁ y₂
    |(∑ y₀ ∈ (Finset.Icc 1 N).filter (fun y₀ => Nat.Coprime y₀ M₀),
        volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K }) -
      coprimeDensity M₀ * volume.real K| ≤
      (2 : ℝ) ^ (ω M₀) * (2 * B / ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ)) := by
  intro N M₀ K
  rcases hval with ⟨hg1, _, hw1, _, hv2, _, hy1, hy2⟩
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hM0_pos : 1 ≤ M₀ := by dsimp [M₀]; exact Nat.succ_le_of_lt (by positivity)
  set R₃ : ℝ := B / ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ)
  have hR3_nn : 0 ≤ R₃ := by dsimp [R₃]; positivity
  have hK_meas : MeasurableSet K := measurableSet_fiberDomain d B g w₁ v₂ y₁ y₂
  have hK_sub : K ⊆ Set.Icc (-B) B ×ˢ Set.Icc (-R₃) R₃ :=
    fiberDomain_subset_box hB hg1 hw1 hv2 hy2 d
  set Box0 : Set ℝ := Set.Icc (-B) B
  set Box3 : Set ℝ := Set.Icc (-R₃) R₃
  have hBox0_meas : MeasurableSet Box0 := measurableSet_Icc
  have hBox3_meas : MeasurableSet Box3 := measurableSet_Icc
  have hBox0_fin : volume Box0 < ⊤ := by dsimp [Box0]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hBox3_fin : volume Box3 < ⊤ := by dsimp [Box3]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hBox3_real : volume.real Box3 = 2 * R₃ := by
    dsimp [Box3]
    rw [Measure.real, Real.volume_Icc, show R₃ - -R₃ = 2 * R₃ by ring,
      ENNReal.toReal_ofReal (by positivity)]
  have hBox2D_fin : volume (Box0 ×ˢ Box3) < ⊤ := by
    change (volume.prod volume) (Box0 ×ˢ Box3) < ⊤
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hBox0_fin hBox3_fin
  have hK_fin : volume K < ⊤ := lt_of_le_of_lt (measure_mono hK_sub) hBox2D_fin
  let indK : ℝ × ℝ → ℝ := K.indicator (fun _ => (1 : ℝ))
  obtain ⟨hK_int, hK_vol⟩ := integrable_indicator_one_of_lt_top hK_meas hK_fin
  have hslice_u3 : ∀ u₀ : ℝ,
      Integrable (fun u₃ : ℝ => indK (u₀, u₃)) ∧
      (∫ u₃ : ℝ, indK (u₀, u₃)) = volume.real { u₃ : ℝ | (u₀, u₃) ∈ K } := by
    intro u₀
    set S₃ : Set ℝ := { u₃ : ℝ | (u₀, u₃) ∈ K }
    have hS3_meas : MeasurableSet S₃ := hK_meas.preimage (measurable_const.prodMk measurable_id)
    have hS3_sub : S₃ ⊆ Box3 := fun u₃ hu₃ => (hK_sub hu₃).2
    obtain ⟨hi, hv⟩ := integrable_indicator_one_of_lt_top hS3_meas
      (lt_of_le_of_lt (measure_mono hS3_sub) hBox3_fin)
    have hfn : (fun u₃ : ℝ => indK (u₀, u₃)) = S₃.indicator (fun _ => (1 : ℝ)) := by
      ext u₃; dsimp [indK, S₃]; by_cases h : (u₀, u₃) ∈ K <;> simp [h]
    rw [hfn]; exact ⟨hi, hv⟩
  have hslice_u0 : ∀ u₃ : ℝ,
      (∫ u₀ : ℝ, indK (u₀, u₃)) = volume.real { u₀ : ℝ | (u₀, u₃) ∈ K } := by
    intro u₃
    set S₀ : Set ℝ := { u₀ : ℝ | (u₀, u₃) ∈ K }
    have hS0_meas : MeasurableSet S₀ := hK_meas.preimage (measurable_id.prodMk measurable_const)
    have hS0_sub : S₀ ⊆ Box0 := fun u₀ hu₀ => (hK_sub hu₀).1
    obtain ⟨_, hv⟩ := integrable_indicator_one_of_lt_top hS0_meas
      (lt_of_le_of_lt (measure_mono hS0_sub) hBox0_fin)
    have hfn : (fun u₀ : ℝ => indK (u₀, u₃)) = S₀.indicator (fun _ => (1 : ℝ)) := by
      ext u₀; dsimp [indK, S₀]; by_cases h : (u₀, u₃) ∈ K <;> simp [h]
    rw [hfn]; exact hv
  have hK_fubini : volume.real K =
      ∫ u₃ : ℝ, volume.real { u₀ : ℝ | (u₀, u₃) ∈ K } := by
    rw [← hK_vol]
    change (∫ z : ℝ × ℝ, indK z ∂(volume.prod volume)) = _
    rw [MeasureTheory.integral_prod_symm indK hK_int]
    exact integral_congr_ae (Filter.Eventually.of_forall hslice_u0)
  have hK_right_int : Integrable (fun u₃ : ℝ => volume.real { u₀ : ℝ | (u₀, u₃) ∈ K }) :=
    (hK_int.swap.integral_prod_left).congr (Filter.Eventually.of_forall hslice_u0)
  have hmoeb :
      (∑ y₀ ∈ (Finset.Icc 1 N).filter (fun y₀ => Nat.Coprime y₀ M₀),
        volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K }) =
      ∑ d₀ ∈ M₀.divisors,
        (μ d₀ : ℝ) * ∑ y₀ ∈ (Finset.Icc 1 N).filter (fun y₀ => d₀ ∣ y₀),
          volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K } := by
    rw [Finset.sum_filter]
    have h1 : ∀ y₀ ∈ Finset.Icc 1 N,
        (if Nat.Coprime y₀ M₀ then volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K } else 0) =
        ∑ d₀ ∈ M₀.divisors,
          if d₀ ∣ y₀ then (μ d₀ : ℝ) * volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K } else 0 := by
      intro y₀ _
      have hm := congr_arg (· * volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K })
        (sum_divisors_moebius_dvd_eq_ite_coprime y₀ hM0_pos)
      rw [Finset.sum_mul] at hm
      convert hm using 1
      · split_ifs <;> ring
      · refine Finset.sum_congr rfl fun d₀ _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₀ _ => by split_ifs <;> ring
  have hmain_rew :
      coprimeDensity M₀ * volume.real K =
      ∑ d₀ ∈ M₀.divisors, (μ d₀ : ℝ) * ((1 / (d₀ : ℝ)) * volume.real K) := by
    unfold coprimeDensity
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₀ _ => by ring
  rw [hmoeb, hmain_rew, ← Finset.sum_sub_distrib]
  set B1_int : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hB1_cov : ∀ (u₃ : ℝ) (z : ℤ), ((z : ℝ), u₃) ∈ K → z ∈ B1_int := by
    intro u₃ z hzK
    have hz_Icc : (z : ℝ) ∈ Set.Icc (-B) B := (hK_sub hzK).1
    have habs : |(z : ℝ)| ≤ B := abs_le.mpr hz_Icc
    have hnat_le : z.natAbs ≤ N := Nat.le_floor (by rwa [real_cast_natAbs])
    exact Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hnat_le))
  have hd0_err : ∀ d₀ ∈ M₀.divisors,
      |(μ d₀ : ℝ) * (∑ y₀ ∈ (Finset.Icc 1 N).filter (fun y₀ => d₀ ∣ y₀),
          volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K }) -
        (μ d₀ : ℝ) * ((1 / (d₀ : ℝ)) * volume.real K)| ≤
      if Squarefree d₀ then 2 * R₃ else 0 := by
    intro d₀ hd₀
    by_cases hsf_d0 : Squarefree d₀
    · simp only [hsf_d0, ↓reduceIte, ← mul_sub, abs_mul]
      have hmu_le : |(μ d₀ : ℝ)| ≤ 1 := by
        rcases moebius_eq_or d₀ with h | h | h <;> simp [h]
      have hd0_pos : 1 ≤ d₀ := Nat.pos_of_mem_divisors hd₀
      let _ : NeZero d₀ := ⟨by omega⟩
      set Y_d0 : Finset ℕ := (Finset.Icc 1 N).filter (fun y₀ => d₀ ∣ y₀)
      let diff0 : ℝ → ℝ := fun u₃ =>
        (∑ y₀ ∈ Y_d0, indK ((y₀ : ℝ), u₃)) -
          (1 / (d₀ : ℝ)) * volume.real { u₀ : ℝ | (u₀, u₃) ∈ K }
      have hdiff0_int : Integrable diff0 :=
        (integrable_finsetSum Y_d0 (fun y₀ _ => (hslice_u3 (y₀ : ℝ)).1)).sub
          (hK_right_int.const_mul _)
      have hdiff0_val : (∫ u₃ : ℝ, diff0 u₃) =
          (∑ y₀ ∈ Y_d0, volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K }) -
            (1 / (d₀ : ℝ)) * volume.real K := by
        dsimp [diff0]
        rw [integral_sub
            (integrable_finsetSum Y_d0 (fun y₀ _ => (hslice_u3 (y₀ : ℝ)).1))
            (hK_right_int.const_mul _),
          integral_finsetSum Y_d0 (fun y₀ _ => (hslice_u3 (y₀ : ℝ)).1),
          integral_const_mul, hK_fubini]
        congr 1
        exact Finset.sum_congr rfl fun y₀ _ => (hslice_u3 (y₀ : ℝ)).2
      have hdiff0_supp : ∀ u₃ : ℝ, u₃ ∉ Box3 → diff0 u₃ = 0 := fun u₃ hu₃ => by
        dsimp [diff0]
        have hsum0 : ∑ y₀ ∈ Y_d0, indK ((y₀ : ℝ), u₃) = 0 :=
          Finset.sum_eq_zero fun y₀ _ => Set.indicator_of_notMem
            (fun hmem => hu₃ (hK_sub hmem).2) _
        have hemp : { u₀ : ℝ | (u₀, u₃) ∈ K } = ∅ := by
          ext u₀; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          intro hmem; exact hu₃ (hK_sub hmem).2
        rw [hsum0, hemp]; simp [Measure.real]
      have hdiff0_bd : ∀ u₃ ∈ Box3, |diff0 u₃| ≤ 1 := fun u₃ _ => by
        dsimp [diff0]
        set S₀ : Set ℝ := { u₀ : ℝ | (u₀, u₃) ∈ K }
        have hS0_sub : S₀ ⊆ Box0 := fun u₀ hu₀ => (hK_sub hu₀).1
        have hS0_dec : DecompOrdConnected 1 S₀ :=
          decompOrdConnected_fiberDomain_u0 d B g w₁ v₂ y₁ y₂ u₃
        have hsum_card : ∑ y₀ ∈ Y_d0, indK ((y₀ : ℝ), u₃) =
            ((B1_int.filter (fun z : ℤ => (z : ZMod d₀) = 0 ∧ (z : ℝ) ∈ S₀)).card : ℝ) := by
          have hflt : ∑ y₀ ∈ Y_d0, indK ((y₀ : ℝ), u₃) =
              ((Y_d0.filter (fun y₀ : ℕ => (y₀ : ℝ) ∈ S₀)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun y₀ _ => ?_
            dsimp [indK, S₀]
            by_cases h : ((y₀ : ℝ), u₃) ∈ K <;> simp [h]
          rw [hflt]
          congr 1
          refine Finset.card_bij (fun y₀ _ => (y₀ : ℤ)) ?_ ?_ ?_
          · intro y₀ hy0
            rcases Finset.mem_filter.mp hy0 with ⟨hy0_Y, hy0_S⟩
            rcases Finset.mem_filter.mp hy0_Y with ⟨_, hd_y0⟩
            refine Finset.mem_filter.mpr ⟨hB1_cov u₃ (y₀ : ℤ) hy0_S, ?_, hy0_S⟩
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y₀ : ℤ) d₀).mpr
              (Int.natCast_dvd_natCast.mpr hd_y0)
          · intro a _ b _ h; exact Int.ofNat.inj h
          · intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hz_B1, hz_mod, hz_S⟩
            have hz_pos : 0 < (z : ℝ) := hz_S.1
            have hz_ge1 : 1 ≤ z := by
              have : (0 : ℤ) < z := by exact_mod_cast hz_pos
              omega
            have hz_leN : z ≤ (N : ℤ) := (Finset.mem_Icc.mp hz_B1).2
            set y₀ : ℕ := z.toNat
            have hy0_z : (y₀ : ℤ) = z := Int.toNat_of_nonneg (by omega)
            have hy0_1 : 1 ≤ y₀ := by omega
            have hy0_N : y₀ ≤ N := by omega
            have hd_y0 : d₀ ∣ y₀ := by
              have hdiv_z : (d₀ : ℤ) ∣ z :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd z d₀).mp hz_mod
              rw [← hy0_z] at hdiv_z
              exact Int.natCast_dvd_natCast.mp hdiv_z
            refine ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hy0_1, hy0_N⟩, hd_y0⟩, ?_⟩, hy0_z⟩
            have hr : (y₀ : ℝ) = (z : ℝ) := by exact_mod_cast hy0_z
            rwa [hr]
        rw [hsum_card]
        have hap := decompOrdConnected_ap_approx hd0_pos (0 : ZMod d₀) hB0 hS0_dec hS0_sub B1_int
          (fun z hz => hB1_cov u₃ z hz)
        simpa using hap
      have hint_bd := abs_integral_le_of_support_subset hBox3_meas hBox3_fin hdiff0_int
        zero_le_one hdiff0_supp hdiff0_bd
      rw [hdiff0_val, hBox3_real, mul_one] at hint_bd
      calc |(μ d₀ : ℝ)| *
              |(∑ y₀ ∈ Y_d0, volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K }) -
                (1 / (d₀ : ℝ)) * volume.real K|
          ≤ 1 * (2 * R₃) := mul_le_mul hmu_le hint_bd (abs_nonneg _) zero_le_one
        _ = 2 * R₃ := one_mul _
    · simp only [hsf_d0, ↓reduceIte, moebius_eq_zero_of_not_squarefree hsf_d0,
        Int.cast_zero, zero_mul, sub_zero, abs_zero, le_rfl]
  calc |∑ d₀ ∈ M₀.divisors,
          ((μ d₀ : ℝ) * (∑ y₀ ∈ (Finset.Icc 1 N).filter (fun y₀ => d₀ ∣ y₀),
              volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ K }) -
            (μ d₀ : ℝ) * ((1 / (d₀ : ℝ)) * volume.real K))|
      ≤ ∑ d₀ ∈ M₀.divisors, if Squarefree d₀ then 2 * R₃ else 0 :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hd0_err)
    _ = ∑ _d₀ ∈ M₀.divisors.filter Squarefree, 2 * R₃ := by rw [← Finset.sum_filter]
    _ = ((M₀.divisors.filter Squarefree).card : ℝ) * (2 * R₃) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (ω M₀) * (2 * R₃) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : ∑ _k ∈ M₀.divisors.filter Squarefree, (1 : ℝ) ^ (ω _k) ≤
            ((1 : ℝ) + 1) ^ (ω M₀) :=
          sum_divisors_squarefree_pow_omega_le hM0_pos zero_le_one
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h1
    _ = (2 : ℝ) ^ (ω M₀) * (2 * B / ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ)) := by
        dsimp [R₃]; ring


private lemma sum_gcd_omega_div_sq_le (N : ℕ) :
    ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      ((Nat.gcd p.1 p.2 : ℝ) * (6 : ℝ) ^ (ω p.1) * (3 : ℝ) ^ (ω p.2)) /
        (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) ≤ (2 : ℝ) ^ 27 := by
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p =>
    let e := Nat.gcd p.1 p.2
    (e, (p.1 / e, p.2 / e))
  have hinj : Set.InjOn φ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N : Finset _) : Set _) := by
    rintro ⟨v1, y1⟩ h1 ⟨v2, y2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at h1 h2
    dsimp [φ] at heq
    rcases Prod.mk.inj heq with ⟨he, hpq⟩
    rcases Prod.mk.inj hpq with ⟨ha, hb⟩
    have hv1 : Nat.gcd v1 y1 * (v1 / Nat.gcd v1 y1) = v1 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left v1 y1)
    have hv2 : Nat.gcd v2 y2 * (v2 / Nat.gcd v2 y2) = v2 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left v2 y2)
    have hy1 : Nat.gcd v1 y1 * (y1 / Nat.gcd v1 y1) = y1 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right v1 y1)
    have hy2 : Nat.gcd v2 y2 * (y2 / Nat.gcd v2 y2) = y2 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right v2 y2)
    exact Prod.ext (by rw [← hv1, ← hv2, ha, he]) (by rw [← hy1, ← hy2, hb, he])
  have hsub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image φ ⊆
      Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨v, y⟩, hvy, rfl⟩
    rcases Finset.mem_product.mp hvy with ⟨hv, hy⟩
    rcases Finset.mem_Icc.mp hv with ⟨hv1, hvN⟩
    rcases Finset.mem_Icc.mp hy with ⟨hy1, hyN⟩
    set e := Nat.gcd v y
    have he1 : 1 ≤ e := Nat.gcd_pos_of_pos_left y hv1
    have he_le : e ≤ N := le_trans (Nat.le_of_dvd hv1 (Nat.gcd_dvd_left v y)) hvN
    have hv_eq : e * (v / e) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v y)
    have hy_eq : e * (y / e) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right v y)
    have ha1 : 1 ≤ v / e := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hv_eq; omega
    have hb1 : 1 ≤ y / e := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he1, he_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, le_trans (Nat.div_le_self v e) hvN⟩,
        Finset.mem_Icc.mpr ⟨hb1, le_trans (Nat.div_le_self y e) hyN⟩⟩⟩
  have hterm : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      ((Nat.gcd p.1 p.2 : ℝ) * (6 : ℝ) ^ (ω p.1) * (3 : ℝ) ^ (ω p.2)) /
        (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) ≤
      (((18 : ℝ) ^ (ω (φ p).1)) / (((φ p).1 : ℝ) ^ 2)) *
        ((((6 : ℝ) ^ (ω (φ p).2.1)) / (((φ p).2.1 : ℝ) ^ 2)) *
          (((3 : ℝ) ^ (ω (φ p).2.2)) / (((φ p).2.2 : ℝ) ^ 2))) := by
    rintro ⟨v, y⟩ hvy
    rcases Finset.mem_product.mp hvy with ⟨hv, hy⟩
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    dsimp [φ]
    set e := Nat.gcd v y
    set a := v / e
    set b := y / e
    have he1 : 1 ≤ e := Nat.gcd_pos_of_pos_left y hv1
    have hv_eq : e * a = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v y)
    have hy_eq : e * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right v y)
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hv_eq; omega
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; omega
    have hom6 : (6 : ℝ) ^ (ω v) ≤ (6 : ℝ) ^ (ω e) * (6 : ℝ) ^ (ω a) := by
      rw [← hv_eq]; exact pow_omega_mul_le (by norm_num) (by omega) (by omega)
    have hom3 : (3 : ℝ) ^ (ω y) ≤ (3 : ℝ) ^ (ω e) * (3 : ℝ) ^ (ω b) := by
      rw [← hy_eq]; exact pow_omega_mul_le (by norm_num) (by omega) (by omega)
    have h63 : (6 : ℝ) ^ (ω e) * (3 : ℝ) ^ (ω e) = (18 : ℝ) ^ (ω e) := by
      rw [← mul_pow]; norm_num
    have hden_le : (e : ℝ) / (((v : ℝ) ^ 2) * ((y : ℝ) ^ 2)) ≤
        1 / (((e : ℝ) ^ 2) * ((a : ℝ) ^ 2) * ((b : ℝ) ^ 2)) := by
      have hvr : (v : ℝ) = (e : ℝ) * (a : ℝ) := by exact_mod_cast hv_eq.symm
      have hyr : (y : ℝ) = (e : ℝ) * (b : ℝ) := by exact_mod_cast hy_eq.symm
      have he_r : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
      rw [hvr, hyr]
      calc (e : ℝ) / ((((e : ℝ) * (a : ℝ)) ^ 2) * (((e : ℝ) * (b : ℝ)) ^ 2))
          = 1 / (((e : ℝ) ^ 3) * ((a : ℝ) ^ 2) * ((b : ℝ) ^ 2)) := by
            field_simp [he_pos.ne', ha_pos.ne', hb_pos.ne']
        _ ≤ 1 / (((e : ℝ) ^ 2) * ((a : ℝ) ^ 2) * ((b : ℝ) ^ 2)) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            have he23 : (e : ℝ) ^ 2 ≤ (e : ℝ) ^ 3 := by nlinarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right he23 (sq_nonneg _)) (sq_nonneg _)
    calc ((e : ℝ) * (6 : ℝ) ^ (ω v) * (3 : ℝ) ^ (ω y)) / (((v : ℝ) ^ 2) * ((y : ℝ) ^ 2))
        = ((6 : ℝ) ^ (ω v) * (3 : ℝ) ^ (ω y)) * ((e : ℝ) / (((v : ℝ) ^ 2) * ((y : ℝ) ^ 2))) := by
          ring
      _ ≤ (((6 : ℝ) ^ (ω e) * (6 : ℝ) ^ (ω a)) * ((3 : ℝ) ^ (ω e) * (3 : ℝ) ^ (ω b))) *
            (1 / (((e : ℝ) ^ 2) * ((a : ℝ) ^ 2) * ((b : ℝ) ^ 2))) := by
          refine mul_le_mul (mul_le_mul hom6 hom3 (by positivity) (by positivity))
            hden_le (by positivity) (by positivity)
      _ = (((6 : ℝ) ^ (ω e) * (3 : ℝ) ^ (ω e)) / ((e : ℝ) ^ 2)) *
            ((((6 : ℝ) ^ (ω a)) / ((a : ℝ) ^ 2)) * (((3 : ℝ) ^ (ω b)) / ((b : ℝ) ^ 2))) := by
          ring
      _ = (((18 : ℝ) ^ (ω e)) / ((e : ℝ) ^ 2)) *
            ((((6 : ℝ) ^ (ω a)) / ((a : ℝ) ^ 2)) * (((3 : ℝ) ^ (ω b)) / ((b : ℝ) ^ 2))) := by
          rw [h63]
  calc ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          ((Nat.gcd p.1 p.2 : ℝ) * (6 : ℝ) ^ (ω p.1) * (3 : ℝ) ^ (ω p.2)) /
            (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))
      ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          (((18 : ℝ) ^ (ω (φ p).1)) / (((φ p).1 : ℝ) ^ 2)) *
            ((((6 : ℝ) ^ (ω (φ p).2.1)) / (((φ p).2.1 : ℝ) ^ 2)) *
              (((3 : ℝ) ^ (ω (φ p).2.2)) / (((φ p).2.2 : ℝ) ^ 2))) :=
        Finset.sum_le_sum hterm
    _ = ∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image φ,
          (((18 : ℝ) ^ (ω q.1)) / ((q.1 : ℝ) ^ 2)) *
            ((((6 : ℝ) ^ (ω q.2.1)) / ((q.2.1 : ℝ) ^ 2)) *
              (((3 : ℝ) ^ (ω q.2.2)) / ((q.2.2 : ℝ) ^ 2))) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ q ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N),
          (((18 : ℝ) ^ (ω q.1)) / ((q.1 : ℝ) ^ 2)) *
            ((((6 : ℝ) ^ (ω q.2.1)) / ((q.2.1 : ℝ) ^ 2)) *
              (((3 : ℝ) ^ (ω q.2.2)) / ((q.2.2 : ℝ) ^ 2))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (∑ e ∈ Finset.Icc 1 N, (((18 : ℝ) ^ (ω e)) / ((e : ℝ) ^ 2))) *
          ((∑ a ∈ Finset.Icc 1 N, (((6 : ℝ) ^ (ω a)) / ((a : ℝ) ^ 2))) *
            (∑ b ∈ Finset.Icc 1 N, (((3 : ℝ) ^ (ω b)) / ((b : ℝ) ^ 2)))) := by
        rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
        congr 1
        rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
    _ ≤ (2 : ℝ) ^ 18 * ((2 : ℝ) ^ 6 * (2 : ℝ) ^ 3) := by
        have h18 := sum_Icc_pow_omega_div_sq_le (by norm_num : 1 ≤ 18) N
        have h6 := sum_Icc_pow_omega_div_sq_le (by norm_num : 1 ≤ 6) N
        have h3 := sum_Icc_pow_omega_div_sq_le (by norm_num : 1 ≤ 3) N
        have h6_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, (((6 : ℝ) ^ (ω a)) / ((a : ℝ) ^ 2)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h3_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 N, (((3 : ℝ) ^ (ω b)) / ((b : ℝ) ^ 2)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        refine mul_le_mul (by simpa using h18)
          (mul_le_mul (by simpa using h6) (by simpa using h3) h3_nn (by positivity))
          (mul_nonneg h6_nn h3_nn) (by positivity)
    _ = (2 : ℝ) ^ 27 := by norm_num

private lemma sum_y2_divisors_omega_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ y₂ ∈ Finset.Icc 1 N,
      (1 / (y₂ : ℝ)) * (∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ)) ≤
      4 * (1 + Real.log (N : ℝ)) := by
  calc ∑ y₂ ∈ Finset.Icc 1 N,
          (1 / (y₂ : ℝ)) * (∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ))
      = ∑ y₂ ∈ Finset.Icc 1 N,
          (∑ b₂ ∈ y₂.divisors,
            (((2 : ℝ) ^ (ω b₂)) / ((b₂ : ℝ) ^ 2)) * (1 / (((y₂ / b₂ : ℕ) : ℝ)))) := by
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ hb₂ => ?_
        have hy_eq : (y₂ : ℝ) = (b₂ : ℝ) * ((y₂ / b₂ : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb₂)).symm
        rw [hy_eq]; ring
    _ ≤ (∑ b₂ ∈ Finset.Icc 1 N, (((2 : ℝ) ^ (ω b₂)) / ((b₂ : ℝ) ^ 2))) *
          (∑ q₂ ∈ Finset.Icc 1 N, (1 / (q₂ : ℝ))) :=
        sum_Icc_divisors_le_prod
          (f := fun b₂ => ((2 : ℝ) ^ (ω b₂)) / ((b₂ : ℝ) ^ 2))
          (g := fun q₂ => 1 / (q₂ : ℝ))
          (fun _ _ => by positivity) (fun _ _ => by positivity)
    _ ≤ (2 : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) := by
        have h2 := sum_Icc_pow_omega_div_sq_le (by norm_num : 1 ≤ 2) N
        have hlog := sum_Icc_inv_le_one_add_log hN
        exact mul_le_mul (by simpa using h2) hlog
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 4 * (1 + Real.log (N : ℝ)) := by ring

/-- **Main Sub-Torsor Fiber-Sieve Theorem (`O_d(B log B)` Total Error)**:
For any non-zero `d : ℤ`, `(torsorPoints d B).card` is approximated up to `O_d(B log B)` for all
`B ≥ 2` by the weighted real cusp-volume sum
`∑_{n=1}^{⌊B⌋₊} n · torsorCoeff d n · volume.real { archHeightDenom d t ≤ B / n }`. -/
theorem card_torsorPoints_approx_sum_torsorCoeff {d : ℤ} (hd : d ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      |((torsorPoints d B).card : ℝ) -
        ∑ n ∈ Finset.Icc 1 (Nat.floor B),
          (n : ℝ) * torsorCoeff d n *
            volume.real { t : ℝ × ℝ | archHeightDenom d t ≤ B / (n : ℝ) }| ≤
        C * B * Real.log B := by
  set Cbad : ℝ := (((4 * d.natAbs ^ 2) ^ (2 * d.natAbs) : ℕ) : ℝ)
  set Sg : ℝ := ∑ g ∈ (squarePart d).divisors, ((2 : ℝ) ^ (ω g)) / (g : ℝ)
  have hCbad_pos : 0 < Cbad := by
    dsimp [Cbad]
    have hd_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
    have hbase : 1 ≤ 4 * d.natAbs ^ 2 := by nlinarith
    exact_mod_cast (Nat.one_le_pow _ _ hbase)
  have hSg_pos : 0 < Sg := by
    have h1_mem : 1 ∈ (squarePart d).divisors :=
      Nat.mem_divisors.mpr ⟨one_dvd _, (Nat.pos_iff_ne_zero.mp (squarePart_pos d))⟩
    have h1_pos : (0 : ℝ) < ((2 : ℝ) ^ (ω 1)) / ((1 : ℕ) : ℝ) := by simp
    exact lt_of_lt_of_le h1_pos
      (Finset.single_le_sum (f := fun g => ((2 : ℝ) ^ (ω g)) / (g : ℝ))
        (fun _ _ => by positivity) h1_mem)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ :=
    (4 * (2 : ℝ) ^ 30 + 16 * (2 : ℝ) ^ 22) * Cbad * Sg * (1 + 1 / Real.log 2)
  refine ⟨C, by dsimp [C]; positivity, fun B hB2 => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  set N : ℕ := Nat.floor B
  have hN_ge2 : 2 ≤ N := Nat.le_floor hB2
  have hN_ge1 : 1 ≤ N := by omega
  have hN_le_B : (N : ℝ) ≤ B := Nat.floor_le hB0
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log B :=
    Real.log_le_log (Nat.cast_pos.mpr hN_ge1) hN_le_B
  have h1_add_logB : 1 + Real.log B ≤ (1 + 1 / Real.log 2) * Real.log B := by
    have hlog2_le : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB2
    have h1_le : 1 ≤ (1 / Real.log 2) * Real.log B := by
      calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (1 / Real.log 2) * Real.log B :=
            mul_le_mul_of_nonneg_left hlog2_le (by positivity)
    linarith
  rw [card_torsorPoints_eq_sum_innerFiber d hB0]
  have hmain_expand :
      ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) * torsorCoeff d n *
          volume.real { t : ℝ × ℝ | archHeightDenom d t ≤ B / (n : ℝ) } =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ u ∈ outerDivisorTuples d n,
          2 * ((sieveFactorX4 d u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 /
              (((u.2.2.1 * u.2.2.2.1 ^ 2 : ℕ) : ℝ))) *
            coprimeDensity (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1) *
            volume.real (fiberDomain d B u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : (n : ℝ) ≤ B := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hN_le_B
    unfold torsorCoeff
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rcases u with ⟨g, w₁, v₂, y₁, y₂⟩
    dsimp only
    rcases mem_outerDivisorTuples_iff.mp hu with ⟨_, hval, hxn⟩
    dsimp only at hval hxn
    have hx1_le : (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) ≤ B := by rwa [hxn]
    have hvol := two_mul_volume_fiberDomain_eq hval hx1_le
    rcases hval with ⟨_, _, hw1, _, hv2, _, hy1, hy2⟩
    have hw1_ne : (w₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv2_ne : (v₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hy1_ne : (y₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hy2_ne : (y₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (n : ℝ) * outerTupleWeight d g w₁ v₂ y₁ y₂ *
            volume.real { t : ℝ × ℝ | archHeightDenom d t ≤ B / (n : ℝ) }
        = (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) * outerTupleWeight d g w₁ v₂ y₁ y₂ *
            volume.real { t : ℝ × ℝ |
              archHeightDenom d t ≤ B / (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) } := by
          rw [hxn]
      _ = ((sieveFactorX4 d g w₁ v₂ y₁ y₂ / (((v₂ * y₁ ^ 2 : ℕ) : ℝ))) *
            coprimeDensity (g * w₁ * v₂ * y₁)) *
            (((g * w₁ * v₂ * y₁ : ℕ) : ℝ) * ((g * w₁ ^ 2 * v₂ ^ 2 * y₁ ^ 2 * y₂ : ℕ) : ℝ) *
              volume.real { t : ℝ × ℝ |
                archHeightDenom d t ≤ B / (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) }) := by
          unfold torsorX1Nat outerTupleWeight
          push_cast
          field_simp [hw1_ne, hv2_ne, hy1_ne, hy2_ne]
      _ = ((sieveFactorX4 d g w₁ v₂ y₁ y₂ / (((v₂ * y₁ ^ 2 : ℕ) : ℝ))) *
            coprimeDensity (g * w₁ * v₂ * y₁)) *
            (2 * volume.real (fiberDomain d B g w₁ v₂ y₁ y₂)) := by
          rw [← hvol]
      _ = 2 * ((sieveFactorX4 d g w₁ v₂ y₁ y₂ / (((v₂ * y₁ ^ 2 : ℕ) : ℝ))) *
            coprimeDensity (g * w₁ * v₂ * y₁) *
            volume.real (fiberDomain d B g w₁ v₂ y₁ y₂)) := by ring
  rw [hmain_expand, ← Finset.sum_sub_distrib]
  let errA : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ := fun u =>
    4 * Cbad *
      (Real.sqrt B / (Real.sqrt (u.2.2.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.2.2 : ℝ))) *
      (Nat.gcd u.2.2.1 u.2.2.2.2 : ℝ) *
      (6 : ℝ) ^ (ω u.2.2.1) * (3 : ℝ) ^ (ω u.2.1) * (3 : ℝ) ^ (ω u.2.2.2.2) *
      (2 : ℝ) ^ (ω u.2.2.2.1)
  let errB : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ := fun u =>
    4 * Cbad * B *
      (((2 : ℝ) ^ (ω u.1)) / (u.1 : ℝ)) *
      (((6 : ℝ) ^ (ω u.2.1)) / ((u.2.1 : ℝ) ^ 2)) *
      (((12 : ℝ) ^ (ω u.2.2.1)) / ((u.2.2.1 : ℝ) ^ 2)) *
      (((4 : ℝ) ^ (ω u.2.2.2.1)) / ((u.2.2.2.1 : ℝ) ^ 2)) *
      ((1 / (u.2.2.2.2 : ℝ)) *
        ∑ b₂ ∈ u.2.2.2.2.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ))
  have hper_u : ∀ n ∈ Finset.Icc 1 N, ∀ u ∈ outerDivisorTuples d n,
      |2 * ((innerFiber d B u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2).card : ℝ) -
        2 * ((sieveFactorX4 d u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 /
            (((u.2.2.1 * u.2.2.2.1 ^ 2 : ℕ) : ℝ))) *
          coprimeDensity (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1) *
          volume.real (fiberDomain d B u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2))| ≤
      errA u + errB u := by
    intro n _ ⟨g, w₁, v₂, y₁, y₂⟩ hu
    dsimp only [errA, errB]
    rcases mem_outerDivisorTuples_iff.mp hu with ⟨_, hval, _⟩
    dsimp only at hval
    have hA := abs_card_innerFiber_sub_y0SliceSum_le hd hB1 hval
    have hB_st := abs_y0SliceSum_sub_fiberDomain_le d hB1 hval
    have hX4 := abs_sieveFactorX4_le hd hval
    set S_y0 := ∑ y₀ ∈ (Finset.Icc 1 N).filter (fun y₀ => Nat.Coprime y₀ (g * w₁ * v₂ * y₁)),
      volume.real { u₃ : ℝ | ((y₀ : ℝ), u₃) ∈ fiberDomain d B g w₁ v₂ y₁ y₂ }
    set sf := sieveFactorX4 d g w₁ v₂ y₁ y₂
    set den : ℝ := ((v₂ * y₁ ^ 2 : ℕ) : ℝ)
    rcases hval with ⟨hg1, _, hw1, _, hv2, _, hy1, hy2⟩
    have hden_pos : 0 < den := by dsimp [den]; positivity
    have hsplit :
        2 * ((innerFiber d B g w₁ v₂ y₁ y₂).card : ℝ) -
          2 * ((sf / den) * coprimeDensity (g * w₁ * v₂ * y₁) *
            volume.real (fiberDomain d B g w₁ v₂ y₁ y₂)) =
        2 * (((innerFiber d B g w₁ v₂ y₁ y₂).card : ℝ) - (sf / den) * S_y0) +
          2 * (sf / den) *
            (S_y0 - coprimeDensity (g * w₁ * v₂ * y₁) *
              volume.real (fiberDomain d B g w₁ v₂ y₁ y₂)) := by ring
    rw [hsplit]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos zero_lt_two]
      have h2 := mul_le_mul_of_nonneg_left hA zero_le_two
      dsimp [N, S_y0, sf, den] at h2 ⊢
      linarith
    · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_div, abs_of_pos hden_pos]
      have hom_M0 : (2 : ℝ) ^ (ω (g * w₁ * v₂ * y₁)) ≤
          (2 : ℝ) ^ (ω g) * (2 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) := by
        calc (2 : ℝ) ^ (ω (g * w₁ * v₂ * y₁))
            ≤ (2 : ℝ) ^ (ω (g * w₁ * v₂)) * (2 : ℝ) ^ (ω y₁) :=
              pow_omega_mul_le (by norm_num) (by positivity) (by omega)
          _ ≤ ((2 : ℝ) ^ (ω (g * w₁)) * (2 : ℝ) ^ (ω v₂)) * (2 : ℝ) ^ (ω y₁) :=
              mul_le_mul_of_nonneg_right
                (pow_omega_mul_le (by norm_num) (by positivity) (by omega)) (by positivity)
          _ ≤ (((2 : ℝ) ^ (ω g) * (2 : ℝ) ^ (ω w₁)) * (2 : ℝ) ^ (ω v₂)) * (2 : ℝ) ^ (ω y₁) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (pow_omega_mul_le (by norm_num) (by omega) (by omega)) (by positivity))
                (by positivity)
          _ = (2 : ℝ) ^ (ω g) * (2 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) := by ring
      have hB_st2 : |S_y0 - coprimeDensity (g * w₁ * v₂ * y₁) *
            volume.real (fiberDomain d B g w₁ v₂ y₁ y₂)| ≤
          ((2 : ℝ) ^ (ω g) * (2 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁)) *
            (2 * B / ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ)) :=
        le_trans hB_st (mul_le_mul_of_nonneg_right hom_M0 (by positivity))
      have hprod := mul_le_mul
        (div_le_div_of_nonneg_right hX4 hden_pos.le) hB_st2 (abs_nonneg _) (by positivity)
      have h2prod := mul_le_mul_of_nonneg_left hprod zero_le_two
      have h32 : (3 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω w₁) = (6 : ℝ) ^ (ω w₁) := by
        rw [← mul_pow]; norm_num
      have h62 : (6 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω v₂) = (12 : ℝ) ^ (ω v₂) := by
        rw [← mul_pow]; norm_num
      have h22 : (2 : ℝ) ^ (ω y₁) * (2 : ℝ) ^ (ω y₁) = (4 : ℝ) ^ (ω y₁) := by
        rw [← mul_pow]; norm_num
      rw [mul_assoc]
      refine le_trans h2prod (le_of_eq ?_)
      have hden_eq : den = (v₂ : ℝ) * (y₁ : ℝ) ^ 2 := by dsimp [den]; push_cast; ring
      have hcast_g : ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℝ) =
          (g : ℝ) * (w₁ : ℝ) ^ 2 * (v₂ : ℝ) * (y₂ : ℝ) := by push_cast; ring
      rw [hden_eq, hcast_g]
      calc 2 *
            (Cbad * (6 : ℝ) ^ (ω v₂) * (3 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω y₁) *
                (∑ b₂ ∈ y₂.divisors, (2 : ℝ) ^ (ω b₂) / (b₂ : ℝ)) /
              ((v₂ : ℝ) * (y₁ : ℝ) ^ 2) *
            ((2 : ℝ) ^ (ω g) * (2 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω y₁) *
              (2 * B / ((g : ℝ) * (w₁ : ℝ) ^ 2 * (v₂ : ℝ) * (y₂ : ℝ)))))
          = 4 * Cbad * B *
              (((2 : ℝ) ^ (ω g)) / (g : ℝ)) *
              ((((3 : ℝ) ^ (ω w₁) * (2 : ℝ) ^ (ω w₁))) / ((w₁ : ℝ) ^ 2)) *
              ((((6 : ℝ) ^ (ω v₂) * (2 : ℝ) ^ (ω v₂))) / ((v₂ : ℝ) ^ 2)) *
              ((((2 : ℝ) ^ (ω y₁) * (2 : ℝ) ^ (ω y₁))) / ((y₁ : ℝ) ^ 2)) *
              ((1 / (y₂ : ℝ)) * ∑ b₂ ∈ y₂.divisors, (2 : ℝ) ^ (ω b₂) / (b₂ : ℝ)) := by ring
        _ = _ := by rw [h32, h62, h22]
  set Box5 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (squarePart d).divisors ×ˢ
      (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)))
  set AllOuter : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Box5.filter fun u => (torsorX1Nat u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 : ℝ) ≤ B
  have hsigma_le : ∀ F : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ,
      (∀ u ∈ AllOuter, 0 ≤ F u) →
      ∑ n ∈ Finset.Icc 1 N, ∑ u ∈ outerDivisorTuples d n, F u ≤
        ∑ u ∈ AllOuter, F u := by
    intro F hF
    rw [Finset.sum_sigma']
    let pr2 : (Σ _n : ℕ, ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ × ℕ := fun p => p.2
    have hinj : Set.InjOn pr2
        ((((Finset.Icc 1 N).sigma (outerDivisorTuples d)) : Finset _) : Set _) := by
      rintro ⟨n1, u1⟩ h1 ⟨n2, u2⟩ h2 heq
      dsimp [pr2] at heq; subst heq
      have hn1 := (mem_outerDivisorTuples_iff.mp (Finset.mem_sigma.mp h1).2).2.2
      have hn2 := (mem_outerDivisorTuples_iff.mp (Finset.mem_sigma.mp h2).2).2.2
      have hne : n1 = n2 := hn1.symm.trans hn2
      subst hne; rfl
    have hsub : (((Finset.Icc 1 N).sigma (outerDivisorTuples d)).image pr2) ⊆ AllOuter := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨n, g, w₁, v₂, y₁, y₂⟩, hnu, rfl⟩
      rcases Finset.mem_sigma.mp hnu with ⟨hn_Icc, hu_mem⟩
      rcases Finset.mem_Icc.mp hn_Icc with ⟨hn1, hnN⟩
      rcases mem_outerDivisorTuples_iff.mp hu_mem with ⟨_, hval, hxn⟩
      dsimp only at hval hxn
      unfold outerDivisorTuples at hu_mem
      rcases (Finset.mem_filter.mp hu_mem) with ⟨hd_all, _, _⟩
      simp only [Finset.mem_product, Nat.mem_divisors] at hd_all
      rcases hd_all with ⟨_, ⟨hdw1, _⟩, ⟨hdv2, _⟩, ⟨hdy1, _⟩, ⟨hdy2, _⟩⟩
      rcases hval with ⟨_, hg_d, hw1, _, hv2, _, hy1, hy2⟩
      have hsp0 : squarePart d ≠ 0 := Nat.pos_iff_ne_zero.mp (squarePart_pos d)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg_d, hsp0⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hw1, le_trans (Nat.le_of_dvd hn1 hdw1) hnN⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv2, le_trans (Nat.le_of_dvd hn1 hdv2) hnN⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, le_trans (Nat.le_of_dvd hn1 hdy1) hnN⟩,
        Finset.mem_Icc.mpr ⟨hy2, le_trans (Nat.le_of_dvd hn1 hdy2) hnN⟩⟩⟩⟩⟩, ?_⟩
      rw [hxn]; exact le_trans (by exact_mod_cast hnN) hN_le_B
    calc ∑ p ∈ (Finset.Icc 1 N).sigma (outerDivisorTuples d), F p.2
        = ∑ u ∈ ((Finset.Icc 1 N).sigma (outerDivisorTuples d)).image pr2, F u := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ u ∈ AllOuter, F u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ => hF u hu
  have hsumB_le : ∑ u ∈ AllOuter, errB u ≤
      16 * (2 : ℝ) ^ 22 * Cbad * Sg * B * (1 + Real.log B) := by
    calc ∑ u ∈ AllOuter, errB u
        ≤ ∑ u ∈ Box5, errB u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun u _ _ => by dsimp [errB]; positivity
      _ = 4 * Cbad * B * Sg *
            (∑ w₁ ∈ Finset.Icc 1 N, (((6 : ℝ) ^ (ω w₁)) / ((w₁ : ℝ) ^ 2))) *
            (∑ v₂ ∈ Finset.Icc 1 N, (((12 : ℝ) ^ (ω v₂)) / ((v₂ : ℝ) ^ 2))) *
            (∑ y₁ ∈ Finset.Icc 1 N, (((4 : ℝ) ^ (ω y₁)) / ((y₁ : ℝ) ^ 2))) *
            (∑ y₂ ∈ Finset.Icc 1 N,
              (1 / (y₂ : ℝ)) * ∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ)) := by
          dsimp [Box5, errB, Sg]
          rw [Finset.sum_product]
          simp_rw [Finset.sum_product]
          have hpull : ∀ (s1 s2 s3 s4 s5 : Finset ℕ)
              (c : ℝ) (f1 f2 f3 f4 f5 : ℕ → ℝ),
              (∑ a1 ∈ s1, ∑ a2 ∈ s2, ∑ a3 ∈ s3, ∑ a4 ∈ s4, ∑ a5 ∈ s5,
                c * f1 a1 * f2 a2 * f3 a3 * f4 a4 * f5 a5) =
              c * (∑ a1 ∈ s1, f1 a1) * (∑ a2 ∈ s2, f2 a2) * (∑ a3 ∈ s3, f3 a3) *
                (∑ a4 ∈ s4, f4 a4) * (∑ a5 ∈ s5, f5 a5) := by
            intro s1 s2 s3 s4 s5 c f1 f2 f3 f4 f5
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          exact hpull _ _ _ _ _ (4 * Cbad * B) _ _ _ _ _
      _ ≤ 4 * Cbad * B * Sg * (2 : ℝ) ^ 6 * (2 : ℝ) ^ 12 * (2 : ℝ) ^ 4 *
            (4 * (1 + Real.log (N : ℝ))) := by
          have hw := sum_Icc_pow_omega_div_sq_le (by norm_num : 1 ≤ 6) N
          have hv := sum_Icc_pow_omega_div_sq_le (by norm_num : 1 ≤ 12) N
          have hy1_bd := sum_Icc_pow_omega_div_sq_le (by norm_num : 1 ≤ 4) N
          have hy2_bd := sum_y2_divisors_omega_le hN_ge1
          have hw_nn : 0 ≤ ∑ w₁ ∈ Finset.Icc 1 N, (((6 : ℝ) ^ (ω w₁)) / ((w₁ : ℝ) ^ 2)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hv_nn : 0 ≤ ∑ v₂ ∈ Finset.Icc 1 N, (((12 : ℝ) ^ (ω v₂)) / ((v₂ : ℝ) ^ 2)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hy1_nn : 0 ≤ ∑ y₁ ∈ Finset.Icc 1 N, (((4 : ℝ) ^ (ω y₁)) / ((y₁ : ℝ) ^ 2)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hy2_nn : 0 ≤ ∑ y₂ ∈ Finset.Icc 1 N,
              (1 / (y₂ : ℝ)) * ∑ b₂ ∈ y₂.divisors, ((2 : ℝ) ^ (ω b₂)) / (b₂ : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hc_nn : 0 ≤ 4 * Cbad * B * Sg := by positivity
          have h1 := mul_le_mul_of_nonneg_left (by simpa using hw) hc_nn
          have h2 := mul_le_mul h1 (by simpa using hv) hv_nn (by positivity)
          have h3 := mul_le_mul h2 (by simpa using hy1_bd) hy1_nn (by positivity)
          exact mul_le_mul h3 hy2_bd hy2_nn (by positivity)
      _ ≤ 4 * Cbad * B * Sg * (2 : ℝ) ^ 6 * (2 : ℝ) ^ 12 * (2 : ℝ) ^ 4 *
            (4 * (1 + Real.log B)) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 16 * (2 : ℝ) ^ 22 * Cbad * Sg * B * (1 + Real.log B) := by ring
  have hsumA_le : ∑ u ∈ AllOuter, errA u ≤
      4 * (2 : ℝ) ^ 30 * Cbad * Sg * B * (1 + Real.log B) := by
    set Box4 : Finset (ℕ × ℕ × ℕ × ℕ) :=
      (squarePart d).divisors ×ˢ (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))
    let Y1_lim : ℕ × ℕ × ℕ × ℕ → ℕ := fun q =>
      Nat.floor (Real.sqrt B /
        ((q.1 : ℝ) * ((q.2.1 : ℝ) ^ 2) * (q.2.2.1 : ℝ) *
          Real.sqrt (q.2.2.1 : ℝ) * (q.2.2.2 : ℝ)))
    let sw : ℕ × ℕ × ℕ × ℕ × ℕ → (Σ _q : ℕ × ℕ × ℕ × ℕ, ℕ) :=
      fun u => ⟨(u.1, u.2.1, u.2.2.1, u.2.2.2.2), u.2.2.2.1⟩
    have hsw_inj : Set.InjOn sw ((AllOuter : Finset _) : Set _) := by
      rintro ⟨g1, w1, v1, y11, y21⟩ _ ⟨g2, w2, v2, y12, y22⟩ _ heq
      dsimp [sw] at heq
      rcases Sigma.mk.inj_iff.mp heq with ⟨hq, hy⟩
      rw [heq_eq_eq] at hy
      simp only [Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl, rfl, rfl⟩
      subst hy; rfl
    have hsw_sub : AllOuter.image sw ⊆ Box4.sigma (fun q => Finset.Icc 1 (Y1_lim q)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨g, w₁, v₂, y₁, y₂⟩, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨hu_box, hx1_le⟩
      dsimp [Box5] at hu_box
      simp only [Finset.mem_product] at hu_box
      rcases hu_box with ⟨hg_div, hw1_I, hv2_I, hy1_I, hy2_I⟩
      dsimp [sw]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hg_div,
        Finset.mem_product.mpr ⟨hw1_I, Finset.mem_product.mpr ⟨hv2_I, hy2_I⟩⟩⟩, ?_⟩
      have hy1_1 : 1 ≤ y₁ := (Finset.mem_Icc.mp hy1_I).1
      have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg_div
      have hw1 : 1 ≤ w₁ := (Finset.mem_Icc.mp hw1_I).1
      have hv2 : 1 ≤ v₂ := (Finset.mem_Icc.mp hv2_I).1
      have hy2 : 1 ≤ y₂ := (Finset.mem_Icc.mp hy2_I).1
      refine Finset.mem_Icc.mpr ⟨hy1_1, Nat.le_floor ?_⟩
      dsimp only [Y1_lim]
      have hden_pos : (0 : ℝ) <
          (g : ℝ) * ((w₁ : ℝ) ^ 2) * (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) * (y₂ : ℝ) := by
        have hv_pos : (0 : ℝ) < (v₂ : ℝ) := Nat.cast_pos.mpr hv2
        have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
        have hw_pos : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw1
        have hy_pos : (0 : ℝ) < (y₂ : ℝ) := Nat.cast_pos.mpr hy2
        positivity
      rw [le_div_iff₀ hden_pos]
      have hprod_nn : 0 ≤ (y₁ : ℝ) *
          ((g : ℝ) * ((w₁ : ℝ) ^ 2) * (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) * (y₂ : ℝ)) := by positivity
      rw [← Real.sqrt_sq hprod_nn]
      refine Real.sqrt_le_sqrt ?_
      have hid : ((y₁ : ℝ) *
          ((g : ℝ) * ((w₁ : ℝ) ^ 2) * (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) * (y₂ : ℝ))) ^ 2 =
          (torsorX1Nat g w₁ v₂ y₁ y₂ : ℝ) := by
        unfold torsorX1Nat; push_cast
        have hv_sq : Real.sqrt (v₂ : ℝ) ^ 2 = (v₂ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg v₂)
        calc ((y₁ : ℝ) * ((g : ℝ) * ((w₁ : ℝ) ^ 2) * (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) * (y₂ : ℝ))) ^ 2
            = (g : ℝ) ^ 2 * (w₁ : ℝ) ^ 4 * ((v₂ : ℝ) ^ 2 * (Real.sqrt (v₂ : ℝ) ^ 2)) *
                (y₁ : ℝ) ^ 2 * (y₂ : ℝ) ^ 2 := by ring
          _ = (g : ℝ) ^ 2 * (w₁ : ℝ) ^ 4 * (v₂ : ℝ) ^ 3 * (y₁ : ℝ) ^ 2 * (y₂ : ℝ) ^ 2 := by
                rw [hv_sq, show (v₂ : ℝ) ^ 2 * (v₂ : ℝ) = (v₂ : ℝ) ^ 3 by ring]
      rw [hid]; exact hx1_le
    let fA : (Σ _q : ℕ × ℕ × ℕ × ℕ, ℕ) → ℝ := fun p =>
      (4 * Cbad *
        (Real.sqrt B / (Real.sqrt (p.1.2.2.1 : ℝ) * (p.1.2.1 : ℝ) * (p.1.2.2.2 : ℝ))) *
        (Nat.gcd p.1.2.2.1 p.1.2.2.2 : ℝ) *
        (6 : ℝ) ^ (ω p.1.2.2.1) * (3 : ℝ) ^ (ω p.1.2.1) * (3 : ℝ) ^ (ω p.1.2.2.2)) *
      (2 : ℝ) ^ (ω p.2)
    have hfA_eq : ∀ u : ℕ × ℕ × ℕ × ℕ × ℕ, errA u = fA (sw u) := fun _ => by
      dsimp [errA, fA, sw]
    have hstep_sw : ∑ u ∈ AllOuter, errA u ≤
        ∑ q ∈ Box4,
          (4 * Cbad *
            (Real.sqrt B / (Real.sqrt (q.2.2.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2.2 : ℝ))) *
            (Nat.gcd q.2.2.1 q.2.2.2 : ℝ) *
            (6 : ℝ) ^ (ω q.2.2.1) * (3 : ℝ) ^ (ω q.2.1) * (3 : ℝ) ^ (ω q.2.2.2)) *
          ∑ y₁ ∈ Finset.Icc 1 (Y1_lim q), (2 : ℝ) ^ (ω y₁) := by
      calc ∑ u ∈ AllOuter, errA u
          = ∑ u ∈ AllOuter, fA (sw u) := Finset.sum_congr rfl fun u _ => hfA_eq u
        _ = ∑ p ∈ AllOuter.image sw, fA p := by rw [Finset.sum_image hsw_inj]
        _ ≤ ∑ p ∈ Box4.sigma (fun q => Finset.Icc 1 (Y1_lim q)), fA p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsw_sub fun _ _ _ => by dsimp [fA]; positivity
        _ = _ := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun q _ => by
              dsimp only [fA]
              exact (Finset.mul_sum _ _ _).symm
    have hy1_bound : ∀ q ∈ Box4,
        (Real.sqrt B / (Real.sqrt (q.2.2.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2.2 : ℝ))) *
          ∑ y₁ ∈ Finset.Icc 1 (Y1_lim q), (2 : ℝ) ^ (ω y₁) ≤
        B * (1 + Real.log B) *
          (1 / (q.1 : ℝ)) * (1 / ((q.2.1 : ℝ) ^ 2)) *
          (1 / (((q.2.2.1 : ℝ) ^ 2) * ((q.2.2.2 : ℝ) ^ 2))) := by
      rintro ⟨g, w₁, v₂, y₂⟩ hq
      dsimp [Box4] at hq
      simp only [Finset.mem_product] at hq
      rcases hq with ⟨hg_div, hw1_I, hv2_I, hy2_I⟩
      have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg_div
      have hw1 : 1 ≤ w₁ := (Finset.mem_Icc.mp hw1_I).1
      have hv2 : 1 ≤ v₂ := (Finset.mem_Icc.mp hv2_I).1
      have hy2 : 1 ≤ y₂ := (Finset.mem_Icc.mp hy2_I).1
      dsimp only [Y1_lim]
      set L1 : ℝ := Real.sqrt B /
        ((g : ℝ) * ((w₁ : ℝ) ^ 2) * (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) * (y₂ : ℝ))
      have hL1_nn : 0 ≤ L1 := by dsimp [L1]; positivity
      have hsum_y1 : ∑ y₁ ∈ Finset.Icc 1 (Nat.floor L1), (2 : ℝ) ^ (ω y₁) ≤
          L1 * (1 + Real.log B) := by
        rcases eq_or_lt_of_le (Nat.zero_le (Nat.floor L1)) with h0 | hpos
        · rw [← h0]; simp
          exact mul_nonneg hL1_nn (add_nonneg zero_le_one (Real.log_nonneg hB1))
        · have h1 := sum_Icc_two_pow_omega_le hpos
          have hfl_le : (Nat.floor L1 : ℝ) ≤ L1 := Nat.floor_le hL1_nn
          have hden_ge1 : (1 : ℝ) ≤
              (g : ℝ) * ((w₁ : ℝ) ^ 2) * (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) * (y₂ : ℝ) := by
            have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
            have hw_r : (1 : ℝ) ≤ (w₁ : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (w₁ : ℝ) := by exact_mod_cast hw1
              nlinarith
            have hv_r : (1 : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast hv2
            have hvs_r : (1 : ℝ) ≤ Real.sqrt (v₂ : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv_r
            have hy_r : (1 : ℝ) ≤ (y₂ : ℝ) := by exact_mod_cast hy2
            calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by norm_num
              _ ≤ (g : ℝ) * ((w₁ : ℝ) ^ 2) * (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) * (y₂ : ℝ) :=
                  mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hg_r hw_r zero_le_one (by positivity))
                    hv_r zero_le_one (by positivity)) hvs_r zero_le_one (by positivity))
                    hy_r zero_le_one (by positivity)
          have hL1_le_B : L1 ≤ B := by
            have h1' : L1 ≤ Real.sqrt B := div_le_self (Real.sqrt_nonneg B) hden_ge1
            have h2' : Real.sqrt B ≤ B := by
              conv_rhs => rw [← Real.sqrt_sq hB0]
              exact Real.sqrt_le_sqrt (by nlinarith)
            exact le_trans h1' h2'
          have hlog_le : Real.log (Nat.floor L1 : ℝ) ≤ Real.log B :=
            Real.log_le_log (Nat.cast_pos.mpr hpos) (le_trans hfl_le hL1_le_B)
          calc ∑ y₁ ∈ Finset.Icc 1 (Nat.floor L1), (2 : ℝ) ^ (ω y₁)
              ≤ (Nat.floor L1 : ℝ) * (1 + Real.log (Nat.floor L1 : ℝ)) := h1
            _ ≤ L1 * (1 + Real.log B) :=
                mul_le_mul hfl_le (by linarith)
                  (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hpos))) hL1_nn
      have hmul_L1 :
          (Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) * L1 ≤
          B * (1 / (g : ℝ)) * (1 / ((w₁ : ℝ) ^ 2)) * (1 / (((v₂ : ℝ) ^ 2) * ((y₂ : ℝ) ^ 2))) := by
        dsimp [L1]
        have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hw_ne : (w₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hv_pos : (0 : ℝ) < (v₂ : ℝ) := Nat.cast_pos.mpr hv2
        have hvs_ne : Real.sqrt (v₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
        have hy_ne : (y₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hprod_eq :
            (Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) *
              (Real.sqrt B / ((g : ℝ) * ((w₁ : ℝ) ^ 2) * (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) * (y₂ : ℝ))) =
            B * (1 / (g : ℝ)) * (1 / ((w₁ : ℝ) ^ 3)) * (1 / (((v₂ : ℝ) ^ 2) * ((y₂ : ℝ) ^ 2))) := by
          have hB_sq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB0
          have hv_sq : Real.sqrt (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) = (v₂ : ℝ) :=
            Real.mul_self_sqrt hv_pos.le
          calc (Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) *
                  (Real.sqrt B / ((g : ℝ) * ((w₁ : ℝ) ^ 2) * (v₂ : ℝ) * Real.sqrt (v₂ : ℝ) * (y₂ : ℝ)))
              = (Real.sqrt B * Real.sqrt B) /
                  ((g : ℝ) * ((w₁ : ℝ) ^ 3) * ((v₂ : ℝ) * (Real.sqrt (v₂ : ℝ) * Real.sqrt (v₂ : ℝ))) *
                    ((y₂ : ℝ) ^ 2)) := by
                rw [div_mul_div_comm]; congr 1; ring
            _ = B / ((g : ℝ) * ((w₁ : ℝ) ^ 3) * ((v₂ : ℝ) ^ 2) * ((y₂ : ℝ) ^ 2)) := by
                rw [hB_sq, hv_sq]; congr 1; ring
            _ = B * (1 / (g : ℝ)) * (1 / ((w₁ : ℝ) ^ 3)) * (1 / (((v₂ : ℝ) ^ 2) * ((y₂ : ℝ) ^ 2))) := by
                ring
        rw [hprod_eq]
        have hw23 : 1 / ((w₁ : ℝ) ^ 3) ≤ 1 / ((w₁ : ℝ) ^ 2) := by
          have hw_r : (1 : ℝ) ≤ (w₁ : ℝ) := by exact_mod_cast hw1
          refine one_div_le_one_div_of_le (by positivity) (by nlinarith)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw23 (by positivity)) (by positivity)
      calc (Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) *
              ∑ y₁ ∈ Finset.Icc 1 (Nat.floor L1), (2 : ℝ) ^ (ω y₁)
          ≤ (Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) *
              (L1 * (1 + Real.log B)) :=
            mul_le_mul_of_nonneg_left hsum_y1 (by positivity)
        _ = ((Real.sqrt B / (Real.sqrt (v₂ : ℝ) * (w₁ : ℝ) * (y₂ : ℝ))) * L1) *
              (1 + Real.log B) := by ring
        _ ≤ (B * (1 / (g : ℝ)) * (1 / ((w₁ : ℝ) ^ 2)) *
              (1 / (((v₂ : ℝ) ^ 2) * ((y₂ : ℝ) ^ 2)))) * (1 + Real.log B) :=
            mul_le_mul_of_nonneg_right hmul_L1
              (add_nonneg zero_le_one (Real.log_nonneg hB1))
        _ = B * (1 + Real.log B) *
              (1 / (g : ℝ)) * (1 / ((w₁ : ℝ) ^ 2)) *
              (1 / (((v₂ : ℝ) ^ 2) * ((y₂ : ℝ) ^ 2))) := by ring
    calc ∑ u ∈ AllOuter, errA u
        ≤ ∑ q ∈ Box4,
            (4 * Cbad * B * (1 + Real.log B)) *
              (1 / (q.1 : ℝ)) *
              (((3 : ℝ) ^ (ω q.2.1)) / ((q.2.1 : ℝ) ^ 2)) *
              (((Nat.gcd q.2.2.1 q.2.2.2 : ℝ) * (6 : ℝ) ^ (ω q.2.2.1) * (3 : ℝ) ^ (ω q.2.2.2)) /
                (((q.2.2.1 : ℝ) ^ 2) * ((q.2.2.2 : ℝ) ^ 2))) := by
          refine le_trans hstep_sw (Finset.sum_le_sum fun q hq => ?_)
          have hy1_q := hy1_bound q hq
          have hfac_nn : 0 ≤ 4 * Cbad * (Nat.gcd q.2.2.1 q.2.2.2 : ℝ) *
              (6 : ℝ) ^ (ω q.2.2.1) * (3 : ℝ) ^ (ω q.2.1) * (3 : ℝ) ^ (ω q.2.2.2) := by
            positivity
          have hm := mul_le_mul_of_nonneg_left hy1_q hfac_nn
          calc (4 * Cbad *
                  (Real.sqrt B / (Real.sqrt (q.2.2.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2.2 : ℝ))) *
                  (Nat.gcd q.2.2.1 q.2.2.2 : ℝ) *
                  (6 : ℝ) ^ (ω q.2.2.1) * (3 : ℝ) ^ (ω q.2.1) * (3 : ℝ) ^ (ω q.2.2.2)) *
                ∑ y₁ ∈ Finset.Icc 1 (Y1_lim q), (2 : ℝ) ^ (ω y₁)
              = (4 * Cbad * (Nat.gcd q.2.2.1 q.2.2.2 : ℝ) *
                  (6 : ℝ) ^ (ω q.2.2.1) * (3 : ℝ) ^ (ω q.2.1) * (3 : ℝ) ^ (ω q.2.2.2)) *
                ((Real.sqrt B / (Real.sqrt (q.2.2.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2.2 : ℝ))) *
                  ∑ y₁ ∈ Finset.Icc 1 (Y1_lim q), (2 : ℝ) ^ (ω y₁)) := by ring
            _ ≤ (4 * Cbad * (Nat.gcd q.2.2.1 q.2.2.2 : ℝ) *
                  (6 : ℝ) ^ (ω q.2.2.1) * (3 : ℝ) ^ (ω q.2.1) * (3 : ℝ) ^ (ω q.2.2.2)) *
                (B * (1 + Real.log B) *
                  (1 / (q.1 : ℝ)) * (1 / ((q.2.1 : ℝ) ^ 2)) *
                  (1 / (((q.2.2.1 : ℝ) ^ 2) * ((q.2.2.2 : ℝ) ^ 2)))) := hm
            _ = _ := by ring
      _ = (4 * Cbad * B * (1 + Real.log B)) *
            (∑ g ∈ (squarePart d).divisors, (1 / (g : ℝ))) *
            (∑ w₁ ∈ Finset.Icc 1 N, (((3 : ℝ) ^ (ω w₁)) / ((w₁ : ℝ) ^ 2))) *
            (∑ vy ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              ((Nat.gcd vy.1 vy.2 : ℝ) * (6 : ℝ) ^ (ω vy.1) * (3 : ℝ) ^ (ω vy.2)) /
                (((vy.1 : ℝ) ^ 2) * ((vy.2 : ℝ) ^ 2))) := by
          dsimp [Box4]
          rw [Finset.sum_product]
          simp_rw [Finset.sum_product (s := Finset.Icc 1 N) (t := Finset.Icc 1 N ×ˢ Finset.Icc 1 N)]
          have hpull4 : ∀ (s1 s2 : Finset ℕ) (s3 : Finset (ℕ × ℕ))
              (c : ℝ) (f1 f2 : ℕ → ℝ) (f3 : ℕ × ℕ → ℝ),
              (∑ a1 ∈ s1, ∑ a2 ∈ s2, ∑ a3 ∈ s3, c * f1 a1 * f2 a2 * f3 a3) =
              c * (∑ a1 ∈ s1, f1 a1) * (∑ a2 ∈ s2, f2 a2) * (∑ a3 ∈ s3, f3 a3) := by
            intro s1 s2 s3 c f1 f2 f3
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          exact hpull4 _ _ _ (4 * Cbad * B * (1 + Real.log B)) _ _ _
      _ ≤ (4 * Cbad * B * (1 + Real.log B)) * Sg * (2 : ℝ) ^ 3 * (2 : ℝ) ^ 27 := by
          have hg_le : ∑ g ∈ (squarePart d).divisors, (1 / (g : ℝ)) ≤ Sg := by
            dsimp [Sg]
            refine Finset.sum_le_sum fun g _ => ?_
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ω g) := one_le_pow₀ (by norm_num)
            exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg g)
          have hw3 := sum_Icc_pow_omega_div_sq_le (by norm_num : 1 ≤ 3) N
          have hvy_bd := sum_gcd_omega_div_sq_le N
          have hc_nn : 0 ≤ 4 * Cbad * B * (1 + Real.log B) := by
            have : 0 ≤ 1 + Real.log B := add_nonneg zero_le_one (Real.log_nonneg hB1)
            positivity
          have hw3_nn : 0 ≤ ∑ w₁ ∈ Finset.Icc 1 N, (((3 : ℝ) ^ (ω w₁)) / ((w₁ : ℝ) ^ 2)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hvy_nn : 0 ≤ ∑ vy ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              ((Nat.gcd vy.1 vy.2 : ℝ) * (6 : ℝ) ^ (ω vy.1) * (3 : ℝ) ^ (ω vy.2)) /
                (((vy.1 : ℝ) ^ 2) * ((vy.2 : ℝ) ^ 2)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h1 := mul_le_mul_of_nonneg_left hg_le hc_nn
          have h2 := mul_le_mul h1 (by simpa using hw3) hw3_nn (by positivity)
          exact mul_le_mul h2 hvy_bd hvy_nn (by positivity)
      _ = 4 * (2 : ℝ) ^ 30 * Cbad * Sg * B * (1 + Real.log B) := by ring
  calc |∑ n ∈ Finset.Icc 1 N,
          ((∑ u ∈ outerDivisorTuples d n,
              2 * ((innerFiber d B u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2).card : ℝ)) -
            (∑ u ∈ outerDivisorTuples d n,
              2 * ((sieveFactorX4 d u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 /
                  (((u.2.2.1 * u.2.2.2.1 ^ 2 : ℕ) : ℝ))) *
                coprimeDensity (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1) *
                volume.real (fiberDomain d B u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2))))|
      ≤ ∑ n ∈ Finset.Icc 1 N, ∑ u ∈ outerDivisorTuples d n, (errA u + errB u) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n hn => ?_)
        rw [← Finset.sum_sub_distrib]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun u hu => hper_u n hn u hu)
    _ ≤ ∑ u ∈ AllOuter, (errA u + errB u) :=
        hsigma_le _ fun u _ => add_nonneg (by dsimp [errA]; positivity) (by dsimp [errB]; positivity)
    _ = (∑ u ∈ AllOuter, errA u) + (∑ u ∈ AllOuter, errB u) := Finset.sum_add_distrib
    _ ≤ 4 * (2 : ℝ) ^ 30 * Cbad * Sg * B * (1 + Real.log B) +
          16 * (2 : ℝ) ^ 22 * Cbad * Sg * B * (1 + Real.log B) :=
        add_le_add hsumA_le hsumB_le
    _ = (4 * (2 : ℝ) ^ 30 + 16 * (2 : ℝ) ^ 22) * Cbad * Sg * B * (1 + Real.log B) := by ring
    _ ≤ (4 * (2 : ℝ) ^ 30 + 16 * (2 : ℝ) ^ 22) * Cbad * Sg * B *
          ((1 + 1 / Real.log 2) * Real.log B) :=
        mul_le_mul_of_nonneg_left h1_add_logB (by positivity)
    _ = C * B * Real.log B := by dsimp [C]; ring

end QuarticDelPezzoD4Manin

end
