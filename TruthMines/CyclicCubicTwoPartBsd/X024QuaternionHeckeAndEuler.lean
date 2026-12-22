module

public import TruthMines.CyclicCubicTwoPartBsd.CyclicCubicStructureAndClassOne
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Norm-Euclidean Quaternion Order `𝒪_max` (`D = 6`), Hecke Multiplicativity of `X₀(24)` Theta Coefficients, Mod-`24` `2`-Sylow Point Counts, and Cyclic Cubic Archimedean Periods

Establishes the exact Hecke / Euler-product arithmetic of the `X₀(24)` Fourier coefficients
`x024An : ℕ → ℤ`, the `2`-Sylow valuation `padicValNat 2 #X₀(24)(𝔽_q) = 3` for all primes
`q ≡ 5 (mod 24)`, and the archimedean period formulas linking `realWeierstrassPeriod` and
`globalMinimalArchimedeanPeriod` over `CyclicCubicField p` (`0 sorry`).
-/

@[expose] public section

noncomputable section

open Filter Topology Complex MeasureTheory NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Real BigOperators

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 0: Rational Real Néron Period Helper Definitions -/

/-- Completed-square real cubic polynomial `4 x³ + b₂ x² + 2 b₄ x + b₆` of `W : WeierstrassCurve ℚ`. -/
def realCubic (W : WeierstrassCurve ℚ) (x : ℝ) : ℝ :=
  4 * x ^ 3 + (W.b₂ : ℝ) * x ^ 2 + 2 * (W.b₄ : ℝ) * x + (W.b₆ : ℝ)

/-- Positive real locus `{x : ℝ | 0 < realCubic W x}`. -/
def realPosLocus (W : WeierstrassCurve ℚ) : Set ℝ :=
  {x : ℝ | 0 < realCubic W x}

/-- Real Néron period `∫_{x ∈ realPosLocus W} 2 / √(realCubic W x)` of `W : WeierstrassCurve ℚ`
(identically equal to `realWeierstrassPeriod (W.map (algebraMap ℚ ℝ))`). -/
def realPeriod (W : WeierstrassCurve ℚ) : ℝ :=
  ∫ x in realPosLocus W, 2 / Real.sqrt (realCubic W x)

theorem continuous_realCubic (W : WeierstrassCurve ℚ) : Continuous (realCubic W) := by
  unfold realCubic
  fun_prop

theorem measurableSet_realPosLocus (W : WeierstrassCurve ℚ) :
    MeasurableSet (realPosLocus W) :=
  (isOpen_lt continuous_const (continuous_realCubic W)).measurableSet


/-! ## Section 1: Quadratic-Form Representation Counts `r_{1,1,6,6}`, `r_{2,2,3,3}`, `r_{1,1,3,3}` and `x024An` -/

section QuadraticRepresentationCounts

/-- Finite integer box `[-n, n]⁴ ⊂ ℤ⁴` containing every integer solution to positive-definite
quaternary forms of value `≤ n`. -/
def quatBox (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (I ×ˢ I ×ˢ I ×ˢ I).map
    ⟨fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2), fun a b h ↦ by
      rcases a with ⟨a1, a2, a3, a4⟩
      rcases b with ⟨b1, b2, b3, b4⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

theorem mem_quatBox_iff {n : ℕ} {v : ℤ × ℤ × ℤ × ℤ} :
    v ∈ quatBox n ↔
      |v.1| ≤ (n : ℤ) ∧ |v.2.1| ≤ (n : ℤ) ∧ |v.2.2.1| ≤ (n : ℤ) ∧ |v.2.2.2| ≤ (n : ℤ) := by
  rcases v with ⟨x₁, x₂, y₁, y₂⟩
  simp only [quatBox, Finset.mem_map, Finset.mem_product, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨a1, a2, a3, a4⟩, ⟨ha1, ha2, ha3, ha4⟩, hmk⟩
    change (a1, a2, a3, a4) = (x₁, x₂, y₁, y₂) at hmk
    simp only [Prod.mk.injEq] at hmk
    rcases hmk with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨ha1, ha2, ha3, ha4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(x₁, x₂, y₁, y₂), ⟨h1, h2, h3, h4⟩, rfl⟩

theorem mem_quatBox_of_weighted_sq_eq {c₁ c₂ c₃ c₄ : ℤ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₃ : 1 ≤ c₃) (hc₄ : 1 ≤ c₄)
    {n : ℕ} {v : ℤ × ℤ × ℤ × ℤ}
    (hv : c₁ * v.1 ^ 2 + c₂ * v.2.1 ^ 2 + c₃ * v.2.2.1 ^ 2 + c₄ * v.2.2.2 ^ 2 = (n : ℤ)) :
    v ∈ quatBox n := by
  rw [mem_quatBox_iff]
  have hbound : ∀ {z : ℤ}, z ^ 2 ≤ (n : ℤ) → |z| ≤ (n : ℤ) := by
    intro z hz
    have h1 : |z| ≤ |z| ^ 2 := by
      rcases eq_or_ne z 0 with rfl | hne
      · simp
      · have hpos : 1 ≤ |z| := Int.one_le_abs hne
        nlinarith
    have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
    linarith
  refine ⟨hbound ?_, hbound ?_, hbound ?_, hbound ?_⟩ <;>
    nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2.1, sq_nonneg v.2.2.2]

/-- Finite set of solutions `(x₁, x₂, u₁, u₂) ∈ ℤ⁴` to `x₁² + x₂² + 6 u₁² + 6 u₂² = n`. -/
def sol1166 (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (quatBox n).filter fun v ↦
    v.1 ^ 2 + v.2.1 ^ 2 + 6 * v.2.2.1 ^ 2 + 6 * v.2.2.2 ^ 2 = (n : ℤ)

/-- Finite set of solutions `(u₁, u₂, y₁, y₂) ∈ ℤ⁴` to `2 u₁² + 2 u₂² + 3 y₁² + 3 y₂² = n`. -/
def sol2233 (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (quatBox n).filter fun v ↦
    2 * v.1 ^ 2 + 2 * v.2.1 ^ 2 + 3 * v.2.2.1 ^ 2 + 3 * v.2.2.2 ^ 2 = (n : ℤ)

/-- Finite set of solutions `(x₁, x₂, y₁, y₂) ∈ ℤ⁴` to `x₁² + x₂² + 3 y₁² + 3 y₂² = n`. -/
def sol1133 (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (quatBox n).filter fun v ↦
    v.1 ^ 2 + v.2.1 ^ 2 + 3 * v.2.2.1 ^ 2 + 3 * v.2.2.2 ^ 2 = (n : ℤ)

@[simp]
theorem mem_sol1166_iff {n : ℕ} {v : ℤ × ℤ × ℤ × ℤ} :
    v ∈ sol1166 n ↔ v.1 ^ 2 + v.2.1 ^ 2 + 6 * v.2.2.1 ^ 2 + 6 * v.2.2.2 ^ 2 = (n : ℤ) := by
  simp only [sol1166, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_quatBox_of_weighted_sq_eq (c₁ := 1) (c₂ := 1) (c₃ := 6) (c₄ := 6)
    (by decide) (by decide) (by decide) (by decide) (by linarith)

@[simp]
theorem mem_sol2233_iff {n : ℕ} {v : ℤ × ℤ × ℤ × ℤ} :
    v ∈ sol2233 n ↔ 2 * v.1 ^ 2 + 2 * v.2.1 ^ 2 + 3 * v.2.2.1 ^ 2 + 3 * v.2.2.2 ^ 2 = (n : ℤ) := by
  simp only [sol2233, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_quatBox_of_weighted_sq_eq (by decide) (by decide) (by decide) (by decide) h

@[simp]
theorem mem_sol1133_iff {n : ℕ} {v : ℤ × ℤ × ℤ × ℤ} :
    v ∈ sol1133 n ↔ v.1 ^ 2 + v.2.1 ^ 2 + 3 * v.2.2.1 ^ 2 + 3 * v.2.2.2 ^ 2 = (n : ℤ) := by
  simp only [sol1133, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_quatBox_of_weighted_sq_eq (c₁ := 1) (c₂ := 1) (c₃ := 3) (c₄ := 3)
    (by decide) (by decide) (by decide) (by decide) (by linarith)

/-- Representation count `r_{1,1,6,6}(n)` as an integer. -/
def r1166 (n : ℕ) : ℤ := ((sol1166 n).card : ℤ)

/-- Representation count `r_{2,2,3,3}(n)` as an integer. -/
def r2233 (n : ℕ) : ℤ := ((sol2233 n).card : ℤ)

/-- Representation count `r_{1,1,3,3}(n)` as an integer. -/
def r1133 (n : ℕ) : ℤ := ((sol1133 n).card : ℤ)

/-- `n`-th Fourier coefficient `a_n = (r_{1,1,6,6}(n) - r_{2,2,3,3}(n)) / 4` of the weight-`2`
`Γ₀(24)` cusp form `f₂₄(z)` (`x024An 0 = 0`). -/
def x024An (n : ℕ) : ℤ :=
  if n = 0 then 0 else (r1166 n - r2233 n) / 4

@[simp]
theorem x024An_zero : x024An 0 = 0 := rfl

end QuadraticRepresentationCounts

/-! ## Section 2: Elementary Bijections at `n = 1`, `2 ∣ n`, `3 ∣ n`, and Odd-`n` Decomposition of `sol1133` -/

section ElementaryBijections

private theorem card_four_orbit_dvd {α : Type*} [DecidableEq α] (S : Finset α)
    (rot : α → α) (hmem : ∀ x ∈ S, rot x ∈ S)
    (hrot4 : ∀ x ∈ S, rot (rot (rot (rot x))) = x)
    (hno2 : ∀ x ∈ S, rot (rot x) ≠ x) :
    4 ∣ S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hemp : S = ∅
    · subst hemp; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let x0 := x
      let x1 := rot x0
      let x2 := rot x1
      let x3 := rot x2
      have hx1 : x1 ∈ S := hmem x0 hx
      have hx2 : x2 ∈ S := hmem x1 hx1
      have hx3 : x3 ∈ S := hmem x2 hx2
      have hx4 : rot x3 = x0 := hrot4 x0 hx
      have h02 : x0 ≠ x2 := (hno2 x0 hx).symm
      have h13 : x1 ≠ x3 := (hno2 x1 hx1).symm
      have h01 : x0 ≠ x1 := by
        intro h
        have h' : x1 = x2 := congrArg rot h
        exact h02 (h.trans h')
      have h12 : x1 ≠ x2 := by
        intro h
        have h' : x2 = x3 := congrArg rot h
        exact h13 (h.trans h')
      have h23 : x2 ≠ x3 := by
        intro h
        have h' : x3 = x0 := (congrArg rot h).trans hx4
        exact h02 (h.trans h').symm
      have h03 : x0 ≠ x3 := by
        intro h
        have h' : x1 = x0 := (congrArg rot h).trans hx4
        exact h01 h'.symm
      let O : Finset α := {x0, x1, x2, x3}
      have hO_sub : O ⊆ S := by
        intro y hy
        simp only [O, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      have hO_card : O.card = 4 := by
        simp [O, h01, h02, h03, h12, h13, h23]
      have hrot_inj_S : ∀ a ∈ S, ∀ b ∈ S, rot a = rot b → a = b := by
        intro a ha b hb hab
        have h3 := congrArg (fun z ↦ rot (rot (rot z))) hab
        rwa [hrot4 a ha, hrot4 b hb] at h3
      let S' := S \ O
      have hS'_ssub : S' ⊂ S := by
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨x0, hx, by simp [O]⟩
      have hmem' : ∀ y ∈ S', rot y ∈ S' := by
        intro y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hmem y hy.1, fun hroty ↦ hy.2 ?_⟩
        simp only [O, Finset.mem_insert, Finset.mem_singleton] at hroty ⊢
        rcases hroty with h | h | h | h
        · right; right; right; exact hrot_inj_S y hy.1 x3 hx3 (h.trans hx4.symm)
        · left; exact hrot_inj_S y hy.1 x0 hx h
        · right; left; exact hrot_inj_S y hy.1 x1 hx1 h
        · right; right; left; exact hrot_inj_S y hy.1 x2 hx2 h
      have hdvd' : 4 ∣ S'.card :=
        ih S' hS'_ssub hmem'
          (fun y hy ↦ hrot4 y (Finset.sdiff_subset hy))
          (fun y hy ↦ hno2 y (Finset.sdiff_subset hy))
      have hcard_union : S.card = S'.card + O.card := by
        rw [← Finset.card_sdiff_add_card_eq_card hO_sub]
      rw [hcard_union, hO_card]
      exact dvd_add hdvd' (dvd_refl 4)

theorem four_dvd_r1166_of_odd {n : ℕ} (hn : n % 2 = 1) : (4 : ℤ) ∣ r1166 n := by
  suffices h : 4 ∣ (sol1166 n).card by
    unfold r1166; exact_mod_cast h
  refine card_four_orbit_dvd (sol1166 n)
    (fun v ↦ (-v.2.1, v.1, v.2.2.1, v.2.2.2)) ?_ ?_ ?_
  · intro v hv
    rw [mem_sol1166_iff] at hv ⊢
    dsimp; linarith
  · intro v _
    rcases v with ⟨a, b, c, d⟩; simp
  · intro v hv hfix
    rw [mem_sol1166_iff] at hv
    rcases v with ⟨x₁, x₂, u₁, u₂⟩
    simp only [Prod.mk.injEq] at hfix
    dsimp at hv
    have hx1 : x₁ = 0 := by omega
    have hx2 : x₂ = 0 := by omega
    rw [hx1, hx2] at hv
    omega

theorem four_dvd_r2233_of_odd {n : ℕ} (hn : n % 2 = 1) : (4 : ℤ) ∣ r2233 n := by
  suffices h : 4 ∣ (sol2233 n).card by
    unfold r2233; exact_mod_cast h
  refine card_four_orbit_dvd (sol2233 n)
    (fun v ↦ (v.1, v.2.1, -v.2.2.2, v.2.2.1)) ?_ ?_ ?_
  · intro v hv
    rw [mem_sol2233_iff] at hv ⊢
    dsimp; linarith
  · intro v _
    rcases v with ⟨a, b, c, d⟩; simp
  · intro v hv hfix
    rw [mem_sol2233_iff] at hv
    rcases v with ⟨u₁, u₂, y₁, y₂⟩
    simp only [Prod.mk.injEq] at hfix
    dsimp at hv
    have hy1 : y₁ = 0 := by omega
    have hy2 : y₂ = 0 := by omega
    rw [hy1, hy2] at hv
    omega

/-- For all `m : ℕ`, `r1166 (2 * m) = r1133 m`. -/
theorem r1166_two_mul (m : ℕ) : r1166 (2 * m) = r1133 m := by
  unfold r1166 r1133
  congr 1
  refine Finset.card_bij (fun v _ ↦ ((v.1 + v.2.1) / 2, (v.1 - v.2.1) / 2, v.2.2.1, v.2.2.2))
    ?_ ?_ ?_
  · intro v hv
    rw [mem_sol1166_iff] at hv
    rw [mem_sol1133_iff]
    rcases v with ⟨x₁, x₂, u₁, u₂⟩
    dsimp at hv ⊢
    have hpar : (x₁ + x₂) % 2 = 0 ∧ (x₁ - x₂) % 2 = 0 := by
      have hsq : (x₁ ^ 2 + x₂ ^ 2) % 2 = 0 := by omega
      have h1 : (x₁ ^ 2) % 2 = x₁ % 2 := by
        rcases Int.emod_two_eq_zero_or_one x₁ with h | h <;>
          (have ⟨k, hk⟩ : ∃ k, x₁ = 2 * k + x₁ % 2 := ⟨x₁ / 2, (Int.mul_ediv_add_emod x₁ 2).symm⟩
           rw [hk, h]; ring_nf; omega)
      have h2 : (x₂ ^ 2) % 2 = x₂ % 2 := by
        rcases Int.emod_two_eq_zero_or_one x₂ with h | h <;>
          (have ⟨k, hk⟩ : ∃ k, x₂ = 2 * k + x₂ % 2 := ⟨x₂ / 2, (Int.mul_ediv_add_emod x₂ 2).symm⟩
           rw [hk, h]; ring_nf; omega)
      omega
    obtain ⟨a, ha⟩ : (2 : ℤ) ∣ (x₁ + x₂) := Int.dvd_of_emod_eq_zero hpar.1
    obtain ⟨b, hb⟩ : (2 : ℤ) ∣ (x₁ - x₂) := Int.dvd_of_emod_eq_zero hpar.2
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hx1 : x₁ = a + b := by linarith
    have hx2 : x₂ = a - b := by linarith
    rw [hx1, hx2] at hv
    linarith
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [mem_sol1166_iff] at hv₁ hv₂
    rcases v₁ with ⟨x₁, x₂, u₁, u₂⟩
    rcases v₂ with ⟨x₁', x₂', u₁', u₂'⟩
    dsimp at hv₁ hv₂ heq
    simp only [Prod.mk.injEq] at heq
    have hpar₁ : (x₁ + x₂) % 2 = 0 ∧ (x₁ - x₂) % 2 = 0 := by
      have h1 : (x₁ ^ 2) % 2 = x₁ % 2 := by
        have ⟨k, hk⟩ : ∃ k, x₁ = 2 * k + x₁ % 2 := ⟨x₁ / 2, (Int.mul_ediv_add_emod x₁ 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one x₁ with h | h <;> (rw [hk, h]; ring_nf; omega)
      have h2 : (x₂ ^ 2) % 2 = x₂ % 2 := by
        have ⟨k, hk⟩ : ∃ k, x₂ = 2 * k + x₂ % 2 := ⟨x₂ / 2, (Int.mul_ediv_add_emod x₂ 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one x₂ with h | h <;> (rw [hk, h]; ring_nf; omega)
      omega
    have hpar₂ : (x₁' + x₂') % 2 = 0 ∧ (x₁' - x₂') % 2 = 0 := by
      have h1 : (x₁' ^ 2) % 2 = x₁' % 2 := by
        have ⟨k, hk⟩ : ∃ k, x₁' = 2 * k + x₁' % 2 := ⟨x₁' / 2, (Int.mul_ediv_add_emod x₁' 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one x₁' with h | h <;> (rw [hk, h]; ring_nf; omega)
      have h2 : (x₂' ^ 2) % 2 = x₂' % 2 := by
        have ⟨k, hk⟩ : ∃ k, x₂' = 2 * k + x₂' % 2 := ⟨x₂' / 2, (Int.mul_ediv_add_emod x₂' 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one x₂' with h | h <;> (rw [hk, h]; ring_nf; omega)
      omega
    ext <;> dsimp <;> omega
  · intro w hw
    rw [mem_sol1133_iff] at hw
    rcases w with ⟨a, b, u₁, u₂⟩
    dsimp at hw
    refine ⟨(a + b, a - b, u₁, u₂), ?_, ?_⟩
    · rw [mem_sol1166_iff]; dsimp; linarith
    · dsimp
      have h1 : (a + b + (a - b)) / 2 = a := by
        rw [show a + b + (a - b) = 2 * a by ring, Int.mul_ediv_cancel_left _ (by decide)]
      have h2 : (a + b - (a - b)) / 2 = b := by
        rw [show a + b - (a - b) = 2 * b by ring, Int.mul_ediv_cancel_left _ (by decide)]
      rw [h1, h2]

/-- For all `m : ℕ`, `r2233 (2 * m) = r1133 m`. -/
theorem r2233_two_mul (m : ℕ) : r2233 (2 * m) = r1133 m := by
  unfold r2233 r1133
  congr 1
  refine Finset.card_bij (fun v _ ↦ (v.1, v.2.1, (v.2.2.1 + v.2.2.2) / 2, (v.2.2.1 - v.2.2.2) / 2))
    ?_ ?_ ?_
  · intro v hv
    rw [mem_sol2233_iff] at hv
    rw [mem_sol1133_iff]
    rcases v with ⟨u₁, u₂, y₁, y₂⟩
    dsimp at hv ⊢
    have hpar : (y₁ + y₂) % 2 = 0 ∧ (y₁ - y₂) % 2 = 0 := by
      have h1 : (y₁ ^ 2) % 2 = y₁ % 2 := by
        have ⟨k, hk⟩ : ∃ k, y₁ = 2 * k + y₁ % 2 := ⟨y₁ / 2, (Int.mul_ediv_add_emod y₁ 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one y₁ with h | h <;> (rw [hk, h]; ring_nf; omega)
      have h2 : (y₂ ^ 2) % 2 = y₂ % 2 := by
        have ⟨k, hk⟩ : ∃ k, y₂ = 2 * k + y₂ % 2 := ⟨y₂ / 2, (Int.mul_ediv_add_emod y₂ 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one y₂ with h | h <;> (rw [hk, h]; ring_nf; omega)
      omega
    obtain ⟨a, ha⟩ : (2 : ℤ) ∣ (y₁ + y₂) := Int.dvd_of_emod_eq_zero hpar.1
    obtain ⟨b, hb⟩ : (2 : ℤ) ∣ (y₁ - y₂) := Int.dvd_of_emod_eq_zero hpar.2
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hy1 : y₁ = a + b := by linarith
    have hy2 : y₂ = a - b := by linarith
    rw [hy1, hy2] at hv
    linarith
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [mem_sol2233_iff] at hv₁ hv₂
    rcases v₁ with ⟨u₁, u₂, y₁, y₂⟩
    rcases v₂ with ⟨u₁', u₂', y₁', y₂'⟩
    dsimp at hv₁ hv₂ heq
    simp only [Prod.mk.injEq] at heq
    have hpar₁ : (y₁ + y₂) % 2 = 0 ∧ (y₁ - y₂) % 2 = 0 := by
      have h1 : (y₁ ^ 2) % 2 = y₁ % 2 := by
        have ⟨k, hk⟩ : ∃ k, y₁ = 2 * k + y₁ % 2 := ⟨y₁ / 2, (Int.mul_ediv_add_emod y₁ 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one y₁ with h | h <;> (rw [hk, h]; ring_nf; omega)
      have h2 : (y₂ ^ 2) % 2 = y₂ % 2 := by
        have ⟨k, hk⟩ : ∃ k, y₂ = 2 * k + y₂ % 2 := ⟨y₂ / 2, (Int.mul_ediv_add_emod y₂ 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one y₂ with h | h <;> (rw [hk, h]; ring_nf; omega)
      omega
    have hpar₂ : (y₁' + y₂') % 2 = 0 ∧ (y₁' - y₂') % 2 = 0 := by
      have h1 : (y₁' ^ 2) % 2 = y₁' % 2 := by
        have ⟨k, hk⟩ : ∃ k, y₁' = 2 * k + y₁' % 2 := ⟨y₁' / 2, (Int.mul_ediv_add_emod y₁' 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one y₁' with h | h <;> (rw [hk, h]; ring_nf; omega)
      have h2 : (y₂' ^ 2) % 2 = y₂' % 2 := by
        have ⟨k, hk⟩ : ∃ k, y₂' = 2 * k + y₂' % 2 := ⟨y₂' / 2, (Int.mul_ediv_add_emod y₂' 2).symm⟩
        rcases Int.emod_two_eq_zero_or_one y₂' with h | h <;> (rw [hk, h]; ring_nf; omega)
      omega
    ext <;> dsimp <;> omega
  · intro w hw
    rw [mem_sol1133_iff] at hw
    rcases w with ⟨u₁, u₂, a, b⟩
    dsimp at hw
    refine ⟨(u₁, u₂, a + b, a - b), ?_, ?_⟩
    · rw [mem_sol2233_iff]; dsimp; linarith
    · dsimp
      have h1 : (a + b + (a - b)) / 2 = a := by
        rw [show a + b + (a - b) = 2 * a by ring, Int.mul_ediv_cancel_left _ (by decide)]
      have h2 : (a + b - (a - b)) / 2 = b := by
        rw [show a + b - (a - b) = 2 * b by ring, Int.mul_ediv_cancel_left _ (by decide)]
      rw [h1, h2]

/-- Every even coefficient vanishes: `x024An (2 * m) = 0`. -/
@[simp]
theorem x024An_two_mul (m : ℕ) : x024An (2 * m) = 0 := by
  unfold x024An
  split_ifs with h0
  · rfl
  · rw [r1166_two_mul, r2233_two_mul, sub_self, Int.zero_ediv]

/-- Exact divisibility `4 * x024An n = r1166 n - r2233 n` for every `n ≥ 1`. -/
theorem four_mul_x024An {n : ℕ} (hn : n ≠ 0) :
    4 * x024An n = r1166 n - r2233 n := by
  unfold x024An
  simp [hn]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [r1166_two_mul, r2233_two_mul, sub_self, Int.zero_ediv, mul_zero]
  · have hodd : (2 * m + 1) % 2 = 1 := by omega
    have hdvd : (4 : ℤ) ∣ (r1166 (2 * m + 1) - r2233 (2 * m + 1)) :=
      dvd_sub (four_dvd_r1166_of_odd hodd) (four_dvd_r2233_of_odd hodd)
    exact Int.mul_ediv_cancel' hdvd

/-- `x024An 1 = 1`. -/
@[simp]
theorem x024An_one : x024An 1 = 1 := by
  have h1166 : sol1166 1 = {(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0)} := by
    ext ⟨x₁, x₂, u₁, u₂⟩
    rw [mem_sol1166_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      dsimp at h
      have hu1 : u₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg u₁, sq_nonneg u₂]
      have hu2 : u₂ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg u₁, sq_nonneg u₂]
      rw [hu1, hu2] at h
      have hx1_le : x₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg x₂]
      have hx1_cases : x₁ = -1 ∨ x₁ = 0 ∨ x₁ = 1 := by
        have : -1 ≤ x₁ ∧ x₁ ≤ 1 := by
          constructor <;> nlinarith
        omega
      rcases hx1_cases with rfl | rfl | rfl
      · have hx2 : x₂ = 0 := by nlinarith
        subst hx2; simp [hu1, hu2]
      · have hx2_sq : x₂ ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hx2_sq with rfl | rfl <;> simp [hu1, hu2]
      · have hx2 : x₂ = 0 := by nlinarith
        subst hx2; simp [hu1, hu2]
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num
  have h2233 : sol2233 1 = ∅ := by
    ext ⟨u₁, u₂, y₁, y₂⟩
    rw [mem_sol2233_iff]
    simp only [Finset.notMem_empty, iff_false]
    intro h; dsimp at h
    have hy1 : y₁ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg y₁, sq_nonneg y₂]
    have hy2 : y₂ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg y₁, sq_nonneg y₂]
    rw [hy1, hy2] at h
    omega
  have hr1 : r1166 1 = 4 := by unfold r1166; rw [h1166]; decide
  have hr2 : r2233 1 = 0 := by unfold r2233; rw [h2233]; rfl
  have h4 := four_mul_x024An (n := 1) (by decide)
  rw [hr1, hr2] at h4
  omega

private theorem three_dvd_both_of_three_dvd_sum_sq (a b : ℤ) (h : (3 : ℤ) ∣ (a ^ 2 + b ^ 2)) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have ha_mod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb_mod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have ha_eq : a = 3 * (a / 3) + a % 3 := (Int.mul_ediv_add_emod a 3).symm
  have hb_eq : b = 3 * (b / 3) + b % 3 := (Int.mul_ediv_add_emod b 3).symm
  obtain ⟨k, hk⟩ := h
  rcases ha_mod with ha0 | ha1 | ha2 <;> rcases hb_mod with hb0 | hb1 | hb2
  · exact ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hb0⟩
  · rw [ha_eq, hb_eq, ha0, hb1] at hk; ring_nf at hk; omega
  · rw [ha_eq, hb_eq, ha0, hb2] at hk; ring_nf at hk; omega
  · rw [ha_eq, hb_eq, ha1, hb0] at hk; ring_nf at hk; omega
  · rw [ha_eq, hb_eq, ha1, hb1] at hk; ring_nf at hk; omega
  · rw [ha_eq, hb_eq, ha1, hb2] at hk; ring_nf at hk; omega
  · rw [ha_eq, hb_eq, ha2, hb0] at hk; ring_nf at hk; omega
  · rw [ha_eq, hb_eq, ha2, hb1] at hk; ring_nf at hk; omega
  · rw [ha_eq, hb_eq, ha2, hb2] at hk; ring_nf at hk; omega

theorem r1166_three_mul (m : ℕ) : r1166 (3 * m) = r2233 m := by
  unfold r1166 r2233
  congr 1
  refine Finset.card_bij (fun v _ ↦ (v.2.2.1, v.2.2.2, v.1 / 3, v.2.1 / 3)) ?_ ?_ ?_
  · intro v hv
    rw [mem_sol1166_iff] at hv
    rw [mem_sol2233_iff]
    rcases v with ⟨x₁, x₂, u₁, u₂⟩
    dsimp at hv ⊢
    have h3 : (3 : ℤ) ∣ (x₁ ^ 2 + x₂ ^ 2) := ⟨(m : ℤ) - 2 * u₁ ^ 2 - 2 * u₂ ^ 2, by linarith⟩
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := three_dvd_both_of_three_dvd_sum_sq _ _ h3
    rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    linarith
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [mem_sol1166_iff] at hv₁ hv₂
    rcases v₁ with ⟨x₁, x₂, u₁, u₂⟩
    rcases v₂ with ⟨x₁', x₂', u₁', u₂'⟩
    dsimp at hv₁ hv₂ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := three_dvd_both_of_three_dvd_sum_sq x₁ x₂
      ⟨(m : ℤ) - 2 * u₁ ^ 2 - 2 * u₂ ^ 2, by linarith⟩
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := three_dvd_both_of_three_dvd_sum_sq x₁' x₂'
      ⟨(m : ℤ) - 2 * u₁' ^ 2 - 2 * u₂' ^ 2, by linarith⟩
    rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · intro w hw
    rw [mem_sol2233_iff] at hw
    rcases w with ⟨u₁, u₂, y₁, y₂⟩
    dsimp at hw
    refine ⟨(3 * y₁, 3 * y₂, u₁, u₂), ?_, ?_⟩
    · rw [mem_sol1166_iff]; dsimp; linarith
    · dsimp
      rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]

theorem r2233_three_mul (m : ℕ) : r2233 (3 * m) = r1166 m := by
  unfold r2233 r1166
  congr 1
  refine Finset.card_bij (fun v _ ↦ (v.2.2.1, v.2.2.2, v.1 / 3, v.2.1 / 3)) ?_ ?_ ?_
  · intro v hv
    rw [mem_sol2233_iff] at hv
    rw [mem_sol1166_iff]
    rcases v with ⟨u₁, u₂, y₁, y₂⟩
    dsimp at hv ⊢
    have h3_2 : (3 : ℤ) ∣ 2 * (u₁ ^ 2 + u₂ ^ 2) :=
      ⟨(m : ℤ) - y₁ ^ 2 - y₂ ^ 2, by linarith⟩
    have hcop : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have h3 : (3 : ℤ) ∣ (u₁ ^ 2 + u₂ ^ 2) := hcop.dvd_of_dvd_mul_left h3_2
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := three_dvd_both_of_three_dvd_sum_sq _ _ h3
    rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    linarith
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [mem_sol2233_iff] at hv₁ hv₂
    rcases v₁ with ⟨u₁, u₂, y₁, y₂⟩
    rcases v₂ with ⟨u₁', u₂', y₁', y₂'⟩
    dsimp at hv₁ hv₂ heq
    simp only [Prod.mk.injEq] at heq
    have hcop : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := three_dvd_both_of_three_dvd_sum_sq u₁ u₂
      (hcop.dvd_of_dvd_mul_left ⟨(m : ℤ) - y₁ ^ 2 - y₂ ^ 2, by linarith⟩)
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := three_dvd_both_of_three_dvd_sum_sq u₁' u₂'
      (hcop.dvd_of_dvd_mul_left ⟨(m : ℤ) - y₁' ^ 2 - y₂' ^ 2, by linarith⟩)
    rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · intro w hw
    rw [mem_sol1166_iff] at hw
    rcases w with ⟨x₁, x₂, w₁, w₂⟩
    dsimp at hw
    refine ⟨(3 * w₁, 3 * w₂, x₁, x₂), ?_, ?_⟩
    · rw [mem_sol2233_iff]; dsimp; linarith
    · dsimp
      rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]

/-- Exact Atkin–Lehner `W₃` sign recurrence: `x024An (3 * m) = -x024An m` for all `m : ℕ`. -/
@[simp]
theorem x024An_three_mul (m : ℕ) : x024An (3 * m) = -x024An m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have h3m : 3 * m ≠ 0 := Nat.mul_ne_zero (by decide) hm
    have h1 := four_mul_x024An h3m
    have h2 := four_mul_x024An hm
    rw [r1166_three_mul, r2233_three_mul] at h1
    omega

/-- Parity sign `ε(x₁, x₂, y₁, y₂) := (-1)^{y₁ + y₂} ∈ {+1, -1}` on `sol1133 n` (`n` odd). -/
def quatEps (v : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  if (v.2.2.1 + v.2.2.2) % 2 = 0 then 1 else -1

/-- For odd `n`, `sol1133 n` partitions disjointly into `{y₁ + y₂ ≡ 0 mod 2} ≃ sol1166 n` and
`{y₁ + y₂ ≡ 1 mod 2} ≃ sol2233 n`, yielding both `r1133 n = r1166 n + r2233 n` and
`4 * x024An n = ∑ v ∈ sol1133 n, quatEps v`. -/
theorem r1133_eq_add_and_four_mul_x024An_eq_sum_quatEps {n : ℕ} (hn : n % 2 = 1) :
    r1133 n = r1166 n + r2233 n ∧
      4 * x024An n = ∑ v ∈ sol1133 n, quatEps v := by
  have hn_ne : n ≠ 0 := by omega
  let S_pos := (sol1133 n).filter fun v ↦ (v.2.2.1 + v.2.2.2) % 2 = 0
  let S_neg := (sol1133 n).filter fun v ↦ ¬ ((v.2.2.1 + v.2.2.2) % 2 = 0)
  have hpos_card : (S_pos.card : ℤ) = r1166 n := by
    unfold r1166
    congr 1
    refine Finset.card_bij
      (fun v _ ↦ (v.1, v.2.1, (v.2.2.1 + v.2.2.2) / 2, (v.2.2.1 - v.2.2.2) / 2)) ?_ ?_ ?_
    · intro v hv
      simp only [S_pos, Finset.mem_filter, mem_sol1133_iff] at hv
      rw [mem_sol1166_iff]
      rcases v with ⟨x₁, x₂, y₁, y₂⟩
      dsimp at hv ⊢
      obtain ⟨a, ha⟩ : (2 : ℤ) ∣ (y₁ + y₂) := Int.dvd_of_emod_eq_zero hv.2
      obtain ⟨b, hb⟩ : (2 : ℤ) ∣ (y₁ - y₂) := Int.dvd_of_emod_eq_zero (by omega)
      rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
      have hy1 : y₁ = a + b := by linarith
      have hy2 : y₂ = a - b := by linarith
      rw [hy1, hy2] at hv
      linarith [hv.1]
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [S_pos, Finset.mem_filter, mem_sol1133_iff] at hv₁ hv₂
      rcases v₁ with ⟨x₁, x₂, y₁, y₂⟩
      rcases v₂ with ⟨x₁', x₂', y₁', y₂'⟩
      dsimp at hv₁ hv₂ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp <;> omega
    · intro w hw
      rw [mem_sol1166_iff] at hw
      rcases w with ⟨x₁, x₂, u₁, u₂⟩
      dsimp at hw
      refine ⟨(x₁, x₂, u₁ + u₂, u₁ - u₂), ?_, ?_⟩
      · simp only [S_pos, Finset.mem_filter, mem_sol1133_iff]
        refine ⟨by linarith, by omega⟩
      · dsimp
        rw [show u₁ + u₂ + (u₁ - u₂) = 2 * u₁ by ring,
          show u₁ + u₂ - (u₁ - u₂) = 2 * u₂ by ring,
          Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  have hneg_card : (S_neg.card : ℤ) = r2233 n := by
    unfold r2233
    congr 1
    refine Finset.card_bij
      (fun v _ ↦ ((v.1 + v.2.1) / 2, (v.1 - v.2.1) / 2, v.2.2.1, v.2.2.2)) ?_ ?_ ?_
    · intro v hv
      simp only [S_neg, Finset.mem_filter, mem_sol1133_iff] at hv
      rw [mem_sol2233_iff]
      rcases v with ⟨x₁, x₂, y₁, y₂⟩
      dsimp at hv ⊢
      have hx_par : (x₁ + x₂) % 2 = 0 ∧ (x₁ - x₂) % 2 = 0 := by
        have h1 : (x₁ ^ 2) % 2 = x₁ % 2 := by
          have ⟨k, hk⟩ : ∃ k, x₁ = 2 * k + x₁ % 2 := ⟨x₁ / 2, (Int.mul_ediv_add_emod x₁ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one x₁ with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h2 : (x₂ ^ 2) % 2 = x₂ % 2 := by
          have ⟨k, hk⟩ : ∃ k, x₂ = 2 * k + x₂ % 2 := ⟨x₂ / 2, (Int.mul_ediv_add_emod x₂ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one x₂ with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h3 : (y₁ ^ 2) % 2 = y₁ % 2 := by
          have ⟨k, hk⟩ : ∃ k, y₁ = 2 * k + y₁ % 2 := ⟨y₁ / 2, (Int.mul_ediv_add_emod y₁ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one y₁ with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h4 : (y₂ ^ 2) % 2 = y₂ % 2 := by
          have ⟨k, hk⟩ : ∃ k, y₂ = 2 * k + y₂ % 2 := ⟨y₂ / 2, (Int.mul_ediv_add_emod y₂ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one y₂ with h | h <;> (rw [hk, h]; ring_nf; omega)
        omega
      obtain ⟨a, ha⟩ : (2 : ℤ) ∣ (x₁ + x₂) := Int.dvd_of_emod_eq_zero hx_par.1
      obtain ⟨b, hb⟩ : (2 : ℤ) ∣ (x₁ - x₂) := Int.dvd_of_emod_eq_zero hx_par.2
      rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
      have hx1 : x₁ = a + b := by linarith
      have hx2 : x₂ = a - b := by linarith
      rw [hx1, hx2] at hv
      linarith [hv.1]
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [S_neg, Finset.mem_filter, mem_sol1133_iff] at hv₁ hv₂
      rcases v₁ with ⟨x₁, x₂, y₁, y₂⟩
      rcases v₂ with ⟨x₁', x₂', y₁', y₂'⟩
      dsimp at hv₁ hv₂ heq
      simp only [Prod.mk.injEq] at heq
      have hx_par₁ : (x₁ + x₂) % 2 = 0 := by
        have h1 : (x₁ ^ 2) % 2 = x₁ % 2 := by
          have ⟨k, hk⟩ : ∃ k, x₁ = 2 * k + x₁ % 2 := ⟨x₁ / 2, (Int.mul_ediv_add_emod x₁ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one x₁ with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h2 : (x₂ ^ 2) % 2 = x₂ % 2 := by
          have ⟨k, hk⟩ : ∃ k, x₂ = 2 * k + x₂ % 2 := ⟨x₂ / 2, (Int.mul_ediv_add_emod x₂ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one x₂ with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h3 : (y₁ ^ 2) % 2 = y₁ % 2 := by
          have ⟨k, hk⟩ : ∃ k, y₁ = 2 * k + y₁ % 2 := ⟨y₁ / 2, (Int.mul_ediv_add_emod y₁ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one y₁ with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h4 : (y₂ ^ 2) % 2 = y₂ % 2 := by
          have ⟨k, hk⟩ : ∃ k, y₂ = 2 * k + y₂ % 2 := ⟨y₂ / 2, (Int.mul_ediv_add_emod y₂ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one y₂ with h | h <;> (rw [hk, h]; ring_nf; omega)
        omega
      have hx_par₂ : (x₁' + x₂') % 2 = 0 := by
        have h1 : (x₁' ^ 2) % 2 = x₁' % 2 := by
          have ⟨k, hk⟩ : ∃ k, x₁' = 2 * k + x₁' % 2 := ⟨x₁' / 2, (Int.mul_ediv_add_emod x₁' 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one x₁' with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h2 : (x₂' ^ 2) % 2 = x₂' % 2 := by
          have ⟨k, hk⟩ : ∃ k, x₂' = 2 * k + x₂' % 2 := ⟨x₂' / 2, (Int.mul_ediv_add_emod x₂' 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one x₂' with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h3 : (y₁' ^ 2) % 2 = y₁' % 2 := by
          have ⟨k, hk⟩ : ∃ k, y₁' = 2 * k + y₁' % 2 := ⟨y₁' / 2, (Int.mul_ediv_add_emod y₁' 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one y₁' with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h4 : (y₂' ^ 2) % 2 = y₂' % 2 := by
          have ⟨k, hk⟩ : ∃ k, y₂' = 2 * k + y₂' % 2 := ⟨y₂' / 2, (Int.mul_ediv_add_emod y₂' 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one y₂' with h | h <;> (rw [hk, h]; ring_nf; omega)
        omega
      ext <;> dsimp <;> omega
    · intro w hw
      rw [mem_sol2233_iff] at hw
      rcases w with ⟨u₁, u₂, y₁, y₂⟩
      dsimp at hw
      have hy_odd : ¬ ((y₁ + y₂) % 2 = 0) := by
        have h3 : (y₁ ^ 2) % 2 = y₁ % 2 := by
          have ⟨k, hk⟩ : ∃ k, y₁ = 2 * k + y₁ % 2 := ⟨y₁ / 2, (Int.mul_ediv_add_emod y₁ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one y₁ with h | h <;> (rw [hk, h]; ring_nf; omega)
        have h4 : (y₂ ^ 2) % 2 = y₂ % 2 := by
          have ⟨k, hk⟩ : ∃ k, y₂ = 2 * k + y₂ % 2 := ⟨y₂ / 2, (Int.mul_ediv_add_emod y₂ 2).symm⟩
          rcases Int.emod_two_eq_zero_or_one y₂ with h | h <;> (rw [hk, h]; ring_nf; omega)
        omega
      refine ⟨(u₁ + u₂, u₁ - u₂, y₁, y₂), ?_, ?_⟩
      · simp only [S_neg, Finset.mem_filter, mem_sol1133_iff]
        exact ⟨by linarith, hy_odd⟩
      · dsimp
        rw [show u₁ + u₂ + (u₁ - u₂) = 2 * u₁ by ring,
          show u₁ + u₂ - (u₁ - u₂) = 2 * u₂ by ring,
          Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  have hcard_split : (sol1133 n).card = S_pos.card + S_neg.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  refine ⟨?_, ?_⟩
  · unfold r1133
    rw [hcard_split, Nat.cast_add, hpos_card, hneg_card]
  · rw [four_mul_x024An hn_ne, ← Finset.sum_filter_add_sum_filter_not (sol1133 n)
      (fun v ↦ (v.2.2.1 + v.2.2.2) % 2 = 0)]
    have hsum_pos : ∑ v ∈ S_pos, quatEps v = (S_pos.card : ℤ) := by
      calc ∑ v ∈ S_pos, quatEps v
          = ∑ _v ∈ S_pos, (1 : ℤ) := Finset.sum_congr rfl fun v hv ↦ by
              simp only [S_pos, Finset.mem_filter] at hv
              simp [quatEps, hv.2]
        _ = (S_pos.card : ℤ) := by simp
    have hsum_neg : ∑ v ∈ S_neg, quatEps v = -(S_neg.card : ℤ) := by
      calc ∑ v ∈ S_neg, quatEps v
          = ∑ _v ∈ S_neg, (-1 : ℤ) := Finset.sum_congr rfl fun v hv ↦ by
              simp only [S_neg, Finset.mem_filter] at hv
              simp [quatEps, hv.2]
        _ = -(S_neg.card : ℤ) := by simp
    rw [hsum_pos, hsum_neg, hpos_card, hneg_card]
    ring

end ElementaryBijections

/-! ## Section 3: Norm-Euclidean Quaternion Maximal Order `QuatMax` (`14 M² < 16 M²`) and Index-`3` Suborder -/

section NormEuclideanQuaternionOrder

/-- Doubled-coordinate element `(X₁, X₂, Y₁, Y₂)` of the maximal order `𝒪_max` in `(-1, -3 / ℚ)`,
representing `(X₁ + X₂ i + Y₁ J + Y₂ i J) / 2` with `X₁ % 2 = Y₁ % 2` and `X₂ % 2 = Y₂ % 2`. -/
@[ext]
structure QuatMax where
  x1 : ℤ
  x2 : ℤ
  y1 : ℤ
  y2 : ℤ
  par1 : x1 % 2 = y1 % 2
  par2 : x2 % 2 = y2 % 2
  deriving DecidableEq

namespace QuatMax

def zero : QuatMax := ⟨0, 0, 0, 0, rfl, rfl⟩
def one : QuatMax := ⟨2, 0, 0, 0, rfl, rfl⟩

def add (z w : QuatMax) : QuatMax where
  x1 := z.x1 + w.x1
  x2 := z.x2 + w.x2
  y1 := z.y1 + w.y1
  y2 := z.y2 + w.y2
  par1 := by have := z.par1; have := w.par1; omega
  par2 := by have := z.par2; have := w.par2; omega

def neg (z : QuatMax) : QuatMax where
  x1 := -z.x1
  x2 := -z.x2
  y1 := -z.y1
  y2 := -z.y2
  par1 := by have := z.par1; omega
  par2 := by have := z.par2; omega

def sub (z w : QuatMax) : QuatMax := add z (neg w)

/-- Quaternion conjugate `z̄ = (X₁ - X₂ i - Y₁ J - Y₂ i J) / 2`. -/
def conj (z : QuatMax) : QuatMax where
  x1 := z.x1
  x2 := -z.x2
  y1 := -z.y1
  y2 := -z.y2
  par1 := by have := z.par1; omega
  par2 := by have := z.par2; omega

/-- Integer scalar multiple `m • z`. -/
def zsmul (m : ℤ) (z : QuatMax) : QuatMax where
  x1 := m * z.x1
  x2 := m * z.x2
  y1 := m * z.y1
  y2 := m * z.y2
  par1 := by
    have hz := z.par1
    have hx : z.x1 = 2 * (z.x1 / 2) + z.x1 % 2 := (Int.mul_ediv_add_emod z.x1 2).symm
    have hy : z.y1 = 2 * (z.y1 / 2) + z.y1 % 2 := (Int.mul_ediv_add_emod z.y1 2).symm
    rw [hx, hy, ← hz]
    have : m * (2 * (z.x1 / 2) + z.x1 % 2) - m * (2 * (z.y1 / 2) + z.x1 % 2) =
        2 * (m * (z.x1 / 2 - z.y1 / 2)) := by ring
    omega
  par2 := by
    have hz := z.par2
    have hx : z.x2 = 2 * (z.x2 / 2) + z.x2 % 2 := (Int.mul_ediv_add_emod z.x2 2).symm
    have hy : z.y2 = 2 * (z.y2 / 2) + z.y2 % 2 := (Int.mul_ediv_add_emod z.y2 2).symm
    rw [hx, hy, ← hz]
    have : m * (2 * (z.x2 / 2) + z.x2 % 2) - m * (2 * (z.y2 / 2) + z.x2 % 2) =
        2 * (m * (z.x2 / 2 - z.y2 / 2)) := by ring
    omega

/-- Doubled raw product numerators before dividing by `2`. -/
def rawM1 (z w : QuatMax) : ℤ :=
  z.x1 * w.x1 - z.x2 * w.x2 - 3 * z.y1 * w.y1 - 3 * z.y2 * w.y2
def rawM2 (z w : QuatMax) : ℤ :=
  z.x1 * w.x2 + z.x2 * w.x1 + 3 * z.y1 * w.y2 - 3 * z.y2 * w.y1
def rawN1 (z w : QuatMax) : ℤ :=
  z.x1 * w.y1 - z.x2 * w.y2 + z.y1 * w.x1 + z.y2 * w.x2
def rawN2 (z w : QuatMax) : ℤ :=
  z.x1 * w.y2 + z.x2 * w.y1 - z.y1 * w.x2 + z.y2 * w.x1

private theorem raw_even_and_mod4 (z w : QuatMax) :
    rawM1 z w % 2 = 0 ∧ rawM2 z w % 2 = 0 ∧ rawN1 z w % 2 = 0 ∧ rawN2 z w % 2 = 0 ∧
      (rawM1 z w - rawN1 z w) % 4 = 0 ∧ (rawM2 z w - rawN2 z w) % 4 = 0 := by
  obtain ⟨kx1, hkx1⟩ : (2 : ℤ) ∣ (z.x1 - z.y1) := Int.dvd_of_emod_eq_zero (by have := z.par1; omega)
  obtain ⟨kx2, hkx2⟩ : (2 : ℤ) ∣ (z.x2 - z.y2) := Int.dvd_of_emod_eq_zero (by have := z.par2; omega)
  obtain ⟨kw1, hkw1⟩ : (2 : ℤ) ∣ (w.x1 - w.y1) := Int.dvd_of_emod_eq_zero (by have := w.par1; omega)
  obtain ⟨kw2, hkw2⟩ : (2 : ℤ) ∣ (w.x2 - w.y2) := Int.dvd_of_emod_eq_zero (by have := w.par2; omega)
  have hx1 : z.x1 = z.y1 + 2 * kx1 := by linarith
  have hx2 : z.x2 = z.y2 + 2 * kx2 := by linarith
  have hu1 : w.x1 = w.y1 + 2 * kw1 := by linarith
  have hu2 : w.x2 = w.y2 + 2 * kw2 := by linarith
  dsimp [rawM1, rawM2, rawN1, rawN2]
  rw [hx1, hx2, hu1, hu2]
  have e1 : (z.y1 + 2 * kx1) * (w.y1 + 2 * kw1) - (z.y2 + 2 * kx2) * (w.y2 + 2 * kw2) -
      3 * z.y1 * w.y1 - 3 * z.y2 * w.y2 =
      2 * (-z.y1 * w.y1 - 2 * z.y2 * w.y2 + z.y1 * kw1 + kx1 * w.y1 + 2 * kx1 * kw1 -
        z.y2 * kw2 - kx2 * w.y2 - 2 * kx2 * kw2) := by ring
  have e2 : (z.y1 + 2 * kx1) * (w.y2 + 2 * kw2) + (z.y2 + 2 * kx2) * (w.y1 + 2 * kw1) +
      3 * z.y1 * w.y2 - 3 * z.y2 * w.y1 =
      2 * (2 * z.y1 * w.y2 - z.y2 * w.y1 + z.y1 * kw2 + kx1 * w.y2 + 2 * kx1 * kw2 +
        z.y2 * kw1 + kx2 * w.y1 + 2 * kx2 * kw1) := by ring
  have e3 : (z.y1 + 2 * kx1) * w.y1 - (z.y2 + 2 * kx2) * w.y2 +
      z.y1 * (w.y1 + 2 * kw1) + z.y2 * (w.y2 + 2 * kw2) =
      2 * (z.y1 * w.y1 + kx1 * w.y1 - kx2 * w.y2 + z.y1 * kw1 + z.y2 * kw2) := by ring
  have e4 : (z.y1 + 2 * kx1) * w.y2 + (z.y2 + 2 * kx2) * w.y1 -
      z.y1 * (w.y2 + 2 * kw2) + z.y2 * (w.y1 + 2 * kw1) =
      2 * (z.y2 * w.y1 + kx1 * w.y2 + kx2 * w.y1 - z.y1 * kw2 + z.y2 * kw1) := by ring
  have d1 : ((z.y1 + 2 * kx1) * (w.y1 + 2 * kw1) - (z.y2 + 2 * kx2) * (w.y2 + 2 * kw2) -
      3 * z.y1 * w.y1 - 3 * z.y2 * w.y2) -
      ((z.y1 + 2 * kx1) * w.y1 - (z.y2 + 2 * kx2) * w.y2 +
        z.y1 * (w.y1 + 2 * kw1) + z.y2 * (w.y2 + 2 * kw2)) =
      4 * (-z.y1 * w.y1 - z.y2 * w.y2 + kx1 * kw1 - kx2 * kw2 - z.y2 * kw2) := by ring
  have d2 : ((z.y1 + 2 * kx1) * (w.y2 + 2 * kw2) + (z.y2 + 2 * kx2) * (w.y1 + 2 * kw1) +
      3 * z.y1 * w.y2 - 3 * z.y2 * w.y1) -
      ((z.y1 + 2 * kx1) * w.y2 + (z.y2 + 2 * kx2) * w.y1 -
        z.y1 * (w.y2 + 2 * kw2) + z.y2 * (w.y1 + 2 * kw1)) =
      4 * (z.y1 * w.y2 - z.y2 * w.y1 + z.y1 * kw2 + kx1 * kw2 + kx2 * kw1) := by ring
  exact ⟨by rw [e1]; omega, by rw [e2]; omega, by rw [e3]; omega, by rw [e4]; omega,
    by rw [d1]; omega, by rw [d2]; omega⟩

/-- Quaternion multiplication in `𝒪_max`. -/
def mul (z w : QuatMax) : QuatMax where
  x1 := rawM1 z w / 2
  x2 := rawM2 z w / 2
  y1 := rawN1 z w / 2
  y2 := rawN2 z w / 2
  par1 := by
    have h := raw_even_and_mod4 z w
    obtain ⟨a, ha⟩ : (2 : ℤ) ∣ rawM1 z w := Int.dvd_of_emod_eq_zero h.1
    obtain ⟨b, hb⟩ : (2 : ℤ) ∣ rawN1 z w := Int.dvd_of_emod_eq_zero h.2.2.1
    have hd : (2 * a - 2 * b) % 4 = 0 := by rw [← ha, ← hb]; exact h.2.2.2.2.1
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    omega
  par2 := by
    have h := raw_even_and_mod4 z w
    obtain ⟨a, ha⟩ : (2 : ℤ) ∣ rawM2 z w := Int.dvd_of_emod_eq_zero h.2.1
    obtain ⟨b, hb⟩ : (2 : ℤ) ∣ rawN2 z w := Int.dvd_of_emod_eq_zero h.2.2.2.1
    have hd : (2 * a - 2 * b) % 4 = 0 := by rw [← ha, ← hb]; exact h.2.2.2.2.2
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    omega

instance : Zero QuatMax := ⟨zero⟩
instance : One QuatMax := ⟨one⟩
instance : Add QuatMax := ⟨add⟩
instance : Neg QuatMax := ⟨neg⟩
instance : Sub QuatMax := ⟨sub⟩
instance : Mul QuatMax := ⟨mul⟩

@[simp] theorem zero_coords :
    (0 : QuatMax).x1 = 0 ∧ (0 : QuatMax).x2 = 0 ∧ (0 : QuatMax).y1 = 0 ∧ (0 : QuatMax).y2 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem one_coords :
    (1 : QuatMax).x1 = 2 ∧ (1 : QuatMax).x2 = 0 ∧ (1 : QuatMax).y1 = 0 ∧ (1 : QuatMax).y2 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem add_x1 (z w : QuatMax) : (z + w).x1 = z.x1 + w.x1 := rfl
@[simp] theorem add_x2 (z w : QuatMax) : (z + w).x2 = z.x2 + w.x2 := rfl
@[simp] theorem add_y1 (z w : QuatMax) : (z + w).y1 = z.y1 + w.y1 := rfl
@[simp] theorem add_y2 (z w : QuatMax) : (z + w).y2 = z.y2 + w.y2 := rfl

@[simp] theorem neg_x1 (z : QuatMax) : (-z).x1 = -z.x1 := rfl
@[simp] theorem neg_x2 (z : QuatMax) : (-z).x2 = -z.x2 := rfl
@[simp] theorem neg_y1 (z : QuatMax) : (-z).y1 = -z.y1 := rfl
@[simp] theorem neg_y2 (z : QuatMax) : (-z).y2 = -z.y2 := rfl

@[simp] theorem sub_x1 (z w : QuatMax) : (z - w).x1 = z.x1 - w.x1 := by change z.x1 + -w.x1 = z.x1 - w.x1; ring
@[simp] theorem sub_x2 (z w : QuatMax) : (z - w).x2 = z.x2 - w.x2 := by change z.x2 + -w.x2 = z.x2 - w.x2; ring
@[simp] theorem sub_y1 (z w : QuatMax) : (z - w).y1 = z.y1 - w.y1 := by change z.y1 + -w.y1 = z.y1 - w.y1; ring
@[simp] theorem sub_y2 (z w : QuatMax) : (z - w).y2 = z.y2 - w.y2 := by change z.y2 + -w.y2 = z.y2 - w.y2; ring

theorem two_mul_coords (z w : QuatMax) :
    2 * (z * w).x1 = rawM1 z w ∧ 2 * (z * w).x2 = rawM2 z w ∧
      2 * (z * w).y1 = rawN1 z w ∧ 2 * (z * w).y2 = rawN2 z w := by
  have h := raw_even_and_mod4 z w
  exact ⟨Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.1),
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.2.1),
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.2.2.1),
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.2.2.2.1)⟩

private theorem ext_of_two_mul {z w : QuatMax}
    (h1 : 2 * z.x1 = 2 * w.x1) (h2 : 2 * z.x2 = 2 * w.x2)
    (h3 : 2 * z.y1 = 2 * w.y1) (h4 : 2 * z.y2 = 2 * w.y2) : z = w := by
  ext <;> omega

instance : Ring QuatMax where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by
    have habc := two_mul_coords a (b + c)
    have hab := two_mul_coords a b
    have hac := two_mul_coords a c
    refine ext_of_two_mul ?_ ?_ ?_ ?_
    · rw [habc.1, add_x1, mul_add, hab.1, hac.1]; dsimp [rawM1]; ring
    · rw [habc.2.1, add_x2, mul_add, hab.2.1, hac.2.1]; dsimp [rawM2]; ring
    · rw [habc.2.2.1, add_y1, mul_add, hab.2.2.1, hac.2.2.1]; dsimp [rawN1]; ring
    · rw [habc.2.2.2, add_y2, mul_add, hab.2.2.2, hac.2.2.2]; dsimp [rawN2]; ring
  right_distrib a b c := by
    have habc := two_mul_coords (a + b) c
    have hac := two_mul_coords a c
    have hbc := two_mul_coords b c
    refine ext_of_two_mul ?_ ?_ ?_ ?_
    · rw [habc.1, add_x1, mul_add, hac.1, hbc.1]; dsimp [rawM1]; ring
    · rw [habc.2.1, add_x2, mul_add, hac.2.1, hbc.2.1]; dsimp [rawM2]; ring
    · rw [habc.2.2.1, add_y1, mul_add, hac.2.2.1, hbc.2.2.1]; dsimp [rawN1]; ring
    · rw [habc.2.2.2, add_y2, mul_add, hac.2.2.2, hbc.2.2.2]; dsimp [rawN2]; ring
  zero_mul a := by
    have h := two_mul_coords 0 a
    refine ext_of_two_mul ?_ ?_ ?_ ?_
    · rw [h.1]; simp [rawM1]
    · rw [h.2.1]; simp [rawM2]
    · rw [h.2.2.1]; simp [rawN1]
    · rw [h.2.2.2]; simp [rawN2]
  mul_zero a := by
    have h := two_mul_coords a 0
    refine ext_of_two_mul ?_ ?_ ?_ ?_
    · rw [h.1]; simp [rawM1]
    · rw [h.2.1]; simp [rawM2]
    · rw [h.2.2.1]; simp [rawN1]
    · rw [h.2.2.2]; simp [rawN2]
  one := 1
  one_mul a := by
    have h := two_mul_coords 1 a
    refine ext_of_two_mul ?_ ?_ ?_ ?_
    · rw [h.1]; simp [rawM1]
    · rw [h.2.1]; simp [rawM2]
    · rw [h.2.2.1]; simp [rawN1]
    · rw [h.2.2.2]; simp [rawN2]
  mul_one a := by
    have h := two_mul_coords a 1
    refine ext_of_two_mul ?_ ?_ ?_ ?_
    · rw [h.1]; simp [rawM1, mul_comm]
    · rw [h.2.1]; simp [rawM2, mul_comm]
    · rw [h.2.2.1]; simp [rawN1, mul_comm]
    · rw [h.2.2.2]; simp [rawN2, mul_comm]
  mul_assoc a b c := by
    have hab := two_mul_coords a b
    have hbc := two_mul_coords b c
    have hab_c := two_mul_coords (a * b) c
    have ha_bc := two_mul_coords a (b * c)
    refine ext_of_two_mul ?_ ?_ ?_ ?_ <;> apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
    · rw [hab_c.1, ha_bc.1]
      calc 2 * rawM1 (a * b) c
          = (2 * (a * b).x1) * c.x1 - (2 * (a * b).x2) * c.x2 -
              3 * (2 * (a * b).y1) * c.y1 - 3 * (2 * (a * b).y2) * c.y2 := by dsimp [rawM1]; ring
        _ = rawM1 a b * c.x1 - rawM2 a b * c.x2 - 3 * rawN1 a b * c.y1 - 3 * rawN2 a b * c.y2 := by
              rw [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2]
        _ = a.x1 * rawM1 b c - a.x2 * rawM2 b c - 3 * a.y1 * rawN1 b c - 3 * a.y2 * rawN2 b c := by
              dsimp [rawM1, rawM2, rawN1, rawN2]; ring
        _ = a.x1 * (2 * (b * c).x1) - a.x2 * (2 * (b * c).x2) -
              3 * a.y1 * (2 * (b * c).y1) - 3 * a.y2 * (2 * (b * c).y2) := by
              rw [hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2]
        _ = 2 * rawM1 a (b * c) := by dsimp [rawM1]; ring
    · rw [hab_c.2.1, ha_bc.2.1]
      calc 2 * rawM2 (a * b) c
          = (2 * (a * b).x1) * c.x2 + (2 * (a * b).x2) * c.x1 +
              3 * (2 * (a * b).y1) * c.y2 - 3 * (2 * (a * b).y2) * c.y1 := by dsimp [rawM2]; ring
        _ = rawM1 a b * c.x2 + rawM2 a b * c.x1 + 3 * rawN1 a b * c.y2 - 3 * rawN2 a b * c.y1 := by
              rw [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2]
        _ = a.x1 * rawM2 b c + a.x2 * rawM1 b c + 3 * a.y1 * rawN2 b c - 3 * a.y2 * rawN1 b c := by
              dsimp [rawM1, rawM2, rawN1, rawN2]; ring
        _ = a.x1 * (2 * (b * c).x2) + a.x2 * (2 * (b * c).x1) +
              3 * a.y1 * (2 * (b * c).y2) - 3 * a.y2 * (2 * (b * c).y1) := by
              rw [hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2]
        _ = 2 * rawM2 a (b * c) := by dsimp [rawM2]; ring
    · rw [hab_c.2.2.1, ha_bc.2.2.1]
      calc 2 * rawN1 (a * b) c
          = (2 * (a * b).x1) * c.y1 - (2 * (a * b).x2) * c.y2 +
              (2 * (a * b).y1) * c.x1 + (2 * (a * b).y2) * c.x2 := by dsimp [rawN1]; ring
        _ = rawM1 a b * c.y1 - rawM2 a b * c.y2 + rawN1 a b * c.x1 + rawN2 a b * c.x2 := by
              rw [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2]
        _ = a.x1 * rawN1 b c - a.x2 * rawN2 b c + a.y1 * rawM1 b c + a.y2 * rawM2 b c := by
              dsimp [rawM1, rawM2, rawN1, rawN2]; ring
        _ = a.x1 * (2 * (b * c).y1) - a.x2 * (2 * (b * c).y2) +
              a.y1 * (2 * (b * c).x1) + a.y2 * (2 * (b * c).x2) := by
              rw [hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2]
        _ = 2 * rawN1 a (b * c) := by dsimp [rawN1]; ring
    · rw [hab_c.2.2.2, ha_bc.2.2.2]
      calc 2 * rawN2 (a * b) c
          = (2 * (a * b).x1) * c.y2 + (2 * (a * b).x2) * c.y1 -
              (2 * (a * b).y1) * c.x2 + (2 * (a * b).y2) * c.x1 := by dsimp [rawN2]; ring
        _ = rawM1 a b * c.y2 + rawM2 a b * c.y1 - rawN1 a b * c.x2 + rawN2 a b * c.x1 := by
              rw [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2]
        _ = a.x1 * rawN2 b c + a.x2 * rawN1 b c - a.y1 * rawM2 b c + a.y2 * rawM1 b c := by
              dsimp [rawM1, rawM2, rawN1, rawN2]; ring
        _ = a.x1 * (2 * (b * c).y2) + a.x2 * (2 * (b * c).y1) -
              a.y1 * (2 * (b * c).x2) + a.y2 * (2 * (b * c).x1) := by
              rw [hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2]
        _ = 2 * rawN2 a (b * c) := by dsimp [rawN2]; ring

@[simp]
theorem intCast_coords (m : ℤ) :
    (m : QuatMax).x1 = 2 * m ∧ (m : QuatMax).x2 = 0 ∧
      (m : QuatMax).y1 = 0 ∧ (m : QuatMax).y2 = 0 := by
  have heq : (m : QuatMax) = zsmul m one := by
    induction m using Int.induction_on with
    | zero => ext <;> rfl
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, ih]
      ext
      · change (zsmul (k : ℤ) one).x1 + one.x1 = (zsmul ((k : ℤ) + 1) one).x1; dsimp [zsmul, one]; ring
      · change (zsmul (k : ℤ) one).x2 + one.x2 = (zsmul ((k : ℤ) + 1) one).x2; dsimp [zsmul, one]; ring
      · change (zsmul (k : ℤ) one).y1 + one.y1 = (zsmul ((k : ℤ) + 1) one).y1; dsimp [zsmul, one]; ring
      · change (zsmul (k : ℤ) one).y2 + one.y2 = (zsmul ((k : ℤ) + 1) one).y2; dsimp [zsmul, one]; ring
    | pred k ih =>
      rw [Int.cast_sub, Int.cast_one, ih]
      ext
      · change (zsmul (-(k : ℤ)) one).x1 - one.x1 = (zsmul (-(k : ℤ) - 1) one).x1; dsimp [zsmul, one]; ring
      · change (zsmul (-(k : ℤ)) one).x2 - one.x2 = (zsmul (-(k : ℤ) - 1) one).x2; dsimp [zsmul, one]; ring
      · change (zsmul (-(k : ℤ)) one).y1 - one.y1 = (zsmul (-(k : ℤ) - 1) one).y1; dsimp [zsmul, one]; ring
      · change (zsmul (-(k : ℤ)) one).y2 - one.y2 = (zsmul (-(k : ℤ) - 1) one).y2; dsimp [zsmul, one]; ring
  rw [heq]; dsimp [zsmul, one]; refine ⟨by ring, by ring, by ring, by ring⟩

theorem intCast_eq_zsmul_one (m : ℤ) : (m : QuatMax) = zsmul m 1 := by
  have hc := intCast_coords m
  ext <;> simp [hc, zsmul, mul_comm]

theorem intCast_mul (m : ℤ) (z : QuatMax) : (m : QuatMax) * z = zsmul m z := by
  have h := two_mul_coords (m : QuatMax) z
  have hc := intCast_coords m
  refine ext_of_two_mul ?_ ?_ ?_ ?_
  · rw [h.1]; dsimp [rawM1, zsmul]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
  · rw [h.2.1]; dsimp [rawM2, zsmul]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
  · rw [h.2.2.1]; dsimp [rawN1, zsmul]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
  · rw [h.2.2.2]; dsimp [rawN2, zsmul]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring

/-- Doubled norm numerator `4 N(z) = X₁² + X₂² + 3(Y₁² + Y₂²)`. -/
def norm4 (z : QuatMax) : ℤ :=
  z.x1 ^ 2 + z.x2 ^ 2 + 3 * z.y1 ^ 2 + 3 * z.y2 ^ 2

theorem four_dvd_norm4 (z : QuatMax) : (4 : ℤ) ∣ norm4 z := by
  obtain ⟨k1, hk1⟩ : (2 : ℤ) ∣ (z.x1 - z.y1) := Int.dvd_of_emod_eq_zero (by have := z.par1; omega)
  obtain ⟨k2, hk2⟩ : (2 : ℤ) ∣ (z.x2 - z.y2) := Int.dvd_of_emod_eq_zero (by have := z.par2; omega)
  have hx1 : z.x1 = z.y1 + 2 * k1 := by linarith
  have hx2 : z.x2 = z.y2 + 2 * k2 := by linarith
  unfold norm4
  rw [hx1, hx2]
  exact ⟨z.y1 ^ 2 + z.y1 * k1 + k1 ^ 2 + z.y2 ^ 2 + z.y2 * k2 + k2 ^ 2, by ring⟩

/-- Reduced quaternion norm `N(z) = (X₁² + X₂² + 3(Y₁² + Y₂²)) / 4 ∈ ℤ_{\ge 0}`. -/
def qnorm (z : QuatMax) : ℤ := norm4 z / 4

theorem four_mul_qnorm (z : QuatMax) : 4 * qnorm z = norm4 z :=
  Int.mul_ediv_cancel' (four_dvd_norm4 z)

theorem qnorm_nonneg (z : QuatMax) : 0 ≤ qnorm z := by
  have h4 := four_mul_qnorm z
  have h0 : 0 ≤ norm4 z := by
    unfold norm4; positivity
  omega

theorem qnorm_eq_zero_iff {z : QuatMax} : qnorm z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    have h4 : norm4 z = 0 := by have := four_mul_qnorm z; omega
    unfold norm4 at h4
    ext
    · change z.x1 = 0; nlinarith [sq_nonneg z.x1, sq_nonneg z.x2, sq_nonneg z.y1, sq_nonneg z.y2]
    · change z.x2 = 0; nlinarith [sq_nonneg z.x1, sq_nonneg z.x2, sq_nonneg z.y1, sq_nonneg z.y2]
    · change z.y1 = 0; nlinarith [sq_nonneg z.x1, sq_nonneg z.x2, sq_nonneg z.y1, sq_nonneg z.y2]
    · change z.y2 = 0; nlinarith [sq_nonneg z.x1, sq_nonneg z.x2, sq_nonneg z.y1, sq_nonneg z.y2]
  · rintro rfl; rfl

theorem qnorm_pos_iff {z : QuatMax} : 0 < qnorm z ↔ z ≠ 0 := by
  constructor
  · intro hp h0; rw [h0] at hp; exact lt_irrefl 0 hp
  · intro hne
    have hnn := qnorm_nonneg z
    have hnz : qnorm z ≠ 0 := fun h ↦ hne (qnorm_eq_zero_iff.mp h)
    omega

theorem conj_mul_self (z : QuatMax) : z.conj * z = (qnorm z : QuatMax) := by
  have h := two_mul_coords z.conj z
  have hc := intCast_coords (qnorm z)
  have h4 := four_mul_qnorm z
  refine ext_of_two_mul ?_ ?_ ?_ ?_
  · rw [h.1, hc.1]; dsimp [rawM1, conj, norm4] at h4 ⊢; linarith
  · rw [h.2.1, hc.2.1]; dsimp [rawM2, conj]; ring
  · rw [h.2.2.1, hc.2.2.1]; dsimp [rawN1, conj]; ring
  · rw [h.2.2.2, hc.2.2.2]; dsimp [rawN2, conj]; ring

theorem mul_conj_self (z : QuatMax) : z * z.conj = (qnorm z : QuatMax) := by
  have h := two_mul_coords z z.conj
  have hc := intCast_coords (qnorm z)
  have h4 := four_mul_qnorm z
  refine ext_of_two_mul ?_ ?_ ?_ ?_
  · rw [h.1, hc.1]; dsimp [rawM1, conj, norm4] at h4 ⊢; linarith
  · rw [h.2.1, hc.2.1]; dsimp [rawM2, conj]; ring
  · rw [h.2.2.1, hc.2.2.1]; dsimp [rawN1, conj]; ring
  · rw [h.2.2.2, hc.2.2.2]; dsimp [rawN2, conj]; ring

theorem conj_conj (z : QuatMax) : z.conj.conj = z := by
  ext <;> simp [conj]

theorem conj_add (z w : QuatMax) : (z + w).conj = z.conj + w.conj := by
  ext <;> simp [conj] <;> ring

theorem conj_mul (z w : QuatMax) : (z * w).conj = w.conj * z.conj := by
  have h1 := two_mul_coords z w
  have h2 := two_mul_coords w.conj z.conj
  refine ext_of_two_mul ?_ ?_ ?_ ?_
  · change 2 * (z * w).x1 = 2 * (w.conj * z.conj).x1
    rw [h1.1, h2.1]; dsimp [rawM1, conj]; ring
  · change 2 * -(z * w).x2 = 2 * (w.conj * z.conj).x2
    rw [show 2 * -(z * w).x2 = -(2 * (z * w).x2) by ring, h1.2.1, h2.2.1]
    dsimp [rawM2, conj]; ring
  · change 2 * -(z * w).y1 = 2 * (w.conj * z.conj).y1
    rw [show 2 * -(z * w).y1 = -(2 * (z * w).y1) by ring, h1.2.2.1, h2.2.2.1]
    dsimp [rawN1, conj]; ring
  · change 2 * -(z * w).y2 = 2 * (w.conj * z.conj).y2
    rw [show 2 * -(z * w).y2 = -(2 * (z * w).y2) by ring, h1.2.2.2, h2.2.2.2]
    dsimp [rawN2, conj]; ring

@[simp]
theorem qnorm_conj (z : QuatMax) : qnorm z.conj = qnorm z := by
  have h1 := four_mul_qnorm z.conj
  have h2 := four_mul_qnorm z
  have hn : norm4 z.conj = norm4 z := by dsimp [norm4, conj]; ring
  omega

@[simp]
theorem qnorm_mul (z w : QuatMax) : qnorm (z * w) = qnorm z * qnorm w := by
  have hzw : ((qnorm (z * w) : ℤ) : QuatMax) = ((qnorm z * qnorm w : ℤ) : QuatMax) := by
    calc ((qnorm (z * w) : ℤ) : QuatMax)
        = (z * w).conj * (z * w) := (conj_mul_self (z * w)).symm
      _ = w.conj * (z.conj * z) * w := by rw [conj_mul]; simp only [mul_assoc]
      _ = w.conj * ((qnorm z : QuatMax) * w) := by rw [conj_mul_self, mul_assoc]
      _ = (qnorm z : QuatMax) * (w.conj * w) := by
            have hcomm : ∀ (m : ℤ) (u : QuatMax), u * (m : QuatMax) = (m : QuatMax) * u := by
              intro m u
              have hl := two_mul_coords u (m : QuatMax)
              have hr := two_mul_coords (m : QuatMax) u
              have hc := intCast_coords m
              refine ext_of_two_mul ?_ ?_ ?_ ?_
              · rw [hl.1, hr.1]; dsimp [rawM1]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
              · rw [hl.2.1, hr.2.1]; dsimp [rawM2]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
              · rw [hl.2.2.1, hr.2.2.1]; dsimp [rawN1]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
              · rw [hl.2.2.2, hr.2.2.2]; dsimp [rawN2]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
            rw [← mul_assoc, hcomm (qnorm z) w.conj, mul_assoc]
      _ = ((qnorm z * qnorm w : ℤ) : QuatMax) := by rw [conj_mul_self, Int.cast_mul]
  have hx := congrArg QuatMax.x1 hzw
  rw [(intCast_coords _).1, (intCast_coords _).1] at hx
  omega

/-- No zero divisors in `QuatMax`: `b * z = 0` with `b ≠ 0` implies `z = 0`. -/
theorem eq_zero_of_mul_left_eq_zero {b z : QuatMax} (hb : b ≠ 0) (h : b * z = 0) : z = 0 := by
  have hn : qnorm (b * z) = 0 := by rw [h]; rfl
  rw [qnorm_mul] at hn
  have hb_ne : qnorm b ≠ 0 := (qnorm_pos_iff.mpr hb).ne'
  exact qnorm_eq_zero_iff.mp ((mul_eq_zero.mp hn).resolve_left hb_ne)

/-- **Right Norm-Euclidean Division in `QuatMax` (`14 M² < 16 M²`)**:
For every `a, b ∈ QuatMax` with `b ≠ 0`, there exist `q, r ∈ QuatMax` such that
`a = b * q + r` and `qnorm r < qnorm b`. -/
theorem right_div_mod (a b : QuatMax) (hb : b ≠ 0) :
    ∃ q r : QuatMax, a = b * q + r ∧ qnorm r < qnorm b := by
  let M : ℤ := qnorm b
  have hM_pos : 0 < M := qnorm_pos_iff.mpr hb
  have h2M_pos : 0 < 2 * M := by omega
  let c : QuatMax := b.conj * a
  let R1 : ℤ := (2 * c.y1 + M) / (2 * M)
  let R2 : ℤ := (2 * c.y2 + M) / (2 * M)
  let T1 : ℤ := (c.x1 - M * R1 + M) / (2 * M)
  let T2 : ℤ := (c.x2 - M * R2 + M) / (2 * M)
  let Q1 : ℤ := R1 + 2 * T1
  let Q2 : ℤ := R2 + 2 * T2
  let q : QuatMax := ⟨Q1, Q2, R1, R2, by dsimp [Q1]; omega, by dsimp [Q2]; omega⟩
  let r : QuatMax := a - b * q
  refine ⟨q, r, by dsimp [r]; abel, ?_⟩
  have hbc : b.conj * r = c - (M : QuatMax) * q := by
    dsimp [r, c]
    rw [mul_sub, ← mul_assoc, conj_mul_self]
  have hMq := intCast_mul M q
  have hdiff_coords :
      (c - (M : QuatMax) * q).x1 = c.x1 - M * Q1 ∧
        (c - (M : QuatMax) * q).x2 = c.x2 - M * Q2 ∧
        (c - (M : QuatMax) * q).y1 = c.y1 - M * R1 ∧
        (c - (M : QuatMax) * q).y2 = c.y2 - M * R2 := by
    rw [hMq]; exact ⟨rfl, rfl, rfl, rfl⟩
  -- Bound the 4 shifted remainders:
  have hR1_sq : 4 * (c.y1 - M * R1) ^ 2 ≤ M ^ 2 := by
    have hdiv := Int.mul_ediv_add_emod (2 * c.y1 + M) (2 * M)
    have hlo : 0 ≤ (2 * c.y1 + M) % (2 * M) := Int.emod_nonneg _ h2M_pos.ne'
    have hhi : (2 * c.y1 + M) % (2 * M) < 2 * M := Int.emod_lt_of_pos _ h2M_pos
    have heq : 2 * (c.y1 - M * R1) = (2 * c.y1 + M) % (2 * M) - M := by dsimp [R1]; linarith
    nlinarith
  have hR2_sq : 4 * (c.y2 - M * R2) ^ 2 ≤ M ^ 2 := by
    have hdiv := Int.mul_ediv_add_emod (2 * c.y2 + M) (2 * M)
    have hlo : 0 ≤ (2 * c.y2 + M) % (2 * M) := Int.emod_nonneg _ h2M_pos.ne'
    have hhi : (2 * c.y2 + M) % (2 * M) < 2 * M := Int.emod_lt_of_pos _ h2M_pos
    have heq : 2 * (c.y2 - M * R2) = (2 * c.y2 + M) % (2 * M) - M := by dsimp [R2]; linarith
    nlinarith
  have hQ1_sq : (c.x1 - M * Q1) ^ 2 ≤ M ^ 2 := by
    have hdiv := Int.mul_ediv_add_emod (c.x1 - M * R1 + M) (2 * M)
    have hlo : 0 ≤ (c.x1 - M * R1 + M) % (2 * M) := Int.emod_nonneg _ h2M_pos.ne'
    have hhi : (c.x1 - M * R1 + M) % (2 * M) < 2 * M := Int.emod_lt_of_pos _ h2M_pos
    have heq : c.x1 - M * Q1 = (c.x1 - M * R1 + M) % (2 * M) - M := by
      dsimp [Q1, T1]; linarith
    nlinarith
  have hQ2_sq : (c.x2 - M * Q2) ^ 2 ≤ M ^ 2 := by
    have hdiv := Int.mul_ediv_add_emod (c.x2 - M * R2 + M) (2 * M)
    have hlo : 0 ≤ (c.x2 - M * R2 + M) % (2 * M) := Int.emod_nonneg _ h2M_pos.ne'
    have hhi : (c.x2 - M * R2 + M) % (2 * M) < 2 * M := Int.emod_lt_of_pos _ h2M_pos
    have heq : c.x2 - M * Q2 = (c.x2 - M * R2 + M) % (2 * M) - M := by
      dsimp [Q2, T2]; linarith
    nlinarith
  have h16 : 16 * (M * qnorm r) ≤ 14 * M ^ 2 := by
    have hnorm_prod : M * qnorm r = qnorm (b.conj * r) := by
      rw [qnorm_mul, qnorm_conj]
    rw [hnorm_prod, hbc]
    have h4 := four_mul_qnorm (c - (M : QuatMax) * q)
    have hn4 : norm4 (c - (M : QuatMax) * q) =
        (c.x1 - M * Q1) ^ 2 + (c.x2 - M * Q2) ^ 2 +
          3 * (c.y1 - M * R1) ^ 2 + 3 * (c.y2 - M * R2) ^ 2 := by
      unfold norm4
      rw [hdiff_coords.1, hdiff_coords.2.1, hdiff_coords.2.2.1, hdiff_coords.2.2.2]
    nlinarith
  have hlt : 14 * M ^ 2 < 16 * M ^ 2 := by nlinarith
  nlinarith

/-- **Bézout / Right-Principal-Ideal Theorem in `QuatMax`**:
For any `a, b ∈ QuatMax` with `b ≠ 0`, there exists `g ∈ QuatMax` generating the right ideal
`a · QuatMax + b · QuatMax`: `(∃ s, a = g * s) ∧ (∃ t, b = g * t) ∧ (∃ u v, g = a * u + b * v)`. -/
theorem right_gcd_exists (a b : QuatMax) (hb : b ≠ 0) :
    ∃ g : QuatMax, g ≠ 0 ∧ (∃ s, a = g * s) ∧ (∃ t, b = g * t) ∧
      (∃ u v, g = a * u + b * v) := by
  have hwf : ∀ (n : ℕ) (x y : QuatMax), y ≠ 0 → (qnorm y).toNat = n →
      ∃ g : QuatMax, g ≠ 0 ∧ (∃ s, x = g * s) ∧ (∃ t, y = g * t) ∧
        (∃ u v, g = x * u + y * v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y hy hyn
      obtain ⟨q, r, hxr, hr_lt⟩ := right_div_mod x y hy
      by_cases hr0 : r = 0
      · rw [hr0, add_zero] at hxr
        exact ⟨y, hy, ⟨q, hxr⟩, ⟨1, (mul_one y).symm⟩, ⟨0, 1, by simp⟩⟩
      · have hr_pos : 0 < qnorm r := qnorm_pos_iff.mpr hr0
        have hy_pos : 0 < qnorm y := qnorm_pos_iff.mpr hy
        have hlt_nat : (qnorm r).toNat < n := by
          rw [← hyn]
          exact (Int.toNat_lt_toNat hy_pos).mpr hr_lt
        obtain ⟨g, hg_ne, ⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩, ⟨u₁, v₁, huv₁⟩⟩ :=
          ih (qnorm r).toNat hlt_nat y r hr0 rfl
        refine ⟨g, hg_ne, ⟨s₁ * q + t₁, ?_⟩, ⟨s₁, hs₁⟩, ⟨v₁, u₁ - q * v₁, ?_⟩⟩
        · rw [hxr, hs₁, ht₁, mul_add, mul_assoc]
        · have hr_eq : r = x - y * q := eq_sub_of_add_eq' hxr.symm
          rw [huv₁, hr_eq, sub_mul, mul_sub, mul_assoc]
          abel
  exact hwf (qnorm b).toNat a b hb rfl

/-- The index-`3` suborder predicate `z ∈ 𝒪̃ = ℤ[i] ⊕ ℤ[i] J` (`2 ∣ X₁, X₂, Y₁, Y₂`). -/
def IsSub (z : QuatMax) : Prop :=
  z.x1 % 2 = 0 ∧ z.x2 % 2 = 0 ∧ z.y1 % 2 = 0 ∧ z.y2 % 2 = 0

/-- Embed `(x₁, x₂, y₁, y₂) ∈ ℤ⁴` into `QuatMax` as the `𝒪̃`-element `(2 x₁, 2 x₂, 2 y₁, 2 y₂)`. -/
def ofSub (v : ℤ × ℤ × ℤ × ℤ) : QuatMax where
  x1 := 2 * v.1
  x2 := 2 * v.2.1
  y1 := 2 * v.2.2.1
  y2 := 2 * v.2.2.2
  par1 := by omega
  par2 := by omega

/-- Extract `(x₁, x₂, y₁, y₂) ∈ ℤ⁴` from `z ∈ 𝒪̃`. -/
def toSub (z : QuatMax) : ℤ × ℤ × ℤ × ℤ :=
  (z.x1 / 2, z.x2 / 2, z.y1 / 2, z.y2 / 2)

@[simp]
theorem toSub_ofSub (v : ℤ × ℤ × ℤ × ℤ) : toSub (ofSub v) = v := by
  rcases v with ⟨a, b, c, d⟩
  simp [toSub, ofSub]

theorem ofSub_toSub {z : QuatMax} (hz : IsSub z) : ofSub (toSub z) = z := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  ext <;> dsimp [ofSub, toSub] <;> omega

theorem isSub_ofSub (v : ℤ × ℤ × ℤ × ℤ) : IsSub (ofSub v) := by
  dsimp [IsSub, ofSub]; omega

@[simp]
theorem qnorm_ofSub (v : ℤ × ℤ × ℤ × ℤ) :
    qnorm (ofSub v) = v.1 ^ 2 + v.2.1 ^ 2 + 3 * v.2.2.1 ^ 2 + 3 * v.2.2.2 ^ 2 := by
  have h4 := four_mul_qnorm (ofSub v)
  have hn : norm4 (ofSub v) = 4 * (v.1 ^ 2 + v.2.1 ^ 2 + 3 * v.2.2.1 ^ 2 + 3 * v.2.2.2 ^ 2) := by
    unfold norm4 ofSub; ring
  linarith

theorem isSub_mul {z w : QuatMax} (hz : IsSub z) (hw : IsSub w) : IsSub (z * w) := by
  rw [← ofSub_toSub hz, ← ofSub_toSub hw]
  set a := toSub z
  set b := toSub w
  have h := two_mul_coords (ofSub a) (ofSub b)
  dsimp [IsSub]
  have h1 : 2 * ((ofSub a * ofSub b).x1) = 4 * (a.1 * b.1 - a.2.1 * b.2.1 - 3 * a.2.2.1 * b.2.2.1 - 3 * a.2.2.2 * b.2.2.2) := by
    rw [h.1]; dsimp [rawM1, ofSub]; ring
  have h2 : 2 * ((ofSub a * ofSub b).x2) = 4 * (a.1 * b.2.1 + a.2.1 * b.1 + 3 * a.2.2.1 * b.2.2.2 - 3 * a.2.2.2 * b.2.2.1) := by
    rw [h.2.1]; dsimp [rawM2, ofSub]; ring
  have h3 : 2 * ((ofSub a * ofSub b).y1) = 4 * (a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1) := by
    rw [h.2.2.1]; dsimp [rawN1, ofSub]; ring
  have h4 : 2 * ((ofSub a * ofSub b).y2) = 4 * (a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1) := by
    rw [h.2.2.2]; dsimp [rawN2, ofSub]; ring
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem toSub_mul_ofSub (a b : ℤ × ℤ × ℤ × ℤ) :
    toSub (ofSub a * ofSub b) =
      (a.1 * b.1 - a.2.1 * b.2.1 - 3 * a.2.2.1 * b.2.2.1 - 3 * a.2.2.2 * b.2.2.2,
       a.1 * b.2.1 + a.2.1 * b.1 + 3 * a.2.2.1 * b.2.2.2 - 3 * a.2.2.2 * b.2.2.1,
       a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1,
       a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1) := by
  have h := two_mul_coords (ofSub a) (ofSub b)
  have h1 : (ofSub a * ofSub b).x1 = 2 * (a.1 * b.1 - a.2.1 * b.2.1 - 3 * a.2.2.1 * b.2.2.1 - 3 * a.2.2.2 * b.2.2.2) := by
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide); rw [h.1]; dsimp [rawM1, ofSub]; ring
  have h2 : (ofSub a * ofSub b).x2 = 2 * (a.1 * b.2.1 + a.2.1 * b.1 + 3 * a.2.2.1 * b.2.2.2 - 3 * a.2.2.2 * b.2.2.1) := by
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide); rw [h.2.1]; dsimp [rawM2, ofSub]; ring
  have h3 : (ofSub a * ofSub b).y1 = 2 * (a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1) := by
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide); rw [h.2.2.1]; dsimp [rawN1, ofSub]; ring
  have h4 : (ofSub a * ofSub b).y2 = 2 * (a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1) := by
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide); rw [h.2.2.2]; dsimp [rawN2, ofSub]; ring
  dsimp [toSub]
  rw [h1, h2, h3, h4]
  simp [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

/-- **Multiplicativity of `quatEps` on Odd-Norm Elements of `𝒪̃`**:
For any `a, b ∈ ℤ⁴` whose `sol1133` norms are both odd,
`quatEps (toSub (ofSub a * ofSub b)) = quatEps a * quatEps b`. -/
theorem quatEps_toSub_mul {a b : ℤ × ℤ × ℤ × ℤ}
    (ha : (a.1 ^ 2 + a.2.1 ^ 2 + 3 * a.2.2.1 ^ 2 + 3 * a.2.2.2 ^ 2) % 2 = 1)
    (hb : (b.1 ^ 2 + b.2.1 ^ 2 + 3 * b.2.2.1 ^ 2 + 3 * b.2.2.2 ^ 2) % 2 = 1) :
    quatEps (toSub (ofSub a * ofSub b)) = quatEps a * quatEps b := by
  have hsq_mod : ∀ z : ℤ, (z ^ 2) % 2 = z % 2 := by
    intro z
    have hk : z = 2 * (z / 2) + z % 2 := (Int.mul_ediv_add_emod z 2).symm
    rcases Int.emod_two_eq_zero_or_one z with h | h <;> (rw [hk, h]; ring_nf; omega)
  have ha_par : (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) % 2 = 1 := by
    have h1 := hsq_mod a.1; have h2 := hsq_mod a.2.1
    have h3 := hsq_mod a.2.2.1; have h4 := hsq_mod a.2.2.2
    omega
  have hb_par : (b.1 + b.2.1 + b.2.2.1 + b.2.2.2) % 2 = 1 := by
    have h1 := hsq_mod b.1; have h2 := hsq_mod b.2.1
    have h3 := hsq_mod b.2.2.1; have h4 := hsq_mod b.2.2.2
    omega
  rw [toSub_mul_ofSub]
  unfold quatEps
  dsimp
  -- Notice `(y1' + y2') - ((a1+a2)(b3+b4) + (a3+a4)(b1+b2))` is even!
  have hdiff_even :
      ((a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1 +
        (a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1)) -
        ((a.1 + a.2.1) * (b.2.2.1 + b.2.2.2) + (a.2.2.1 + a.2.2.2) * (b.1 + b.2.1))) % 2 = 0 := by
    have : (a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1 +
        (a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1)) -
        ((a.1 + a.2.1) * (b.2.2.1 + b.2.2.2) + (a.2.2.1 + a.2.2.2) * (b.1 + b.2.1)) =
        2 * (-a.2.1 * b.2.2.2 - a.2.2.1 * b.2.1) := by ring
    rw [this]; omega
  set ya := a.2.2.1 + a.2.2.2
  set yb := b.2.2.1 + b.2.2.2
  set xa := a.1 + a.2.1
  set xb := b.1 + b.2.1
  have hxa : xa % 2 = (1 - ya % 2) := by omega
  have hxb : xb % 2 = (1 - yb % 2) := by omega
  have hprod_par : (xa * yb + ya * xb) % 2 = (ya + yb) % 2 := by
    have hxa_eq : xa = 2 * (xa / 2) + xa % 2 := (Int.mul_ediv_add_emod xa 2).symm
    have hxb_eq : xb = 2 * (xb / 2) + xb % 2 := (Int.mul_ediv_add_emod xb 2).symm
    have hya_eq : ya = 2 * (ya / 2) + ya % 2 := (Int.mul_ediv_add_emod ya 2).symm
    have hyb_eq : yb = 2 * (yb / 2) + yb % 2 := (Int.mul_ediv_add_emod yb 2).symm
    rcases Int.emod_two_eq_zero_or_one ya with ha0 | ha1 <;>
      rcases Int.emod_two_eq_zero_or_one yb with hb0 | hb1
    · rw [hxa_eq, hxb_eq, hya_eq, hyb_eq, hxa, hxb, ha0, hb0]; ring_nf; omega
    · rw [hxa_eq, hxb_eq, hya_eq, hyb_eq, hxa, hxb, ha0, hb1]; ring_nf; omega
    · rw [hxa_eq, hxb_eq, hya_eq, hyb_eq, hxa, hxb, ha1, hb0]; ring_nf; omega
    · rw [hxa_eq, hxb_eq, hya_eq, hyb_eq, hxa, hxb, ha1, hb1]; ring_nf; omega
  split_ifs with h12 h1 h2 h2 <;> omega

/-- The cube-root-of-unity unit `ω = (-1 + J) / 2` in `QuatMax`, together with the `4` units
`{1, -1, i, -i}` of `𝒪̃`. -/
def omega : QuatMax := ⟨-1, 0, 1, 0, by decide, by decide⟩
def unitI : QuatMax := ⟨0, 2, 0, 0, by decide, by decide⟩

theorem omega_cubed : omega * omega * omega = 1 := by
  decide

theorem qnorm_omega : qnorm omega = 1 := by decide

/-- The `4` units `{1, -1, i, -i}` of `𝒪̃`. -/
def subUnitsList : List QuatMax := [1, -1, unitI, -unitI]

/-- Every unit `u ∈ QuatMax` (`qnorm u = 1`) with `IsSub u` is one of `{1, -1, unitI, -unitI}`. -/
theorem mem_subUnits_iff {u : QuatMax} :
    (qnorm u = 1 ∧ IsSub u) ↔ (u = 1 ∨ u = -1 ∨ u = unitI ∨ u = -unitI) := by
  constructor
  · rintro ⟨hn, hs⟩
    rw [← ofSub_toSub hs] at hn ⊢
    rcases v_eq : toSub u with ⟨x₁, x₂, y₁, y₂⟩
    rw [v_eq, qnorm_ofSub] at hn
    dsimp at hn
    have hy1 : y₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg y₁, sq_nonneg y₂]
    have hy2 : y₂ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg y₁, sq_nonneg y₂]
    rw [hy1, hy2] at hn
    have hx1_cases : x₁ = -1 ∨ x₁ = 0 ∨ x₁ = 1 := by
      have : -1 ≤ x₁ ∧ x₁ ≤ 1 := ⟨by nlinarith [sq_nonneg x₂], by nlinarith [sq_nonneg x₂]⟩
      omega
    rcases hx1_cases with rfl | rfl | rfl
    · have hx2 : x₂ = 0 := by nlinarith
      subst hx2; right; left; ext <;> simp [ofSub, hy1, hy2]
    · have hx2_sq : x₂ ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hx2_sq with rfl | rfl
      · right; right; left; ext <;> simp [ofSub, unitI, hy1, hy2]
      · right; right; right; ext <;> simp [ofSub, unitI, hy1, hy2]
    · have hx2 : x₂ = 0 := by nlinarith
      subst hx2; left; ext <;> simp [ofSub, hy1, hy2]
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Unique Right `⟨ω⟩`-Coset Representative in `𝒪̃` for Every Odd-Norm `z ∈ QuatMax`**:
For every `z ∈ QuatMax` with `qnorm z % 2 = 1`, **exactly one** of
`{z, z * omega, z * (omega * omega)}` satisfies `IsSub`. -/
theorem exists_unique_right_omega_isSub {z : QuatMax} (hodd : qnorm z % 2 = 1) :
    (IsSub z ∧ ¬ IsSub (z * omega) ∧ ¬ IsSub (z * (omega * omega))) ∨
    (¬ IsSub z ∧ IsSub (z * omega) ∧ ¬ IsSub (z * (omega * omega))) ∨
    (¬ IsSub z ∧ ¬ IsSub (z * omega) ∧ IsSub (z * (omega * omega))) := by
  have h4 := four_mul_qnorm z
  obtain ⟨k1, hk1⟩ : (2 : ℤ) ∣ (z.x1 - z.y1) := Int.dvd_of_emod_eq_zero (by have := z.par1; omega)
  obtain ⟨k2, hk2⟩ : (2 : ℤ) ∣ (z.x2 - z.y2) := Int.dvd_of_emod_eq_zero (by have := z.par2; omega)
  have hx1 : z.x1 = z.y1 + 2 * k1 := by linarith
  have hx2 : z.x2 = z.y2 + 2 * k2 := by linarith
  have hq : qnorm z = z.y1 ^ 2 + z.y1 * k1 + k1 ^ 2 + z.y2 ^ 2 + z.y2 * k2 + k2 ^ 2 := by
    have hn4 : norm4 z = 4 * (z.y1 ^ 2 + z.y1 * k1 + k1 ^ 2 + z.y2 ^ 2 + z.y2 * k2 + k2 ^ 2) := by
      unfold norm4; rw [hx1, hx2]; ring
    linarith
  have hw2 : omega * omega = ⟨-1, 0, -1, 0, by decide, by decide⟩ := by decide
  have hm1 := two_mul_coords z omega
  have hm2 := two_mul_coords z ⟨-1, 0, -1, 0, by decide, by decide⟩
  rw [hw2]
  have hz_sub : IsSub z ↔ (z.y1 % 2 = 0 ∧ z.y2 % 2 = 0) := by
    unfold IsSub; rw [hx1, hx2]; omega
  have hz1_sub : IsSub (z * omega) ↔ ((k1 - 2 * z.y1) % 2 = 0 ∧ (k2 - 2 * z.y2) % 2 = 0) := by
    have hc1 : (z * omega).x1 = -2 * z.y1 - k1 := by
      apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide); rw [hm1.1]; dsimp [rawM1, omega]; rw [hx1, hx2]; ring
    have hc2 : (z * omega).x2 = -2 * z.y2 - k2 := by
      apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide); rw [hm1.2.1]; dsimp [rawM2, omega]; rw [hx1, hx2]; ring
    have hc3 : (z * omega).y1 = k1 := by
      apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide); rw [hm1.2.2.1]; dsimp [rawN1, omega]; rw [hx1, hx2]; ring
    have hc4 : (z * omega).y2 = k2 := by
      apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide); rw [hm1.2.2.2]; dsimp [rawN2, omega]; rw [hx1, hx2]; ring
    unfold IsSub; rw [hc1, hc2, hc3, hc4]; omega
  have hz2_sub :
      IsSub (z * ⟨-1, 0, -1, 0, by decide, by decide⟩) ↔
        ((z.y1 + k1) % 2 = 0 ∧ (z.y2 + k2) % 2 = 0) := by
    have hc1 : (z * ⟨-1, 0, -1, 0, by decide, by decide⟩).x1 = z.y1 - k1 := by
      have := hm2.1; dsimp [rawM1] at this; rw [hx1, hx2] at this; omega
    have hc2 : (z * ⟨-1, 0, -1, 0, by decide, by decide⟩).x2 = z.y2 - k2 := by
      have := hm2.2.1; dsimp [rawM2] at this; rw [hx1, hx2] at this; omega
    have hc3 : (z * ⟨-1, 0, -1, 0, by decide, by decide⟩).y1 = -z.y1 - k1 := by
      have := hm2.2.2.1; dsimp [rawN1] at this; rw [hx1, hx2] at this; omega
    have hc4 : (z * ⟨-1, 0, -1, 0, by decide, by decide⟩).y2 = -z.y2 - k2 := by
      have := hm2.2.2.2; dsimp [rawN2] at this; rw [hx1, hx2] at this; omega
    unfold IsSub; rw [hc1, hc2, hc3, hc4]; omega
  rw [hz_sub, hz1_sub, hz2_sub]
  -- Check the 16 parities of `(z.y1, z.y2, k1, k2) mod 2`: `hq` & `hodd` restrict to the 6 odd-norm cases!
  have hy1_eq : z.y1 = 2 * (z.y1 / 2) + z.y1 % 2 := (Int.mul_ediv_add_emod z.y1 2).symm
  have hy2_eq : z.y2 = 2 * (z.y2 / 2) + z.y2 % 2 := (Int.mul_ediv_add_emod z.y2 2).symm
  have hk1_eq : k1 = 2 * (k1 / 2) + k1 % 2 := (Int.mul_ediv_add_emod k1 2).symm
  have hk2_eq : k2 = 2 * (k2 / 2) + k2 % 2 := (Int.mul_ediv_add_emod k2 2).symm
  rcases Int.emod_two_eq_zero_or_one z.y1 with hy10 | hy11 <;>
    rcases Int.emod_two_eq_zero_or_one z.y2 with hy20 | hy21 <;>
    rcases Int.emod_two_eq_zero_or_one k1 with hk10 | hk11 <;>
    rcases Int.emod_two_eq_zero_or_one k2 with hk20 | hk21
  all_goals
    rw [hq, hy1_eq, hy2_eq, hk1_eq, hk2_eq] at hodd
    try rw [hy10] at hodd
    try rw [hy11] at hodd
    try rw [hy20] at hodd
    try rw [hy21] at hodd
    try rw [hk10] at hodd
    try rw [hk11] at hodd
    try rw [hk20] at hodd
    try rw [hk21] at hodd
    ring_nf at hodd
    try omega

/-- Every unit `u ∈ QuatMax` (`qnorm u = 1`) factors as `u = (omega ^ j) * v` for some `j ∈ {0, 1, 2}`
and `v ∈ {1, -1, unitI, -unitI}`. -/
theorem unit_eq_omega_pow_mul_subUnit {u : QuatMax} (hu : qnorm u = 1) :
    ∃ j : Fin 3, IsSub ((omega ^ (j : ℕ)) * u) := by
  -- Apply `exists_unique_right_omega_isSub` to `u.conj`!
  have hodd : qnorm u.conj % 2 = 1 := by rw [qnorm_conj, hu]; rfl
  have hconj_omega : omega.conj = omega * omega := by decide
  have hconj_omega2 : (omega * omega).conj = omega := by decide
  have hisSub_conj : ∀ w : QuatMax, IsSub w.conj ↔ IsSub w := by
    intro w; dsimp [IsSub, conj]; omega
  rcases exists_unique_right_omega_isSub hodd with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
  · refine ⟨⟨0, by decide⟩, ?_⟩
    simpa [pow_zero, one_mul, hisSub_conj] using h0
  · refine ⟨⟨2, by decide⟩, ?_⟩
    have : (u.conj * omega).conj = (omega ^ 2) * u := by
      rw [conj_mul, conj_conj, hconj_omega, sq]
    rw [← hisSub_conj] at h1
    rwa [this] at h1
  · refine ⟨⟨1, by decide⟩, ?_⟩
    have : (u.conj * (omega * omega)).conj = (omega ^ 1) * u := by
      rw [conj_mul, conj_conj, hconj_omega2, pow_one]
    rw [← hisSub_conj] at h2
    rwa [this] at h2

end QuatMax

end NormEuclideanQuaternionOrder


/-! ## Section 4: Coprime Multiplicativity `x024An (m * n) = x024An m * x024An n` and Prime-Power Hecke Recurrence -/

section QuaternionHeckeMultiplicativity

namespace QuatMax

theorem intCast_comm (m : ℤ) (z : QuatMax) : z * (m : QuatMax) = (m : QuatMax) * z := by
  have hl := two_mul_coords z (m : QuatMax)
  have hr := two_mul_coords (m : QuatMax) z
  have hc := intCast_coords m
  refine ext_of_two_mul ?_ ?_ ?_ ?_
  · rw [hl.1, hr.1]; dsimp [rawM1]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
  · rw [hl.2.1, hr.2.1]; dsimp [rawM2]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
  · rw [hl.2.2.1, hr.2.2.1]; dsimp [rawN1]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
  · rw [hl.2.2.2, hr.2.2.2]; dsimp [rawN2]; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring

@[simp]
theorem conj_intCast (m : ℤ) : (m : QuatMax).conj = (m : QuatMax) := by
  have hc := intCast_coords m
  ext <;> simp [conj, hc]

@[simp]
theorem qnorm_intCast (m : ℤ) : qnorm (m : QuatMax) = m ^ 2 := by
  have h4 := four_mul_qnorm (m : QuatMax)
  have hc := intCast_coords m
  have hn : norm4 (m : QuatMax) = 4 * m ^ 2 := by
    unfold norm4; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ring
  omega

theorem isSub_conj {z : QuatMax} (hz : IsSub z) : IsSub z.conj := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  unfold IsSub conj; dsimp; omega

theorem isSub_of_odd_intCast_mul {m : ℤ} (hm : m % 2 = 1) {z : QuatMax}
    (h : IsSub ((m : QuatMax) * z)) : IsSub z := by
  rw [intCast_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold zsmul at h1 h2 h3 h4
  dsimp at h1 h2 h3 h4
  have hodd_cancel : ∀ x : ℤ, (m * x) % 2 = 0 → x % 2 = 0 := by
    intro x hx
    have hm_eq : m = 2 * (m / 2) + 1 := by
      have := Int.mul_ediv_add_emod m 2; omega
    have hx_eq : x = 2 * (x / 2) + x % 2 := (Int.mul_ediv_add_emod x 2).symm
    rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
    · exact hx0
    · rw [hm_eq, hx_eq, hx1] at hx; ring_nf at hx; omega
  exact ⟨hodd_cancel z.x1 h1, hodd_cancel z.x2 h2, hodd_cancel z.y1 h3, hodd_cancel z.y2 h4⟩

/-- From `z = g * s` with `IsSub z`, `IsSub g`, and `qnorm g` odd, `IsSub s` follows automatically. -/
theorem isSub_right_factor_of_odd_qnorm {z g s : QuatMax}
    (hz : IsSub z) (hg : IsSub g) (hodd : qnorm g % 2 = 1) (heq : z = g * s) :
    IsSub s := by
  have hm : ((qnorm g : QuatMax) * s) = g.conj * z := by
    rw [heq, ← mul_assoc, conj_mul_self]
  refine isSub_of_odd_intCast_mul hodd ?_
  rw [hm]
  exact isSub_mul (isSub_conj hg) hz

/-- Shifting a factorization `z = g * s` (`qnorm g` odd) by a unique power of `ω` puts the left
factor in `𝒪̃` without changing the norm or product. -/
theorem exists_sub_factorization_of_odd_qnorm {z g s : QuatMax}
    (hz : IsSub z) (hodd : qnorm g % 2 = 1) (heq : z = g * s) :
    ∃ g₀ s₀ : QuatMax, IsSub g₀ ∧ IsSub s₀ ∧ qnorm g₀ = qnorm g ∧
      qnorm s₀ = qnorm s ∧ z = g₀ * s₀ := by
  have hw_inv1 : omega * (omega * omega) = 1 := by
    rw [← mul_assoc]; exact omega_cubed
  have hw_inv2 : (omega * omega) * omega = 1 := omega_cubed
  rcases exists_unique_right_omega_isSub hodd with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
  · exact ⟨g, s, h0, isSub_right_factor_of_odd_qnorm hz h0 hodd heq, rfl, rfl, heq⟩
  · let g₀ := g * omega
    let s₀ := (omega * omega) * s
    have hprod : z = g₀ * s₀ := by
      dsimp [g₀, s₀]
      calc z = g * (1 * s) := by rw [one_mul, heq]
        _ = g * ((omega * (omega * omega)) * s) := by rw [hw_inv1]
        _ = (g * omega) * ((omega * omega) * s) := by simp only [mul_assoc]
    have hng : qnorm g₀ = qnorm g := by dsimp [g₀]; rw [qnorm_mul, qnorm_omega, mul_one]
    have hns : qnorm s₀ = qnorm s := by
      dsimp [s₀]; rw [qnorm_mul, qnorm_mul, qnorm_omega, mul_one, one_mul]
    exact ⟨g₀, s₀, h1, isSub_right_factor_of_odd_qnorm hz h1 (hng ▸ hodd) hprod, hng, hns, hprod⟩
  · let g₀ := g * (omega * omega)
    let s₀ := omega * s
    have hprod : z = g₀ * s₀ := by
      dsimp [g₀, s₀]
      calc z = g * (1 * s) := by rw [one_mul, heq]
        _ = g * (((omega * omega) * omega) * s) := by rw [hw_inv2]
        _ = (g * (omega * omega)) * (omega * s) := by simp only [mul_assoc]
    have hng : qnorm g₀ = qnorm g := by
      dsimp [g₀]; rw [qnorm_mul, qnorm_mul, qnorm_omega, mul_one, mul_one]
    have hns : qnorm s₀ = qnorm s := by dsimp [s₀]; rw [qnorm_mul, qnorm_omega, one_mul]
    exact ⟨g₀, s₀, h2, isSub_right_factor_of_odd_qnorm hz h2 (hng ▸ hodd) hprod, hng, hns, hprod⟩

/-- Distinctness of the `4` units `{1, -1, unitI, -unitI}` of `𝒪̃`. -/
def subUnitsFinset : Finset QuatMax := {1, -1, unitI, -unitI}

theorem card_subUnitsFinset : subUnitsFinset.card = 4 := by decide

theorem mem_subUnitsFinset_iff {u : QuatMax} :
    u ∈ subUnitsFinset ↔ (qnorm u = 1 ∧ IsSub u) := by
  simp only [subUnitsFinset, Finset.mem_insert, Finset.mem_singleton]
  exact mem_subUnits_iff.symm

end QuatMax

private theorem int_eq_of_dvd {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ∣ b) (h2 : b ∣ a) :
    a = b := by
  have hd1 : a.natAbs ∣ b.natAbs := Int.natAbs_dvd_natAbs.mpr h1
  have hd2 : b.natAbs ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr h2
  have heq : a.natAbs = b.natAbs := Nat.dvd_antisymm hd1 hd2
  omega

/-- **Exact `4`-to-`1` Coprime Factorization Fiber on `sol1133`**:
For odd coprime `m, n` and every `c ∈ sol1133 (m * n)`, the fiber
`{(a, b) ∈ sol1133 m ×ˢ sol1133 n | toSub (ofSub a * ofSub b) = c}` has cardinality `4`. -/
private theorem card_coprime_mul_fiber_eq_four {m n : ℕ}
    (hm_odd : m % 2 = 1) (hn_odd : n % 2 = 1) (hcop : Nat.Coprime m n)
    {c : ℤ × ℤ × ℤ × ℤ} (hc : c ∈ sol1133 (m * n)) :
    ((sol1133 m ×ˢ sol1133 n).filter
      (fun ab ↦ QuatMax.toSub (QuatMax.ofSub ab.1 * QuatMax.ofSub ab.2) = c)).card = 4 := by
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  let Q : QuatMax := QuatMax.ofSub c
  have hQ_sub : QuatMax.IsSub Q := QuatMax.isSub_ofSub c
  have hQ_norm : QuatMax.qnorm Q = (m : ℤ) * (n : ℤ) := by
    rw [mem_sol1133_iff] at hc
    dsimp [Q]; rw [QuatMax.qnorm_ofSub, hc]; push_cast; ring
  have hmQ_ne : ((m : ℤ) : QuatMax) ≠ 0 := by
    intro h0
    have := (QuatMax.intCast_coords (m : ℤ)).1
    rw [h0] at this; simp at this; omega
  obtain ⟨g, hg_ne, ⟨s, hQs⟩, ⟨t, hmt⟩, ⟨u, v, hguv⟩⟩ :=
    QuatMax.right_gcd_exists Q ((m : ℤ) : QuatMax) hmQ_ne
  -- Step 1: Prove `qnorm g = m`!
  have hg_pos : 0 < QuatMax.qnorm g := QuatMax.qnorm_pos_iff.mpr hg_ne
  have hg_dvd_m : QuatMax.qnorm g ∣ (m : ℤ) := by
    have hd1 : (QuatMax.qnorm g).toNat ∣ m ^ 2 := by
      have hsq : QuatMax.qnorm g * QuatMax.qnorm t = (m : ℤ) ^ 2 := by
        rw [← QuatMax.qnorm_mul, ← hmt, QuatMax.qnorm_intCast]
      have ht_nn : 0 ≤ QuatMax.qnorm t := QuatMax.qnorm_nonneg t
      refine ⟨(QuatMax.qnorm t).toNat, ?_⟩
      zify
      rw [Int.toNat_of_nonneg hg_pos.le, Int.toNat_of_nonneg ht_nn]
      exact hsq.symm
    have hd2 : (QuatMax.qnorm g).toNat ∣ m * n := by
      have hmn : QuatMax.qnorm g * QuatMax.qnorm s = (m : ℤ) * (n : ℤ) := by
        rw [← QuatMax.qnorm_mul, ← hQs, hQ_norm]
      have hs_nn : 0 ≤ QuatMax.qnorm s := QuatMax.qnorm_nonneg s
      refine ⟨(QuatMax.qnorm s).toNat, ?_⟩
      zify
      rw [Int.toNat_of_nonneg hg_pos.le, Int.toNat_of_nonneg hs_nn]
      exact hmn.symm
    have hcop_gn : Nat.Coprime (QuatMax.qnorm g).toNat n :=
      (hcop.pow_left 2).coprime_dvd_left hd1
    have hnat_dvd : (QuatMax.qnorm g).toNat ∣ m := hcop_gn.dvd_of_dvd_mul_right hd2
    have hz_dvd : ((QuatMax.qnorm g).toNat : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hnat_dvd
    rwa [Int.toNat_of_nonneg hg_pos.le] at hz_dvd
  have hm_dvd_g : (m : ℤ) ∣ QuatMax.qnorm g := by
    let W : QuatMax :=
      ((n : ℤ) * QuatMax.qnorm u : ℤ) + Q * u * v.conj + v * u.conj * Q.conj +
        ((m : ℤ) : QuatMax) * v * v.conj
    have hnorm_eq : ((QuatMax.qnorm g : ℤ) : QuatMax) = ((m : ℤ) : QuatMax) * W := by
      calc ((QuatMax.qnorm g : ℤ) : QuatMax)
          = g * g.conj := (QuatMax.mul_conj_self g).symm
        _ = (Q * u + ((m : ℤ) : QuatMax) * v) *
              (u.conj * Q.conj + v.conj * ((m : ℤ) : QuatMax)) := by
              rw [hguv, QuatMax.conj_add, QuatMax.conj_mul, QuatMax.conj_mul, QuatMax.conj_intCast]
        _ = Q * (u * u.conj) * Q.conj + Q * u * (v.conj * ((m : ℤ) : QuatMax)) +
              ((m : ℤ) : QuatMax) * v * (u.conj * Q.conj) +
              ((m : ℤ) : QuatMax) * v * (v.conj * ((m : ℤ) : QuatMax)) := by
              simp only [add_mul, mul_add, mul_assoc]; abel
        _ = ((m : ℤ) : QuatMax) * W := by
              have hterm1 :
                  Q * (u * u.conj) * Q.conj =
                    ((m : ℤ) : QuatMax) * (((n : ℤ) * QuatMax.qnorm u : ℤ) : QuatMax) := by
                rw [QuatMax.mul_conj_self u, QuatMax.intCast_comm (QuatMax.qnorm u) Q,
                  mul_assoc, QuatMax.mul_conj_self Q, hQ_norm,
                  QuatMax.intCast_comm ((m : ℤ) * (n : ℤ)), ← Int.cast_mul,
                  show ((m : ℤ) * (n : ℤ)) * QuatMax.qnorm u =
                    (m : ℤ) * ((n : ℤ) * QuatMax.qnorm u) by ring,
                  Int.cast_mul]
              have hterm2 :
                  Q * u * (v.conj * ((m : ℤ) : QuatMax)) =
                    ((m : ℤ) : QuatMax) * (Q * u * v.conj) := by
                rw [QuatMax.intCast_comm (m : ℤ) v.conj, ← mul_assoc (Q * u),
                  QuatMax.intCast_comm (m : ℤ) (Q * u), mul_assoc]
              have hterm4 :
                  ((m : ℤ) : QuatMax) * v * (v.conj * ((m : ℤ) : QuatMax)) =
                    ((m : ℤ) : QuatMax) * (((m : ℤ) : QuatMax) * v * v.conj) := by
                rw [QuatMax.intCast_comm (m : ℤ) v.conj, ← mul_assoc (((m : ℤ) : QuatMax) * v),
                  QuatMax.intCast_comm (m : ℤ) (((m : ℤ) : QuatMax) * v)]
                simp only [mul_assoc]
              rw [hterm1, hterm2, hterm4]
              dsimp [W]
              simp only [mul_add, mul_assoc]
    have hx1 := congrArg QuatMax.x1 hnorm_eq
    rw [(QuatMax.intCast_coords _).1, QuatMax.intCast_mul] at hx1
    change 2 * QuatMax.qnorm g = (m : ℤ) * W.x1 at hx1
    have h2m_dvd : (m : ℤ) ∣ 2 * QuatMax.qnorm g := ⟨W.x1, hx1⟩
    have hm_cop2 : IsCoprime (m : ℤ) 2 := by
      have hm_eq : (m : ℤ) = 2 * ((m : ℤ) / 2) + 1 := by
        have := Int.mul_ediv_add_emod (m : ℤ) 2; omega
      exact ⟨1, -((m : ℤ) / 2), by linear_combination hm_eq⟩
    exact hm_cop2.dvd_of_dvd_mul_left h2m_dvd
  have hgnorm_eq : QuatMax.qnorm g = (m : ℤ) :=
    int_eq_of_dvd hg_pos.le (Nat.cast_nonneg m) hg_dvd_m hm_dvd_g
  have hsnorm_eq : QuatMax.qnorm s = (n : ℤ) := by
    have hmn : QuatMax.qnorm g * QuatMax.qnorm s = (m : ℤ) * (n : ℤ) := by
      rw [← QuatMax.qnorm_mul, ← hQs, hQ_norm]
    rw [hgnorm_eq] at hmn
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne') hmn
  -- Shift `(g, s)` into `𝒪̃` via `exists_sub_factorization_of_odd_qnorm`:
  have hg_odd : QuatMax.qnorm g % 2 = 1 := by rw [hgnorm_eq]; omega
  obtain ⟨g₀, s₀, hg₀_sub, hs₀_sub, hg₀_norm, hs₀_norm, hQs₀⟩ :=
    QuatMax.exists_sub_factorization_of_odd_qnorm hQ_sub hg_odd hQs
  rw [hgnorm_eq] at hg₀_norm
  rw [hsnorm_eq] at hs₀_norm
  have hg₀_ne : g₀ ≠ 0 := QuatMax.qnorm_pos_iff.mp (by rw [hg₀_norm]; positivity)
  -- Biject `QuatMax.subUnitsFinset` (`card = 4`) onto the fiber!
  rw [← QuatMax.card_subUnitsFinset]
  symm
  refine Finset.card_bij
    (fun w _ ↦ (QuatMax.toSub (g₀ * w), QuatMax.toSub (w.conj * s₀))) ?_ ?_ ?_
  · intro w hw
    rw [QuatMax.mem_subUnitsFinset_iff] at hw
    have hgw_sub : QuatMax.IsSub (g₀ * w) := QuatMax.isSub_mul hg₀_sub hw.2
    have hws_sub : QuatMax.IsSub (w.conj * s₀) :=
      QuatMax.isSub_mul (QuatMax.isSub_conj hw.2) hs₀_sub
    simp only [Finset.mem_filter, Finset.mem_product, mem_sol1133_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← QuatMax.qnorm_ofSub, QuatMax.ofSub_toSub hgw_sub, QuatMax.qnorm_mul,
        hg₀_norm, hw.1, mul_one]
    · rw [← QuatMax.qnorm_ofSub, QuatMax.ofSub_toSub hws_sub, QuatMax.qnorm_mul,
        QuatMax.qnorm_conj, hw.1, hs₀_norm, one_mul]
    · rw [QuatMax.ofSub_toSub hgw_sub, QuatMax.ofSub_toSub hws_sub]
      have hprod : (g₀ * w) * (w.conj * s₀) = Q := by
        calc (g₀ * w) * (w.conj * s₀) = g₀ * ((w * w.conj) * s₀) := by simp only [mul_assoc]
          _ = g₀ * (((1 : ℤ) : QuatMax) * s₀) := by rw [QuatMax.mul_conj_self, hw.1]
          _ = g₀ * s₀ := by simp
          _ = Q := hQs₀.symm
      rw [hprod]
      exact QuatMax.toSub_ofSub c
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [QuatMax.mem_subUnitsFinset_iff] at hw₁ hw₂
    simp only [Prod.mk.injEq] at heq
    have h1 := congrArg QuatMax.ofSub heq.1
    rw [QuatMax.ofSub_toSub (QuatMax.isSub_mul hg₀_sub hw₁.2),
      QuatMax.ofSub_toSub (QuatMax.isSub_mul hg₀_sub hw₂.2)] at h1
    have hdiff : g₀ * (w₁ - w₂) = 0 := by rw [mul_sub, h1, sub_self]
    exact sub_eq_zero.mp (QuatMax.eq_zero_of_mul_left_eq_zero hg₀_ne hdiff)
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product, mem_sol1133_iff] at hab
    rcases hab with ⟨⟨ha_mem, hb_mem⟩, hab_eq⟩
    let A := QuatMax.ofSub ab.1
    let B := QuatMax.ofSub ab.2
    have hAB_sub : QuatMax.IsSub (A * B) :=
      QuatMax.isSub_mul (QuatMax.isSub_ofSub _) (QuatMax.isSub_ofSub _)
    have hAB_eq : A * B = Q := by
      calc A * B = QuatMax.ofSub (QuatMax.toSub (A * B)) := (QuatMax.ofSub_toSub hAB_sub).symm
        _ = Q := by rw [hab_eq]
    have hA_norm : QuatMax.qnorm A = (m : ℤ) := by
      dsimp [A]; rw [QuatMax.qnorm_ofSub]; exact ha_mem
    have hB_norm : QuatMax.qnorm B = (n : ℤ) := by
      dsimp [B]; rw [QuatMax.qnorm_ofSub]; exact hb_mem
    -- Bézout `m * gcdA + n * gcdB = 1` shows `g₀` divides `A` on the left!
    have hbez : (1 : ℤ) = (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n := by
      have hg := Nat.gcd_eq_gcd_ab m n
      rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
    let w : QuatMax :=
      g₀.conj * A * (m.gcdA n : QuatMax) + s₀ * B.conj * (m.gcdB n : QuatMax)
    have hA_gw : A = g₀ * w := by
      calc A = A * ((1 : ℤ) : QuatMax) := by simp
        _ = A * (((m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n : ℤ) : QuatMax) := by rw [← hbez]
        _ = A * ((m : ℤ) : QuatMax) * (m.gcdA n : QuatMax) +
              A * ((n : ℤ) : QuatMax) * (m.gcdB n : QuatMax) := by
              push_cast; simp only [mul_add, mul_assoc]
        _ = g₀ * (g₀.conj * A * (m.gcdA n : QuatMax)) +
              (A * B) * B.conj * (m.gcdB n : QuatMax) := by
              have hm_g₀ : ((m : ℤ) : QuatMax) = g₀ * g₀.conj := by
                rw [QuatMax.mul_conj_self, hg₀_norm]
              have hn_B : ((n : ℤ) : QuatMax) = B * B.conj := by
                rw [QuatMax.mul_conj_self, hB_norm]
              rw [QuatMax.intCast_comm (m : ℤ) A, hm_g₀, hn_B]
              simp only [mul_assoc]
        _ = g₀ * w := by
              rw [hAB_eq, hQs₀]
              dsimp [w]
              simp only [mul_add, mul_assoc]
    have hw_norm : QuatMax.qnorm w = 1 := by
      have hn : QuatMax.qnorm A = QuatMax.qnorm g₀ * QuatMax.qnorm w := by
        rw [hA_gw, QuatMax.qnorm_mul]
      rw [hA_norm, hg₀_norm] at hn
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne')
        (hn.symm.trans (mul_one (m : ℤ)).symm))
    have hw_sub : QuatMax.IsSub w :=
      QuatMax.isSub_right_factor_of_odd_qnorm (QuatMax.isSub_ofSub ab.1) hg₀_sub
        (by rw [hg₀_norm]; omega) hA_gw
    have hB_ws : B = w.conj * s₀ := by
      have h1 : g₀ * (w * B) = g₀ * s₀ := by
        rw [← mul_assoc, ← hA_gw, hAB_eq, hQs₀]
      have hwB : w * B = s₀ :=
        sub_eq_zero.mp (QuatMax.eq_zero_of_mul_left_eq_zero hg₀_ne (by rw [mul_sub, h1, sub_self]))
      calc B = ((1 : ℤ) : QuatMax) * B := by simp
        _ = (w.conj * w) * B := by rw [QuatMax.conj_mul_self, hw_norm]
        _ = w.conj * s₀ := by rw [mul_assoc, hwB]
    refine ⟨w, QuatMax.mem_subUnitsFinset_iff.mpr ⟨hw_norm, hw_sub⟩, ?_⟩
    rw [← hA_gw, ← hB_ws]
    dsimp [A, B]
    rw [QuatMax.toSub_ofSub, QuatMax.toSub_ofSub]

/-- **Coprime Multiplicativity of `x024An`**:
For all `m, n : ℕ` with `Nat.Coprime m n`, `x024An (m * n) = x024An m * x024An n`. -/
theorem x024An_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    x024An (m * n) = x024An m * x024An n := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hn0 : n = 0
  · subst hn0; simp
  rcases Nat.even_or_odd' m with ⟨km, rfl | rfl⟩
  · rw [show 2 * km * n = 2 * (km * n) by ring, x024An_two_mul, x024An_two_mul, zero_mul]
  rcases Nat.even_or_odd' n with ⟨kn, rfl | rfl⟩
  · rw [show (2 * km + 1) * (2 * kn) = 2 * ((2 * km + 1) * kn) by ring,
      x024An_two_mul, x024An_two_mul, mul_zero]
  set m' := 2 * km + 1
  set n' := 2 * kn + 1
  have hm_odd : m' % 2 = 1 := by omega
  have hn_odd : n' % 2 = 1 := by omega
  have hmn_odd : (m' * n') % 2 = 1 := by
    change ((2 * km + 1) * (2 * kn + 1)) % 2 = 1
    have : (2 * km + 1) * (2 * kn + 1) = 2 * (2 * km * kn + km + kn) + 1 := by ring
    omega
  have hsum_m := (r1133_eq_add_and_four_mul_x024An_eq_sum_quatEps hm_odd).2
  have hsum_n := (r1133_eq_add_and_four_mul_x024An_eq_sum_quatEps hn_odd).2
  have hsum_mn := (r1133_eq_add_and_four_mul_x024An_eq_sum_quatEps hmn_odd).2
  let f : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ) :=
    fun ab ↦ QuatMax.toSub (QuatMax.ofSub ab.1 * QuatMax.ofSub ab.2)
  have hf_maps : ∀ ab ∈ sol1133 m' ×ˢ sol1133 n', f ab ∈ sol1133 (m' * n') := by
    intro ab hab
    rw [Finset.mem_product, mem_sol1133_iff, mem_sol1133_iff] at hab
    rw [mem_sol1133_iff, ← QuatMax.qnorm_ofSub]
    dsimp [f]
    rw [QuatMax.ofSub_toSub (QuatMax.isSub_mul (QuatMax.isSub_ofSub _) (QuatMax.isSub_ofSub _)),
      QuatMax.qnorm_mul, QuatMax.qnorm_ofSub, QuatMax.qnorm_ofSub, hab.1, hab.2]
  have h16 : (4 * x024An m') * (4 * x024An n') = 4 * (4 * x024An (m' * n')) := by
    rw [hsum_m, hsum_n, hsum_mn, Finset.sum_mul_sum, ← Finset.sum_product']
    have hcongr :
        ∑ ab ∈ sol1133 m' ×ˢ sol1133 n', quatEps ab.1 * quatEps ab.2 =
          ∑ ab ∈ sol1133 m' ×ˢ sol1133 n', quatEps (f ab) := by
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [Finset.mem_product, mem_sol1133_iff, mem_sol1133_iff] at hab
      exact (QuatMax.quatEps_toSub_mul
        (by rw [hab.1]; omega) (by rw [hab.2]; omega)).symm
    rw [hcongr, ← Finset.sum_fiberwise_of_maps_to hf_maps]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hfib_sum :
        ∑ ab ∈ (sol1133 m' ×ˢ sol1133 n').filter (fun x ↦ f x = c), quatEps (f ab) =
          (((sol1133 m' ×ˢ sol1133 n').filter (fun x ↦ f x = c)).card : ℤ) * quatEps c := by
      calc ∑ ab ∈ (sol1133 m' ×ˢ sol1133 n').filter (fun x ↦ f x = c), quatEps (f ab)
          = ∑ _ab ∈ (sol1133 m' ×ˢ sol1133 n').filter (fun x ↦ f x = c), quatEps c :=
              Finset.sum_congr rfl fun ab hab ↦ by
                rw [Finset.mem_filter] at hab; rw [hab.2]
        _ = _ := by simp
    rw [hfib_sum, card_coprime_mul_fiber_eq_four hm_odd hn_odd hcop hc]
    push_cast; rfl
  linarith

/-- For every prime `p` (`p ≠ 2`), there exist `u₀, v₀ : ZMod p` with `u₀ ^ 2 + v₀ ^ 2 = -3`. -/
private theorem exists_sq_add_sq_eq_neg_three (p : ℕ) [hp : Fact p.Prime] :
    ∃ u₀ v₀ : ZMod p, u₀ ^ 2 + v₀ ^ 2 = -3 := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨1, 0, ?_⟩; decide +revert
  · let S₁ : Finset (ZMod p) := Finset.univ.image (fun u : ZMod p ↦ u ^ 2)
    let S₂ : Finset (ZMod p) := Finset.univ.image (fun v : ZMod p ↦ -3 - v ^ 2)
    have h0_mem : (0 : ZMod p) ∈ S₁ :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by ring⟩
    have hcard_S₁ : p + 1 ≤ 2 * S₁.card := by
      let U : Finset (ZMod p) := Finset.univ.erase 0
      have hU_card : U.card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
      have hmaps : ∀ u ∈ U, u ^ 2 ∈ S₁.erase 0 := by
        intro u hu
        rw [Finset.mem_erase] at hu ⊢
        exact ⟨pow_ne_zero 2 hu.1, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      have hfib_le : ∀ y ∈ S₁.erase 0, (U.filter (fun u ↦ u ^ 2 = y)).card ≤ 2 := by
        intro y _
        by_cases hemp : (U.filter (fun u ↦ u ^ 2 = y)) = ∅
        · rw [hemp]; simp
        · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          rw [Finset.mem_filter] at hu₀
          have hsub : U.filter (fun u ↦ u ^ 2 = y) ⊆ ({u₀, -u₀} : Finset (ZMod p)) := by
            intro u hu
            rw [Finset.mem_filter] at hu
            have hsq : u ^ 2 - u₀ ^ 2 = 0 := by rw [hu.2, hu₀.2, sub_self]
            have hfac : (u - u₀) * (u + u₀) = 0 := by linear_combination hsq
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases mul_eq_zero.mp hfac with h1 | h2
            · left; exact sub_eq_zero.mp h1
            · right; exact eq_neg_of_add_eq_zero_left h2
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le u₀ {-u₀})
      have hsum_le : U.card ≤ 2 * (S₁.erase 0).card := by
        have hfib_eq :
            ∑ y ∈ S₁.erase 0, (U.filter (fun u ↦ u ^ 2 = y)).card = U.card := by
          rw [Finset.sum_card_fiberwise_eq_card_filter]
          congr 1
          ext u
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact fun hu ↦ hmaps u hu
        rw [← hfib_eq]
        calc ∑ y ∈ S₁.erase 0, (U.filter (fun u ↦ u ^ 2 = y)).card
            ≤ ∑ _y ∈ S₁.erase 0, 2 := Finset.sum_le_sum hfib_le
          _ = 2 * (S₁.erase 0).card := by simp [mul_comm]
      have herase_card : (S₁.erase 0).card = S₁.card - 1 :=
        Finset.card_erase_of_mem h0_mem
      have hp_pos : 1 ≤ p := hp.1.pos
      have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
      omega
    have hcard_S₂ : S₂.card = S₁.card := by
      have hS₂_eq : S₂ = S₁.image (fun w : ZMod p ↦ -3 - w) := by
        dsimp [S₁, S₂]; rw [Finset.image_image]; rfl
      rw [hS₂_eq]
      exact Finset.card_image_of_injective S₁ fun a b h ↦ by linear_combination -h
    have hunion_le : (S₁ ∪ S₂).card ≤ p := by
      calc (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (ZMod p)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = p := by rw [Finset.card_univ, ZMod.card]
    have hinter_pos : 0 < (S₁ ∩ S₂).card := by
      have hadd := Finset.card_union_add_card_inter S₁ S₂
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
    rw [Finset.mem_inter] at hw
    obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp hw.1
    obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hw.2
    refine ⟨u₀, v₀, ?_⟩
    linear_combination hu₀ - hv₀

/-- Explicit `2 × 2` matrix algebra multiplication over `ZMod p` on `4`-tuples
`(m11, m12, m21, m22)`. -/
private def mat2Mul {p : ℕ} (A B : ZMod p × ZMod p × ZMod p × ZMod p) :
    ZMod p × ZMod p × ZMod p × ZMod p :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def mat2Det {p : ℕ} (A : ZMod p × ZMod p × ZMod p × ZMod p) : ZMod p :=
  A.1 * A.2.2.2 - A.2.1 * A.2.2.1

/-- Left row-annihilator predicate `(c_L, d_L) * A = (0, 0)` for `L : Option (ZMod p)`, where
`some d` represents `(1, d)` and `none` represents `(0, 1)`. -/
private def killsLine {p : ℕ} (L : Option (ZMod p))
    (A : ZMod p × ZMod p × ZMod p × ZMod p) : Prop :=
  match L with
  | some d => A.1 + d * A.2.2.1 = 0 ∧ A.2.1 + d * A.2.2.2 = 0
  | none => A.2.2.1 = 0 ∧ A.2.2.2 = 0

private theorem killsLine_mat2Mul {p : ℕ} {L : Option (ZMod p)}
    {A : ZMod p × ZMod p × ZMod p × ZMod p} (B : ZMod p × ZMod p × ZMod p × ZMod p)
    (h : killsLine L A) : killsLine L (mat2Mul A B) := by
  cases L with
  | some d =>
    dsimp [killsLine, mat2Mul] at h ⊢
    exact ⟨by linear_combination B.1 * h.1 + B.2.2.1 * h.2,
      by linear_combination B.2.1 * h.1 + B.2.2.2 * h.2⟩
  | none =>
    dsimp [killsLine, mat2Mul] at h ⊢
    rw [h.1, h.2]; simp

private theorem mat2Det_eq_zero_of_killsLine {p : ℕ} {L : Option (ZMod p)}
    {A : ZMod p × ZMod p × ZMod p × ZMod p} (h : killsLine L A) :
    mat2Det A = 0 := by
  cases L with
  | some d =>
    dsimp [killsLine, mat2Det] at h ⊢
    linear_combination A.2.2.2 * h.1 - A.2.2.1 * h.2
  | none =>
    dsimp [killsLine, mat2Det] at h ⊢
    rw [h.1, h.2]; ring

/-- Unique left-kernel projective line of a nonzero singular `2 × 2` matrix over `ZMod p`. -/
private def lineOfMat2 {p : ℕ} (A : ZMod p × ZMod p × ZMod p × ZMod p) : Option (ZMod p) :=
  if A.2.2.1 ≠ 0 then some (-A.1 * A.2.2.1⁻¹)
  else if A.2.2.2 ≠ 0 then some (-A.2.1 * A.2.2.2⁻¹)
  else none

private theorem killsLine_iff_eq_lineOfMat2 {p : ℕ} [Fact p.Prime]
    {A : ZMod p × ZMod p × ZMod p × ZMod p}
    (hne : A ≠ (0, 0, 0, 0)) (hdet : mat2Det A = 0) (L : Option (ZMod p)) :
    killsLine L A ↔ L = lineOfMat2 A := by
  rcases A with ⟨a, b, c, d⟩
  dsimp [mat2Det] at hdet
  unfold lineOfMat2
  dsimp
  by_cases hc : c ≠ 0
  · simp only [hc, not_false_eq_true, ↓reduceIte]
    cases L with
    | some t =>
      dsimp [killsLine]
      constructor
      · rintro ⟨h1, _⟩
        congr 1
        apply mul_right_cancel₀ hc
        rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
        linear_combination h1
      · intro h
        injection h with ht
        subst ht
        refine ⟨?_, ?_⟩
        · rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]; ring
        · apply mul_right_cancel₀ hc
          calc (b + -a * c⁻¹ * d) * c = b * c - a * d * (c⁻¹ * c) := by ring
            _ = b * c - a * d := by rw [inv_mul_cancel₀ hc, mul_one]
            _ = 0 * c := by linear_combination -hdet
    | none =>
      dsimp [killsLine]
      simp [hc]
  · push Not at hc
    subst hc
    simp only [not_true_eq_false, ↓reduceIte]
    by_cases hd : d ≠ 0
    · simp only [hd, not_false_eq_true, ↓reduceIte]
      have ha0 : a = 0 := by
        have : a * d = 0 := by linear_combination hdet
        exact (mul_eq_zero.mp this).resolve_right hd
      subst ha0
      cases L with
      | some t =>
        dsimp [killsLine]
        constructor
        · rintro ⟨_, h2⟩
          congr 1
          apply mul_right_cancel₀ hd
          rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
          linear_combination h2
        · intro h
          injection h with ht
          subst ht
          refine ⟨by ring, ?_⟩
          rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]; ring
      | none =>
        dsimp [killsLine]
        simp [hd]
    · push Not at hd
      subst hd
      simp only [not_true_eq_false, ↓reduceIte]
      cases L with
      | some t =>
        dsimp [killsLine]
        simp only [mul_zero, add_zero, Option.some_ne_none, iff_false]
        rintro ⟨rfl, rfl⟩
        exact hne rfl
      | none =>
        dsimp [killsLine]; simp

/-- Reduction homomorphism `QuatMax → M₂(ZMod p)` attached to `u₀² + v₀² = -3` (`p ≥ 5` prime). -/
private def quatToMat2 {p : ℕ} (u₀ v₀ : ZMod p) (z : QuatMax) :
    ZMod p × ZMod p × ZMod p × ZMod p :=
  let i2 : ZMod p := (2 : ZMod p)⁻¹
  let x₁ : ZMod p := i2 * (z.x1 : ZMod p)
  let x₂ : ZMod p := i2 * (z.x2 : ZMod p)
  let y₁ : ZMod p := i2 * (z.y1 : ZMod p)
  let y₂ : ZMod p := i2 * (z.y2 : ZMod p)
  (x₁ + u₀ * y₁ - v₀ * y₂,
   -x₂ + v₀ * y₁ + u₀ * y₂,
   x₂ + v₀ * y₁ + u₀ * y₂,
   x₁ - u₀ * y₁ + v₀ * y₂)

private theorem quatToMat2_properties {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {u₀ v₀ : ZMod p} (huv : u₀ ^ 2 + v₀ ^ 2 = -3) :
    (∀ z w : QuatMax, quatToMat2 u₀ v₀ (z + w) =
      ((quatToMat2 u₀ v₀ z).1 + (quatToMat2 u₀ v₀ w).1,
       (quatToMat2 u₀ v₀ z).2.1 + (quatToMat2 u₀ v₀ w).2.1,
       (quatToMat2 u₀ v₀ z).2.2.1 + (quatToMat2 u₀ v₀ w).2.2.1,
       (quatToMat2 u₀ v₀ z).2.2.2 + (quatToMat2 u₀ v₀ w).2.2.2)) ∧
    (∀ z w : QuatMax, quatToMat2 u₀ v₀ (z * w) =
      mat2Mul (quatToMat2 u₀ v₀ z) (quatToMat2 u₀ v₀ w)) ∧
    (∀ z : QuatMax, mat2Det (quatToMat2 u₀ v₀ z) = (z.qnorm : ZMod p)) ∧
    (quatToMat2 u₀ v₀ (p : QuatMax) = (0, 0, 0, 0)) ∧
    (∀ v : ℤ × ℤ × ℤ × ℤ, quatToMat2 u₀ v₀ (QuatMax.ofSub v) = (0, 0, 0, 0) ↔
      ((p : ℤ) ∣ v.1 ∧ (p : ℤ) ∣ v.2.1 ∧ (p : ℤ) ∣ v.2.2.1 ∧ (p : ℤ) ∣ v.2.2.2)) ∧
    (∀ A : ZMod p × ZMod p × ZMod p × ZMod p,
      ∃ v : ℤ × ℤ × ℤ × ℤ, quatToMat2 u₀ v₀ (QuatMax.ofSub v) = A) := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p hd).resolve_left hp.1.ne_one)
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p hd).resolve_left hp.1.ne_one)
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
  have hi2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z w
    dsimp [quatToMat2]
    push_cast
    ext <;> dsimp <;> ring
  · intro z w
    set i2 : ZMod p := (2 : ZMod p)⁻¹
    have hm := QuatMax.two_mul_coords z w
    have hc1 : (2 : ZMod p) * ((z * w).x1 : ZMod p) = (QuatMax.rawM1 z w : ZMod p) := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) hm.1
    have hc2 : (2 : ZMod p) * ((z * w).x2 : ZMod p) = (QuatMax.rawM2 z w : ZMod p) := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) hm.2.1
    have hc3 : (2 : ZMod p) * ((z * w).y1 : ZMod p) = (QuatMax.rawN1 z w : ZMod p) := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) hm.2.2.1
    have hc4 : (2 : ZMod p) * ((z * w).y2 : ZMod p) = (QuatMax.rawN2 z w : ZMod p) := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) hm.2.2.2
    have hx1 : i2 * ((z * w).x1 : ZMod p) =
        (i2 * (z.x1 : ZMod p)) * (i2 * (w.x1 : ZMod p)) -
          (i2 * (z.x2 : ZMod p)) * (i2 * (w.x2 : ZMod p)) -
          3 * (i2 * (z.y1 : ZMod p)) * (i2 * (w.y1 : ZMod p)) -
          3 * (i2 * (z.y2 : ZMod p)) * (i2 * (w.y2 : ZMod p)) := by
      apply mul_left_cancel₀ h4_ne
      calc (4 : ZMod p) * (i2 * ((z * w).x1 : ZMod p))
          = ((2 : ZMod p) * i2) * ((2 : ZMod p) * ((z * w).x1 : ZMod p)) := by ring
        _ = (QuatMax.rawM1 z w : ZMod p) := by rw [hi2, one_mul, hc1]
        _ = (1 * 1) * (QuatMax.rawM1 z w : ZMod p) := by ring
        _ = ((2 : ZMod p) * i2) * ((2 : ZMod p) * i2) * (QuatMax.rawM1 z w : ZMod p) := by
              rw [hi2]
        _ = _ := by dsimp [QuatMax.rawM1]; push_cast; ring
    have hx2 : i2 * ((z * w).x2 : ZMod p) =
        (i2 * (z.x1 : ZMod p)) * (i2 * (w.x2 : ZMod p)) +
          (i2 * (z.x2 : ZMod p)) * (i2 * (w.x1 : ZMod p)) +
          3 * (i2 * (z.y1 : ZMod p)) * (i2 * (w.y2 : ZMod p)) -
          3 * (i2 * (z.y2 : ZMod p)) * (i2 * (w.y1 : ZMod p)) := by
      apply mul_left_cancel₀ h4_ne
      calc (4 : ZMod p) * (i2 * ((z * w).x2 : ZMod p))
          = ((2 : ZMod p) * i2) * ((2 : ZMod p) * ((z * w).x2 : ZMod p)) := by ring
        _ = (QuatMax.rawM2 z w : ZMod p) := by rw [hi2, one_mul, hc2]
        _ = (1 * 1) * (QuatMax.rawM2 z w : ZMod p) := by ring
        _ = ((2 : ZMod p) * i2) * ((2 : ZMod p) * i2) * (QuatMax.rawM2 z w : ZMod p) := by
              rw [hi2]
        _ = _ := by dsimp [QuatMax.rawM2]; push_cast; ring
    have hy1 : i2 * ((z * w).y1 : ZMod p) =
        (i2 * (z.x1 : ZMod p)) * (i2 * (w.y1 : ZMod p)) -
          (i2 * (z.x2 : ZMod p)) * (i2 * (w.y2 : ZMod p)) +
          (i2 * (z.y1 : ZMod p)) * (i2 * (w.x1 : ZMod p)) +
          (i2 * (z.y2 : ZMod p)) * (i2 * (w.x2 : ZMod p)) := by
      apply mul_left_cancel₀ h4_ne
      calc (4 : ZMod p) * (i2 * ((z * w).y1 : ZMod p))
          = ((2 : ZMod p) * i2) * ((2 : ZMod p) * ((z * w).y1 : ZMod p)) := by ring
        _ = (QuatMax.rawN1 z w : ZMod p) := by rw [hi2, one_mul, hc3]
        _ = (1 * 1) * (QuatMax.rawN1 z w : ZMod p) := by ring
        _ = ((2 : ZMod p) * i2) * ((2 : ZMod p) * i2) * (QuatMax.rawN1 z w : ZMod p) := by
              rw [hi2]
        _ = _ := by dsimp [QuatMax.rawN1]; push_cast; ring
    have hy2 : i2 * ((z * w).y2 : ZMod p) =
        (i2 * (z.x1 : ZMod p)) * (i2 * (w.y2 : ZMod p)) +
          (i2 * (z.x2 : ZMod p)) * (i2 * (w.y1 : ZMod p)) -
          (i2 * (z.y1 : ZMod p)) * (i2 * (w.x2 : ZMod p)) +
          (i2 * (z.y2 : ZMod p)) * (i2 * (w.x1 : ZMod p)) := by
      apply mul_left_cancel₀ h4_ne
      calc (4 : ZMod p) * (i2 * ((z * w).y2 : ZMod p))
          = ((2 : ZMod p) * i2) * ((2 : ZMod p) * ((z * w).y2 : ZMod p)) := by ring
        _ = (QuatMax.rawN2 z w : ZMod p) := by rw [hi2, one_mul, hc4]
        _ = (1 * 1) * (QuatMax.rawN2 z w : ZMod p) := by ring
        _ = ((2 : ZMod p) * i2) * ((2 : ZMod p) * i2) * (QuatMax.rawN2 z w : ZMod p) := by
              rw [hi2]
        _ = _ := by dsimp [QuatMax.rawN2]; push_cast; ring
    dsimp [quatToMat2, mat2Mul]
    change (i2 * ((z * w).x1 : ZMod p) + u₀ * (i2 * ((z * w).y1 : ZMod p)) -
        v₀ * (i2 * ((z * w).y2 : ZMod p)),
      -(i2 * ((z * w).x2 : ZMod p)) + v₀ * (i2 * ((z * w).y1 : ZMod p)) +
        u₀ * (i2 * ((z * w).y2 : ZMod p)),
      i2 * ((z * w).x2 : ZMod p) + v₀ * (i2 * ((z * w).y1 : ZMod p)) +
        u₀ * (i2 * ((z * w).y2 : ZMod p)),
      i2 * ((z * w).x1 : ZMod p) - u₀ * (i2 * ((z * w).y1 : ZMod p)) +
        v₀ * (i2 * ((z * w).y2 : ZMod p))) = _
    rw [hx1, hx2, hy1, hy2]
    simp only [Prod.mk.injEq]
    exact ⟨
      by linear_combination -((i2 * (z.y1 : ZMod p)) * (i2 * (w.y1 : ZMod p)) +
          (i2 * (z.y2 : ZMod p)) * (i2 * (w.y2 : ZMod p))) * huv,
      by linear_combination -((i2 * (z.y1 : ZMod p)) * (i2 * (w.y2 : ZMod p)) -
          (i2 * (z.y2 : ZMod p)) * (i2 * (w.y1 : ZMod p))) * huv,
      by linear_combination -((i2 * (z.y2 : ZMod p)) * (i2 * (w.y1 : ZMod p)) -
          (i2 * (z.y1 : ZMod p)) * (i2 * (w.y2 : ZMod p))) * huv,
      by linear_combination -((i2 * (z.y1 : ZMod p)) * (i2 * (w.y1 : ZMod p)) +
          (i2 * (z.y2 : ZMod p)) * (i2 * (w.y2 : ZMod p))) * huv⟩
  · intro z
    set i2 : ZMod p := (2 : ZMod p)⁻¹
    have hqn : (4 : ZMod p) * (z.qnorm : ZMod p) =
        (z.x1 : ZMod p) ^ 2 + (z.x2 : ZMod p) ^ 2 +
          3 * (z.y1 : ZMod p) ^ 2 + 3 * (z.y2 : ZMod p) ^ 2 := by
      have h4 := QuatMax.four_mul_qnorm z
      unfold QuatMax.norm4 at h4
      simpa using congrArg (Int.cast : ℤ → ZMod p) h4
    have hq : (z.qnorm : ZMod p) =
        (i2 * (z.x1 : ZMod p)) ^ 2 + (i2 * (z.x2 : ZMod p)) ^ 2 +
          3 * (i2 * (z.y1 : ZMod p)) ^ 2 + 3 * (i2 * (z.y2 : ZMod p)) ^ 2 := by
      apply mul_left_cancel₀ h4_ne
      calc (4 : ZMod p) * (z.qnorm : ZMod p)
          = (1 * 1) * ((4 : ZMod p) * (z.qnorm : ZMod p)) := by ring
        _ = ((2 : ZMod p) * i2) * ((2 : ZMod p) * i2) *
              ((z.x1 : ZMod p) ^ 2 + (z.x2 : ZMod p) ^ 2 +
                3 * (z.y1 : ZMod p) ^ 2 + 3 * (z.y2 : ZMod p) ^ 2) := by rw [hi2, hqn]
        _ = _ := by ring
    dsimp [quatToMat2, mat2Det]
    rw [hq]
    linear_combination -((i2 * (z.y1 : ZMod p)) ^ 2 + (i2 * (z.y2 : ZMod p)) ^ 2) * huv
  · have hcast : (p : QuatMax) = ((p : ℤ) : QuatMax) := (Int.cast_natCast p).symm
    rw [hcast]
    have hc := QuatMax.intCast_coords (p : ℤ)
    dsimp [quatToMat2]
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    push_cast
    simp
  · intro v
    have hi2' : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := inv_mul_cancel₀ h2_ne
    have h_ofSub :
        quatToMat2 u₀ v₀ (QuatMax.ofSub v) =
          ((v.1 : ZMod p) + u₀ * (v.2.2.1 : ZMod p) - v₀ * (v.2.2.2 : ZMod p),
           -(v.2.1 : ZMod p) + v₀ * (v.2.2.1 : ZMod p) + u₀ * (v.2.2.2 : ZMod p),
           (v.2.1 : ZMod p) + v₀ * (v.2.2.1 : ZMod p) + u₀ * (v.2.2.2 : ZMod p),
           (v.1 : ZMod p) - u₀ * (v.2.2.1 : ZMod p) + v₀ * (v.2.2.2 : ZMod p)) := by
      dsimp [quatToMat2, QuatMax.ofSub]
      push_cast
      simp only [← mul_assoc, hi2', one_mul]
    rw [h_ofSub, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨e1, e2, e3, e4⟩
      have ha : (v.1 : ZMod p) = 0 :=
        mul_left_cancel₀ h2_ne (by linear_combination e1 + e4)
      have hb : (v.2.1 : ZMod p) = 0 :=
        mul_left_cancel₀ h2_ne (by linear_combination e3 - e2)
      have hc : (v.2.2.1 : ZMod p) = 0 :=
        mul_left_cancel₀ (neg_ne_zero.mpr h3_ne)
          (by linear_combination u₀ * (e1 - ha) + v₀ * (e3 - hb) - (v.2.2.1 : ZMod p) * huv)
      have hd : (v.2.2.2 : ZMod p) = 0 :=
        mul_left_cancel₀ (neg_ne_zero.mpr h3_ne)
          (by linear_combination -v₀ * (e1 - ha) + u₀ * (e3 - hb) - (v.2.2.2 : ZMod p) * huv)
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd v.1 p).mp ha,
        (ZMod.intCast_zmod_eq_zero_iff_dvd v.2.1 p).mp hb,
        (ZMod.intCast_zmod_eq_zero_iff_dvd v.2.2.1 p).mp hc,
        (ZMod.intCast_zmod_eq_zero_iff_dvd v.2.2.2 p).mp hd⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd v.1 p).mpr h1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd v.2.1 p).mpr h2,
        (ZMod.intCast_zmod_eq_zero_iff_dvd v.2.2.1 p).mpr h3,
        (ZMod.intCast_zmod_eq_zero_iff_dvd v.2.2.2 p).mpr h4]
      exact ⟨by ring, by ring, by ring, by ring⟩
  · rintro ⟨m1, m2, m3, m4⟩
    set i2 : ZMod p := (2 : ZMod p)⁻¹
    have hi2' : i2 * (2 : ZMod p) = 1 := inv_mul_cancel₀ h2_ne
    let i3 : ZMod p := (-3 : ZMod p)⁻¹
    have hi3 : (-3 : ZMod p) * i3 = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr h3_ne)
    let a : ZMod p := i2 * (m1 + m4)
    let b : ZMod p := i2 * (m3 - m2)
    let s1 : ZMod p := i2 * (m1 - m4)
    let s2 : ZMod p := i2 * (m2 + m3)
    let c : ZMod p := i3 * (u₀ * s1 + v₀ * s2)
    let d : ZMod p := i3 * (-v₀ * s1 + u₀ * s2)
    refine ⟨((a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (d.val : ℤ)), ?_⟩
    have h2i : (2 : ZMod p)⁻¹ * 2 = 1 := hi2'
    dsimp [quatToMat2, QuatMax.ofSub]
    push_cast
    rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val b,
      ZMod.natCast_zmod_val c, ZMod.natCast_zmod_val d]
    simp only [← mul_assoc, h2i, one_mul]
    have hs1 : u₀ * c - v₀ * d = s1 := by
      dsimp [c, d]; linear_combination i3 * s1 * huv + s1 * hi3
    have hs2 : v₀ * c + u₀ * d = s2 := by
      dsimp [c, d]; linear_combination i3 * s2 * huv + s2 * hi3
    simp only [Prod.mk.injEq]
    exact ⟨by linear_combination hs1 + m1 * hi2,
      by linear_combination hs2 + m2 * hi2,
      by linear_combination hs2 + m3 * hi2,
      by linear_combination -hs1 + m4 * hi2⟩

private theorem killsLine_add {p : ℕ} {L : Option (ZMod p)}
    {A B : ZMod p × ZMod p × ZMod p × ZMod p}
    (hA : killsLine L A) (hB : killsLine L B) :
    killsLine L (A.1 + B.1, A.2.1 + B.2.1, A.2.2.1 + B.2.2.1, A.2.2.2 + B.2.2.2) := by
  cases L with
  | some d =>
    dsimp [killsLine] at hA hB ⊢
    exact ⟨by linear_combination hA.1 + hB.1, by linear_combination hA.2 + hB.2⟩
  | none =>
    dsimp [killsLine] at hA hB ⊢
    rw [hA.1, hA.2, hB.1, hB.2]; simp

private theorem mat2Mul_zero_left {p : ℕ} (B : ZMod p × ZMod p × ZMod p × ZMod p) :
    mat2Mul (0, 0, 0, 0) B = (0, 0, 0, 0) := by
  dsimp [mat2Mul]; simp

/-- Two elements `g₀, A ∈ 𝒪̃` of prime norm `p ≥ 5` sharing a left-kernel line mod `p` differ on
the right by a unit `w ∈ subUnitsFinset` of `𝒪̃`. -/
private theorem exists_subUnit_of_qnorm_prime_killsLine {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) {u₀ v₀ : ZMod p} (huv : u₀ ^ 2 + v₀ ^ 2 = -3)
    {L : Option (ZMod p)} {g₀ A : QuatMax}
    (hg₀_sub : QuatMax.IsSub g₀) (hg₀_norm : g₀.qnorm = (p : ℤ))
    (hg₀_kills : killsLine L (quatToMat2 u₀ v₀ g₀))
    (hA_sub : QuatMax.IsSub A) (hA_norm : A.qnorm = (p : ℤ))
    (hA_kills : killsLine L (quatToMat2 u₀ v₀ A)) :
    ∃ w ∈ QuatMax.subUnitsFinset, A = g₀ * w := by
  obtain ⟨hφ_add, hφ_mul, hφ_det, _, _, _⟩ := quatToMat2_properties hp2 hp3 huv
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.1.pos
  have hA_ne : A ≠ 0 := QuatMax.qnorm_pos_iff.mp (by rw [hA_norm]; exact hp_pos)
  obtain ⟨d, hd_ne, ⟨s₁, hg₀_ds₁⟩, ⟨s₂, hA_ds₂⟩, ⟨α₁, β₁, hd_bez⟩⟩ :=
    QuatMax.right_gcd_exists g₀ A hA_ne
  have hd_kills : killsLine L (quatToMat2 u₀ v₀ d) := by
    rw [hd_bez, hφ_add, hφ_mul, hφ_mul]
    exact killsLine_add (killsLine_mat2Mul _ hg₀_kills) (killsLine_mat2Mul _ hA_kills)
  have hd_det : (d.qnorm : ZMod p) = 0 := by
    rw [← hφ_det]; exact mat2Det_eq_zero_of_killsLine hd_kills
  have hp_dvd_d : (p : ℤ) ∣ d.qnorm :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd d.qnorm p).mp hd_det
  have hd_dvd_p : d.qnorm ∣ (p : ℤ) := by
    refine ⟨s₁.qnorm, ?_⟩
    rw [← QuatMax.qnorm_mul, ← hg₀_ds₁, hg₀_norm]
  have hd_pos : 0 < d.qnorm := QuatMax.qnorm_pos_iff.mpr hd_ne
  have hd_norm : d.qnorm = (p : ℤ) :=
    int_eq_of_dvd hd_pos.le hp_pos.le hd_dvd_p hp_dvd_d
  have hs₁_norm : s₁.qnorm = 1 := by
    have h1 : d.qnorm * s₁.qnorm = (p : ℤ) * 1 := by
      rw [← QuatMax.qnorm_mul, ← hg₀_ds₁, hg₀_norm, mul_one]
    rw [hd_norm] at h1
    exact mul_left_cancel₀ hp_pos.ne' h1
  have hs₂_norm : s₂.qnorm = 1 := by
    have h2 : d.qnorm * s₂.qnorm = (p : ℤ) * 1 := by
      rw [← QuatMax.qnorm_mul, ← hA_ds₂, hA_norm, mul_one]
    rw [hd_norm] at h2
    exact mul_left_cancel₀ hp_pos.ne' h2
  have hd_eq : d = g₀ * s₁.conj := by
    calc d = d * ((1 : ℤ) : QuatMax) := by simp
      _ = d * (s₁ * s₁.conj) := by rw [QuatMax.mul_conj_self, hs₁_norm]
      _ = g₀ * s₁.conj := by rw [← mul_assoc, ← hg₀_ds₁]
  let w : QuatMax := s₁.conj * s₂
  have hA_gw : A = g₀ * w := by
    rw [hA_ds₂, hd_eq, mul_assoc]
  have hw_norm : w.qnorm = 1 := by
    dsimp [w]; rw [QuatMax.qnorm_mul, QuatMax.qnorm_conj, hs₁_norm, hs₂_norm, one_mul]
  have hp_odd : g₀.qnorm % 2 = 1 := by
    have hp_mod : p % 2 = 1 := (hp.1.eq_two_or_odd).resolve_left hp2
    rw [hg₀_norm]; omega
  have hw_sub : QuatMax.IsSub w :=
    QuatMax.isSub_right_factor_of_odd_qnorm hA_sub hg₀_sub hp_odd hA_gw
  exact ⟨w, QuatMax.mem_subUnitsFinset_iff.mpr ⟨hw_norm, hw_sub⟩, hA_gw⟩

/-- Existence of a prime-norm element `g₀ ∈ 𝒪̃` realizing any projective left-kernel line `L` mod `p`
(`p ≥ 5` prime). -/
private theorem exists_sub_qnorm_prime_killsLine {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) {u₀ v₀ : ZMod p} (huv : u₀ ^ 2 + v₀ ^ 2 = -3)
    (L : Option (ZMod p)) :
    ∃ g₀ : QuatMax, QuatMax.IsSub g₀ ∧ g₀.qnorm = (p : ℤ) ∧
      killsLine L (quatToMat2 u₀ v₀ g₀) := by
  obtain ⟨hφ_add, hφ_mul, hφ_det, hφ_p, _, hφ_surj⟩ := quatToMat2_properties hp2 hp3 huv
  let A_L : ZMod p × ZMod p × ZMod p × ZMod p :=
    match L with
    | some d => (-d, 0, 1, 0)
    | none => (1, 0, 0, 0)
  have hA_ne : A_L ≠ (0, 0, 0, 0) := by
    cases L <;> dsimp [A_L] <;> simp
  have hA_kills : killsLine L A_L := by
    cases L <;> simp [A_L, killsLine]
  obtain ⟨v_L, hv_L⟩ := hφ_surj A_L
  let Z_L := QuatMax.ofSub v_L
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.1.pos
  have hpQ_ne : ((p : ℤ) : QuatMax) ≠ 0 := by
    intro h0
    have := (QuatMax.intCast_coords (p : ℤ)).1
    rw [h0] at this; simp at this; omega
  obtain ⟨g, hg_ne, ⟨s, hZs⟩, ⟨t, hpt⟩, ⟨α, β, hg_bez⟩⟩ :=
    QuatMax.right_gcd_exists Z_L ((p : ℤ) : QuatMax) hpQ_ne
  have hg_kills : killsLine L (quatToMat2 u₀ v₀ g) := by
    rw [hg_bez, hφ_add, hφ_mul, hφ_mul, show ((p : ℤ) : QuatMax) = (p : QuatMax) from
      Int.cast_natCast p, hφ_p, mat2Mul_zero_left]
    have h1 : killsLine L (mat2Mul (quatToMat2 u₀ v₀ Z_L) (quatToMat2 u₀ v₀ α)) := by
      dsimp [Z_L]; rw [hv_L]; exact killsLine_mat2Mul _ hA_kills
    simpa using h1
  have hp_dvd_g : (p : ℤ) ∣ g.qnorm := by
    have hd : (g.qnorm : ZMod p) = 0 := by
      rw [← hφ_det]; exact mat2Det_eq_zero_of_killsLine hg_kills
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd g.qnorm p).mp hd
  obtain ⟨m, hgm⟩ := hp_dvd_g
  have hg_pos : 0 < g.qnorm := QuatMax.qnorm_pos_iff.mpr hg_ne
  have hm_pos : 0 < m := by
    by_contra hle; push Not at hle
    have : g.qnorm ≤ 0 := by rw [hgm]; exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le hle
    omega
  have hmt : m * t.qnorm = (p : ℤ) := by
    have hsq : ((p : ℤ) * m) * t.qnorm = (p : ℤ) * (p : ℤ) := by
      rw [← hgm, ← QuatMax.qnorm_mul, ← hpt, QuatMax.qnorm_intCast, sq]
    exact mul_left_cancel₀ hp_pos.ne' (by linear_combination hsq)
  have hm_dvd_p : m.toNat ∣ p := by
    refine ⟨t.qnorm.toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hm_pos.le, Int.toNat_of_nonneg (QuatMax.qnorm_nonneg t)]
    exact hmt.symm
  have hm_eq_one : m = 1 := by
    rcases hp.1.eq_one_or_self_of_dvd m.toNat hm_dvd_p with h1 | hp_eq
    · omega
    · exfalso
      have hm_p : m = (p : ℤ) := by omega
      have ht1 : t.qnorm = 1 := by
        rw [hm_p] at hmt
        exact mul_left_cancel₀ hp_pos.ne' (hmt.trans (mul_one (p : ℤ)).symm)
      have hg_eq : g = ((p : ℤ) : QuatMax) * t.conj := by
        calc g = g * ((1 : ℤ) : QuatMax) := by simp
          _ = g * (t * t.conj) := by rw [QuatMax.mul_conj_self, ht1]
          _ = ((p : ℤ) : QuatMax) * t.conj := by rw [← mul_assoc, ← hpt]
      have hZ_eq : quatToMat2 u₀ v₀ Z_L = (0, 0, 0, 0) := by
        rw [hZs, hg_eq, mul_assoc, hφ_mul,
          show ((p : ℤ) : QuatMax) = (p : QuatMax) from Int.cast_natCast p,
          hφ_p, mat2Mul_zero_left]
      dsimp [Z_L] at hZ_eq
      rw [hv_L] at hZ_eq
      exact hA_ne hZ_eq
  have hg_norm : g.qnorm = (p : ℤ) := by rw [hgm, hm_eq_one, mul_one]
  have hg_odd : g.qnorm % 2 = 1 := by
    have hp_mod : p % 2 = 1 := (hp.1.eq_two_or_odd).resolve_left hp2
    rw [hg_norm]; omega
  rcases QuatMax.exists_unique_right_omega_isSub hg_odd with
    ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
  · exact ⟨g, h0, hg_norm, hg_kills⟩
  · refine ⟨g * QuatMax.omega, h1, ?_, ?_⟩
    · rw [QuatMax.qnorm_mul, hg_norm, QuatMax.qnorm_omega, mul_one]
    · rw [hφ_mul]; exact killsLine_mat2Mul _ hg_kills
  · refine ⟨g * (QuatMax.omega * QuatMax.omega), h2, ?_, ?_⟩
    · rw [QuatMax.qnorm_mul, QuatMax.qnorm_mul, hg_norm, QuatMax.qnorm_omega, mul_one, mul_one]
    · rw [hφ_mul]; exact killsLine_mat2Mul _ hg_kills

/-- **Jacobi–Quaternionic Representation Formula `r1133 p = 4 * (p + 1)`**:
For every prime `p ≥ 5` (`p ≠ 2`, `p ≠ 3`), there are exactly `4 * (p + 1)` integer solutions to
`x₁² + x₂² + 3 y₁² + 3 y₂² = p`. -/
theorem r1133_prime_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    r1133 p = 4 * ((p : ℤ) + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u₀, v₀, huv⟩ := exists_sq_add_sq_eq_neg_three p
  obtain ⟨_, hφ_mul, hφ_det, _, hφ_ker, _⟩ := quatToMat2_properties hp2 hp3 huv
  have hne_zero_on_sol :
      ∀ v ∈ sol1133 p, quatToMat2 u₀ v₀ (QuatMax.ofSub v) ≠ (0, 0, 0, 0) := by
    intro v hv h0
    rw [mem_sol1133_iff] at hv
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, ⟨k4, hk4⟩⟩ := (hφ_ker v).mp h0
    rw [hk1, hk2, hk3, hk4] at hv
    have hdvd : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) :=
      ⟨k1 ^ 2 + k2 ^ 2 + 3 * k3 ^ 2 + 3 * k4 ^ 2, by linear_combination -hv⟩
    have hnat_dvd : p * p ∣ p := Int.natCast_dvd_natCast.mp hdvd
    have hle : p * p ≤ p := Nat.le_of_dvd hp.pos hnat_dvd
    have hp_ge2 : 2 ≤ p := hp.two_le
    nlinarith
  have hdet_zero_on_sol :
      ∀ v ∈ sol1133 p, mat2Det (quatToMat2 u₀ v₀ (QuatMax.ofSub v)) = 0 := by
    intro v hv
    rw [mem_sol1133_iff] at hv
    rw [hφ_det, QuatMax.qnorm_ofSub, hv]
    simp
  -- Partition `sol1133 p` by `lineOfMat2 (quatToMat2 u₀ v₀ (ofSub v))` over `Option (ZMod p)`!
  have hcard_sol : (sol1133 p).card = 4 * (p + 1) := by
    have hsum :
        (sol1133 p).card =
          ∑ L ∈ (Finset.univ : Finset (Option (ZMod p))),
            ((sol1133 p).filter
              (fun v ↦ lineOfMat2 (quatToMat2 u₀ v₀ (QuatMax.ofSub v)) = L)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (f := fun v ↦ lineOfMat2 (quatToMat2 u₀ v₀ (QuatMax.ofSub v)))
        (t := (Finset.univ : Finset (Option (ZMod p))))]
      intro v _; exact Finset.mem_univ _
    have hfib :
        ∀ L : Option (ZMod p),
          ((sol1133 p).filter
            (fun v ↦ lineOfMat2 (quatToMat2 u₀ v₀ (QuatMax.ofSub v)) = L)).card = 4 := by
      intro L
      obtain ⟨g₀, hg₀_sub, hg₀_norm, hg₀_kills⟩ :=
        exists_sub_qnorm_prime_killsLine hp2 hp3 huv L
      have hg₀_ne : g₀ ≠ 0 :=
        QuatMax.qnorm_pos_iff.mp (by rw [hg₀_norm]; exact Nat.cast_pos.mpr hp.pos)
      rw [← QuatMax.card_subUnitsFinset]
      symm
      refine Finset.card_bij (fun w _ ↦ QuatMax.toSub (g₀ * w)) ?_ ?_ ?_
      · intro w hw
        rw [QuatMax.mem_subUnitsFinset_iff] at hw
        have hgw_sub : QuatMax.IsSub (g₀ * w) := QuatMax.isSub_mul hg₀_sub hw.2
        have hmem : QuatMax.toSub (g₀ * w) ∈ sol1133 p := by
          rw [mem_sol1133_iff, ← QuatMax.qnorm_ofSub, QuatMax.ofSub_toSub hgw_sub,
            QuatMax.qnorm_mul, hg₀_norm, hw.1, mul_one]
        rw [Finset.mem_filter]
        refine ⟨hmem, ?_⟩
        symm
        rw [← killsLine_iff_eq_lineOfMat2 (hne_zero_on_sol _ hmem) (hdet_zero_on_sol _ hmem),
          QuatMax.ofSub_toSub hgw_sub, hφ_mul]
        exact killsLine_mat2Mul _ hg₀_kills
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [QuatMax.mem_subUnitsFinset_iff] at hw₁ hw₂
        have h1 := congrArg QuatMax.ofSub heq
        rw [QuatMax.ofSub_toSub (QuatMax.isSub_mul hg₀_sub hw₁.2),
          QuatMax.ofSub_toSub (QuatMax.isSub_mul hg₀_sub hw₂.2)] at h1
        exact sub_eq_zero.mp
          (QuatMax.eq_zero_of_mul_left_eq_zero hg₀_ne (by rw [mul_sub, h1, sub_self]))
      · intro v hv
        rw [Finset.mem_filter] at hv
        have hkills : killsLine L (quatToMat2 u₀ v₀ (QuatMax.ofSub v)) :=
          (killsLine_iff_eq_lineOfMat2 (hne_zero_on_sol v hv.1)
            (hdet_zero_on_sol v hv.1) L).mpr hv.2.symm
        have hv_norm : (QuatMax.ofSub v).qnorm = (p : ℤ) := by
          rw [QuatMax.qnorm_ofSub]; exact (mem_sol1133_iff.mp hv.1)
        obtain ⟨w, hw_mem, h_eq⟩ :=
          exists_subUnit_of_qnorm_prime_killsLine hp2 hp3 huv hg₀_sub hg₀_norm hg₀_kills
            (QuatMax.isSub_ofSub v) hv_norm hkills
        refine ⟨w, hw_mem, ?_⟩
        rw [← h_eq, QuatMax.toSub_ofSub]
    rw [hsum]
    calc ∑ L ∈ (Finset.univ : Finset (Option (ZMod p))),
          ((sol1133 p).filter
            (fun v ↦ lineOfMat2 (quatToMat2 u₀ v₀ (QuatMax.ofSub v)) = L)).card
        = ∑ _L ∈ (Finset.univ : Finset (Option (ZMod p))), 4 :=
            Finset.sum_congr rfl fun L _ ↦ hfib L
      _ = (Finset.univ : Finset (Option (ZMod p))).card * 4 := by simp
      _ = 4 * (p + 1) := by
            rw [Finset.card_univ, Fintype.card_option, ZMod.card]
            ring
  unfold r1133
  rw [hcard_sol]
  push_cast; ring

/-- `90°`-rotation action on `ℤ × ℤ`. -/
private def rot4 (j : Fin 4) (ab : ℤ × ℤ) : ℤ × ℤ :=
  if j = 0 then (ab.1, ab.2)
  else if j = 1 then (-ab.2, ab.1)
  else if j = 2 then (-ab.1, -ab.2)
  else (ab.2, -ab.1)

private theorem rot4_sq_sum (j : Fin 4) (ab : ℤ × ℤ) :
    (rot4 j ab).1 ^ 2 + (rot4 j ab).2 ^ 2 = ab.1 ^ 2 + ab.2 ^ 2 := by
  fin_cases j <;> simp [rot4] <;> ring

private theorem exists_rot4_quadrant {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ x y : ℤ, 0 < x ∧ 0 ≤ y ∧ ∃ j : Fin 4, rot4 j (x, y) = (a, b) := by
  by_cases h1 : 0 < a ∧ 0 ≤ b
  · exact ⟨a, b, h1.1, h1.2, 0, by simp [rot4]⟩
  by_cases h2 : 0 < b ∧ a ≤ 0
  · exact ⟨b, -a, h2.1, by omega, 1, by simp [rot4]⟩
  by_cases h3 : a < 0 ∧ b ≤ 0
  · exact ⟨-a, -b, by omega, by omega, 2, by simp [rot4]⟩
  · have h4 : b < 0 ∧ 0 ≤ a := by
      rcases hne with ha | hb <;> omega
    exact ⟨-b, a, by omega, h4.2, 3, by simp [rot4]⟩

/-- **Free `16`-Fold Rotational Symmetry `16 ∣ (sol2233 n).card` for `gcd(n, 6) = 1`**:
Whenever `n % 2 = 1` and `n % 3 ≠ 0`, neither `(u₁, u₂)` nor `(y₁, y₂)` can be `(0, 0)` on
`2 u₁² + 2 u₂² + 3 y₁² + 3 y₂² = n`, so `Fin 4 × Fin 4` acts freely by `90°` rotations. -/
theorem sixteen_dvd_card_sol2233 {n : ℕ} (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    16 ∣ (sol2233 n).card := by
  let Q_pos : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (sol2233 n).filter (fun v ↦ 0 < v.1 ∧ 0 ≤ v.2.1 ∧ 0 < v.2.2.1 ∧ 0 ≤ v.2.2.2)
  refine ⟨Q_pos.card, ?_⟩
  have hbij :
      (sol2233 n).card =
        (Q_pos ×ˢ (Finset.univ : Finset (Fin 4 × Fin 4))).card := by
    symm
    refine Finset.card_bij
      (fun p _ ↦
        ((rot4 p.2.1 (p.1.1, p.1.2.1)).1,
         (rot4 p.2.1 (p.1.1, p.1.2.1)).2,
         (rot4 p.2.2 (p.1.2.2.1, p.1.2.2.2)).1,
         (rot4 p.2.2 (p.1.2.2.1, p.1.2.2.2)).2)) ?_ ?_ ?_
    · intro p hp
      simp only [Q_pos, Finset.mem_product, Finset.mem_filter, mem_sol2233_iff] at hp ⊢
      have hru := rot4_sq_sum p.2.1 (p.1.1, p.1.2.1)
      have hry := rot4_sq_sum p.2.2 (p.1.2.2.1, p.1.2.2.2)
      dsimp at hru hry ⊢
      linarith [hp.1.1]
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨⟨a₁, b₁, c₁, d₁⟩, ⟨i₁, j₁⟩⟩
      rcases p₂ with ⟨⟨a₂, b₂, c₂, d₂⟩, ⟨i₂, j₂⟩⟩
      simp only [Q_pos, Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      dsimp at hp₁ hp₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨e1, e2, e3, e4⟩
      have hij1 : i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> simp [rot4] at e1 e2 ⊢ <;> omega
      have hij2 : j₁ = j₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
        fin_cases j₁ <;> fin_cases j₂ <;> simp [rot4] at e3 e4 ⊢ <;> omega
      rcases hij1 with ⟨rfl, rfl, rfl⟩
      rcases hij2 with ⟨rfl, rfl, rfl⟩
      rfl
    · intro w hw
      rw [mem_sol2233_iff] at hw
      rcases w with ⟨u₁, u₂, y₁, y₂⟩
      dsimp at hw
      have hu_ne : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
        by_contra h0; push Not at h0
        rw [h0.1, h0.2] at hw
        have : (n : ℤ) % 3 = 0 := by omega
        omega
      have hy_ne : y₁ ≠ 0 ∨ y₂ ≠ 0 := by
        by_contra h0; push Not at h0
        rw [h0.1, h0.2] at hw
        have : (n : ℤ) % 2 = 0 := by omega
        omega
      obtain ⟨a, b, ha, hb, i, hi⟩ := exists_rot4_quadrant hu_ne
      obtain ⟨c, d, hc, hd, j, hj⟩ := exists_rot4_quadrant hy_ne
      refine ⟨((a, b, c, d), (i, j)), ?_, ?_⟩
      · simp only [Q_pos, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true,
          mem_sol2233_iff]
        have hru := rot4_sq_sum i (a, b)
        have hry := rot4_sq_sum j (c, d)
        rw [hi] at hru
        rw [hj] at hry
        dsimp at hru hry ⊢
        exact ⟨by linarith, ha, hb, hc, hd⟩
      · dsimp
        rw [hi, hj]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Mod-`8` Congruence and Trivial Bound on `x024An p` for Primes `p ≥ 5`**:
For every prime `p ≥ 5` (`p ≠ 2`, `p ≠ 3`),
`(8 : ℤ) ∣ (((p : ℤ) + 1) - x024An p)` and `|x024An p| ≤ (p : ℤ) + 1`. -/
theorem eight_dvd_sub_and_abs_x024An_prime_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (8 : ℤ) ∣ (((p : ℤ) + 1) - x024An p) ∧ |x024An p| ≤ (p : ℤ) + 1 := by
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hp_mod3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hp3 ((hp.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
  have hr_tot := r1133_prime_eq hp hp2 hp3
  have hr_split := (r1133_eq_add_and_four_mul_x024An_eq_sum_quatEps hp_odd).1
  have h4_an := four_mul_x024An hp.ne_zero
  obtain ⟨k, hk⟩ := sixteen_dvd_card_sol2233 hp_odd hp_mod3
  have hr2233 : r2233 p = 16 * (k : ℤ) := by
    unfold r2233; rw [hk]; push_cast; ring
  have hr1166_nn : 0 ≤ r1166 p := by unfold r1166; positivity
  have hr2233_nn : 0 ≤ r2233 p := by unfold r2233; positivity
  have han_eq : x024An p = ((p : ℤ) + 1) - 8 * (k : ℤ) := by linarith
  refine ⟨⟨(k : ℤ), by linarith⟩, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- **Hecke Prime-Power Recurrence `x024An (p ^ (k + 2)) = x024An p * x024An (p ^ (k + 1)) - p * x024An (p ^ k)`**
for all primes `p ≥ 5` (`p ≠ 2`, `p ≠ 3`) and all `k : ℕ`, proved directly by counting the `4` vs.
`4 * (p + 1)` multiplication fibers on `sol1133`. -/
theorem x024An_prime_pow_succ_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (k : ℕ) :
    x024An (p ^ (k + 2)) = x024An p * x024An (p ^ (k + 1)) - (p : ℤ) * x024An (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hpow_odd : ∀ m : ℕ, (p ^ m) % 2 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih, hp_odd]
  have hsum_p := (r1133_eq_add_and_four_mul_x024An_eq_sum_quatEps hp_odd).2
  have hsum_k := (r1133_eq_add_and_four_mul_x024An_eq_sum_quatEps (hpow_odd k)).2
  have hsum_k1 := (r1133_eq_add_and_four_mul_x024An_eq_sum_quatEps (hpow_odd (k + 1))).2
  have hsum_k2 := (r1133_eq_add_and_four_mul_x024An_eq_sum_quatEps (hpow_odd (k + 2))).2
  obtain ⟨u₀, v₀, huv⟩ := exists_sq_add_sq_eq_neg_three p
  obtain ⟨hφ_add, hφ_mul, hφ_det, hφ_p, hφ_ker, _⟩ := quatToMat2_properties hp2 hp3 huv
  let f : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ) :=
    fun ab ↦ QuatMax.toSub (QuatMax.ofSub ab.1 * QuatMax.ofSub ab.2)
  have hf_maps : ∀ ab ∈ sol1133 p ×ˢ sol1133 (p ^ (k + 1)), f ab ∈ sol1133 (p ^ (k + 2)) := by
    intro ab hab
    rw [Finset.mem_product, mem_sol1133_iff, mem_sol1133_iff] at hab
    rw [mem_sol1133_iff, ← QuatMax.qnorm_ofSub]
    dsimp [f]
    rw [QuatMax.ofSub_toSub (QuatMax.isSub_mul (QuatMax.isSub_ofSub _) (QuatMax.isSub_ofSub _)),
      QuatMax.qnorm_mul, QuatMax.qnorm_ofSub, QuatMax.qnorm_ofSub, hab.1, hab.2]
    push_cast; ring
  have hne_zero_on_sol_p :
      ∀ a ∈ sol1133 p, quatToMat2 u₀ v₀ (QuatMax.ofSub a) ≠ (0, 0, 0, 0) := by
    intro a ha h0
    rw [mem_sol1133_iff] at ha
    obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩, ⟨c3, hc3⟩, ⟨c4, hc4⟩⟩ := (hφ_ker a).mp h0
    rw [hc1, hc2, hc3, hc4] at ha
    have hdvd : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) :=
      ⟨c1 ^ 2 + c2 ^ 2 + 3 * c3 ^ 2 + 3 * c4 ^ 2, by linear_combination -ha⟩
    have hle : p * p ≤ p := Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp hdvd)
    have hp_ge2 : 2 ≤ p := hp.two_le
    nlinarith
  have hdet_zero_on_sol_p :
      ∀ a ∈ sol1133 p, mat2Det (quatToMat2 u₀ v₀ (QuatMax.ofSub a)) = 0 := by
    intro a ha
    rw [mem_sol1133_iff] at ha
    rw [hφ_det, QuatMax.qnorm_ofSub, ha]; simp
  let P_div : (ℤ × ℤ × ℤ × ℤ) → Prop :=
    fun c ↦ quatToMat2 u₀ v₀ (QuatMax.ofSub c) = (0, 0, 0, 0)
  -- Fiber cardinality 1: when `¬ P_div c`, the fiber has cardinality `4`.
  have hfib_prim :
      ∀ c ∈ sol1133 (p ^ (k + 2)), ¬ P_div c →
        ((sol1133 p ×ˢ sol1133 (p ^ (k + 1))).filter (fun ab ↦ f ab = c)).card = 4 := by
    intro c hc hnot_div
    dsimp [P_div] at hnot_div
    let C := QuatMax.ofSub c
    have hC_sub : QuatMax.IsSub C := QuatMax.isSub_ofSub c
    have hC_norm : C.qnorm = ((p ^ (k + 2) : ℕ) : ℤ) := by
      dsimp [C]; rw [QuatMax.qnorm_ofSub]; exact mem_sol1133_iff.mp hc
    have hC_det : mat2Det (quatToMat2 u₀ v₀ C) = 0 := by
      rw [hφ_det, hC_norm]; push_cast
      rw [show (k + 2 : ℕ) = (k + 1) + 1 by omega, pow_succ]
      simp
    let L := lineOfMat2 (quatToMat2 u₀ v₀ C)
    have hC_kills : killsLine L (quatToMat2 u₀ v₀ C) :=
      (killsLine_iff_eq_lineOfMat2 hnot_div hC_det L).mpr rfl
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    have hpQ_ne : ((p : ℤ) : QuatMax) ≠ 0 := by
      intro h0
      have := (QuatMax.intCast_coords (p : ℤ)).1
      rw [h0] at this; simp at this; omega
    obtain ⟨g, hg_ne, ⟨s, hCs⟩, ⟨t, hpt⟩, ⟨α, β, hg_bez⟩⟩ :=
      QuatMax.right_gcd_exists C ((p : ℤ) : QuatMax) hpQ_ne
    have hg_kills : killsLine L (quatToMat2 u₀ v₀ g) := by
      rw [hg_bez, hφ_add, hφ_mul, hφ_mul,
        show ((p : ℤ) : QuatMax) = (p : QuatMax) from Int.cast_natCast p,
        hφ_p, mat2Mul_zero_left]
      simpa using killsLine_mat2Mul (quatToMat2 u₀ v₀ α) hC_kills
    have hp_dvd_g : (p : ℤ) ∣ g.qnorm := by
      have hd : (g.qnorm : ZMod p) = 0 := by
        rw [← hφ_det]; exact mat2Det_eq_zero_of_killsLine hg_kills
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd g.qnorm p).mp hd
    obtain ⟨m, hgm⟩ := hp_dvd_g
    have hg_pos : 0 < g.qnorm := QuatMax.qnorm_pos_iff.mpr hg_ne
    have hm_pos : 0 < m := by
      by_contra hle; push Not at hle
      have : g.qnorm ≤ 0 := by rw [hgm]; exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le hle
      omega
    have hmt : m * t.qnorm = (p : ℤ) := by
      have hsq : ((p : ℤ) * m) * t.qnorm = (p : ℤ) * (p : ℤ) := by
        rw [← hgm, ← QuatMax.qnorm_mul, ← hpt, QuatMax.qnorm_intCast, sq]
      exact mul_left_cancel₀ hp_pos.ne' (by linear_combination hsq)
    have hm_dvd_p : m.toNat ∣ p := by
      refine ⟨t.qnorm.toNat, ?_⟩
      zify
      rw [Int.toNat_of_nonneg hm_pos.le, Int.toNat_of_nonneg (QuatMax.qnorm_nonneg t)]
      exact hmt.symm
    have hm_eq_one : m = 1 := by
      rcases hp.eq_one_or_self_of_dvd m.toNat hm_dvd_p with h1 | hp_eq
      · omega
      · exfalso
        have hm_p : m = (p : ℤ) := by omega
        have ht1 : t.qnorm = 1 := by
          rw [hm_p] at hmt
          exact mul_left_cancel₀ hp_pos.ne' (hmt.trans (mul_one (p : ℤ)).symm)
        have hg_eq : g = ((p : ℤ) : QuatMax) * t.conj := by
          calc g = g * ((1 : ℤ) : QuatMax) := by simp
            _ = g * (t * t.conj) := by rw [QuatMax.mul_conj_self, ht1]
            _ = ((p : ℤ) : QuatMax) * t.conj := by rw [← mul_assoc, ← hpt]
        have hC_zero : quatToMat2 u₀ v₀ C = (0, 0, 0, 0) := by
          rw [hCs, hg_eq, mul_assoc, hφ_mul,
            show ((p : ℤ) : QuatMax) = (p : QuatMax) from Int.cast_natCast p,
            hφ_p, mat2Mul_zero_left]
        exact hnot_div hC_zero
    have hg_norm : g.qnorm = (p : ℤ) := by rw [hgm, hm_eq_one, mul_one]
    have hs_norm : s.qnorm = ((p ^ (k + 1) : ℕ) : ℤ) := by
      have hprod : g.qnorm * s.qnorm = (p : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) := by
        rw [← QuatMax.qnorm_mul, ← hCs, hC_norm]
        push_cast; ring
      rw [hg_norm] at hprod
      exact mul_left_cancel₀ hp_pos.ne' hprod
    have hg_odd : g.qnorm % 2 = 1 := by rw [hg_norm]; omega
    -- Shift `(g, s)` to `(g₀, s₀)` in `𝒪̃` while preserving `killsLine L (quatToMat2 g₀)`!
    have hex_sub :
        ∃ g₀ s₀ : QuatMax, QuatMax.IsSub g₀ ∧ QuatMax.IsSub s₀ ∧
          g₀.qnorm = (p : ℤ) ∧ s₀.qnorm = ((p ^ (k + 1) : ℕ) : ℤ) ∧
          C = g₀ * s₀ ∧ killsLine L (quatToMat2 u₀ v₀ g₀) := by
      have hw_inv1 : QuatMax.omega * (QuatMax.omega * QuatMax.omega) = 1 := by
        rw [← mul_assoc]; exact QuatMax.omega_cubed
      have hw_inv2 : (QuatMax.omega * QuatMax.omega) * QuatMax.omega = 1 :=
        QuatMax.omega_cubed
      rcases QuatMax.exists_unique_right_omega_isSub hg_odd with
        ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
      · exact ⟨g, s, h0, QuatMax.isSub_right_factor_of_odd_qnorm hC_sub h0 hg_odd hCs,
          hg_norm, hs_norm, hCs, hg_kills⟩
      · let g₀ := g * QuatMax.omega
        let s₀ := (QuatMax.omega * QuatMax.omega) * s
        have hprod : C = g₀ * s₀ := by
          dsimp [g₀, s₀]
          calc C = g * (1 * s) := by rw [one_mul, hCs]
            _ = g * ((QuatMax.omega * (QuatMax.omega * QuatMax.omega)) * s) := by rw [hw_inv1]
            _ = (g * QuatMax.omega) * ((QuatMax.omega * QuatMax.omega) * s) := by
                  simp only [mul_assoc]
        have hng : g₀.qnorm = (p : ℤ) := by
          dsimp [g₀]; rw [QuatMax.qnorm_mul, hg_norm, QuatMax.qnorm_omega, mul_one]
        have hns : s₀.qnorm = ((p ^ (k + 1) : ℕ) : ℤ) := by
          dsimp [s₀]; rw [QuatMax.qnorm_mul, QuatMax.qnorm_mul, QuatMax.qnorm_omega,
            hs_norm, mul_one, one_mul]
          push_cast; rfl
        exact ⟨g₀, s₀, h1,
          QuatMax.isSub_right_factor_of_odd_qnorm hC_sub h1 (by rw [hng]; omega) hprod,
          hng, hns, hprod, by dsimp [g₀]; rw [hφ_mul]; exact killsLine_mat2Mul _ hg_kills⟩
      · let g₀ := g * (QuatMax.omega * QuatMax.omega)
        let s₀ := QuatMax.omega * s
        have hprod : C = g₀ * s₀ := by
          dsimp [g₀, s₀]
          calc C = g * (1 * s) := by rw [one_mul, hCs]
            _ = g * (((QuatMax.omega * QuatMax.omega) * QuatMax.omega) * s) := by rw [hw_inv2]
            _ = (g * (QuatMax.omega * QuatMax.omega)) * (QuatMax.omega * s) := by
                  simp only [mul_assoc]
        have hng : g₀.qnorm = (p : ℤ) := by
          dsimp [g₀]; rw [QuatMax.qnorm_mul, QuatMax.qnorm_mul, hg_norm, QuatMax.qnorm_omega,
            mul_one, mul_one]
        have hns : s₀.qnorm = ((p ^ (k + 1) : ℕ) : ℤ) := by
          dsimp [s₀]; rw [QuatMax.qnorm_mul, QuatMax.qnorm_omega, hs_norm, one_mul]
          push_cast; rfl
        exact ⟨g₀, s₀, h2,
          QuatMax.isSub_right_factor_of_odd_qnorm hC_sub h2 (by rw [hng]; omega) hprod,
          hng, hns, hprod, by dsimp [g₀]; rw [hφ_mul]; exact killsLine_mat2Mul _ hg_kills⟩
    obtain ⟨g₀, s₀, hg₀_sub, hs₀_sub, hg₀_norm, hs₀_norm, hCs₀, hg₀_kills⟩ := hex_sub
    have hg₀_ne : g₀ ≠ 0 := QuatMax.qnorm_pos_iff.mp (by rw [hg₀_norm]; exact hp_pos)
    rw [← QuatMax.card_subUnitsFinset]
    symm
    refine Finset.card_bij
      (fun w _ ↦ (QuatMax.toSub (g₀ * w), QuatMax.toSub (w.conj * s₀))) ?_ ?_ ?_
    · intro w hw
      rw [QuatMax.mem_subUnitsFinset_iff] at hw
      have hgw_sub : QuatMax.IsSub (g₀ * w) := QuatMax.isSub_mul hg₀_sub hw.2
      have hws_sub : QuatMax.IsSub (w.conj * s₀) :=
        QuatMax.isSub_mul (QuatMax.isSub_conj hw.2) hs₀_sub
      simp only [Finset.mem_filter, Finset.mem_product, mem_sol1133_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← QuatMax.qnorm_ofSub, QuatMax.ofSub_toSub hgw_sub, QuatMax.qnorm_mul,
          hg₀_norm, hw.1, mul_one]
      · rw [← QuatMax.qnorm_ofSub, QuatMax.ofSub_toSub hws_sub, QuatMax.qnorm_mul,
          QuatMax.qnorm_conj, hw.1, hs₀_norm, one_mul]
      · dsimp [f]
        rw [QuatMax.ofSub_toSub hgw_sub, QuatMax.ofSub_toSub hws_sub]
        have hprod : (g₀ * w) * (w.conj * s₀) = C := by
          calc (g₀ * w) * (w.conj * s₀) = g₀ * ((w * w.conj) * s₀) := by simp only [mul_assoc]
            _ = g₀ * (((1 : ℤ) : QuatMax) * s₀) := by rw [QuatMax.mul_conj_self, hw.1]
            _ = g₀ * s₀ := by simp
            _ = C := hCs₀.symm
        rw [hprod]
        exact QuatMax.toSub_ofSub c
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [QuatMax.mem_subUnitsFinset_iff] at hw₁ hw₂
      simp only [Prod.mk.injEq] at heq
      have h1 := congrArg QuatMax.ofSub heq.1
      rw [QuatMax.ofSub_toSub (QuatMax.isSub_mul hg₀_sub hw₁.2),
        QuatMax.ofSub_toSub (QuatMax.isSub_mul hg₀_sub hw₂.2)] at h1
      exact sub_eq_zero.mp
        (QuatMax.eq_zero_of_mul_left_eq_zero hg₀_ne (by rw [mul_sub, h1, sub_self]))
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_product] at hab
      rcases hab with ⟨⟨ha_mem, _⟩, hab_eq⟩
      let A := QuatMax.ofSub ab.1
      let B := QuatMax.ofSub ab.2
      have hAB_eq : A * B = C := by
        have hsub := QuatMax.isSub_mul (QuatMax.isSub_ofSub ab.1) (QuatMax.isSub_ofSub ab.2)
        calc A * B = QuatMax.ofSub (f ab) := (QuatMax.ofSub_toSub hsub).symm
          _ = C := by rw [hab_eq]
      have hA_kills_own :
          killsLine (lineOfMat2 (quatToMat2 u₀ v₀ A)) (quatToMat2 u₀ v₀ A) :=
        (killsLine_iff_eq_lineOfMat2 (hne_zero_on_sol_p ab.1 ha_mem)
          (hdet_zero_on_sol_p ab.1 ha_mem) _).mpr rfl
      have hC_kills_A :
          killsLine (lineOfMat2 (quatToMat2 u₀ v₀ A)) (quatToMat2 u₀ v₀ C) := by
        rw [← hAB_eq, hφ_mul]
        exact killsLine_mat2Mul _ hA_kills_own
      have hline_eq : lineOfMat2 (quatToMat2 u₀ v₀ A) = L :=
        (killsLine_iff_eq_lineOfMat2 hnot_div hC_det _).mp hC_kills_A
      have hA_kills : killsLine L (quatToMat2 u₀ v₀ A) := by rwa [← hline_eq]
      have hA_norm : A.qnorm = (p : ℤ) := by
        dsimp [A]; rw [QuatMax.qnorm_ofSub]; exact mem_sol1133_iff.mp ha_mem
      obtain ⟨w, hw_mem, hA_gw⟩ :=
        exists_subUnit_of_qnorm_prime_killsLine hp2 hp3 huv hg₀_sub hg₀_norm hg₀_kills
          (QuatMax.isSub_ofSub ab.1) hA_norm hA_kills
      have hw_norm : w.qnorm = 1 := (QuatMax.mem_subUnitsFinset_iff.mp hw_mem).1
      have hB_ws : B = w.conj * s₀ := by
        have h1 : g₀ * (w * B) = g₀ * s₀ := by
          rw [← mul_assoc, ← hA_gw, hAB_eq, hCs₀]
        have hwB : w * B = s₀ :=
          sub_eq_zero.mp (QuatMax.eq_zero_of_mul_left_eq_zero hg₀_ne (by rw [mul_sub, h1, sub_self]))
        calc B = ((1 : ℤ) : QuatMax) * B := by simp
          _ = (w.conj * w) * B := by rw [QuatMax.conj_mul_self, hw_norm]
          _ = w.conj * s₀ := by rw [mul_assoc, hwB]
      refine ⟨w, hw_mem, ?_⟩
      rw [← hA_gw, ← hB_ws]
      dsimp [A, B]
      rw [QuatMax.toSub_ofSub, QuatMax.toSub_ofSub]
  -- Fiber cardinality 2: when `P_div c`, the fiber is in bijection with `sol1133 p` (`card = 4(p+1)`).
  have hfib_div :
      ∀ c ∈ sol1133 (p ^ (k + 2)), P_div c →
        ((sol1133 p ×ˢ sol1133 (p ^ (k + 1))).filter (fun ab ↦ f ab = c)).card =
          (sol1133 p).card := by
    intro c hc hdiv
    dsimp [P_div] at hdiv
    obtain ⟨⟨d1, hd1⟩, ⟨d2, hd2⟩, ⟨d3, hd3⟩, ⟨d4, hd4⟩⟩ := (hφ_ker c).mp hdiv
    let d : ℤ × ℤ × ℤ × ℤ := (d1, d2, d3, d4)
    let D := QuatMax.ofSub d
    have hC_pD : QuatMax.ofSub c = ((p : ℤ) : QuatMax) * D := by
      rw [QuatMax.intCast_mul]
      ext
      · dsimp [D, d, QuatMax.ofSub, QuatMax.zsmul]; rw [hd1]; ring
      · dsimp [D, d, QuatMax.ofSub, QuatMax.zsmul]; rw [hd2]; ring
      · dsimp [D, d, QuatMax.ofSub, QuatMax.zsmul]; rw [hd3]; ring
      · dsimp [D, d, QuatMax.ofSub, QuatMax.zsmul]; rw [hd4]; ring
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    have hD_norm : D.qnorm = ((p ^ k : ℕ) : ℤ) := by
      have hc_norm : (QuatMax.ofSub c).qnorm = (p : ℤ) ^ 2 * ((p ^ k : ℕ) : ℤ) := by
        rw [QuatMax.qnorm_ofSub, mem_sol1133_iff.mp hc]; push_cast; ring
      rw [hC_pD, QuatMax.qnorm_mul, QuatMax.qnorm_intCast] at hc_norm
      exact mul_left_cancel₀ (pow_ne_zero 2 hp_pos.ne') hc_norm
    symm
    refine Finset.card_bij
      (fun a _ ↦ (a, QuatMax.toSub ((QuatMax.ofSub a).conj * D))) ?_ ?_ ?_
    · intro a ha
      have ha_norm : (QuatMax.ofSub a).qnorm = (p : ℤ) := by
        rw [QuatMax.qnorm_ofSub]; exact mem_sol1133_iff.mp ha
      have hb_sub : QuatMax.IsSub ((QuatMax.ofSub a).conj * D) :=
        QuatMax.isSub_mul (QuatMax.isSub_conj (QuatMax.isSub_ofSub a)) (QuatMax.isSub_ofSub d)
      simp only [Finset.mem_filter, Finset.mem_product, ha, true_and, mem_sol1133_iff]
      refine ⟨?_, ?_⟩
      · rw [← QuatMax.qnorm_ofSub, QuatMax.ofSub_toSub hb_sub, QuatMax.qnorm_mul,
          QuatMax.qnorm_conj, ha_norm, hD_norm]
        push_cast; ring
      · dsimp [f]
        rw [QuatMax.ofSub_toSub hb_sub, ← mul_assoc, QuatMax.mul_conj_self, ha_norm,
          ← hC_pD, QuatMax.toSub_ofSub]
    · intro a₁ _ a₂ _ heq
      exact (Prod.mk.injEq _ _ _ _ |>.mp heq).1
    · rintro ⟨a₀, b₀⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product] at hab
      rcases hab with ⟨⟨ha_mem, _⟩, hab_eq⟩
      refine ⟨a₀, ha_mem, ?_⟩
      simp only [Prod.mk.injEq, true_and]
      have ha_norm : (QuatMax.ofSub a₀).qnorm = (p : ℤ) := by
        rw [QuatMax.qnorm_ofSub]; exact mem_sol1133_iff.mp ha_mem
      have ha_ne : QuatMax.ofSub a₀ ≠ 0 :=
        QuatMax.qnorm_pos_iff.mp (by rw [ha_norm]; exact hp_pos)
      have hAB : QuatMax.ofSub a₀ * QuatMax.ofSub b₀ = QuatMax.ofSub c := by
        calc QuatMax.ofSub a₀ * QuatMax.ofSub b₀
            = QuatMax.ofSub (f (a₀, b₀)) :=
                (QuatMax.ofSub_toSub (QuatMax.isSub_mul (QuatMax.isSub_ofSub _)
                  (QuatMax.isSub_ofSub _))).symm
          _ = QuatMax.ofSub c := by rw [hab_eq]
      have hAB' : QuatMax.ofSub a₀ * QuatMax.ofSub b₀ =
          QuatMax.ofSub a₀ * ((QuatMax.ofSub a₀).conj * D) := by
        rw [hAB, hC_pD, ← mul_assoc, QuatMax.mul_conj_self, ha_norm]
      have hB_eq : QuatMax.ofSub b₀ = (QuatMax.ofSub a₀).conj * D :=
        sub_eq_zero.mp
          (QuatMax.eq_zero_of_mul_left_eq_zero ha_ne (by rw [mul_sub, hAB', sub_self]))
      rw [← hB_eq, QuatMax.toSub_ofSub]
  -- Biject `{c ∈ sol1133 (p^(k+2)) | P_div c}` with `sol1133 (p^k)` preserving `quatEps`!
  have hsum_div :
      ∑ c ∈ (sol1133 (p ^ (k + 2))).filter P_div, quatEps c =
        ∑ d ∈ sol1133 (p ^ k), quatEps d := by
    symm
    refine Finset.sum_bij
      (fun d _ ↦ ((p : ℤ) * d.1, (p : ℤ) * d.2.1, (p : ℤ) * d.2.2.1, (p : ℤ) * d.2.2.2))
      ?_ ?_ ?_ ?_
    · intro d hd
      rw [mem_sol1133_iff] at hd
      simp only [Finset.mem_filter, mem_sol1133_iff, P_div]
      refine ⟨by push_cast at hd ⊢; linear_combination (p : ℤ) ^ 2 * hd, ?_⟩
      exact (hφ_ker _).mpr ⟨⟨d.1, rfl⟩, ⟨d.2.1, rfl⟩, ⟨d.2.2.1, rfl⟩, ⟨d.2.2.2, rfl⟩⟩
    · intro d₁ _ d₂ _ heq
      have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rcases d₁ with ⟨a1, a2, a3, a4⟩
      rcases d₂ with ⟨b1, b2, b3, b4⟩
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨mul_left_cancel₀ hp_ne heq.1, mul_left_cancel₀ hp_ne heq.2.1,
        mul_left_cancel₀ hp_ne heq.2.2.1, mul_left_cancel₀ hp_ne heq.2.2.2⟩
    · intro c hc
      simp only [Finset.mem_filter, mem_sol1133_iff, P_div] at hc
      obtain ⟨⟨d1, hd1⟩, ⟨d2, hd2⟩, ⟨d3, hd3⟩, ⟨d4, hd4⟩⟩ := (hφ_ker c).mp hc.2
      refine ⟨(d1, d2, d3, d4), ?_, ?_⟩
      · rw [mem_sol1133_iff]
        have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
        apply mul_left_cancel₀ hp2_ne
        have hc1 := hc.1
        rw [hd1, hd2, hd3, hd4] at hc1
        push_cast at hc1 ⊢
        linear_combination hc1
      · rcases c with ⟨c1, c2, c3, c4⟩
        dsimp at hd1 hd2 hd3 hd4
        simp [hd1, hd2, hd3, hd4]
    · intro d _
      unfold quatEps
      dsimp
      have hp_eq : (p : ℤ) = 2 * ((p : ℤ) / 2) + 1 := by
        have := Int.mul_ediv_add_emod (p : ℤ) 2; omega
      have hdiff :
          ((p : ℤ) * d.2.2.1 + (p : ℤ) * d.2.2.2) - (d.2.2.1 + d.2.2.2) =
            2 * (((p : ℤ) / 2) * (d.2.2.1 + d.2.2.2)) := by
        calc ((p : ℤ) * d.2.2.1 + (p : ℤ) * d.2.2.2) - (d.2.2.1 + d.2.2.2)
            = ((p : ℤ) - 1) * (d.2.2.1 + d.2.2.2) := by ring
          _ = 2 * (((p : ℤ) / 2) * (d.2.2.1 + d.2.2.2)) := by
                have hsub : (p : ℤ) - 1 = 2 * ((p : ℤ) / 2) := by linarith
                rw [hsub]; ring
      split_ifs with h1 h2 h2 <;> omega
  -- Assemble `16 * a_p * a_{p^{k+1}} = 16 * a_{p^{k+2}} + 16 * p * a_{p^k}`!
  have h16 :
      (4 * x024An p) * (4 * x024An (p ^ (k + 1))) =
        4 * (4 * x024An (p ^ (k + 2))) + 4 * (p : ℤ) * (4 * x024An (p ^ k)) := by
    rw [hsum_p, hsum_k1, hsum_k2, hsum_k, Finset.sum_mul_sum, ← Finset.sum_product']
    have hcongr :
        ∑ ab ∈ sol1133 p ×ˢ sol1133 (p ^ (k + 1)), quatEps ab.1 * quatEps ab.2 =
          ∑ ab ∈ sol1133 p ×ˢ sol1133 (p ^ (k + 1)), quatEps (f ab) := by
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [Finset.mem_product, mem_sol1133_iff, mem_sol1133_iff] at hab
      exact (QuatMax.quatEps_toSub_mul
        (by rw [hab.1]; omega) (by rw [hab.2]; have := hpow_odd (k + 1); omega)).symm
    rw [hcongr, ← Finset.sum_fiberwise_of_maps_to hf_maps]
    have hcard_p : ((sol1133 p).card : ℤ) = 4 + 4 * (p : ℤ) := by
      have := r1133_prime_eq hp hp2 hp3
      unfold r1133 at this
      linarith
    have hfib_val :
        ∀ c ∈ sol1133 (p ^ (k + 2)),
          ∑ ab ∈ (sol1133 p ×ˢ sol1133 (p ^ (k + 1))).filter (fun x ↦ f x = c), quatEps (f ab) =
            4 * quatEps c + (if P_div c then 4 * (p : ℤ) * quatEps c else 0) := by
      intro c hc
      have hconst :
          ∑ ab ∈ (sol1133 p ×ˢ sol1133 (p ^ (k + 1))).filter (fun x ↦ f x = c), quatEps (f ab) =
            (((sol1133 p ×ˢ sol1133 (p ^ (k + 1))).filter (fun x ↦ f x = c)).card : ℤ) *
              quatEps c := by
        calc ∑ ab ∈ (sol1133 p ×ˢ sol1133 (p ^ (k + 1))).filter (fun x ↦ f x = c), quatEps (f ab)
            = ∑ _ab ∈ (sol1133 p ×ˢ sol1133 (p ^ (k + 1))).filter (fun x ↦ f x = c), quatEps c :=
                Finset.sum_congr rfl fun ab hab ↦ by
                  rw [Finset.mem_filter] at hab; rw [hab.2]
          _ = _ := by simp
      rw [hconst]
      by_cases hP : P_div c
      · simp only [hP, ↓reduceIte]
        rw [hfib_div c hc hP, hcard_p]; ring
      · simp only [hP, ↓reduceIte]
        rw [hfib_prim c hc hP]; push_cast; ring
    rw [Finset.sum_congr rfl hfib_val, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, ← Finset.mul_sum, hsum_div]
  linarith

@[simp]
theorem x024An_two_pow_succ (k : ℕ) : x024An (2 ^ (k + 1)) = 0 := by
  rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring, x024An_two_mul]

@[simp]
theorem x024An_three_pow (k : ℕ) : x024An (3 ^ k) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 ^ (k + 1) = 3 * 3 ^ k by ring, x024An_three_mul, ih, pow_succ]
    ring

private theorem exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, 1 ≤ m ∧ ¬ (p ∣ m) ∧ n = p ^ k * m := by
  intro n
  refine Nat.strong_induction_on n fun n ih hn ↦ ?_
  by_cases hd : p ∣ n
  · obtain ⟨n', rfl⟩ := hd
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hn'_pos : 1 ≤ n' := by
      by_contra h0; push Not at h0
      have : n' = 0 := by omega
      subst this; omega
    have hn'_lt : p * n' > n' := by nlinarith
    obtain ⟨k', m, hm_pos, hnot, rfl⟩ := ih n' hn'_lt hn'_pos
    exact ⟨k' + 1, m, hm_pos, hnot, by ring⟩
  · exact ⟨0, n, hn, hd, by simp⟩

/-- **Euler-Product Uniqueness Criterion for `x024An`**:
Any arithmetic function `g : ℕ → ℤ` satisfying coprime multiplicativity, the bad-prime values at
`p = 2, 3`, agreement with `x024An p` on good primes `p ≥ 5`, and the weight-`2` Hecke recurrence
`g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - p * g (p ^ k)` on good primes `p ≥ 5` agrees identically
with `x024An n` for every `n ≥ 1`. -/
theorem x024An_eq_of_euler_recurrence (g : ℕ → ℤ)
    (hg1 : g 1 = 1)
    (hg_cop : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n)
    (hg2 : ∀ k : ℕ, g (2 ^ (k + 1)) = 0)
    (hg3 : ∀ k : ℕ, g (3 ^ k) = (-1 : ℤ) ^ k)
    (hg_prime : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → g p = x024An p)
    (hg_rec : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → ∀ k : ℕ,
      g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - (p : ℤ) * g (p ^ k)) :
    ∀ {n : ℕ}, n ≠ 0 → x024An n = g n := by
  have hppow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, x024An (p ^ k) = g (p ^ k) := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      intro k
      cases k with
      | zero => simp [hg1]
      | succ k => rw [x024An_two_pow_succ, hg2]
    by_cases hp3 : p = 3
    · subst hp3
      intro k
      rw [x024An_three_pow, hg3]
    · intro k
      refine Nat.strong_induction_on k fun k ih ↦ ?_
      match k with
      | 0 => simp [hg1]
      | 1 => simp [(hg_prime hp hp2 hp3).symm]
      | m + 2 =>
        rw [x024An_prime_pow_succ_succ hp hp2 hp3 m, hg_rec hp hp2 hp3 m,
          ← hg_prime hp hp2 hp3, ih (m + 1) (by omega), ih m (by omega)]
  intro n
  refine Nat.strong_induction_on n fun n ih hn0 ↦ ?_
  by_cases hn1 : n = 1
  · subst hn1; simp [hg1]
  · have hn_ge2 : 2 ≤ n := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    obtain ⟨k, m, hm_pos, hnot_dvd, hfac⟩ := exists_prime_pow_mul_not_dvd hp n (by omega)
    have hk_pos : 1 ≤ k := by
      by_contra hk0; push Not at hk0
      have hk_zero : k = 0 := by omega
      rw [hk_zero, pow_zero, one_mul] at hfac
      exact hnot_dvd (hfac ▸ Nat.minFac_dvd n)
    have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
    by_cases hm1 : m = 1
    · rw [hfac, hm1, mul_one]
      exact hppow hp k
    · have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := by
        rw [hfac]
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
      rw [hfac, x024An_mul_of_coprime hcop, hg_cop hcop, hppow hp k,
        ih m hm_lt (by omega)]

end QuaternionHeckeMultiplicativity


section PrimaryTorsionDecomposition

/-- The `p`-primary torsion subgroup `A[p^∞] = {a ∈ A | ∃ k : ℕ, (p ^ k) • a = 0}` of an additive
abelian group `A`. -/
def primaryTorsionSubgroup (A : Type*) [AddCommGroup A] (p : ℕ) : AddSubgroup A where
  carrier := {a : A | ∃ k : ℕ, (p ^ k) • a = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro a b ⟨ka, ha⟩ ⟨kb, hb⟩
    refine ⟨ka + kb, ?_⟩
    have ha0 : (p ^ (ka + kb)) • a = 0 := by
      rw [pow_add, mul_comm (p ^ ka) (p ^ kb), mul_smul, ha, smul_zero]
    have hb0 : (p ^ (ka + kb)) • b = 0 := by
      rw [pow_add, mul_smul, hb, smul_zero]
    rw [smul_add, ha0, hb0, add_zero]
  neg_mem' := by
    rintro a ⟨k, ha⟩
    exact ⟨k, by rw [smul_neg, ha, neg_zero]⟩

/-- Every element of a finite `p`-primary torsion subgroup (`p` prime) has order dividing a power
of `p`, so `Nat.card (primaryTorsionSubgroup A p) = p ^ padicValNat p (Nat.card (primaryTorsionSubgroup A p))`. -/
theorem card_primaryTorsionSubgroup_eq_pow_padicValNat (A : Type*) [AddCommGroup A]
    (p : ℕ) [hp : Fact p.Prime] [Finite (primaryTorsionSubgroup A p)] :
    Nat.card (primaryTorsionSubgroup A p) =
      p ^ padicValNat p (Nat.card (primaryTorsionSubgroup A p)) := by
  let _ : Fintype (primaryTorsionSubgroup A p) := Fintype.ofFinite _
  set N := Nat.card (primaryTorsionSubgroup A p)
  have hN_pos : 0 < N := Nat.card_pos
  have honly_p : ∀ q : ℕ, q.Prime → q ∣ N → q = p := by
    intro q hq hqN
    let _ : Fact q.Prime := ⟨hq⟩
    have hqN' : q ∣ Fintype.card (primaryTorsionSubgroup A p) := by
      have hcard_eq : N = Fintype.card (primaryTorsionSubgroup A p) := Nat.card_eq_fintype_card
      rwa [← hcard_eq]
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := primaryTorsionSubgroup A p) q hqN'
    obtain ⟨k, hk⟩ := x.2
    have hxk : (p ^ k) • x = 0 := Subtype.ext hk
    have hdvd : q ∣ p ^ k := by
      rw [← hx]
      exact addOrderOf_dvd_of_nsmul_eq_zero hxk
    exact (hp.1.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one
  have hcop : N / p ^ padicValNat p N = 1 := by
    by_contra hne1
    have hpos_div : 0 < N / p ^ padicValNat p N :=
      Nat.div_pos (Nat.le_of_dvd hN_pos pow_padicValNat_dvd) (pow_pos hp.1.pos _)
    let q := (N / p ^ padicValNat p N).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hne1
    have hq_dvd_div : q ∣ N / p ^ padicValNat p N := Nat.minFac_dvd _
    have hq_dvd_N : q ∣ N :=
      dvd_trans hq_dvd_div ⟨p ^ padicValNat p N, (Nat.div_mul_cancel pow_padicValNat_dvd).symm⟩
    have hqp : q = p := honly_p q hq_prime hq_dvd_N
    rw [hqp] at hq_dvd_div
    obtain ⟨t, ht⟩ := hq_dvd_div
    have hmul : p ^ (padicValNat p N + 1) ∣ N := by
      refine ⟨t, ?_⟩
      have h1 := (Nat.div_mul_cancel (pow_padicValNat_dvd (p := p) (n := N))).symm
      rw [ht] at h1
      linarith [show p * t * p ^ padicValNat p N = p ^ (padicValNat p N + 1) * t by ring]
    exact absurd (padicValNat_dvd_iff_le hN_pos.ne' |>.mp hmul) (by omega)
  have hmul := Nat.div_mul_cancel (pow_padicValNat_dvd (p := p) (n := N))
  rw [hcop, one_mul] at hmul
  exact hmul.symm

/-- If `Finite (primaryTorsionSubgroup A p)` (`p` prime), then `primaryTorsionSubgroup A p = ⊥`
if and only if `padicValNat p (Nat.card (primaryTorsionSubgroup A p)) = 0`. -/
theorem primaryTorsionSubgroup_eq_bot_iff_padicValNat_eq_zero (A : Type*) [AddCommGroup A]
    (p : ℕ) [hp : Fact p.Prime] [Finite (primaryTorsionSubgroup A p)] :
    primaryTorsionSubgroup A p = ⊥ ↔
      padicValNat p (Nat.card (primaryTorsionSubgroup A p)) = 0 := by
  constructor
  · intro hbot
    have hcard1 : Nat.card (primaryTorsionSubgroup A p) = 1 := by
      rw [hbot]
      exact Nat.card_unique
    rw [hcard1, padicValNat_one_right]
  · intro hv0
    have hcard1 : Nat.card (primaryTorsionSubgroup A p) = 1 := by
      rw [card_primaryTorsionSubgroup_eq_pow_padicValNat A p, hv0, pow_zero]
    have hsub : Subsingleton (primaryTorsionSubgroup A p) :=
      (Nat.card_eq_one_iff_unique.mp hcard1).1
    ext a
    rw [AddSubgroup.mem_bot]
    constructor
    · intro ha
      have hEq : (⟨a, ha⟩ : primaryTorsionSubgroup A p) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val hEq
    · rintro rfl
      exact (primaryTorsionSubgroup A p).zero_mem

/-- **Unconditional Finiteness and Primary Cardinality Formula for Torsion Abelian Groups**:
If every element of an additive abelian group `A` has finite order (`∀ a : A, IsOfFinAddOrder a`),
every `p`-primary subgroup `A[p^∞]` is finite, and `padicValNat p #(A[p^∞]) = 0` outside a finite
set of primes `p`, then `A` itself is finite, `#A = ∏ᶠ p : Nat.Primes, #(A[p^∞])`, and
`padicValNat p (#A) = padicValNat p #(A[p^∞])` for every prime `p`. -/
theorem finite_and_card_eq_finprod_primary_of_forall_isOfFinAddOrder
    (A : Type*) [AddCommGroup A]
    (htors : ∀ a : A, IsOfFinAddOrder a)
    (hfin : ∀ (p : ℕ), p.Prime → Finite (primaryTorsionSubgroup A p))
    (hsupp : {p : Nat.Primes |
      @padicValNat p.1 (Nat.card (primaryTorsionSubgroup A p.1)) ≠ 0}.Finite) :
    Finite A ∧
      Nat.card A = (∏ᶠ p : Nat.Primes, Nat.card (primaryTorsionSubgroup A p.1)) ∧
      ∀ (p : ℕ) [Fact p.Prime],
        padicValNat p (Nat.card A) = padicValNat p (Nat.card (primaryTorsionSubgroup A p)) := by
  classical
  let S : Finset Nat.Primes := hsupp.toFinset
  have hbot_outside : ∀ q : Nat.Primes, q ∉ S → primaryTorsionSubgroup A q.1 = ⊥ := by
    intro q hqS
    let _ : Fact q.1.Prime := ⟨q.2⟩
    have _ : Finite (primaryTorsionSubgroup A q.1) := hfin q.1 q.2
    have hv0 : padicValNat q.1 (Nat.card (primaryTorsionSubgroup A q.1)) = 0 := by
      by_contra hne
      exact hqS (hsupp.mem_toFinset.mpr hne)
    exact (primaryTorsionSubgroup_eq_bot_iff_padicValNat_eq_zero A q.1).mpr hv0
  let sumHom : (∀ q : S, primaryTorsionSubgroup A q.1.1) →+ A :=
    { toFun := fun b ↦ ∑ q : S, (b q).1
      map_zero' := by simp
      map_add' := fun b₁ b₂ ↦ by simp [Finset.sum_add_distrib] }
  -- Injectivity via prime-power coprimality Bezout annihilation.
  have hinj : Function.Injective sumHom := by
    intro b₁ b₂ hEq
    rw [← sub_eq_zero, ← map_sub] at hEq
    suffices h0 : ∀ b : (∀ q : S, primaryTorsionSubgroup A q.1.1), sumHom b = 0 → b = 0 by
      exact sub_eq_zero.mp (h0 (b₁ - b₂) hEq)
    intro b hb0
    funext q₀
    obtain ⟨k₀, hk₀⟩ := (b q₀).2
    choose k_fn hk_fn using fun q : S ↦ (b q).2
    let M : ℕ := ∏ q ∈ Finset.univ.erase q₀, q.1.1 ^ k_fn q
    have hM_kill_other : ∀ q ∈ Finset.univ.erase q₀, M • (b q).1 = 0 := by
      intro q hq
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r : S ↦ r.1.1 ^ k_fn r) hq
      change (∏ r ∈ Finset.univ.erase q₀, r.1.1 ^ k_fn r) • (b q).1 = 0
      rw [hc, mul_comm, mul_smul, hk_fn q, smul_zero]
    have hM_sum : M • sumHom b = M • (b q₀).1 := by
      change M • (∑ q : S, (b q).1) = M • (b q₀).1
      rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
      have hrest : (∑ q ∈ Finset.univ.erase q₀, M • (b q).1) = 0 :=
        Finset.sum_eq_zero hM_kill_other
      rw [hrest, add_zero]
    have hM_b₀ : M • (b q₀).1 = 0 := by
      rw [← hM_sum, hb0, smul_zero]
    have hcop : Nat.Coprime (q₀.1.1 ^ k₀) M := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne_sub : q ≠ q₀ := Finset.ne_of_mem_erase hq
      have hne_nat : q.1.1 ≠ q₀.1.1 := fun h ↦ hne_sub (Subtype.ext (Subtype.ext h))
      exact ((q₀.1.2.coprime_iff_not_dvd.mpr fun hdvd ↦
        hne_nat ((q.1.2.eq_one_or_self_of_dvd q₀.1.1 hdvd).resolve_left q₀.1.2.ne_one).symm).pow_left
        k₀).pow_right (k_fn q)
    have hbez := Nat.gcd_eq_gcd_ab (q₀.1.1 ^ k₀) M
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    apply Subtype.ext
    change (b q₀).1 = 0
    calc (b q₀).1 = (1 : ℤ) • (b q₀).1 := (one_zsmul _).symm
      _ = ((q₀.1.1 ^ k₀ : ℕ) * Nat.gcdA (q₀.1.1 ^ k₀) M +
            (M : ℕ) * Nat.gcdB (q₀.1.1 ^ k₀) M) • (b q₀).1 := by rw [← hbez]
      _ = Nat.gcdA (q₀.1.1 ^ k₀) M • ((q₀.1.1 ^ k₀) • (b q₀).1) +
            Nat.gcdB (q₀.1.1 ^ k₀) M • (M • (b q₀).1) := by
            rw [add_zsmul, mul_comm ((q₀.1.1 ^ k₀ : ℕ) : ℤ), mul_zsmul, natCast_zsmul,
              mul_comm ((M : ℕ) : ℤ), mul_zsmul, natCast_zsmul]
      _ = 0 := by rw [hk₀, hM_b₀, smul_zero, smul_zero, add_zero]
  -- Surjectivity by strong induction on an annihilating positive integer `n` (`n • a = 0`).
  have hsurj : Function.Surjective sumHom := by
    have hind : ∀ n : ℕ, 0 < n → ∀ a : A, n • a = 0 → ∃ b, sumHom b = a := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn_pos a hna
        by_cases hn1 : n = 1
        · subst hn1
          rw [one_nsmul] at hna
          exact ⟨0, by rw [map_zero, hna]⟩
        · let p := n.minFac
          have hp : p.Prime := Nat.minFac_prime hn1
          let _ : Fact p.Prime := ⟨hp⟩
          let k := padicValNat p n
          have hp_dvd : p ∣ n := Nat.minFac_dvd n
          have hk_pos : 0 < k := by
            have hne0 : k ≠ 0 :=
              (padicValNat.eq_zero_iff.not.mpr (by push Not; exact ⟨hp.ne_one, hn_pos.ne', hp_dvd⟩))
            omega
          have hpk_dvd : p ^ k ∣ n := pow_padicValNat_dvd
          let m := n / p ^ k
          have hnm : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
          have hm_pos : 0 < m := by
            refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
            have h0 : p ^ k * 0 = n := hm0 ▸ hnm
            rw [mul_zero] at h0
            exact hn_pos.ne' h0.symm
          have hm_lt : m < n := by
            have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
            nlinarith
          have hp_not_dvd_m : ¬ p ∣ m := by
            rintro ⟨t, ht⟩
            have hmul : p ^ (k + 1) ∣ n := ⟨t, by rw [← hnm, ht]; ring⟩
            exact absurd ((padicValNat_dvd_iff_le hn_pos.ne').mp hmul) (by omega)
          have hcop : Nat.Coprime (p ^ k) m :=
            (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left k
          let u := Nat.gcdA (p ^ k) m
          let v := Nat.gcdB (p ^ k) m
          have hbez : (1 : ℤ) = (p ^ k : ℕ) * u + (m : ℕ) * v := by
            have h := Nat.gcd_eq_gcd_ab (p ^ k) m
            rwa [hcop.gcd_eq_one, Nat.cast_one] at h
          let a_p : A := (((m : ℕ) : ℤ) * v) • a
          let a_m : A := (((p ^ k : ℕ) : ℤ) * u) • a
          have ha_decomp : a = a_p + a_m := by
            calc a = (1 : ℤ) • a := (one_zsmul a).symm
              _ = (((p ^ k : ℕ) : ℤ) * u + ((m : ℕ) : ℤ) * v) • a := by rw [← hbez]
              _ = a_p + a_m := by rw [add_zsmul, add_comm]
          have hap_mem : a_p ∈ primaryTorsionSubgroup A p := by
            refine ⟨k, ?_⟩
            dsimp [a_p]
            rw [← natCast_zsmul, ← mul_zsmul]
            have hmul_z : (p : ℤ) ^ k * ((m : ℤ) * v) = v * (n : ℤ) := by
              rw [← hnm]; push_cast; ring
            push_cast
            rw [hmul_z, mul_zsmul, natCast_zsmul, hna, smul_zero]
          have ham_zero : m • a_m = 0 := by
            dsimp [a_m]
            rw [← natCast_zsmul, ← mul_zsmul]
            have hmul_z : (m : ℤ) * ((p : ℤ) ^ k * u) = u * (n : ℤ) := by
              rw [← hnm]; push_cast; ring
            rw [hmul_z, mul_zsmul, natCast_zsmul, hna, smul_zero]
          obtain ⟨b_m, hbm⟩ := ih m hm_lt hm_pos a_m ham_zero
          let q_p : Nat.Primes := ⟨p, hp⟩
          by_cases hqS : q_p ∈ S
          · let b_p : ∀ q : S, primaryTorsionSubgroup A q.1.1 :=
              fun q ↦ if h : q = ⟨q_p, hqS⟩ then h ▸ ⟨a_p, hap_mem⟩ else 0
            have hbp_sum : sumHom b_p = a_p := by
              change (∑ q : S, (b_p q).1) = a_p
              rw [Finset.sum_eq_single ⟨q_p, hqS⟩]
              · simp [b_p]
              · intro q _ hne
                simp [b_p, hne]
              · intro hnot
                exact (hnot (Finset.mem_univ _)).elim
            exact ⟨b_p + b_m, by rw [map_add, hbp_sum, hbm, ha_decomp]⟩
          · have hap0 : a_p = 0 := by
              have hbot := hbot_outside q_p hqS
              rw [hbot, AddSubgroup.mem_bot] at hap_mem
              exact hap_mem
            rw [hap0, zero_add] at ha_decomp
            exact ⟨b_m, by rw [hbm, ← ha_decomp]⟩
    intro a
    obtain ⟨n, hn_pos, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htors a)
    exact hind n hn_pos a hna
  let equivA : (∀ q : S, primaryTorsionSubgroup A q.1.1) ≃+ A :=
    AddEquiv.ofBijective sumHom ⟨hinj, hsurj⟩
  have hfin_pi : Finite (∀ q : S, primaryTorsionSubgroup A q.1.1) := by
    have : ∀ q : S, Finite (primaryTorsionSubgroup A q.1.1) := fun q ↦ hfin q.1.1 q.1.2
    infer_instance
  have hfinA : Finite A := Finite.of_equiv _ equivA.toEquiv
  have hcard_S : Nat.card A = ∏ q : S, Nat.card (primaryTorsionSubgroup A q.1.1) := by
    let _ : ∀ q : S, Fintype (primaryTorsionSubgroup A q.1.1) :=
      fun q ↦ Fintype.ofFinite _
    rw [← Nat.card_congr equivA.toEquiv, Nat.card_pi]
  have hmulSupp_sub :
      (Function.mulSupport fun q : Nat.Primes ↦ Nat.card (primaryTorsionSubgroup A q.1)) ⊆
        (S : Set Nat.Primes) := by
    intro q hq_ne1
    rw [Function.mem_mulSupport] at hq_ne1
    by_contra hq_notS
    have hbot := hbot_outside q hq_notS
    have h1 : Nat.card (primaryTorsionSubgroup A q.1) = 1 := by
      rw [hbot]; exact Nat.card_unique
    exact hq_ne1 h1
  have hcard_finprod :
      Nat.card A = ∏ᶠ q : Nat.Primes, Nat.card (primaryTorsionSubgroup A q.1) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hmulSupp_sub, hcard_S]
    exact Finset.prod_coe_sort S
      (fun q : Nat.Primes ↦ Nat.card (primaryTorsionSubgroup A q.1))
  refine ⟨hfinA, hcard_finprod, fun p hp_fact ↦ ?_⟩
  let q₀ : Nat.Primes := ⟨p, hp_fact.1⟩
  have _ : Finite (primaryTorsionSubgroup A p) := hfin p hp_fact.1
  have hcard_S' : Nat.card A = ∏ q ∈ S, Nat.card (primaryTorsionSubgroup A q.1) :=
    hcard_S.trans (Finset.prod_coe_sort S
      (fun q : Nat.Primes ↦ Nat.card (primaryTorsionSubgroup A q.1)))
  rw [hcard_S']
  have hpadic_prod :
      ∀ (T : Finset Nat.Primes),
        padicValNat p (∏ q ∈ T, Nat.card (primaryTorsionSubgroup A q.1)) =
          ∑ q ∈ T, padicValNat p (Nat.card (primaryTorsionSubgroup A q.1)) := by
    intro T
    induction T using Finset.cons_induction with
    | empty => simp
    | cons r T hr ih =>
      have hr_ne : Nat.card (primaryTorsionSubgroup A r.1) ≠ 0 := by
        have _ : Finite (primaryTorsionSubgroup A r.1) := hfin r.1 r.2
        exact Nat.card_pos.ne'
      have hT_ne : (∏ q ∈ T, Nat.card (primaryTorsionSubgroup A q.1)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_
        have _ : Finite (primaryTorsionSubgroup A q.1) := hfin q.1 q.2
        exact Nat.card_pos.ne'
      rw [Finset.prod_cons, padicValNat.mul hr_ne hT_ne, Finset.sum_cons, ih]
  rw [hpadic_prod S]
  by_cases hq₀S : q₀ ∈ S
  · rw [Finset.sum_eq_single q₀]
    · intro q hqS hne
      let _ : Fact q.1.Prime := ⟨q.2⟩
      have _ : Finite (primaryTorsionSubgroup A q.1) := hfin q.1 q.2
      rw [card_primaryTorsionSubgroup_eq_pow_padicValNat A q.1, padicValNat.pow]
      have hne_nat : p ≠ q.1 := fun h ↦ hne (Subtype.ext h.symm)
      rw [padicValNat_primes hne_nat, mul_zero]
    · intro hnot
      exact (hnot hq₀S).elim
  · rw [Finset.sum_eq_zero]
    · have hbot := hbot_outside q₀ hq₀S
      have h1 : Nat.card (primaryTorsionSubgroup A p) = 1 := by
        change Nat.card (primaryTorsionSubgroup A q₀.1) = 1
        rw [hbot]; exact Nat.card_unique
      rw [h1, padicValNat_one_right]
    · intro q hqS
      have hne : q ≠ q₀ := fun h ↦ hq₀S (h ▸ hqS)
      let _ : Fact q.1.Prime := ⟨q.2⟩
      have _ : Finite (primaryTorsionSubgroup A q.1) := hfin q.1 q.2
      rw [card_primaryTorsionSubgroup_eq_pow_padicValNat A q.1, padicValNat.pow]
      have hne_nat : p ≠ q.1 := fun h ↦ hne (Subtype.ext h.symm)
      rw [padicValNat_primes hne_nat, mul_zero]


end PrimaryTorsionDecomposition

section SplitCubicHalvingObstruction

/-- Monic split-cubic Weierstrass curve `y² = (x - e₁)(x - e₂)(x - e₃)` over any commutative ring `R`,
matching the Weierstrass coefficients `(0, -(e₁ + e₂ + e₃), 0, e₁ e₂ + e₂ e₃ + e₃ e₁, -(e₁ e₂ e₃))`. -/
def splitCubicCurve {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(e₁ + e₂ + e₃)
  a₃ := 0
  a₄ := e₁ * e₂ + e₂ * e₃ + e₃ * e₁
  a₆ := -(e₁ * e₂ * e₃)

@[simp]
theorem splitCubicCurve_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e₁ e₂ e₃ : R) :
    (splitCubicCurve e₁ e₂ e₃).map f = splitCubicCurve (f e₁) (f e₂) (f e₃) := by
  ext <;> simp [splitCubicCurve]

theorem splitCubicCurve_baseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (e₁ e₂ e₃ : R) :
    (splitCubicCurve e₁ e₂ e₃).baseChange S =
      splitCubicCurve (algebraMap R S e₁) (algebraMap R S e₂) (algebraMap R S e₃) :=
  splitCubicCurve_map (algebraMap R S) e₁ e₂ e₃

theorem splitCubicCurve_Δ {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    (splitCubicCurve e₁ e₂ e₃).Δ =
      16 * (e₂ - e₁) ^ 2 * (e₃ - e₂) ^ 2 * (e₃ - e₁) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, splitCubicCurve]
  ring

theorem splitCubicCurve_c₄ {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    (splitCubicCurve e₁ e₂ e₃).c₄ =
      16 * ((e₂ - e₁) ^ 2 + (e₃ - e₂) * (e₃ - e₁)) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, splitCubicCurve]
  ring

theorem splitCubicCurve_isElliptic {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (splitCubicCurve e₁ e₂ e₃).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [splitCubicCurve_Δ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 hchar
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 (sub_ne_zero.mpr h₁₂.symm)))
    (pow_ne_zero 2 (sub_ne_zero.mpr h₂₃.symm))) (pow_ne_zero 2 (sub_ne_zero.mpr h₃₁))

theorem splitCubicCurve_equation_iff {F : Type*} [Field F] (e₁ e₂ e₃ x y : F) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Equation x y ↔
      y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [splitCubicCurve]
  constructor <;> intro h <;> linear_combination h

theorem splitCubicCurve_nonsingular_iff {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) (x y : F) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Nonsingular x y ↔
      y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  have : (splitCubicCurve e₁ e₂ e₃).IsElliptic :=
    splitCubicCurve_isElliptic hchar h₁₂ h₂₃ h₃₁
  rw [← splitCubicCurve_equation_iff, equation_iff_nonsingular]

/-- First rational `2`-torsion point `(e₁, 0)` on `splitCubicCurve e₁ e₂ e₃`. -/
def splitCubicRootPt₁ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Point :=
  Point.some e₁ 0 ((splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ e₁ 0).mpr (by ring))

/-- Second rational `2`-torsion point `(e₂, 0)` on `splitCubicCurve e₁ e₂ e₃`. -/
def splitCubicRootPt₂ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Point :=
  Point.some e₂ 0 ((splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ e₂ 0).mpr (by ring))

/-- Third rational `2`-torsion point `(e₃, 0)` on `splitCubicCurve e₁ e₂ e₃`. -/
def splitCubicRootPt₃ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.Point :=
  Point.some e₃ 0 ((splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ e₃ 0).mpr (by ring))

theorem two_nsmul_splitCubicRootPt₁ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (2 : ℕ) • splitCubicRootPt₁ hchar h₁₂ h₂₃ h₃₁ = 0 := by
  rw [two_nsmul]
  dsimp [splitCubicRootPt₁]
  exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, splitCubicCurve])

theorem two_nsmul_splitCubicRootPt₂ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (2 : ℕ) • splitCubicRootPt₂ hchar h₁₂ h₂₃ h₃₁ = 0 := by
  rw [two_nsmul]
  dsimp [splitCubicRootPt₂]
  exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, splitCubicCurve])

theorem two_nsmul_splitCubicRootPt₃ {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (2 : ℕ) • splitCubicRootPt₃ hchar h₁₂ h₂₃ h₃₁ = 0 := by
  rw [two_nsmul]
  dsimp [splitCubicRootPt₃]
  exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, splitCubicCurve])

/-- Duplication `x`-coordinate formula on `splitCubicCurve e₁ e₂ e₃` at any point `(x, y)` with `y ≠ 0`. -/
theorem splitCubicCurve_double_addX {F : Type*} [Field F] [DecidableEq F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (_h₁₂ : e₁ ≠ e₂) (_h₂₃ : e₂ ≠ e₃) (_h₃₁ : e₃ ≠ e₁)
    {x y : F} (_hns : (splitCubicCurve e₁ e₂ e₃).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (splitCubicCurve e₁ e₂ e₃).toAffine.addX x x
        ((splitCubicCurve e₁ e₂ e₃).toAffine.slope x x y y) =
      ((3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
        4 * y ^ 2 * (e₁ + e₂ + e₃ - 2 * x)) / (4 * y ^ 2) := by
  have hnegY : y ≠ (splitCubicCurve e₁ e₂ e₃).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY, splitCubicCurve, zero_mul, sub_zero]
    intro h
    apply hy
    have h2y : (2 : F) * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2y).resolve_left hchar
  have h2y_ne : (2 : F) * y ≠ 0 := mul_ne_zero hchar hy
  have h4y2_ne : (4 : F) * y ^ 2 ≠ 0 := mul_ne_zero (by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero hchar hchar) (pow_ne_zero 2 hy)
  have hslope :
      (splitCubicCurve e₁ e₂ e₃).toAffine.slope x x y y =
        (3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hnegY]
    simp only [WeierstrassCurve.Affine.negY, splitCubicCurve]
    have hden : y - (-y - 0 * x - 0) = 2 * y := by ring
    rw [hden, div_eq_div_iff h2y_ne h2y_ne]
    ring
  rw [hslope]
  simp only [WeierstrassCurve.Affine.addX, splitCubicCurve]
  rw [div_pow, eq_div_iff h4y2_ne]
  have hsq2y : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
  rw [hsq2y]
  have hmul := div_mul_cancel₀
    ((3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2) h4y2_ne
  linear_combination hmul

/-- **Exact `2`-Torsion Halving Criterion on `y² = (x - e₁)(x - e₂)(x - e₃)`**:
Over any field `F` of characteristic `≠ 2`, `(e₁, 0) ∈ 2 · E(F)` if and only if both `e₁ - e₂` and
`e₁ - e₃` are squares in `F`. -/
theorem exists_two_nsmul_eq_splitCubicRootPt₁_iff {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (∃ Q : (splitCubicCurve e₁ e₂ e₃).toAffine.Point,
        (2 : ℕ) • Q = splitCubicRootPt₁ hchar h₁₂ h₂₃ h₃₁) ↔
      (IsSquare (e₁ - e₂) ∧ IsSquare (e₁ - e₃)) := by
  let W := (splitCubicCurve e₁ e₂ e₃).toAffine
  have h4_ne : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero hchar hchar
  constructor
  · rintro ⟨Q, hQ⟩
    rcases Q with _ | ⟨x, y, hns⟩
    · change (2 : ℕ) • (0 : W.Point) = _ at hQ
      rw [smul_zero] at hQ
      dsimp [splitCubicRootPt₁] at hQ
      exact absurd hQ.symm (by simp)
    · have hy_ne : y ≠ 0 := by
        intro hy0
        subst hy0
        have hzero : (2 : ℕ) • (Point.some x 0 hns : W.Point) = 0 := by
          rw [two_nsmul]
          exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, W, splitCubicCurve])
        rw [hzero] at hQ
        dsimp [splitCubicRootPt₁] at hQ
        exact absurd hQ.symm (by simp)
      have hnegY : y ≠ W.negY x y := by
        simp only [WeierstrassCurve.Affine.negY, W, splitCubicCurve, zero_mul, sub_zero]
        intro h
        exact hy_ne ((mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination h)).resolve_left hchar)
      rw [two_nsmul, Point.add_self_of_Y_ne hnegY] at hQ
      dsimp [splitCubicRootPt₁] at hQ
      injection hQ with hx_eq _
      change W.addX x x (W.slope x x y y) = e₁ at hx_eq
      have heq := (splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ x y).mp hns
      have haddX := splitCubicCurve_double_addX hchar h₁₂ h₂₃ h₃₁ hns hy_ne
      change W.addX x x (W.slope x x y y) = _ at haddX
      rw [hx_eq] at haddX
      have h4y2_ne : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hy_ne)
      have hnum0 :
          (3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
            4 * y ^ 2 * (e₁ + e₂ + e₃ - 2 * x) - e₁ * (4 * y ^ 2) = 0 := by
        have h1 :
            ((3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
              4 * y ^ 2 * (e₁ + e₂ + e₃ - 2 * x)) = e₁ * (4 * y ^ 2) := by
          exact (div_eq_iff h4y2_ne).mp haddX.symm
        linear_combination h1
      have hpoly_sq :
          ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) ^ 2 = 0 := by
        calc ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) ^ 2
            = (3 * x ^ 2 - 2 * (e₁ + e₂ + e₃) * x + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
                4 * ((x - e₁) * (x - e₂) * (x - e₃)) * (e₁ + e₂ + e₃ - 2 * x) -
                e₁ * (4 * ((x - e₁) * (x - e₂) * (x - e₃))) := by ring
          _ = 0 := by rw [← heq]; exact hnum0
      have hxe1_sq : (x - e₁) ^ 2 = (e₁ - e₂) * (e₁ - e₃) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hpoly_sq)
      have hx_ne_e₂ : x - e₂ ≠ 0 := by
        intro h0
        have hx2 : x = e₂ := sub_eq_zero.mp h0
        rw [hx2, sub_self, mul_zero, zero_mul] at heq
        exact hy_ne (sq_eq_zero_iff.mp heq)
      have hx_ne_e₃ : x - e₃ ≠ 0 := by
        intro h0
        have hx3 : x = e₃ := sub_eq_zero.mp h0
        rw [hx3, sub_self, mul_zero] at heq
        exact hy_ne (sq_eq_zero_iff.mp heq)
      have hy_sq₁ : y ^ 2 = (e₁ - e₂) * (x - e₃) ^ 2 := by
        calc y ^ 2 = ((x - e₁) ^ 2 + (e₁ - e₂) * (x - e₁)) * (x - e₃) := by
              linear_combination heq
          _ = ((e₁ - e₂) * (e₁ - e₃) + (e₁ - e₂) * (x - e₁)) * (x - e₃) := by rw [hxe1_sq]
          _ = (e₁ - e₂) * (x - e₃) ^ 2 := by ring
      have hy_sq₂ : y ^ 2 = (e₁ - e₃) * (x - e₂) ^ 2 := by
        calc y ^ 2 = ((x - e₁) ^ 2 + (e₁ - e₃) * (x - e₁)) * (x - e₂) := by
              linear_combination heq
          _ = ((e₁ - e₂) * (e₁ - e₃) + (e₁ - e₃) * (x - e₁)) * (x - e₂) := by rw [hxe1_sq]
          _ = (e₁ - e₃) * (x - e₂) ^ 2 := by ring
      refine ⟨⟨y / (x - e₃), ?_⟩, ⟨y / (x - e₂), ?_⟩⟩
      · rw [← sq]; field_simp [hx_ne_e₃]; linear_combination -hy_sq₁
      · rw [← sq]; field_simp [hx_ne_e₂]; linear_combination -hy_sq₂
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    have hu₁_ne : u₁ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu₁; exact sub_ne_zero.mpr h₁₂ hu₁
    have hu₂_ne : u₂ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu₂; exact sub_ne_zero.mpr h₃₁.symm hu₂
    have hu_sum_or_diff : u₁ + u₂ ≠ 0 ∨ u₁ - u₂ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h2u₁ : (2 : F) * u₁ = 0 := by linear_combination hall.1 + hall.2
      exact hu₁_ne ((mul_eq_zero.mp h2u₁).resolve_left hchar)
    -- Choose sign `v₂ ∈ {u₂, -u₂}` so that `u₁ + v₂ ≠ 0`.
    obtain ⟨v₂, hv₂_sq, hv₂_ne, hsum_ne⟩ :
        ∃ v₂ : F, e₁ - e₃ = v₂ * v₂ ∧ v₂ ≠ 0 ∧ u₁ + v₂ ≠ 0 := by
      rcases hu_sum_or_diff with hsum | hdiff
      · exact ⟨u₂, hu₂, hu₂_ne, hsum⟩
      · exact ⟨-u₂, by rw [neg_mul_neg]; exact hu₂, neg_ne_zero.mpr hu₂_ne,
          by simpa [sub_eq_add_neg] using hdiff⟩
    let x₀ : F := e₁ + u₁ * v₂
    let y₀ : F := u₁ * v₂ * (u₁ + v₂)
    have hy₀_ne : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero hu₁_ne hv₂_ne) hsum_ne
    have heq₀ : y₀ ^ 2 = (x₀ - e₁) * (x₀ - e₂) * (x₀ - e₃) := by
      dsimp [x₀, y₀]
      have hx2 : e₁ + u₁ * v₂ - e₂ = u₁ * (u₁ + v₂) := by linear_combination hu₁
      have hx3 : e₁ + u₁ * v₂ - e₃ = v₂ * (u₁ + v₂) := by linear_combination hv₂_sq
      rw [show e₁ + u₁ * v₂ - e₁ = u₁ * v₂ by ring, hx2, hx3]
      ring
    have hns₀ : W.Nonsingular x₀ y₀ :=
      (splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ x₀ y₀).mpr heq₀
    have hnegY₀ : y₀ ≠ W.negY x₀ y₀ := by
      simp only [WeierstrassCurve.Affine.negY, W, splitCubicCurve, zero_mul, sub_zero]
      intro h
      exact hy₀_ne ((mul_eq_zero.mp (show (2 : F) * y₀ = 0 by linear_combination h)).resolve_left hchar)
    have haddX₀ : W.addX x₀ x₀ (W.slope x₀ x₀ y₀ y₀) = e₁ := by
      have h1 := splitCubicCurve_double_addX hchar h₁₂ h₂₃ h₃₁ hns₀ hy₀_ne
      change W.addX x₀ x₀ (W.slope x₀ x₀ y₀ y₀) = _ at h1
      rw [h1]
      have h4y2_ne : 4 * y₀ ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hy₀_ne)
      rw [div_eq_iff h4y2_ne]
      have hsub : ((x₀ - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) ^ 2 = 0 := by
        dsimp [x₀]
        rw [hu₁, hv₂_sq]
        ring
      calc (3 * x₀ ^ 2 - 2 * (e₁ + e₂ + e₃) * x₀ + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) ^ 2 +
            4 * y₀ ^ 2 * (e₁ + e₂ + e₃ - 2 * x₀)
          = e₁ * (4 * y₀ ^ 2) +
              ((x₀ - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) ^ 2 +
              4 * (y₀ ^ 2 - (x₀ - e₁) * (x₀ - e₂) * (x₀ - e₃)) *
                (e₁ + e₂ + e₃ - 2 * x₀ - e₁) := by ring
        _ = e₁ * (4 * y₀ ^ 2) := by rw [hsub, heq₀, sub_self, mul_zero, zero_mul, add_zero, add_zero]
    -- Since `[2](x₀, y₀)` has `x`-coordinate `e₁`, its `y`-coordinate satisfies `y² = 0`, so `y = 0`.
    let Q₀ : W.Point := Point.some x₀ y₀ hns₀
    have h2Q : (2 : ℕ) • Q₀ =
        Point.some _ _ (W.nonsingular_add hns₀ hns₀ fun hxy ↦ hnegY₀ hxy.2) := by
      rw [two_nsmul]
      exact Point.add_self_of_Y_ne hnegY₀
    refine ⟨Q₀, ?_⟩
    rw [h2Q]
    dsimp [splitCubicRootPt₁]
    have hns_dbl := W.nonsingular_add hns₀ hns₀ fun hxy ↦ hnegY₀ hxy.2
    have heq_dbl := (splitCubicCurve_nonsingular_iff hchar h₁₂ h₂₃ h₃₁ _ _).mp hns_dbl
    rw [haddX₀, sub_self, zero_mul, zero_mul] at heq_dbl
    have hy_dbl0 : W.addY x₀ x₀ y₀ (W.slope x₀ x₀ y₀ y₀) = 0 := sq_eq_zero_iff.mp heq_dbl
    congr 1

/-- If `(e₁, 0) ∈ 2 · E(F)` on a finite split-cubic curve `splitCubicCurve e₁ e₂ e₃` (`char F ≠ 2`),
then `E(F)` contains an explicit subgroup isomorphic to `ℤ/4ℤ × ℤ/2ℤ` of cardinality `8`, so
`8 ∣ Nat.card E(F)`. -/
theorem eight_dvd_card_splitCubicCurve_of_halved_root₁ {F : Type*} [Field F] [Fintype F]
    (hchar : (2 : F) ≠ 0) {e₁ e₂ e₃ : F}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (hhalv : IsSquare (e₁ - e₂) ∧ IsSquare (e₁ - e₃)) :
    8 ∣ Nat.card (splitCubicCurve e₁ e₂ e₃).toAffine.Point := by
  let G := (splitCubicCurve e₁ e₂ e₃).toAffine.Point
  have : Finite G := by
    let f_inj : G → Option (F × F)
      | 0 => none
      | Point.some x y _ => some (x, y)
    refine Finite.of_injective f_inj ?_
    rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h
    · rfl
    · simp [f_inj] at h
    · simp [f_inj] at h
    · simp [f_inj] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  obtain ⟨Q, hQ⟩ :=
    (exists_two_nsmul_eq_splitCubicRootPt₁_iff hchar h₁₂ h₂₃ h₃₁).mpr hhalv
  let T₁ := splitCubicRootPt₁ hchar h₁₂ h₂₃ h₃₁
  let T₂ := splitCubicRootPt₂ hchar h₁₂ h₂₃ h₃₁
  have hT₁_ne0 : T₁ ≠ 0 := by dsimp [T₁, splitCubicRootPt₁]; simp
  have hT₂_ne0 : T₂ ≠ 0 := by dsimp [T₂, splitCubicRootPt₂]; simp
  have hT₁_ne_T₂ : T₁ ≠ T₂ := by
    dsimp [T₁, T₂, splitCubicRootPt₁, splitCubicRootPt₂]
    intro h
    injection h with hx _
    exact h₁₂ hx
  have h2T₁ : (2 : ℕ) • T₁ = 0 := two_nsmul_splitCubicRootPt₁ hchar h₁₂ h₂₃ h₃₁
  have h2T₂ : (2 : ℕ) • T₂ = 0 := two_nsmul_splitCubicRootPt₂ hchar h₁₂ h₂₃ h₃₁
  have h4Q : (4 : ℕ) • Q = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_comm, mul_smul, hQ, h2T₁]
  -- Map `ZMod 4 × ZMod 2 →+ G` via `(a, b) ↦ a.val • Q + b.val • T₂`.
  let φ : ZMod 4 × ZMod 2 →+ G :=
    { toFun := fun p ↦ p.1.val • Q + p.2.val • T₂
      map_zero' := by simp
      map_add' := fun p₁ p₂ ↦ by
        have hQ_mod : ∀ n : ℕ, (n % 4) • Q = n • Q := fun n ↦ by
          conv_rhs => rw [← Nat.div_add_mod n 4]
          rw [add_nsmul, mul_comm 4 (n / 4), mul_smul, h4Q, smul_zero, zero_add]
        have hT₂_mod : ∀ n : ℕ, (n % 2) • T₂ = n • T₂ := fun n ↦ by
          conv_rhs => rw [← Nat.div_add_mod n 2]
          rw [add_nsmul, mul_comm 2 (n / 2), mul_smul, h2T₂, smul_zero, zero_add]
        dsimp
        rw [ZMod.val_add, ZMod.val_add, hQ_mod, hT₂_mod, add_nsmul, add_nsmul]
        abel }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    dsimp [φ] at hab
    -- Multiply by `2`: `2 • (a.val • Q + b.val • T₂) = a.val • T₁ = 0`.
    have h2ab : (2 : ℕ) • (a.val • Q + b.val • T₂) = 0 := by rw [hab, smul_zero]
    rw [smul_add, ← mul_smul, mul_comm 2 a.val, mul_smul, hQ,
      ← mul_smul, mul_comm 2 b.val, mul_smul, h2T₂, smul_zero, add_zero] at h2ab
    have ha_lt : a.val < 4 := a.val_lt
    have hb_lt : b.val < 2 := b.val_lt
    interval_cases hva : a.val <;> interval_cases hvb : b.val
    · exact Prod.ext (ZMod.val_injective 4 hva) (ZMod.val_injective 2 hvb)
    · exfalso
      rw [zero_nsmul, zero_add, one_nsmul] at hab
      exact hT₂_ne0 hab
    · exfalso
      rw [one_nsmul] at h2ab
      exact hT₁_ne0 h2ab
    · exfalso
      rw [one_nsmul] at h2ab
      exact hT₁_ne0 h2ab
    · exfalso
      rw [zero_nsmul, add_zero, hQ] at hab
      exact hT₁_ne0 hab
    · exfalso
      rw [one_nsmul, hQ] at hab
      have hT₁_eq : T₁ = T₂ := by
        have hneg : T₂ = -T₂ := eq_neg_iff_add_eq_zero.mpr (by rw [← two_nsmul]; exact h2T₂)
        calc T₁ = -T₂ := eq_neg_of_add_eq_zero_left hab
          _ = T₂ := hneg.symm
      exact hT₁_ne_T₂ hT₁_eq
    · exfalso
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, h2T₁, zero_add, one_nsmul] at h2ab
      exact hT₁_ne0 h2ab
    · exfalso
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, h2T₁, zero_add, one_nsmul] at h2ab
      exact hT₁_ne0 h2ab
  have hcard_range : Nat.card φ.range = 8 := by
    have heq := Equiv.ofBijective (φ.rangeRestrict) ⟨fun x y h ↦ hφ_inj (congrArg Subtype.val h),
      φ.rangeRestrict_surjective⟩
    rw [← Nat.card_congr heq, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  rw [← hcard_range]
  exact AddSubgroup.card_addSubgroup_dvd_card φ.range

/-- Permuting the roots `(e₁, e₂, e₃) ↦ (e₂, e₁, e₃)` preserves `splitCubicCurve` identically. -/
theorem splitCubicCurve_swap₁₂ {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    splitCubicCurve e₂ e₁ e₃ = splitCubicCurve e₁ e₂ e₃ := by
  ext <;> simp [splitCubicCurve] <;> ring

/-- Permuting the roots `(e₁, e₂, e₃) ↦ (e₃, e₁, e₂)` preserves `splitCubicCurve` identically. -/
theorem splitCubicCurve_rotate {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    splitCubicCurve e₃ e₁ e₂ = splitCubicCurve e₁ e₂ e₃ := by
  ext <;> simp [splitCubicCurve] <;> ring

/-- Any nonzero odd integer `d : ℤ` whose odd prime divisors are all squares in `ZMod q` (with
`q` prime, `q % 4 = 1`, and `(d : ZMod q) ≠ 0`) reduces to a square in `ZMod q`. -/
private theorem isSquare_intCast_zmod_of_odd_of_prime_factors_sq {q : ℕ} [hq : Fact q.Prime]
    (hq4 : q % 4 = 1) {d : ℤ} (hd_odd : Odd d.natAbs)
    (hprimes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → IsSquare (p : ZMod q)) :
    IsSquare (d : ZMod q) := by
  have hneg1_sq : IsSquare (-1 : ZMod q) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
  have hnat_sq : ∀ n : ℕ, Odd n → (∀ p : ℕ, p.Prime → p ∣ n → IsSquare (p : ZMod q)) →
      IsSquare (n : ZMod q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn_odd hnp
      by_cases hn1 : n = 1
      · subst hn1; rw [Nat.cast_one]; exact IsSquare.one
      · have hn_ne0 : n ≠ 0 := by rintro rfl; simp at hn_odd
        let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        obtain ⟨m, hm_eq⟩ := Nat.minFac_dvd n
        have hm_lt : m < n := by
          have hp_gt1 : 1 < p := hp.one_lt
          have hm_pos : 0 < m := by
            by_contra hm0
            have hm_eq0 : m = 0 := by omega
            rw [hm_eq0, mul_zero] at hm_eq
            exact hn_ne0 hm_eq
          nlinarith
        have hm_odd : Odd m := by
          rw [hm_eq, Nat.odd_mul] at hn_odd
          exact hn_odd.2
        have hmp : ∀ r : ℕ, r.Prime → r ∣ m → IsSquare (r : ZMod q) := fun r hr hrm ↦
          hnp r hr (hm_eq ▸ dvd_mul_of_dvd_right hrm p)
        have hsq_p : IsSquare (p : ZMod q) := hnp p hp hp_dvd
        have hsq_m : IsSquare (m : ZMod q) := ih m hm_lt hm_odd hmp
        rw [hm_eq, Nat.cast_mul]
        exact hsq_p.mul hsq_m
  have habs_sq : IsSquare ((d.natAbs : ℕ) : ZMod q) :=
    hnat_sq d.natAbs hd_odd fun p hp hpd ↦
      hprimes p hp (Int.natCast_dvd.mpr hpd)
  rcases Int.natAbs_eq d with hd_pos | hd_neg
  · rw [hd_pos, Int.cast_natCast]
    exact habs_sq
  · rw [hd_neg, Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul]
    exact hneg1_sq.mul habs_sq

/-- **Theorem B — Universal Split-Conductor Full-Rational-`2`-Torsion Halving Obstruction**
(explaining the missing full rational `2`-torsion case of Banwait & Huang `arXiv:2601.16044v3`,
Theorem 2.14 & Remark 2.15):
Let `e₁, e₂, e₃ ∈ ℤ` have coprime differences `IsCoprime (e₂ - e₁) (e₃ - e₂)`, and let `q` be any
prime with `q % 4 = 1` of good reduction for `splitCubicCurve e₁ e₂ e₃`
(`¬ (q : ℤ) ∣ 2 * (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁)`) such that every odd prime divisor `p` of
`(e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁)` splits in `ℚ(√q)` (`IsSquare (p : ZMod q)`).
Then the unique `2`-torsion root at odd distance from both other roots halves in `E(𝔽_q)`, forcing
`8 ∣ Nat.card E(𝔽_q)` (even when `q ≡ 5 (mod 8)` so `2` does not split in `ℚ(√q)`). -/
theorem eight_dvd_card_splitCubicCurve_of_split_odd_primes
    {e₁ e₂ e₃ : ℤ} (hcop : IsCoprime (e₂ - e₁) (e₃ - e₂))
    {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hgood : ¬ (q : ℤ) ∣ 2 * (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁))
    (hsplit : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (p : ℤ) ∣ (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁) → IsSquare (p : ZMod q)) :
    8 ∣ Nat.card (splitCubicCurve (e₁ : ZMod q) (e₂ : ZMod q) (e₃ : ZMod q)).toAffine.Point := by
  have hchar : (2 : ZMod q) ≠ 0 := by
    intro h20
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
    have hq2 : q = 2 := (Nat.prime_two.eq_one_or_self_of_dvd q hdvd).resolve_left hq.1.ne_one
    omega
  have h₁₂ : (e₁ : ZMod q) ≠ (e₂ : ZMod q) := by
    intro h
    have hdvd : (q : ℤ) ∣ (e₂ - e₁) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (e₂ - e₁) q).mp (by simp [h])
    exact hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd 2) _) _)
  have h₂₃ : (e₂ : ZMod q) ≠ (e₃ : ZMod q) := by
    intro h
    have hdvd : (q : ℤ) ∣ (e₃ - e₂) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (e₃ - e₂) q).mp (by simp [h])
    exact hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _)
  have h₃₁ : (e₃ : ZMod q) ≠ (e₁ : ZMod q) := by
    intro h
    have hdvd : (q : ℤ) ∣ (e₃ - e₁) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (e₃ - e₁) q).mp (by simp [h])
    exact hgood (dvd_mul_of_dvd_right hdvd _)
  -- Helper: any odd integer dividing `(e₂ - e₁)(e₃ - e₂)(e₃ - e₁)` up to sign is a square mod `q`.
  have hsq_of_odd_div :
      ∀ d : ℤ, Odd d.natAbs →
        (∀ p : ℕ, p.Prime → (p : ℤ) ∣ d →
          (p : ℤ) ∣ (e₂ - e₁) * (e₃ - e₂) * (e₃ - e₁)) →
        IsSquare (d : ZMod q) := by
    intro d hd_odd hdiv
    refine isSquare_intCast_zmod_of_odd_of_prime_factors_sq hq4 hd_odd fun p hp hpd ↦ ?_
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2_dvd : 2 ∣ d.natAbs := Int.natCast_dvd.mp hpd
      exact Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr h2_dvd)
    exact hsplit p hp hp_ne2 (hdiv p hp hpd)
  -- Since `IsCoprime (e₂ - e₁) (e₃ - e₂)`, they cannot both be even, giving 3 parity cases:
  have hnot_both_even : ¬ (Even (e₂ - e₁).natAbs ∧ Even (e₃ - e₂).natAbs) := by
    rintro ⟨he1, he2⟩
    obtain ⟨u, v, huv⟩ := hcop
    have h2_1 : (2 : ℤ) ∣ (e₂ - e₁) := Int.natCast_dvd.mpr (even_iff_two_dvd.mp he1)
    have h2_2 : (2 : ℤ) ∣ (e₃ - e₂) := Int.natCast_dvd.mpr (even_iff_two_dvd.mp he2)
    have h2_one : (2 : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right h2_1 u)
      (dvd_mul_of_dvd_right h2_2 v)
    norm_num at h2_one
  by_cases he12 : Odd (e₂ - e₁).natAbs
  · by_cases he23 : Odd (e₃ - e₂).natAbs
    · -- Both `e₂ - e₁` and `e₂ - e₃ = -(e₃ - e₂)` are odd, so root `e₂` halves!
      rw [← splitCubicCurve_swap₁₂ (e₁ : ZMod q) (e₂ : ZMod q) (e₃ : ZMod q)]
      refine eight_dvd_card_splitCubicCurve_of_halved_root₁ hchar h₁₂.symm h₃₁.symm h₂₃.symm ⟨?_, ?_⟩
      · simpa using hsq_of_odd_div (e₂ - e₁) he12 fun p _ hpd ↦
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpd _) _
      · have hodd_neg : Odd (e₂ - e₃).natAbs := by
          rw [show e₂ - e₃ = -(e₃ - e₂) by ring, Int.natAbs_neg]; exact he23
        simpa using hsq_of_odd_div (e₂ - e₃) hodd_neg fun p _ hpd ↦
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (by rw [show e₃ - e₂ = -(e₂ - e₃) by ring]; exact dvd_neg.mpr hpd) _) _
    · -- `e₂ - e₁` is odd and `e₃ - e₂` is even, so `e₃ - e₁ = (e₂ - e₁) + (e₃ - e₂)` is odd: root `e₁` halves!
      have he23_ev : Even (e₃ - e₂).natAbs := Nat.not_odd_iff_even.mp he23
      have he31_odd : Odd (e₃ - e₁).natAbs := by
        rw [Int.natAbs_odd] at he12 ⊢
        have he23_z : Even (e₃ - e₂) := Int.natAbs_even.mp he23_ev
        rw [show e₃ - e₁ = (e₂ - e₁) + (e₃ - e₂) by ring]
        exact he12.add_even he23_z
      refine eight_dvd_card_splitCubicCurve_of_halved_root₁ hchar h₁₂ h₂₃ h₃₁ ⟨?_, ?_⟩
      · have hodd_neg : Odd (e₁ - e₂).natAbs := by
          rw [show e₁ - e₂ = -(e₂ - e₁) by ring, Int.natAbs_neg]; exact he12
        simpa using hsq_of_odd_div (e₁ - e₂) hodd_neg fun p _ hpd ↦
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (by rw [show e₂ - e₁ = -(e₁ - e₂) by ring]; exact dvd_neg.mpr hpd) _) _
      · have hodd_neg : Odd (e₁ - e₃).natAbs := by
          rw [show e₁ - e₃ = -(e₃ - e₁) by ring, Int.natAbs_neg]; exact he31_odd
        simpa using hsq_of_odd_div (e₁ - e₃) hodd_neg fun p _ hpd ↦
          dvd_mul_of_dvd_right
            (by rw [show e₃ - e₁ = -(e₁ - e₃) by ring]; exact dvd_neg.mpr hpd) _
  · -- `e₂ - e₁` is even, so `e₃ - e₂` is odd and `e₃ - e₁` is odd: root `e₃` halves!
    have he12_ev : Even (e₂ - e₁).natAbs := Nat.not_odd_iff_even.mp he12
    have he23_odd : Odd (e₃ - e₂).natAbs :=
      Nat.not_even_iff_odd.mp fun he23_ev ↦ hnot_both_even ⟨he12_ev, he23_ev⟩
    have he31_odd : Odd (e₃ - e₁).natAbs := by
      rw [Int.natAbs_odd] at he23_odd ⊢
      have he12_z : Even (e₂ - e₁) := Int.natAbs_even.mp he12_ev
      rw [show e₃ - e₁ = (e₂ - e₁) + (e₃ - e₂) by ring]
      exact he12_z.add_odd he23_odd
    rw [← splitCubicCurve_rotate (e₁ : ZMod q) (e₂ : ZMod q) (e₃ : ZMod q)]
    refine eight_dvd_card_splitCubicCurve_of_halved_root₁ hchar h₃₁ h₁₂ h₂₃ ⟨?_, ?_⟩
    · simpa using hsq_of_odd_div (e₃ - e₁) he31_odd fun p _ hpd ↦
        dvd_mul_of_dvd_right hpd _
    · simpa using hsq_of_odd_div (e₃ - e₂) he23_odd fun p _ hpd ↦
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpd _) _

end SplitCubicHalvingObstruction

section X024TwistFamilyInvariants

theorem infinite_primes_mod_24_eq_5 :
    Set.Infinite {q : ℕ | q.Prime ∧ q % 24 = 5} := by
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (q := 24) (a := 5)
    (by decide) (by decide)
  convert hinf using 1
  ext q
  simp [Nat.ModEq]

/-- Quadratic non-residue conditions in `ZMod q` for any prime `q` with `q % 24 = 5`:
`¬ IsSquare (2 : ZMod q)`, `¬ IsSquare (3 : ZMod q)`, and `¬ IsSquare (-3 : ZMod q)`. -/
theorem not_isSquare_two_three_negThree_of_mod_24_eq_5 {q : ℕ} [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) :
    ¬ IsSquare (2 : ZMod q) ∧ ¬ IsSquare (3 : ZMod q) ∧ ¬ IsSquare (-3 : ZMod q) := by
  have hq_ge5 : 5 ≤ q := by omega
  have hq_ne2 : q ≠ 2 := by omega
  have hq8 : q % 8 = 5 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hq3 : q % 3 = 2 := by omega
  have hnot2 : ¬ IsSquare (2 : ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff hq_ne2]
    omega
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnot3 : ¬ IsSquare (3 : ZMod q) := by
    change ¬ IsSquare ((3 : ℕ) : ZMod q)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := 3) hq4 (by decide)]
    have hq_mod3 : (q : ZMod 3) = (2 : ZMod 3) := by
      have hdiv := (Nat.div_add_mod q 3).symm
      rw [hq3] at hdiv
      have hc := congrArg (Nat.cast : ℕ → ZMod 3) hdiv
      have h30 : (3 : ZMod 3) = 0 := rfl
      push_cast at hc
      simpa [h30] using hc
    rw [hq_mod3]
    rintro ⟨u, hu⟩
    fin_cases u <;> revert hu <;> decide
  have hneg1_sq : IsSquare (-1 : ZMod q) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
  have hnot_neg3 : ¬ IsSquare (-3 : ZMod q) := by
    intro hneg3
    apply hnot3
    have hprod : IsSquare ((-1 : ZMod q) * (-3 : ZMod q)) := hneg1_sq.mul hneg3
    simpa using hprod
  exact ⟨hnot2, hnot3, hnot_neg3⟩

/-- Integral minimal Weierstrass model `y² = (x + 2)(x - 1)(x - 2)` of `X₀(24)` over `ℤ`
(whose base change to `ℚ` is `x024Curve` and whose base change to `ZMod q` is the special fiber over `𝔽_q`). -/
def x024CurveInt : WeierstrassCurve ℤ :=
  splitCubicCurve (-2 : ℤ) 1 2

theorem splitCubicCurve_eq_cubicTwoTorsionCurve {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    splitCubicCurve e₁ e₂ e₃ = cubicTwoTorsionCurve e₁ e₂ e₃ := by
  ext <;> (simp [splitCubicCurve, cubicTwoTorsionCurve]; try ring)

@[simp]
theorem x024CurveInt_baseChange_rat : x024CurveInt.baseChange ℚ = x024Curve := by
  dsimp [x024CurveInt, x024Curve]
  rw [splitCubicCurve_baseChange, splitCubicCurve_eq_cubicTwoTorsionCurve]
  simp

/-- **Exact `2`-Sylow Valuation `padicValNat 2 #X₀(24)(𝔽_q) = 3` for Every Prime `q ≡ 5 (mod 24)`**:
Unlike split-conductor primes (`q ≡ 1 mod 24`) where `(0, 2)` and `(1, 0)` halve further, at every
prime `q` with `q % 24 = 5` the `2`-primary subgroup of `(x024CurveInt.baseChange (ZMod q)).toAffine.Point`
has exact order `8` (`ℤ/4ℤ × ℤ/2ℤ` generated by `(0, 2)` and `(-2, 0)`), so
`padicValNat 2 (Nat.card (x024CurveInt.baseChange (ZMod q)).toAffine.Point) = 3`. -/
theorem padicValNat_two_card_x024Curve_zmod_eq_three {q : ℕ} [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) :
    padicValNat 2 (Nat.card (x024CurveInt.baseChange (ZMod q)).toAffine.Point) = 3 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hnot_sq2, hnot_sq3, hnot_sq_neg3⟩ :=
    not_isSquare_two_three_negThree_of_mod_24_eq_5 hq24
  have hq_ge5 : 5 ≤ q := by omega
  have hnot_dvd : ∀ n : ℕ, 0 < n → n < 5 → (n : ZMod q) ≠ 0 := by
    intro n hn_pos hn_lt h0
    have hdvd : q ∣ n := (ZMod.natCast_eq_zero_iff n q).mp h0
    exact absurd (Nat.le_of_dvd hn_pos hdvd) (by omega)
  have h2_ne : (2 : ZMod q) ≠ 0 := hnot_dvd 2 (by decide) (by decide)
  have h3_ne : (3 : ZMod q) ≠ 0 := hnot_dvd 3 (by decide) (by decide)
  have h4_ne : (4 : ZMod q) ≠ 0 := hnot_dvd 4 (by decide) (by decide)
  have hbase_eq :
      x024CurveInt.baseChange (ZMod q) = splitCubicCurve (-2 : ZMod q) 1 2 := by
    dsimp [x024CurveInt]
    rw [splitCubicCurve_baseChange]
    simp
  rw [hbase_eq]
  let W_q := splitCubicCurve (-2 : ZMod q) 1 2
  let G := W_q.toAffine.Point
  have : Finite G := by
    let f_inj : G → Option (ZMod q × ZMod q)
      | 0 => none
      | Point.some x y _ => some (x, y)
    refine Finite.of_injective f_inj ?_
    rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h
    · rfl
    · simp [f_inj] at h
    · simp [f_inj] at h
    · simp [f_inj] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  have h12 : (-2 : ZMod q) ≠ 1 := by
    intro h
    exact h3_ne (by simpa [show (3 : ZMod q) = 1 - (-2 : ZMod q) by norm_num] using sub_eq_zero.mpr h.symm)
  have h23 : (1 : ZMod q) ≠ 2 := by
    intro h
    exact one_ne_zero (α := ZMod q) (by linear_combination -h)
  have h31 : (2 : ZMod q) ≠ -2 := by
    intro h
    exact h4_ne (by simpa [show (4 : ZMod q) = 2 - (-2 : ZMod q) by norm_num] using sub_eq_zero.mpr h)
  -- Root `(2, 0)` halves in `G`, so `8 ∣ Nat.card G` (`3 ≤ padicValNat 2 (Nat.card G)`).
  have h8_dvd : 8 ∣ Nat.card G := by
    dsimp [G, W_q]
    rw [← splitCubicCurve_rotate (-2 : ZMod q) 1 2]
    refine eight_dvd_card_splitCubicCurve_of_halved_root₁ h2_ne h31 h12 h23 ⟨?_, ?_⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  have hge3 : 3 ≤ padicValNat 2 (Nat.card G) :=
    (padicValNat_dvd_iff_le hcard_pos.ne').mp (show 2 ^ 3 ∣ Nat.card G from h8_dvd)
  -- Show no point of `G` has `2 • Q` with `x`-coordinate `-2`, `1`, `0`, or `4`, and the only
  -- solutions of `2 • Q = (2, 0)` have `x ∈ {0, 4}` (`Q ∈ {(0, ±2), (4, ±6)}`).
  have hdouble_x_iff :
      ∀ {u v : ZMod q} (hns : W_q.toAffine.Nonsingular u v) (hv : v ≠ 0),
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) =
          (u ^ 4 + 8 * u ^ 2 - 32 * u + 32) / (4 * v ^ 2) := by
    intro u v hns hv
    have h1 := splitCubicCurve_double_addX h2_ne h12 h23 h31 hns hv
    change W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) = _ at h1
    have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 u v).mp hns
    have h4v2_ne : 4 * v ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hv)
    rw [h1, div_eq_div_iff h4v2_ne h4v2_ne]
    calc ((3 * u ^ 2 - 2 * (-2 + 1 + 2) * u + (-2 * 1 + 1 * 2 + 2 * -2)) ^ 2 +
            4 * v ^ 2 * (-2 + 1 + 2 - 2 * u)) * (4 * v ^ 2)
        = ((3 * u ^ 2 - 2 * u - 4) ^ 2 + 4 * ((u - -2) * (u - 1) * (u - 2)) * (1 - 2 * u)) *
            (4 * v ^ 2) := by
            congr 1
            rw [heq]; ring
      _ = (u ^ 4 + 8 * u ^ 2 - 32 * u + 32) * (4 * v ^ 2) := by ring
  -- Helper ruling out solutions in `ZMod q` to the four halving equations:
  have hno_double_x :
      ∀ {u v : ZMod q} (hns : W_q.toAffine.Nonsingular u v) (hv : v ≠ 0),
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) ≠ -2 ∧
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) ≠ 1 ∧
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) ≠ 0 ∧
        W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) ≠ 4 ∧
        (W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) = 2 → u = 0 ∨ u = 4) := by
    intro u v hns hv
    set x2 := W_q.toAffine.addX u u (W_q.toAffine.slope u u v v)
    have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 u v).mp hns
    have h4v2_ne : 4 * v ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hv)
    have hx2_eq : x2 * (4 * v ^ 2) = u ^ 4 + 8 * u ^ 2 - 32 * u + 32 := by
      change W_q.toAffine.addX u u (W_q.toAffine.slope u u v v) * (4 * v ^ 2) = _
      rw [hdouble_x_iff hns hv, div_mul_cancel₀ _ h4v2_ne]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `x2 ≠ -2`: `((u + 2)² - 12)² = 0 ⟹ ((u + 2)/2)² = 3`.
      intro hx
      have h0 : ((u + 2) ^ 2 - 12) ^ 2 = 0 := by
        calc ((u + 2) ^ 2 - 12) ^ 2
            = (u ^ 4 + 8 * u ^ 2 - 32 * u + 32) - (-2) * (4 * ((u - -2) * (u - 1) * (u - 2))) := by
              ring
          _ = x2 * (4 * v ^ 2) - (-2) * (4 * v ^ 2) := by rw [← hx2_eq, ← heq]
          _ = 0 := by rw [hx]; ring
      have h12_eq : (u + 2) ^ 2 = 12 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      refine hnot_sq3 ⟨(u + 2) / 2, ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h2_ne)]
      linear_combination -h12_eq
    · -- `x2 ≠ 1`: `((u - 1)² + 3)² = 0 ⟹ (u - 1)² = -3`.
      intro hx
      have h0 : ((u - 1) ^ 2 + 3) ^ 2 = 0 := by
        calc ((u - 1) ^ 2 + 3) ^ 2
            = (u ^ 4 + 8 * u ^ 2 - 32 * u + 32) - 1 * (4 * ((u - -2) * (u - 1) * (u - 2))) := by
              ring
          _ = x2 * (4 * v ^ 2) - 1 * (4 * v ^ 2) := by rw [← hx2_eq, ← heq]
          _ = 0 := by rw [hx]; ring
      have h3_eq : (u - 1) ^ 2 = -3 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h0)
      exact hnot_sq_neg3 ⟨u - 1, by rw [← sq]; linear_combination -h3_eq⟩
    · -- `x2 ≠ 0`: `(u² + 8)² - 2 (2 u + 4)² = 0 ⟹ IsSquare 2`.
      intro hx
      have h0 : (u ^ 2 + 8) ^ 2 - 2 * (2 * u + 4) ^ 2 = 0 := by
        calc (u ^ 2 + 8) ^ 2 - 2 * (2 * u + 4) ^ 2
            = u ^ 4 + 8 * u ^ 2 - 32 * u + 32 := by ring
          _ = 0 := by rw [← hx2_eq, hx, zero_mul]
      have hden_ne : 2 * u + 4 ≠ 0 := by
        intro hd0
        have hu_eq : u = -2 := by
          apply mul_left_cancel₀ h2_ne
          linear_combination hd0
        rw [hu_eq, sub_self, zero_mul, zero_mul] at heq
        exact hv (sq_eq_zero_iff.mp heq)
      refine hnot_sq2 ⟨(u ^ 2 + 8) / (2 * u + 4), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hden_ne)]
      linear_combination -h0
    · -- `x2 ≠ 4`: `((u - 4)²)² - 2 (6 (u - 2))² = 0 ⟹ IsSquare 2`.
      intro hx
      have h0 : ((u - 4) ^ 2) ^ 2 - 2 * (6 * (u - 2)) ^ 2 = 0 := by
        calc ((u - 4) ^ 2) ^ 2 - 2 * (6 * (u - 2)) ^ 2
            = (u ^ 4 + 8 * u ^ 2 - 32 * u + 32) - 4 * (4 * ((u - -2) * (u - 1) * (u - 2))) := by
              ring
          _ = x2 * (4 * v ^ 2) - 4 * (4 * v ^ 2) := by rw [← hx2_eq, ← heq]
          _ = 0 := by rw [hx]; ring
      have h6_ne : (6 : ZMod q) ≠ 0 := by
        rw [show (6 : ZMod q) = 2 * 3 by norm_num]
        exact mul_ne_zero h2_ne h3_ne
      have hden_ne : 6 * (u - 2) ≠ 0 := by
        refine mul_ne_zero h6_ne fun hu2 ↦ ?_
        rw [sub_eq_zero.mp hu2, sub_self, mul_zero] at heq
        exact hv (sq_eq_zero_iff.mp heq)
      refine hnot_sq2 ⟨(u - 4) ^ 2 / (6 * (u - 2)), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hden_ne)]
      linear_combination -h0
    · -- `x2 = 2 ⟹ u² (u - 4)² = 0 ⟹ u = 0 ∨ u = 4`.
      intro hx
      have h0 : u ^ 2 * (u - 4) ^ 2 = 0 := by
        calc u ^ 2 * (u - 4) ^ 2
            = (u ^ 4 + 8 * u ^ 2 - 32 * u + 32) - 2 * (4 * ((u - -2) * (u - 1) * (u - 2))) := by
              ring
          _ = x2 * (4 * v ^ 2) - 2 * (4 * v ^ 2) := by rw [← hx2_eq, ← heq]
          _ = 0 := by rw [hx]; ring
      rcases mul_eq_zero.mp h0 with hu0 | hu4
      · exact Or.inl (sq_eq_zero_iff.mp hu0)
      · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hu4))
  -- Therefore EVERY element `Q ∈ primaryTorsionSubgroup G 2` satisfies `Q = 0` or has
  -- `x`-coordinate in `{-2, 1, 2, 0, 4}`, bounding `#(primaryTorsionSubgroup G 2) ≤ 8`!
  have hx_mem_five :
      ∀ (k : ℕ) (Q : G), (2 ^ k) • Q = 0 →
        match Q with
        | 0 => True
        | Point.some u _ _ => u = -2 ∨ u = 1 ∨ u = 2 ∨ u = 0 ∨ u = 4 := by
    intro k
    induction k with
    | zero =>
      intro Q hQ
      rw [pow_zero, one_nsmul] at hQ
      subst hQ; trivial
    | succ k ih =>
      intro Q hQ
      have h2Q : (2 ^ k) • ((2 : ℕ) • Q) = 0 := by
        rw [← mul_smul, ← pow_succ]
        exact hQ
      have hih := ih ((2 : ℕ) • Q) h2Q
      rcases Q with _ | ⟨u, v, hns⟩
      · trivial
      · by_cases hv0 : v = 0
        · have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 u v).mp hns
          rw [hv0, zero_pow two_ne_zero] at heq
          rcases mul_eq_zero.mp heq.symm with h12_0 | h3_0
          · rcases mul_eq_zero.mp h12_0 with h1_0 | h2_0
            · exact Or.inl (sub_eq_zero.mp h1_0)
            · exact Or.inr (Or.inl (sub_eq_zero.mp h2_0))
          · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3_0)))
        · have hnegY : v ≠ W_q.toAffine.negY u v := by
            simp only [WeierstrassCurve.Affine.negY, W_q, splitCubicCurve, zero_mul, sub_zero]
            intro h
            exact hv0 ((mul_eq_zero.mp (show (2 : ZMod q) * v = 0 by linear_combination h)).resolve_left
              h2_ne)
          have h2Q_eq : (2 : ℕ) • (Point.some u v hns : G) =
              Point.some _ _ (W_q.toAffine.nonsingular_add hns hns fun hxy ↦ hnegY hxy.2) := by
            rw [two_nsmul]; exact Point.add_self_of_Y_ne hnegY
          rw [h2Q_eq] at hih
          dsimp only at hih
          obtain ⟨hn_m2, hn_1, hn_0, hn_4, himp_2⟩ := hno_double_x hns hv0
          rcases hih with hm2 | h1 | h2 | h0 | h4
          · exact (hn_m2 hm2).elim
          · exact (hn_1 h1).elim
          · rcases himp_2 h2 with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact (hn_0 h0).elim
          · exact (hn_4 h4).elim
  -- Count the `≤ 8` points of `primaryTorsionSubgroup G 2`:
  -- `0` (1 point), `u ∈ {-2, 1, 2}` with `v = 0` (3 points), `u = 0` with `v ∈ {2, -2}` (2 points),
  -- and `u = 4` with `v ∈ {6, -6}` (2 points) -> injection into `Fin 8`!
  have hcard_prim_le8 : Nat.card (primaryTorsionSubgroup G 2) ≤ 8 := by
    let encode : primaryTorsionSubgroup G 2 → Fin 8 := fun ⟨Q, hQ⟩ ↦
      match Q with
      | 0 => 0
      | Point.some u v _ =>
          if u = -2 then 1
          else if u = 1 then 2
          else if u = 2 then 3
          else if u = 0 then (if v = 2 then 4 else 5)
          else (if v = 6 then 6 else 7)
    have henc_inj : Function.Injective encode := by
      rintro ⟨Q₁, k₁, hQ₁⟩ ⟨Q₂, k₂, hQ₂⟩ henc
      apply Subtype.ext
      have hm₁ := hx_mem_five k₁ Q₁ hQ₁
      have hm₂ := hx_mem_five k₂ Q₂ hQ₂
      have hv_of_root : ∀ {u v : ZMod q}, W_q.toAffine.Nonsingular u v →
          (u = -2 ∨ u = 1 ∨ u = 2) → v = 0 := by
        intro u v hns hroot
        have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 u v).mp hns
        rcases hroot with rfl | rfl | rfl
        · rw [sub_self, zero_mul, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
        · rw [sub_self, mul_zero, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
        · rw [sub_self, mul_zero] at heq; exact sq_eq_zero_iff.mp heq
      have hv_of_0 : ∀ {v : ZMod q}, W_q.toAffine.Nonsingular 0 v → v = 2 ∨ v = -2 := by
        intro v hns
        have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 0 v).mp hns
        have hv2 : v ^ 2 = 2 ^ 2 := by linear_combination heq
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hv2
      have hv_of_4 : ∀ {v : ZMod q}, W_q.toAffine.Nonsingular 4 v → v = 6 ∨ v = -6 := by
        intro v hns
        have heq := (splitCubicCurve_nonsingular_iff h2_ne h12 h23 h31 4 v).mp hns
        have hv2 : v ^ 2 = 6 ^ 2 := by linear_combination heq
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hv2
      have h0_ne : (0 : ZMod q) ≠ -2 ∧ (0 : ZMod q) ≠ 1 ∧ (0 : ZMod q) ≠ 2 ∧
          (4 : ZMod q) ≠ -2 ∧ (4 : ZMod q) ≠ 1 ∧ (4 : ZMod q) ≠ 2 ∧ (4 : ZMod q) ≠ 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h4_ne⟩
        · intro h; exact h2_ne (neg_eq_zero.mp h.symm)
        · exact zero_ne_one
        · exact h2_ne.symm
        · intro h
          have h6 : (6 : ZMod q) = 0 := by linear_combination h
          exact mul_ne_zero h2_ne h3_ne (by simpa [show (6 : ZMod q) = 2 * 3 by norm_num] using h6)
        · intro h; exact h3_ne (by linear_combination h)
        · intro h; exact h2_ne (by linear_combination h)
      rcases Q₁ with _ | ⟨u₁, v₁, hns₁⟩ <;> rcases Q₂ with _ | ⟨u₂, v₂, hns₂⟩
      · rfl
      · exfalso
        dsimp [encode] at henc
        split_ifs at henc <;> revert henc <;> decide
      · exfalso
        dsimp [encode] at henc
        split_ifs at henc <;> revert henc <;> decide
      · have hpt_ext :
            ∀ {x₁ y₁ x₂ y₂ : ZMod q} {h₁ : W_q.toAffine.Nonsingular x₁ y₁}
              {h₂ : W_q.toAffine.Nonsingular x₂ y₂},
              x₁ = x₂ → y₁ = y₂ →
                (Point.some x₁ y₁ h₁ : G) = Point.some x₂ y₂ h₂ := by
          rintro x₁ y₁ x₂ y₂ h₁ h₂ rfl rfl
          rfl
        have henc_val :
            ∀ {u v : ZMod q} (_ : W_q.toAffine.Nonsingular u v)
              (h5 : u = -2 ∨ u = 1 ∨ u = 2 ∨ u = 0 ∨ u = 4)
              (hk : ∃ k : ℕ, (2 ^ k) • (Point.some u v ‹_› : G) = 0),
              (u = -2 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 1) ∨
              (u = 1 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 2) ∨
              (u = 2 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 3) ∨
              (u = 0 ∧ ((v = 2 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 4) ∨
                        (v = -2 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 5))) ∨
              (u = 4 ∧ ((v = 6 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 6) ∨
                        (v = -6 ∧ encode ⟨Point.some u v ‹_›, hk⟩ = 7))) := by
          intro u v hns h5 hk
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨rfl, by simp [encode]⟩
          · exact Or.inr (Or.inl ⟨rfl, by simp [encode, h12.symm]⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [encode, h31, h23.symm]⟩))
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
            rcases hv_of_0 hns with rfl | rfl
            · exact Or.inl ⟨rfl, by simp [encode, h0_ne.1, h0_ne.2.1, h0_ne.2.2.1]⟩
            · exact Or.inr ⟨rfl, by simp [encode, h0_ne.1, h0_ne.2.1, h0_ne.2.2.1, h31.symm]⟩
          · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))
            have hneg6_ne6 : (-6 : ZMod q) ≠ 6 := by
              intro h
              have h12_0 : (12 : ZMod q) = 0 := by linear_combination -h
              exact mul_ne_zero h4_ne h3_ne
                (by simpa [show (12 : ZMod q) = 4 * 3 by norm_num] using h12_0)
            rcases hv_of_4 hns with rfl | rfl
            · exact Or.inl ⟨rfl, by simp [encode, h0_ne.2.2.2.1, h0_ne.2.2.2.2.1,
                h0_ne.2.2.2.2.2.1, h0_ne.2.2.2.2.2.2]⟩
            · exact Or.inr ⟨rfl, by simp [encode, h0_ne.2.2.2.1, h0_ne.2.2.2.2.1,
                h0_ne.2.2.2.2.2.1, h0_ne.2.2.2.2.2.2, hneg6_ne6]⟩
        have hc₁ := henc_val hns₁ hm₁ ⟨k₁, hQ₁⟩
        have hc₂ := henc_val hns₂ hm₂ ⟨k₂, hQ₂⟩
        rcases hc₁ with ⟨hu₁, he₁⟩ | ⟨hu₁, he₁⟩ | ⟨hu₁, he₁⟩ |
            ⟨hu₁, ⟨hv₁, he₁⟩ | ⟨hv₁, he₁⟩⟩ | ⟨hu₁, ⟨hv₁, he₁⟩ | ⟨hv₁, he₁⟩⟩ <;>
          rcases hc₂ with ⟨hu₂, he₂⟩ | ⟨hu₂, he₂⟩ | ⟨hu₂, he₂⟩ |
            ⟨hu₂, ⟨hv₂, he₂⟩ | ⟨hv₂, he₂⟩⟩ | ⟨hu₂, ⟨hv₂, he₂⟩ | ⟨hv₂, he₂⟩⟩
        all_goals
          try (exfalso; exact absurd (he₁.symm.trans (henc.trans he₂)) (by decide))
        · exact hpt_ext (hu₁.trans hu₂.symm)
            ((hv_of_root hns₁ (Or.inl hu₁)).trans (hv_of_root hns₂ (Or.inl hu₂)).symm)
        · exact hpt_ext (hu₁.trans hu₂.symm)
            ((hv_of_root hns₁ (Or.inr (Or.inl hu₁))).trans
              (hv_of_root hns₂ (Or.inr (Or.inl hu₂))).symm)
        · exact hpt_ext (hu₁.trans hu₂.symm)
            ((hv_of_root hns₁ (Or.inr (Or.inr hu₁))).trans
              (hv_of_root hns₂ (Or.inr (Or.inr hu₂))).symm)
        · exact hpt_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm)
        · exact hpt_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm)
        · exact hpt_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm)
        · exact hpt_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm)
    let _ : Fintype (primaryTorsionSubgroup G 2) := Fintype.ofFinite _
    calc Nat.card (primaryTorsionSubgroup G 2)
        = Fintype.card (primaryTorsionSubgroup G 2) := Nat.card_eq_fintype_card
      _ ≤ Fintype.card (Fin 8) := Fintype.card_le_of_injective encode henc_inj
      _ = 8 := Fintype.card_fin 8
  -- Connect `padicValNat 2 (Nat.card G)` to `padicValNat 2 (Nat.card (primaryTorsionSubgroup G 2))`!
  have hG_tors : ∀ a : G, IsOfFinAddOrder a := fun a ↦ isOfFinAddOrder_of_finite a
  have hG_fin : ∀ p : ℕ, p.Prime → Finite (primaryTorsionSubgroup G p) := fun _ _ ↦ inferInstance
  have hG_supp :
      {p : Nat.Primes | @padicValNat p.1 (Nat.card (primaryTorsionSubgroup G p.1)) ≠ 0}.Finite := by
    refine Set.Finite.subset (s := {p : Nat.Primes | p.1 ∈ (Nat.card G).primeFactors}) ?_ ?_
    · have hpf : ((Nat.card G).primeFactors : Set ℕ).Finite := Finset.finite_toSet _
      exact hpf.preimage (fun a _ b _ h ↦ Subtype.ext h)
    · intro p hp_ne
      change p.1 ∈ (Nat.card G).primeFactors
      rw [Nat.mem_primeFactors]
      refine ⟨p.2, ?_, hcard_pos.ne'⟩
      let _ : Fact p.1.Prime := ⟨p.2⟩
      have hpow := card_primaryTorsionSubgroup_eq_pow_padicValNat G p.1
      have hp_dvd : p.1 ∣ Nat.card (primaryTorsionSubgroup G p.1) := by
        rw [hpow]; exact dvd_pow_self p.1 hp_ne
      exact dvd_trans hp_dvd (AddSubgroup.card_addSubgroup_dvd_card _)
  obtain ⟨_, _, hpadic_G⟩ :=
    finite_and_card_eq_finprod_primary_of_forall_isOfFinAddOrder G hG_tors hG_fin hG_supp
  have hv_eq := hpadic_G 2
  have hpow2 := card_primaryTorsionSubgroup_eq_pow_padicValNat G 2
  have hpow_le8 : 2 ^ padicValNat 2 (Nat.card G) ≤ 8 := by
    rw [hv_eq]
    exact hpow2 ▸ hcard_prim_le8
  have hle3 : padicValNat 2 (Nat.card G) ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ padicValNat 2 (Nat.card G) := by omega
    have h16 : 16 ≤ 2 ^ padicValNat 2 (Nat.card G) :=
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ padicValNat 2 (Nat.card G) := Nat.pow_le_pow_right two_pos hge4
    omega
  exact le_antisymm hle3 hge3

/-- **Exact Real-Period Scaling Across Positive Quadratic Twists of Split Cubic Curves**:
For any `e₁, e₂, e₃ : ℚ` and positive rational `d > 0`,
`realPeriod (splitCubicCurve (d * e₁) (d * e₂) (d * e₃)) = realPeriod (splitCubicCurve e₁ e₂ e₃) / √d`. -/
theorem realPeriod_splitCubicCurve_pos_twist (e₁ e₂ e₃ : ℚ) {d : ℚ} (hd : 0 < d) :
    realPeriod (splitCubicCurve (d * e₁) (d * e₂) (d * e₃)) =
      realPeriod (splitCubicCurve e₁ e₂ e₃) / Real.sqrt (d : ℝ) := by
  let W := splitCubicCurve e₁ e₂ e₃
  let W_d := splitCubicCurve (d * e₁) (d * e₂) (d * e₃)
  set dr : ℝ := (d : ℝ)
  have hdr_pos : 0 < dr := Rat.cast_pos.mpr hd
  have hdr3_pos : 0 < dr ^ 3 := pow_pos hdr_pos 3
  have hsq_pos : 0 < Real.sqrt dr := Real.sqrt_pos.mpr hdr_pos
  have hcubic_scale : ∀ t : ℝ, realCubic W_d (dr * t) = dr ^ 3 * realCubic W t := by
    intro t
    dsimp [W_d, W, dr]
    simp only [realCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      splitCubicCurve]
    push_cast
    ring
  let f : ℝ → ℝ := fun t ↦ dr * t
  have hf_inj : Set.InjOn f (realPosLocus W) := by
    intro t₁ _ t₂ _ h
    exact mul_left_cancel₀ hdr_pos.ne' h
  have hf_deriv : ∀ t ∈ realPosLocus W, HasDerivWithinAt f dr (realPosLocus W) t := by
    intro t _
    have hd1 : HasDerivAt f (dr * 1) t := (hasDerivAt_id t).const_mul dr
    rw [mul_one] at hd1
    exact hd1.hasDerivWithinAt
  have himg : f '' realPosLocus W = realPosLocus W_d := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 0 < realCubic W_d (dr * t)
      rw [hcubic_scale t]
      exact mul_pos hdr3_pos ht
    · intro hx
      refine ⟨x / dr, ?_, mul_div_cancel₀ x hdr_pos.ne'⟩
      change 0 < realCubic W (x / dr)
      have h1 : realCubic W_d (dr * (x / dr)) = dr ^ 3 * realCubic W (x / dr) :=
        hcubic_scale (x / dr)
      rw [mul_div_cancel₀ x hdr_pos.ne'] at h1
      exact pos_of_mul_pos_right (h1 ▸ hx) hdr3_pos.le
  unfold realPeriod
  rw [← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_realPosLocus W) hf_deriv hf_inj
      (fun x ↦ 2 / Real.sqrt (realCubic W_d x))]
  have hsqrt_dr3 : Real.sqrt (dr ^ 3) = dr * Real.sqrt dr := by
    calc Real.sqrt (dr ^ 3) = Real.sqrt (dr ^ 2 * dr) := by ring_nf
      _ = Real.sqrt (dr ^ 2) * Real.sqrt dr := Real.sqrt_mul (sq_nonneg dr) dr
      _ = dr * Real.sqrt dr := by rw [Real.sqrt_sq hdr_pos.le]
  rw [div_eq_mul_inv, ← MeasureTheory.integral_mul_const]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_realPosLocus W) fun t ht ↦ ?_
  dsimp [f]
  rw [abs_of_pos hdr_pos, hcubic_scale t, Real.sqrt_mul hdr3_pos.le, hsqrt_dr3]
  have hrt_pos : 0 < Real.sqrt (realCubic W t) := Real.sqrt_pos.mpr ht
  have hrt_ne : Real.sqrt (realCubic (splitCubicCurve e₁ e₂ e₃) t) ≠ 0 := hrt_pos.ne'
  dsimp [W]
  field_simp [hdr_pos.ne', hsq_pos.ne', hrt_ne]

/-- **Exact Archimedean Real-Period Formula for `x024Twist q` (`q > 0`)**:
`realPeriod (x024Twist q) = realPeriod x024Curve / √q`. -/
theorem realPeriod_x024Twist_eq {q : ℕ} (hq : 0 < q) :
    realPeriod (x024Twist q) = realPeriod x024Curve / Real.sqrt (q : ℝ) := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have heq : x024Twist q = splitCubicCurve ((q : ℚ) * (-2)) ((q : ℚ) * 1) ((q : ℚ) * 2) := by
    rw [splitCubicCurve_eq_cubicTwoTorsionCurve]
    dsimp [x024Twist]
    congr 1 <;> ring
  rw [heq, realPeriod_splitCubicCurve_pos_twist (-2) 1 2 hqQ,
    splitCubicCurve_eq_cubicTwoTorsionCurve]
  rfl

end X024TwistFamilyInvariants

/-! ## Section 7: Bridge Between `realWeierstrassPeriod`, `realPeriod`, and `globalMinimalArchimedeanPeriod` Over `CyclicCubicField p` -/

section CyclicCubicArchimedeanPeriods

/-- For every rational Weierstrass curve `W : WeierstrassCurve ℚ`,
`weierstrassFourCubic (W.map (algebraMap ℚ ℝ))` agrees identically with `realCubic W`. -/
theorem weierstrassFourCubic_map_rat_eq_realCubic (W : WeierstrassCurve ℚ) (x : ℝ) :
    weierstrassFourCubic (W.map (algebraMap ℚ ℝ)) x = realCubic W x := by
  simp [weierstrassFourCubic, realCubic, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆]

/-- `realWeierstrassPeriod (W.map (algebraMap ℚ ℝ))` agrees identically with `realPeriod W`. -/
theorem realWeierstrassPeriod_map_rat_eq_realPeriod (W : WeierstrassCurve ℚ) :
    realWeierstrassPeriod (W.map (algebraMap ℚ ℝ)) = realPeriod W := by
  unfold realWeierstrassPeriod realPeriod realPosLocus
  simp only [weierstrassFourCubic_map_rat_eq_realCubic]

/-- Every prime `p` with `p % 3 = 1` gives `Fintype.card (InfinitePlace (CyclicCubicField p)) = 3`. -/
theorem card_infinitePlace_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Fintype.card (InfinitePlace (CyclicCubicField p)) = 3 := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  have htot := isTotallyReal_cyclicCubicField p hp3
  have hdeg : Module.finrank ℚ K = 3 := finrank_cyclicCubicField p hp3
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hr2 : InfinitePlace.nrComplexPlaces K = 0 := by
    unfold InfinitePlace.nrComplexPlaces
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr hw) (htot.isReal w)
  have hr1 : InfinitePlace.nrRealPlaces K = Fintype.card (InfinitePlace K) := by
    unfold InfinitePlace.nrRealPlaces
    exact Fintype.card_congr
      { toFun := fun w ↦ w.1
        invFun := fun w ↦ ⟨w, htot.isReal w⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hr1, hr2, hdeg] at hsum
  omega

/-- **Exact Archimedean Global Period Formula for Base-Changed Rational Curves Over `CyclicCubicField p`**:
For every rational Weierstrass curve `W : WeierstrassCurve ℚ` and every prime `p` with `p % 3 = 1`,
`globalMinimalArchimedeanPeriod (W.baseChange (CyclicCubicField p)) = (realPeriod W) ^ 3 / (p : ℝ)`. -/
theorem globalMinimalArchimedeanPeriod_baseChange_cyclicCubicField
    (W : WeierstrassCurve ℚ) (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    globalMinimalArchimedeanPeriod (W.baseChange (CyclicCubicField p)) =
      (realPeriod W) ^ 3 / (p : ℝ) := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  have htot := isTotallyReal_cyclicCubicField p hp3
  have hplace : ∀ w : InfinitePlace K,
      infinitePlacePeriod (W.baseChange K) w = realPeriod W := by
    intro w
    have hw : w.IsReal := htot.isReal w
    unfold infinitePlacePeriod
    rw [dite_eq_left hw]
    have hmap : (W.baseChange K).map (w.embedding_of_isReal hw) = W.map (algebraMap ℚ ℝ) := by
      unfold WeierstrassCurve.baseChange
      rw [WeierstrassCurve.map_map]
      congr 1
      exact Subsingleton.elim _ _
    rw [hmap, realWeierstrassPeriod_map_rat_eq_realPeriod]
  unfold globalMinimalArchimedeanPeriod
  have hprod : (∏ w : InfinitePlace K, infinitePlacePeriod (W.baseChange K) w) =
      (realPeriod W) ^ 3 := by
    rw [Finset.prod_congr rfl (fun w _ ↦ hplace w), Finset.prod_const, Finset.card_univ,
      card_infinitePlace_cyclicCubicField p hp3]
  have hdiscr : Real.sqrt |(NumberField.discr K : ℝ)| = (p : ℝ) := by
    have hd := discr_cyclicCubicField p hp3
    rw [hd]
    push_cast
    rw [abs_of_nonneg (sq_nonneg (p : ℝ)), Real.sqrt_sq (Nat.cast_nonneg p)]
  rw [hprod, hdiscr]

theorem globalMinimalArchimedeanPeriod_x024Twist_eq
    (p q : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (hq : 0 < q) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    letI : NeZero q := ⟨hq.ne'⟩
    globalMinimalArchimedeanPeriod ((x024Twist q).baseChange (CyclicCubicField p)) =
      (realPeriod (x024Twist q)) ^ 3 / (p : ℝ) ∧
    globalMinimalArchimedeanPeriod ((x024Twist q).baseChange (CyclicCubicField p)) =
      (realPeriod x024Curve) ^ 3 / ((p : ℝ) * (q : ℝ) * Real.sqrt (q : ℝ)) := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : NeZero q := ⟨hq.ne'⟩
  have heq := globalMinimalArchimedeanPeriod_baseChange_cyclicCubicField (x024Twist q) p hp3
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have heq2 : (realPeriod (x024Twist q)) ^ 3 / (p : ℝ) =
      (realPeriod x024Curve) ^ 3 / ((p : ℝ) * (q : ℝ) * Real.sqrt (q : ℝ)) := by
    rw [realPeriod_x024Twist_eq hq, div_pow,
      show (Real.sqrt (q : ℝ)) ^ 3 = (Real.sqrt (q : ℝ)) ^ 2 * Real.sqrt (q : ℝ) by ring,
      Real.sq_sqrt hqR_pos.le, div_div]
    ring
  exact ⟨heq, heq.trans heq2⟩

end CyclicCubicArchimedeanPeriods

end TruthMines.CyclicCubicTwoPartBsd

end
