/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.EulerLagrange

/-!
# 4D Lattice Exterior Calculus `(d₁, d₁*, d₂, d₂*)`, Exact Pointwise Hodge–Weitzenböck Identity, and Sharp `6`-Face Minimum Closed Support on `ℤ⁴`

Establishes the discrete cochain calculus on `ℤ⁴` underlying the all-amplitude Cartan torus
stationary action gap:
1. Polymorphic cochain operators `d1Z4`, `d1StarZ4`, `d2Z4`, `d2StarZ4`, `laplacianSiteZ4`,
   `laplacianPlaqZ4` over any `AddCommGroup R` (`ℝ`, `ℤ`, `ZMod 2`, …);
2. Exact cochain complex identities `d2Z4 (d1Z4 a) = 0`, `d1StarZ4 (d2StarZ4 j) = 0`, and the
   exact pointwise 2-form Hodge–Weitzenböck identity
   `d1Z4 (d1StarZ4 ω) p + d2StarZ4 (d2Z4 ω) p = laplacianPlaqZ4 ω p`;
3. Exact finite-support `ℓ²` adjoint pairings `tsum_d1Z4_mul_eq` and `tsum_mul_d2StarZ4_eq`;
4. Sharp `6`-plaquette minimum support theorem `six_le_card_support_of_d2Z4_eq_zero`: every
   non-zero finitely supported closed 2-cochain `m : PlaquetteZ4 → R` (`d2Z4 m = 0`) has at least
   `6` non-zero plaquettes (attained by `d1Z4` of a single link, e.g. `centerFlipConfig`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators

/-! ### 1. Lattice Shift Commutation & 3-Cube Indexing on `ℤ⁴` -/

theorem unShiftSiteZ4_comm (x : SiteZ4) (μ ν : Fin 4) :
    unShiftSiteZ4 (unShiftSiteZ4 x μ) ν = unShiftSiteZ4 (unShiftSiteZ4 x ν) μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · unfold unShiftSiteZ4
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
    exact Function.update_comm h _ _ x

theorem shiftSiteZ4_unShiftSiteZ4_comm (x : SiteZ4) {μ ν : Fin 4} (h : μ ≠ ν) :
    shiftSiteZ4 (unShiftSiteZ4 x μ) ν = unShiftSiteZ4 (shiftSiteZ4 x ν) μ := by
  unfold shiftSiteZ4 unShiftSiteZ4
  rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
  exact Function.update_comm h _ _ x

/-- Ordered 3-axis index `(α, β, γ)` with `0 ≤ α < β < γ < 4` (`4` per lattice site). -/
abbrev Cube3Idx : Type :=
  { t : Fin 4 × Fin 4 × Fin 4 // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

/-- Positively oriented elementary 3-cubes `(x, α < β < γ)` on `ℤ⁴`. -/
abbrev Cube3Z4 : Type :=
  SiteZ4 × Cube3Idx

/-- Constructor for an elementary 3-cube `(x, α < β < γ)` on `ℤ⁴`. -/
def mkCube3 (x : SiteZ4) (α β γ : Fin 4) (h1 : α < β) (h2 : β < γ) : Cube3Z4 :=
  (x, ⟨(α, β, γ), ⟨h1, h2⟩⟩)

/-! ### 2. Antisymmetric Extensions and Polymorphic Exterior Operators `(d₁, d₁*, d₂, d₂*, Δ)` -/

/-- Antisymmetric extension of a 2-cochain `ω : PlaquetteZ4 → R` to all axis pairs `(μ, ν)`. -/
def extPlaqZ4 {R : Type} [AddGroup R] (ω : PlaquetteZ4 → R)
    (x : SiteZ4) (μ ν : Fin 4) : R :=
  if hlt : μ < ν then ω ⟨(x, μ, ν), hlt⟩
  else if hgt : ν < μ then -ω ⟨(x, ν, μ), hgt⟩
  else 0

@[simp] theorem extPlaqZ4_of_lt {R : Type} [AddGroup R] (ω : PlaquetteZ4 → R)
    (x : SiteZ4) {μ ν : Fin 4} (h : μ < ν) :
    extPlaqZ4 ω x μ ν = ω ⟨(x, μ, ν), h⟩ := by
  simp [extPlaqZ4, h]

@[simp] theorem extPlaqZ4_self {R : Type} [AddGroup R] (ω : PlaquetteZ4 → R)
    (x : SiteZ4) (μ : Fin 4) :
    extPlaqZ4 ω x μ μ = 0 := by
  simp [extPlaqZ4]

theorem extPlaqZ4_swap {R : Type} [AddCommGroup R] (ω : PlaquetteZ4 → R)
    (x : SiteZ4) (μ ν : Fin 4) :
    extPlaqZ4 ω x ν μ = -extPlaqZ4 ω x μ ν := by
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · have hnot : ¬ ν < μ := not_lt.mpr (le_of_lt hlt)
    simp [extPlaqZ4, hlt, hnot]
  · simp [extPlaqZ4]
  · have hnot : ¬ μ < ν := not_lt.mpr (le_of_lt hgt)
    simp [extPlaqZ4, hgt, hnot]

/-- Totally antisymmetric extension of a 3-cochain `j : Cube3Z4 → R` to all axis triples. -/
def extCube3Z4 {R : Type} [AddGroup R] (j : Cube3Z4 → R)
    (x : SiteZ4) (α β γ : Fin 4) : R :=
  if h12 : α < β then
    if h23 : β < γ then j (mkCube3 x α β γ h12 h23)
    else if h32 : γ < β then
      if h13 : α < γ then -j (mkCube3 x α γ β h13 h32)
      else if h31 : γ < α then j (mkCube3 x γ α β h31 h12)
      else 0
    else 0
  else if h21 : β < α then
    if h13 : α < γ then -j (mkCube3 x β α γ h21 h13)
    else if h31 : γ < α then
      if h23 : β < γ then j (mkCube3 x β γ α h23 h31)
      else if h32 : γ < β then -j (mkCube3 x γ β α h32 h21)
      else 0
    else 0
  else 0

theorem extCube3Z4_of_lt {R : Type} [AddGroup R] (j : Cube3Z4 → R)
    (x : SiteZ4) {α β γ : Fin 4} (h1 : α < β) (h2 : β < γ) :
    extCube3Z4 j x α β γ = j (mkCube3 x α β γ h1 h2) := by
  simp [extCube3Z4, h1, h2]

theorem extCube3Z4_self12 {R : Type} [AddGroup R] (j : Cube3Z4 → R)
    (x : SiteZ4) (α γ : Fin 4) :
    extCube3Z4 j x α α γ = 0 := by
  simp [extCube3Z4]

theorem extCube3Z4_self23 {R : Type} [AddGroup R] (j : Cube3Z4 → R)
    (x : SiteZ4) (α β : Fin 4) :
    extCube3Z4 j x α β β = 0 := by
  unfold extCube3Z4
  split_ifs <;> first
    | rfl
    | exact False.elim (lt_irrefl _ ‹_›)

theorem extCube3Z4_self13 {R : Type} [AddGroup R] (j : Cube3Z4 → R)
    (x : SiteZ4) (α β : Fin 4) :
    extCube3Z4 j x α β α = 0 := by
  unfold extCube3Z4
  split_ifs <;> first
    | rfl
    | exact False.elim (lt_irrefl _ ‹_›)
    | exact False.elim (lt_asymm ‹_› ‹_›)

theorem extCube3Z4_swap12 {R : Type} [AddCommGroup R] (j : Cube3Z4 → R)
    (x : SiteZ4) (α β γ : Fin 4) :
    extCube3Z4 j x β α γ = -extCube3Z4 j x α β γ := by
  rcases lt_trichotomy α β with h12 | rfl | h21
  · have hn21 : ¬ β < α := not_lt.mpr (le_of_lt h12)
    rcases lt_trichotomy β γ with h23 | rfl | h32
    · simp [extCube3Z4, h12, hn21, h23]
    · simp [extCube3Z4, h12, hn21]
    · have hn23 : ¬ β < γ := not_lt.mpr (le_of_lt h32)
      rcases lt_trichotomy α γ with h13 | rfl | h31
      · simp [extCube3Z4, h12, hn21, h32, hn23, h13]
      · simp [extCube3Z4, h12, hn21]
      · have hn13 : ¬ α < γ := not_lt.mpr (le_of_lt h31)
        simp [extCube3Z4, h12, hn21, h32, hn23, h31, hn13]
  · simp [extCube3Z4]
  · have hn12 : ¬ α < β := not_lt.mpr (le_of_lt h21)
    rcases lt_trichotomy α γ with h13 | rfl | h31
    · simp [extCube3Z4, h21, hn12, h13]
    · simp [extCube3Z4, h21, hn12]
    · have hn13 : ¬ α < γ := not_lt.mpr (le_of_lt h31)
      rcases lt_trichotomy β γ with h23 | rfl | h32
      · simp [extCube3Z4, h21, hn12, h31, hn13, h23]
      · simp [extCube3Z4, h21, hn12]
      · have hn23 : ¬ β < γ := not_lt.mpr (le_of_lt h32)
        simp [extCube3Z4, h21, hn12, h31, hn13, h32, hn23]

theorem extCube3Z4_swap23 {R : Type} [AddCommGroup R] (j : Cube3Z4 → R)
    (x : SiteZ4) (α β γ : Fin 4) :
    extCube3Z4 j x α γ β = -extCube3Z4 j x α β γ := by
  rcases lt_trichotomy β γ with h23 | rfl | h32
  · have hn32 : ¬ γ < β := not_lt.mpr (le_of_lt h23)
    rcases lt_trichotomy α β with h12 | rfl | h21
    · have h13 : α < γ := lt_trans h12 h23
      simp [extCube3Z4, h23, hn32, h12, h13]
    · simp [extCube3Z4, h23, hn32]
    · have hn12 : ¬ α < β := not_lt.mpr (le_of_lt h21)
      rcases lt_trichotomy α γ with h13 | rfl | h31
      · simp [extCube3Z4, h23, hn32, h21, hn12, h13]
      · simp [extCube3Z4, h23, hn32]
      · have hn13 : ¬ α < γ := not_lt.mpr (le_of_lt h31)
        simp [extCube3Z4, h23, hn32, h21, hn12, h31, hn13]
  · rw [extCube3Z4_self23, neg_zero]
  · have hn23 : ¬ β < γ := not_lt.mpr (le_of_lt h32)
    rcases lt_trichotomy α γ with h13 | rfl | h31
    · have h12 : α < β := lt_trans h13 h32
      simp [extCube3Z4, h32, hn23, h13, h12]
    · simp [extCube3Z4, h32, hn23]
    · have hn13 : ¬ α < γ := not_lt.mpr (le_of_lt h31)
      rcases lt_trichotomy α β with h12 | rfl | h21
      · simp [extCube3Z4, h32, hn23, h31, hn13, h12]
      · simp [extCube3Z4, h32, hn23]
      · have hn12 : ¬ α < β := not_lt.mpr (le_of_lt h21)
        simp [extCube3Z4, h32, hn23, h31, hn13, h21, hn12]

theorem extCube3Z4_swap13 {R : Type} [AddCommGroup R] (j : Cube3Z4 → R)
    (x : SiteZ4) (α β γ : Fin 4) :
    extCube3Z4 j x γ β α = -extCube3Z4 j x α β γ := by
  rw [extCube3Z4_swap12 j x β γ α, extCube3Z4_swap23 j x β α γ,
      extCube3Z4_swap12 j x α β γ]
  abel

theorem shiftSiteZ4_unShiftSiteZ4_all (x : SiteZ4) (α β : Fin 4) :
    shiftSiteZ4 (unShiftSiteZ4 x α) β = unShiftSiteZ4 (shiftSiteZ4 x β) α := by
  by_cases h : α = β
  · subst h; rw [shiftSiteZ4_unShiftSiteZ4, unShiftSiteZ4_shiftSiteZ4]
  · exact shiftSiteZ4_unShiftSiteZ4_comm x h

/-- Discrete 1→2 exterior derivative `(d₁ a)(x, μ < ν) = a(x, μ) + a(x + e_μ, ν) - a(x + e_ν, μ) - a(x, ν)`. -/
def d1Z4 {R : Type} [AddCommGroup R] (a : LinkZ4 → R) (p : PlaquetteZ4) : R :=
  a (p.1.1, p.1.2.1) + a (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) -
    a (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) - a (p.1.1, p.1.2.2)

/-- Discrete 2→1 codifferential `(d₁* ω)(x, μ) = ∑_ν (ω(x, μ, ν) - ω(x - e_ν, μ, ν))`. -/
def d1StarZ4 {R : Type} [AddCommGroup R] (ω : PlaquetteZ4 → R) (e : LinkZ4) : R :=
  ∑ ν : Fin 4, (extPlaqZ4 ω e.1 e.2 ν - extPlaqZ4 ω (unShiftSiteZ4 e.1 ν) e.2 ν)

/-- Discrete 2→3 exterior derivative on elementary 3-cubes `(x, α < β < γ)`. -/
def d2Z4 {R : Type} [AddCommGroup R] (ω : PlaquetteZ4 → R) (c : Cube3Z4) : R :=
  let x := c.1
  let α := c.2.1.1
  let β := c.2.1.2.1
  let γ := c.2.1.2.2
  (extPlaqZ4 ω (shiftSiteZ4 x α) β γ - extPlaqZ4 ω x β γ) -
    (extPlaqZ4 ω (shiftSiteZ4 x β) α γ - extPlaqZ4 ω x α γ) +
    (extPlaqZ4 ω (shiftSiteZ4 x γ) α β - extPlaqZ4 ω x α β)

/-- Discrete 3→2 codifferential `(d₂* j)(x, μ < ν) = ∑_α (j(x - e_α, α, μ, ν) - j(x, α, μ, ν))`. -/
def d2StarZ4 {R : Type} [AddCommGroup R] (j : Cube3Z4 → R) (p : PlaquetteZ4) : R :=
  ∑ α : Fin 4,
    (extCube3Z4 j (unShiftSiteZ4 p.1.1 α) α p.1.2.1 p.1.2.2 -
      extCube3Z4 j p.1.1 α p.1.2.1 p.1.2.2)

/-- Scalar positive-semidefinite lattice Laplacian `(Δ f)(x) = ∑_α (2 f(x) - f(x + e_α) - f(x - e_α))`. -/
def laplacianSiteZ4 {R : Type} [AddCommGroup R] (f : SiteZ4 → R) (x : SiteZ4) : R :=
  ∑ α : Fin 4, (f x + f x - f (shiftSiteZ4 x α) - f (unShiftSiteZ4 x α))

/-- Plaquettewise lattice Laplacian acting diagonally on each of the 6 coordinate plane types. -/
def laplacianPlaqZ4 {R : Type} [AddCommGroup R] (ω : PlaquetteZ4 → R) (p : PlaquetteZ4) : R :=
  ∑ α : Fin 4,
    (ω p + ω p -
      ω ⟨(shiftSiteZ4 p.1.1 α, p.1.2.1, p.1.2.2), p.2⟩ -
      ω ⟨(unShiftSiteZ4 p.1.1 α, p.1.2.1, p.1.2.2), p.2⟩)

theorem extPlaqZ4_d1Z4 {R : Type} [AddCommGroup R] (a : LinkZ4 → R)
    (x : SiteZ4) (μ ν : Fin 4) :
    extPlaqZ4 (d1Z4 a) x μ ν =
      a (x, μ) + a (shiftSiteZ4 x μ, ν) - a (shiftSiteZ4 x ν, μ) - a (x, ν) := by
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · rw [extPlaqZ4_of_lt _ _ hlt]; rfl
  · rw [extPlaqZ4_self]; abel
  · rw [extPlaqZ4_swap, extPlaqZ4_of_lt _ _ hgt]
    unfold d1Z4; dsimp only; abel

theorem extCube3Z4_d2Z4 {R : Type} [AddCommGroup R] (ω : PlaquetteZ4 → R)
    (x : SiteZ4) (α β γ : Fin 4) :
    extCube3Z4 (d2Z4 ω) x α β γ =
      (extPlaqZ4 ω (shiftSiteZ4 x α) β γ - extPlaqZ4 ω x β γ) -
        (extPlaqZ4 ω (shiftSiteZ4 x β) α γ - extPlaqZ4 ω x α γ) +
        (extPlaqZ4 ω (shiftSiteZ4 x γ) α β - extPlaqZ4 ω x α β) := by
  rcases lt_trichotomy α β with h12 | rfl | h21
  · rcases lt_trichotomy β γ with h23 | rfl | h32
    · rw [extCube3Z4_of_lt _ _ h12 h23]; rfl
    · rw [extCube3Z4_self23]; simp only [extPlaqZ4_self, extPlaqZ4_swap ω _ β α]; abel
    · rcases lt_trichotomy α γ with h13 | rfl | h31
      · rw [extCube3Z4_swap23, extCube3Z4_of_lt _ _ h13 h32]
        unfold d2Z4 mkCube3; dsimp only
        rw [extPlaqZ4_swap ω (shiftSiteZ4 x α) γ β, extPlaqZ4_swap ω x γ β]
        abel
      · rw [extCube3Z4_self13]; simp only [extPlaqZ4_self, extPlaqZ4_swap ω _ β α]; abel
      · rw [extCube3Z4_swap23, extCube3Z4_swap12, neg_neg, extCube3Z4_of_lt _ _ h31 h12]
        unfold d2Z4 mkCube3; dsimp only
        rw [extPlaqZ4_swap ω (shiftSiteZ4 x α) γ β, extPlaqZ4_swap ω x γ β,
            extPlaqZ4_swap ω (shiftSiteZ4 x β) γ α, extPlaqZ4_swap ω x γ α]
        abel
  · rw [extCube3Z4_self12]; simp only [extPlaqZ4_self]; abel
  · rcases lt_trichotomy α γ with h13 | rfl | h31
    · rw [extCube3Z4_swap12, extCube3Z4_of_lt _ _ h21 h13]
      unfold d2Z4 mkCube3; dsimp only
      rw [extPlaqZ4_swap ω (shiftSiteZ4 x γ) β α, extPlaqZ4_swap ω x β α]
      abel
    · rw [extCube3Z4_self13]; simp only [extPlaqZ4_self, extPlaqZ4_swap ω _ α β]; abel
    · rcases lt_trichotomy β γ with h23 | rfl | h32
      · rw [extCube3Z4_swap12, extCube3Z4_swap23, neg_neg, extCube3Z4_of_lt _ _ h23 h31]
        unfold d2Z4 mkCube3; dsimp only
        rw [extPlaqZ4_swap ω (shiftSiteZ4 x β) γ α, extPlaqZ4_swap ω x γ α,
            extPlaqZ4_swap ω (shiftSiteZ4 x γ) β α, extPlaqZ4_swap ω x β α]
        abel
      · rw [extCube3Z4_self23]; simp only [extPlaqZ4_self, extPlaqZ4_swap ω _ β α]; abel
      · rw [extCube3Z4_swap13, extCube3Z4_of_lt _ _ h32 h21]
        unfold d2Z4 mkCube3; dsimp only
        rw [extPlaqZ4_swap ω (shiftSiteZ4 x α) γ β, extPlaqZ4_swap ω x γ β,
            extPlaqZ4_swap ω (shiftSiteZ4 x β) γ α, extPlaqZ4_swap ω x γ α,
            extPlaqZ4_swap ω (shiftSiteZ4 x γ) β α, extPlaqZ4_swap ω x β α]
        abel

/-- Exact cochain complex identity `d₂ ∘ d₁ = 0` on `ℤ⁴`. -/
theorem d2Z4_d1Z4 {R : Type} [AddCommGroup R] (a : LinkZ4 → R) (c : Cube3Z4) :
    d2Z4 (d1Z4 a) c = 0 := by
  rcases c with ⟨x, ⟨⟨α, β, γ⟩, _h1, _h2⟩⟩
  unfold d2Z4
  dsimp only
  simp only [extPlaqZ4_d1Z4, shiftSiteZ4_comm x β α,
    shiftSiteZ4_comm x γ α, shiftSiteZ4_comm x γ β]
  abel

private theorem sum_four_antisymm {R : Type} [AddCommGroup R]
    (F : Fin 4 → Fin 4 → R) (hanti : ∀ α ν, F ν α = -F α ν) (hdiag : ∀ α, F α α = 0) :
    (∑ ν : Fin 4, ∑ α : Fin 4, F α ν) = 0 := by
  simp only [Fin.sum_univ_four,
    hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hanti 0 1, hanti 0 2, hanti 0 3,
    hanti 1 2, hanti 1 3, hanti 2 3]
  abel

/-- Dual cochain complex identity `d₁* ∘ d₂* = 0` on `ℤ⁴`. -/
theorem d1StarZ4_d2StarZ4 {R : Type} [AddCommGroup R] (j : Cube3Z4 → R) (e : LinkZ4) :
    d1StarZ4 (d2StarZ4 j) e = 0 := by
  rcases e with ⟨x, μ⟩
  have hterm : ∀ ν : Fin 4,
      extPlaqZ4 (d2StarZ4 j) x μ ν - extPlaqZ4 (d2StarZ4 j) (unShiftSiteZ4 x ν) μ ν =
        ∑ α : Fin 4,
          ((extCube3Z4 j (unShiftSiteZ4 x α) α μ ν + extCube3Z4 j (unShiftSiteZ4 x ν) α μ ν) -
            extCube3Z4 j x α μ ν -
            extCube3Z4 j (unShiftSiteZ4 (unShiftSiteZ4 x ν) α) α μ ν) := by
    intro ν
    rcases lt_trichotomy μ ν with hlt | rfl | hgt
    · simp only [extPlaqZ4_of_lt _ _ hlt, d2StarZ4, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => by abel
    · simp only [extPlaqZ4_self, extCube3Z4_self23]
      rw [Finset.sum_eq_zero fun _ _ => by abel]
      abel
    · rw [extPlaqZ4_swap _ x ν μ, extPlaqZ4_swap _ (unShiftSiteZ4 x ν) ν μ,
          extPlaqZ4_of_lt _ x hgt, extPlaqZ4_of_lt _ (unShiftSiteZ4 x ν) hgt]
      unfold d2StarZ4; dsimp only
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [extCube3Z4_swap23 j (unShiftSiteZ4 x α) α ν μ,
          extCube3Z4_swap23 j x α ν μ,
          extCube3Z4_swap23 j (unShiftSiteZ4 (unShiftSiteZ4 x ν) α) α ν μ,
          extCube3Z4_swap23 j (unShiftSiteZ4 x ν) α ν μ]
      abel
  unfold d1StarZ4
  dsimp only
  simp_rw [hterm]
  exact sum_four_antisymm
    (fun α ν =>
      (extCube3Z4 j (unShiftSiteZ4 x α) α μ ν + extCube3Z4 j (unShiftSiteZ4 x ν) α μ ν) -
        extCube3Z4 j x α μ ν -
        extCube3Z4 j (unShiftSiteZ4 (unShiftSiteZ4 x ν) α) α μ ν)
    (fun α ν => by
      rw [unShiftSiteZ4_comm x α ν,
          extCube3Z4_swap13 j (unShiftSiteZ4 x ν) α μ ν,
          extCube3Z4_swap13 j (unShiftSiteZ4 x α) α μ ν,
          extCube3Z4_swap13 j x α μ ν,
          extCube3Z4_swap13 j (unShiftSiteZ4 (unShiftSiteZ4 x ν) α) α μ ν]
      abel)
    (fun α => by simp only [extCube3Z4_self13]; abel)

/-- **Exact Pointwise 2-Form Hodge–Weitzenböck Identity on `ℤ⁴`**:
`(d₁ d₁* + d₂* d₂) ω = Δ_{ℤ⁴} ω` holds identically at every plaquette `p ∈ P(ℤ⁴)` over any
commutative additive group `R`, acting diagonally on the 6 coordinate plane types. -/
theorem hodge_weitzenbock_plaqZ4 {R : Type} [AddCommGroup R]
    (ω : PlaquetteZ4 → R) (p : PlaquetteZ4) :
    d1Z4 (d1StarZ4 ω) p + d2StarZ4 (d2Z4 ω) p = laplacianPlaqZ4 ω p := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hterm : ∀ α : Fin 4,
      (extPlaqZ4 ω x μ α - extPlaqZ4 ω (unShiftSiteZ4 x α) μ α) +
        (extPlaqZ4 ω (shiftSiteZ4 x μ) ν α - extPlaqZ4 ω (unShiftSiteZ4 (shiftSiteZ4 x μ) α) ν α) -
        (extPlaqZ4 ω (shiftSiteZ4 x ν) μ α - extPlaqZ4 ω (unShiftSiteZ4 (shiftSiteZ4 x ν) α) μ α) -
        (extPlaqZ4 ω x ν α - extPlaqZ4 ω (unShiftSiteZ4 x α) ν α) +
        (extCube3Z4 (d2Z4 ω) (unShiftSiteZ4 x α) α μ ν - extCube3Z4 (d2Z4 ω) x α μ ν) =
      ω ⟨(x, μ, ν), hμν⟩ + ω ⟨(x, μ, ν), hμν⟩ -
        ω ⟨(shiftSiteZ4 x α, μ, ν), hμν⟩ - ω ⟨(unShiftSiteZ4 x α, μ, ν), hμν⟩ := by
    intro α
    rw [extCube3Z4_d2Z4, extCube3Z4_d2Z4,
        shiftSiteZ4_unShiftSiteZ4 x α,
        shiftSiteZ4_unShiftSiteZ4_all x α μ,
        shiftSiteZ4_unShiftSiteZ4_all x α ν,
        extPlaqZ4_of_lt ω x hμν,
        extPlaqZ4_of_lt ω (shiftSiteZ4 x α) hμν,
        extPlaqZ4_of_lt ω (unShiftSiteZ4 x α) hμν,
        extPlaqZ4_swap ω _ α ν,
        extPlaqZ4_swap ω _ α ν,
        extPlaqZ4_swap ω _ α ν,
        extPlaqZ4_swap ω _ α ν,
        extPlaqZ4_swap ω _ α μ,
        extPlaqZ4_swap ω _ α μ,
        extPlaqZ4_swap ω _ α μ,
        extPlaqZ4_swap ω _ α μ]
    abel
  unfold d1Z4 d1StarZ4 d2StarZ4 laplacianPlaqZ4
  dsimp only
  simp only [Fin.sum_univ_four]
  have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2; have h3 := hterm 3
  rw [← h0, ← h1, ← h2, ← h3]
  abel

/-! ### 3. Finite-Support `ℓ²` Adjoint Identities for `(d₁, d₁*)` and `(d₂, d₂*)` -/

/-- Unit Kronecker 1-cochain supported on a single link `e₀ ∈ E(ℤ⁴)`. -/
def singleLink1 (e₀ : LinkZ4) (e : LinkZ4) : ℝ :=
  if e = e₀ then 1 else 0

/-- Unit Kronecker 3-cochain supported on a single 3-cube `c₀`. -/
def singleCube3 (c₀ : Cube3Z4) (c : Cube3Z4) : ℝ :=
  if c = c₀ then 1 else 0

private def fwdPlaqOfLink (x₀ : SiteZ4) (μ₀ ν : Fin 4) (h : ν ≠ μ₀) : PlaquetteZ4 :=
  if hlt : μ₀ < ν then mkPlaq x₀ μ₀ ν hlt
  else mkPlaq x₀ ν μ₀ (lt_of_le_of_ne (not_lt.mp hlt) h)

private def bwdPlaqOfLink (x₀ : SiteZ4) (μ₀ ν : Fin 4) (h : ν ≠ μ₀) : PlaquetteZ4 :=
  if hlt : μ₀ < ν then mkPlaq (unShiftSiteZ4 x₀ ν) μ₀ ν hlt
  else mkPlaq (unShiftSiteZ4 x₀ ν) ν μ₀ (lt_of_le_of_ne (not_lt.mp hlt) h)

private def starPlaquettesOfLink (x₀ : SiteZ4) (μ₀ : Fin 4) : Finset PlaquetteZ4 :=
  ((Finset.univ.erase μ₀).attach.image fun ν =>
      fwdPlaqOfLink x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) ∪
  ((Finset.univ.erase μ₀).attach.image fun ν =>
      bwdPlaqOfLink x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1)

private theorem d1Z4_singleLink1_eq_zero_of_notMem (x₀ : SiteZ4) (μ₀ : Fin 4)
    {p : PlaquetteZ4} (hp : p ∉ starPlaquettesOfLink x₀ μ₀) :
    d1Z4 (singleLink1 (x₀, μ₀)) p = 0 := by
  rcases p with ⟨⟨x, α, β⟩, hlt⟩
  have hne_αβ : α ≠ β := ne_of_lt hlt
  have hl1 : (x, α) ≠ (x₀, μ₀) := by
    rintro he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    apply hp; unfold starPlaquettesOfLink
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    left; refine ⟨β, Finset.mem_erase.mpr ⟨hne_αβ.symm, Finset.mem_univ _⟩, ?_⟩
    simp [fwdPlaqOfLink, hlt, mkPlaq]
  have hl4 : (x, β) ≠ (x₀, μ₀) := by
    rintro he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    apply hp; unfold starPlaquettesOfLink
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    left; refine ⟨α, Finset.mem_erase.mpr ⟨hne_αβ, Finset.mem_univ _⟩, ?_⟩
    have hnot : ¬ β < α := not_lt.mpr (le_of_lt hlt)
    simp [fwdPlaqOfLink, hnot, mkPlaq]
  have hl3 : (shiftSiteZ4 x β, α) ≠ (x₀, μ₀) := by
    rintro he; rcases Prod.mk.inj he with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 x₀ β := by rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; apply hp; unfold starPlaquettesOfLink
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    right; refine ⟨β, Finset.mem_erase.mpr ⟨hne_αβ.symm, Finset.mem_univ _⟩, ?_⟩
    simp [bwdPlaqOfLink, hlt, mkPlaq]
  have hl2 : (shiftSiteZ4 x α, β) ≠ (x₀, μ₀) := by
    rintro he; rcases Prod.mk.inj he with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 x₀ α := by rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; apply hp; unfold starPlaquettesOfLink
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    right; refine ⟨α, Finset.mem_erase.mpr ⟨hne_αβ, Finset.mem_univ _⟩, ?_⟩
    have hnot : ¬ β < α := not_lt.mpr (le_of_lt hlt)
    simp [bwdPlaqOfLink, hnot, mkPlaq]
  unfold d1Z4 singleLink1
  dsimp only
  simp [hl1, hl2, hl3, hl4]

private theorem tsum_d1Z4_singleLink1_mul (e₀ : LinkZ4) (ω : PlaquetteZ4 → ℝ) :
    (∑' p : PlaquetteZ4, d1Z4 (singleLink1 e₀) p * ω p) = d1StarZ4 ω e₀ := by
  rcases e₀ with ⟨x₀, μ₀⟩
  have hzero : ∀ p ∉ starPlaquettesOfLink x₀ μ₀,
      d1Z4 (singleLink1 (x₀, μ₀)) p * ω p = 0 := fun p hp => by
    rw [d1Z4_singleLink1_eq_zero_of_notMem x₀ μ₀ hp, zero_mul]
  rw [tsum_eq_sum hzero]
  have hdisj : Disjoint
      ((Finset.univ.erase μ₀).attach.image fun ν =>
        fwdPlaqOfLink x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1)
      ((Finset.univ.erase μ₀).attach.image fun ν =>
        bwdPlaqOfLink x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) := by
    rw [Finset.disjoint_left]
    intro p hpf hpb
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hpf hpb
    rcases hpf with ⟨ν₁, _, h1⟩; rcases hpb with ⟨ν₂, _, h2⟩
    have hs1 : p.1.1 = x₀ := by rw [← h1]; unfold fwdPlaqOfLink; split_ifs <;> rfl
    have hs2 : p.1.1 = unShiftSiteZ4 x₀ ν₂ := by rw [← h2]; unfold bwdPlaqOfLink; split_ifs <;> rfl
    have hcon := congrFun (hs1.symm.trans hs2) ν₂
    simp [unShiftSiteZ4] at hcon
    omega
  have hinj_f : ∀ (a b : { ν : Fin 4 // ν ∈ Finset.univ.erase μ₀ }),
      fwdPlaqOfLink x₀ μ₀ a.1 (Finset.mem_erase.mp a.2).1 =
        fwdPlaqOfLink x₀ μ₀ b.1 (Finset.mem_erase.mp b.2).1 → a = b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq; apply Subtype.ext; dsimp only at heq ⊢
    have ha_ne : a ≠ μ₀ := (Finset.mem_erase.mp ha).1
    have hb_ne : b ≠ μ₀ := (Finset.mem_erase.mp hb).1
    unfold fwdPlaqOfLink at heq
    split_ifs at heq with h1 h2 h2
    · exact (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2
    · exfalso; exact ha_ne (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2
    · exfalso; exact hb_ne (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2.symm
    · exact (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).1
  have hinj_b : ∀ (a b : { ν : Fin 4 // ν ∈ Finset.univ.erase μ₀ }),
      bwdPlaqOfLink x₀ μ₀ a.1 (Finset.mem_erase.mp a.2).1 =
        bwdPlaqOfLink x₀ μ₀ b.1 (Finset.mem_erase.mp b.2).1 → a = b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq; apply Subtype.ext; dsimp only at heq ⊢
    have hs1 : (bwdPlaqOfLink x₀ μ₀ a (Finset.mem_erase.mp ha).1).1.1 = unShiftSiteZ4 x₀ a := by
      unfold bwdPlaqOfLink; split_ifs <;> rfl
    have hs2 : (bwdPlaqOfLink x₀ μ₀ b (Finset.mem_erase.mp hb).1).1.1 = unShiftSiteZ4 x₀ b := by
      unfold bwdPlaqOfLink; split_ifs <;> rfl
    have hsite : unShiftSiteZ4 x₀ a = unShiftSiteZ4 x₀ b := by rw [← hs1, heq, hs2]
    by_contra hab
    have hcon := congrFun hsite a
    simp [unShiftSiteZ4, Function.update_of_ne hab] at hcon
  unfold starPlaquettesOfLink
  rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => hinj_f a b h),
      Finset.sum_image (fun a _ b _ h => hinj_b a b h),
      ← Finset.sum_add_distrib]
  have hval : ∀ ν : { ν : Fin 4 // ν ∈ Finset.univ.erase μ₀ },
      d1Z4 (singleLink1 (x₀, μ₀)) (fwdPlaqOfLink x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) *
          ω (fwdPlaqOfLink x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) +
        d1Z4 (singleLink1 (x₀, μ₀)) (bwdPlaqOfLink x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) *
          ω (bwdPlaqOfLink x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) =
      extPlaqZ4 ω x₀ μ₀ ν.1 - extPlaqZ4 ω (unShiftSiteZ4 x₀ ν.1) μ₀ ν.1 := by
    intro ⟨ν, hν_mem⟩
    have hne : ν ≠ μ₀ := (Finset.mem_erase.mp hν_mem).1
    dsimp only
    unfold fwdPlaqOfLink bwdPlaqOfLink
    split_ifs with hlt
    · have hf2 : (shiftSiteZ4 x₀ μ₀, ν) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have hf3 : (shiftSiteZ4 x₀ ν, μ₀) ≠ (x₀, μ₀) := fun h => by
        have hv := congrFun (Prod.mk.inj h).1 ν; simp [shiftSiteZ4] at hv
      have hf4 : (x₀, ν) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have hb1 : (unShiftSiteZ4 x₀ ν, μ₀) ≠ (x₀, μ₀) := fun h => by
        have hv := congrFun (Prod.mk.inj h).1 ν; simp [unShiftSiteZ4] at hv
      have hb2 : (shiftSiteZ4 (unShiftSiteZ4 x₀ ν) μ₀, ν) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have hb3 : (shiftSiteZ4 (unShiftSiteZ4 x₀ ν) ν, μ₀) = (x₀, μ₀) := by simp
      have hb4 : (unShiftSiteZ4 x₀ ν, ν) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      simp only [d1Z4, mkPlaq, singleLink1, ↓reduceIte, hf2, hf3, hf4, hb1, hb2, hb3, hb4,
        extPlaqZ4_of_lt _ _ hlt]
      ring
    · have hgt : ν < μ₀ := lt_of_le_of_ne (not_lt.mp hlt) hne
      have hf1 : (x₀, ν) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have hf2 : (shiftSiteZ4 x₀ ν, μ₀) ≠ (x₀, μ₀) := fun h => by
        have hv := congrFun (Prod.mk.inj h).1 ν; simp [shiftSiteZ4] at hv
      have hf3 : (shiftSiteZ4 x₀ μ₀, ν) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have hb1 : (unShiftSiteZ4 x₀ ν, ν) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have hb2 : (shiftSiteZ4 (unShiftSiteZ4 x₀ ν) ν, μ₀) = (x₀, μ₀) := by simp
      have hb3 : (shiftSiteZ4 (unShiftSiteZ4 x₀ ν) μ₀, ν) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have hb4 : (unShiftSiteZ4 x₀ ν, μ₀) ≠ (x₀, μ₀) := fun h => by
        have hv := congrFun (Prod.mk.inj h).1 ν; simp [unShiftSiteZ4] at hv
      simp only [d1Z4, mkPlaq, singleLink1, ↓reduceIte, hf1, hf2, hf3, hb1, hb2, hb3, hb4]
      rw [extPlaqZ4_swap ω x₀ ν μ₀, extPlaqZ4_swap ω (unShiftSiteZ4 x₀ ν) ν μ₀,
          extPlaqZ4_of_lt ω x₀ hgt, extPlaqZ4_of_lt ω (unShiftSiteZ4 x₀ ν) hgt]
      ring
  simp_rw [hval]
  rw [Finset.sum_attach (Finset.univ.erase μ₀)
      (fun ν => extPlaqZ4 ω x₀ μ₀ ν - extPlaqZ4 ω (unShiftSiteZ4 x₀ ν) μ₀ ν)]
  unfold d1StarZ4
  dsimp only
  rw [← Finset.add_sum_erase Finset.univ
      (fun ν => extPlaqZ4 ω x₀ μ₀ ν - extPlaqZ4 ω (unShiftSiteZ4 x₀ ν) μ₀ ν)
      (Finset.mem_univ μ₀)]
  simp [extPlaqZ4_self]

/-- **Exact Finite-Support `(d₁, d₁*)` Adjoint Identity**:
For any 1-cochain `a : LinkZ4 → ℝ` supported in `S : Finset LinkZ4` and any 2-cochain
`ω : PlaquetteZ4 → ℝ`, `d1Z4 a * ω` has finite support and
`∑' p : PlaquetteZ4, d1Z4 a p * ω p = ∑ e ∈ S, a e * d1StarZ4 ω e`. -/
theorem tsum_d1Z4_mul_eq {a : LinkZ4 → ℝ} {S : Finset LinkZ4}
    (ha : ∀ e ∉ S, a e = 0) (ω : PlaquetteZ4 → ℝ) :
    (∑' p : PlaquetteZ4, d1Z4 a p * ω p) = ∑ e ∈ S, a e * d1StarZ4 ω e := by
  have ha_decomp : ∀ e : LinkZ4, a e = ∑ e₀ ∈ S, a e₀ * singleLink1 e₀ e := fun e => by
    unfold singleLink1
    by_cases he : e ∈ S
    · rw [Finset.sum_eq_single e
        (fun b _ hbe => by simp [Ne.symm hbe])
        (fun hnot => absurd he hnot)]
      simp
    · rw [ha e he, Finset.sum_eq_zero fun b hb => by
        have hne : e ≠ b := fun h => he (h ▸ hb)
        simp [hne]]
  have hd1_decomp : ∀ p : PlaquetteZ4,
      d1Z4 a p * ω p = ∑ e₀ ∈ S, a e₀ * (d1Z4 (singleLink1 e₀) p * ω p) := fun p => by
    conv_lhs => unfold d1Z4; rw [ha_decomp (p.1.1, p.1.2.1),
      ha_decomp (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2),
      ha_decomp (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1),
      ha_decomp (p.1.1, p.1.2.2)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₀ _ => ?_
    unfold d1Z4; ring
  have hsum_each : ∀ e₀ ∈ S, Summable (fun p : PlaquetteZ4 => a e₀ * (d1Z4 (singleLink1 e₀) p * ω p)) :=
    fun e₀ _ => summable_of_ne_finset_zero (s := starPlaquettesOfLink e₀.1 e₀.2) fun p hp => by
      rw [d1Z4_singleLink1_eq_zero_of_notMem e₀.1 e₀.2 hp, zero_mul, mul_zero]
  simp_rw [hd1_decomp]
  rw [Summable.tsum_finsetSum hsum_each]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  rw [tsum_mul_left, tsum_d1Z4_singleLink1_mul]

/-- The 6 elementary boundary plaquettes of a 3-cube `c = (x, α < β < γ)` on `ℤ⁴`. -/
def cubeFace_bc_hi (c : Cube3Z4) : PlaquetteZ4 :=
  mkPlaq (shiftSiteZ4 c.1 c.2.1.1) c.2.1.2.1 c.2.1.2.2 c.2.2.2
def cubeFace_bc_lo (c : Cube3Z4) : PlaquetteZ4 :=
  mkPlaq c.1 c.2.1.2.1 c.2.1.2.2 c.2.2.2
def cubeFace_ac_hi (c : Cube3Z4) : PlaquetteZ4 :=
  mkPlaq (shiftSiteZ4 c.1 c.2.1.2.1) c.2.1.1 c.2.1.2.2 (lt_trans c.2.2.1 c.2.2.2)
def cubeFace_ac_lo (c : Cube3Z4) : PlaquetteZ4 :=
  mkPlaq c.1 c.2.1.1 c.2.1.2.2 (lt_trans c.2.2.1 c.2.2.2)
def cubeFace_ab_hi (c : Cube3Z4) : PlaquetteZ4 :=
  mkPlaq (shiftSiteZ4 c.1 c.2.1.2.2) c.2.1.1 c.2.1.2.1 c.2.2.1
def cubeFace_ab_lo (c : Cube3Z4) : PlaquetteZ4 :=
  mkPlaq c.1 c.2.1.1 c.2.1.2.1 c.2.2.1

/-- `Finset` of the 6 elementary boundary plaquettes of `c : Cube3Z4`. -/
def cubeFaces6 (c : Cube3Z4) : Finset PlaquetteZ4 :=
  {cubeFace_bc_hi c, cubeFace_bc_lo c,
   cubeFace_ac_hi c, cubeFace_ac_lo c,
   cubeFace_ab_hi c, cubeFace_ab_lo c}

theorem d2Z4_eq_faces {R : Type} [AddCommGroup R] (ω : PlaquetteZ4 → R) (c : Cube3Z4) :
    d2Z4 ω c =
      (ω (cubeFace_bc_hi c) - ω (cubeFace_bc_lo c)) -
        (ω (cubeFace_ac_hi c) - ω (cubeFace_ac_lo c)) +
        (ω (cubeFace_ab_hi c) - ω (cubeFace_ab_lo c)) := by
  rcases c with ⟨x, ⟨⟨α, β, γ⟩, h1, h2⟩⟩
  have h13 : α < γ := lt_trans h1 h2
  unfold d2Z4 cubeFace_bc_hi cubeFace_bc_lo cubeFace_ac_hi cubeFace_ac_lo
    cubeFace_ab_hi cubeFace_ab_lo mkPlaq
  dsimp only
  rw [extPlaqZ4_of_lt _ _ h2, extPlaqZ4_of_lt _ _ h2,
      extPlaqZ4_of_lt _ _ h13, extPlaqZ4_of_lt _ _ h13,
      extPlaqZ4_of_lt _ _ h1, extPlaqZ4_of_lt _ _ h1]

private theorem shiftSiteZ4_ne_self (x : SiteZ4) (κ : Fin 4) :
    shiftSiteZ4 x κ ≠ x := by
  intro h; have hc := congrFun h κ; simp [shiftSiteZ4] at hc

private theorem unShiftSiteZ4_ne_self (x : SiteZ4) (κ : Fin 4) :
    unShiftSiteZ4 x κ ≠ x := by
  intro h; have hc := congrFun h κ; simp [unShiftSiteZ4] at hc

private theorem unShiftSiteZ4_shiftSiteZ4_eq_self_iff (x : SiteZ4) (α κ : Fin 4) :
    unShiftSiteZ4 (shiftSiteZ4 x α) κ = x ↔ κ = α := by
  constructor
  · intro h
    by_contra hne
    have hc := congrFun h κ
    simp [unShiftSiteZ4, shiftSiteZ4, Function.update_of_ne hne] at hc
  · rintro rfl; exact unShiftSiteZ4_shiftSiteZ4 x κ

private theorem extCube3Z4_singleCube3_of_site_ne (c₀ : Cube3Z4) {z : SiteZ4}
    (hz : z ≠ c₀.1) (κ μ ν : Fin 4) :
    extCube3Z4 (singleCube3 c₀) z κ μ ν = 0 := by
  have hne : ∀ t : Cube3Idx, (z, t) ≠ c₀ := fun t h => hz (congrArg Prod.fst h)
  unfold extCube3Z4
  split_ifs <;> simp [singleCube3, mkCube3, hne]

private theorem extCube3Z4_singleCube3_triple {x₀ : SiteZ4} {α β γ : Fin 4}
    (h1 : α < β) (h2 : β < γ) {κ μ ν : Fin 4} (hlt : μ < ν)
    (hnz : extCube3Z4 (singleCube3 (mkCube3 x₀ α β γ h1 h2)) x₀ κ μ ν ≠ 0) :
    (κ = α ∧ μ = β ∧ ν = γ) ∨ (κ = β ∧ μ = α ∧ ν = γ) ∨ (κ = γ ∧ μ = α ∧ ν = β) := by
  rcases lt_trichotomy κ μ with h12 | rfl | h21
  · rw [extCube3Z4_of_lt _ _ h12 hlt] at hnz
    unfold singleCube3 mkCube3 at hnz
    split_ifs at hnz with h
    · rcases Prod.mk.inj (Subtype.mk.inj (Prod.mk.inj h).2) with ⟨rfl, hbc⟩
      rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hnz
  · exact absurd (extCube3Z4_self12 _ x₀ κ ν) hnz
  · rcases lt_trichotomy κ ν with h13 | rfl | h31
    · rw [extCube3Z4_swap12, extCube3Z4_of_lt _ _ h21 h13, neg_ne_zero] at hnz
      unfold singleCube3 mkCube3 at hnz
      split_ifs at hnz with h
      · rcases Prod.mk.inj (Subtype.mk.inj (Prod.mk.inj h).2) with ⟨rfl, hbc⟩
        rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact absurd rfl hnz
    · exact absurd (extCube3Z4_self13 _ x₀ κ μ) hnz
    · rw [extCube3Z4_swap12, extCube3Z4_swap23, neg_neg, extCube3Z4_of_lt _ _ hlt h31] at hnz
      unfold singleCube3 mkCube3 at hnz
      split_ifs at hnz with h
      · rcases Prod.mk.inj (Subtype.mk.inj (Prod.mk.inj h).2) with ⟨rfl, hbc⟩
        rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact absurd rfl hnz

private theorem d2StarZ4_singleCube3_eq_zero_of_notMem (c₀ : Cube3Z4)
    {p : PlaquetteZ4} (hp : p ∉ cubeFaces6 c₀) :
    d2StarZ4 (singleCube3 c₀) p = 0 := by
  rcases c₀ with ⟨x₀, ⟨⟨α, β, γ⟩, h1, h2⟩⟩
  rcases p with ⟨⟨y, μ, ν⟩, hlt⟩
  unfold d2StarZ4
  dsimp only
  refine Finset.sum_eq_zero fun κ _ => ?_
  have h_hi : extCube3Z4 (singleCube3 (mkCube3 x₀ α β γ h1 h2)) (unShiftSiteZ4 y κ) κ μ ν = 0 := by
    by_cases hsite : unShiftSiteZ4 y κ = x₀
    · have hy : y = shiftSiteZ4 x₀ κ := by rw [← hsite, shiftSiteZ4_unShiftSiteZ4]
      by_contra hnz
      rcases extCube3Z4_singleCube3_triple h1 h2 hlt (hsite ▸ hnz) with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · subst hy; exact hp (by simp [cubeFaces6, cubeFace_bc_hi, mkPlaq])
      · subst hy; exact hp (by simp [cubeFaces6, cubeFace_ac_hi, mkPlaq])
      · subst hy; exact hp (by simp [cubeFaces6, cubeFace_ab_hi, mkPlaq])
    · exact extCube3Z4_singleCube3_of_site_ne _ hsite κ μ ν
  have h_lo : extCube3Z4 (singleCube3 (mkCube3 x₀ α β γ h1 h2)) y κ μ ν = 0 := by
    by_cases hsite : y = x₀
    · subst hsite
      by_contra hnz
      rcases extCube3Z4_singleCube3_triple h1 h2 hlt hnz with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hp (by simp [cubeFaces6, cubeFace_bc_lo, mkPlaq])
      · exact hp (by simp [cubeFaces6, cubeFace_ac_lo, mkPlaq])
      · exact hp (by simp [cubeFaces6, cubeFace_ab_lo, mkPlaq])
    · exact extCube3Z4_singleCube3_of_site_ne _ hsite κ μ ν
  change extCube3Z4 (singleCube3 (mkCube3 x₀ α β γ h1 h2)) (unShiftSiteZ4 y κ) κ μ ν -
    extCube3Z4 (singleCube3 (mkCube3 x₀ α β γ h1 h2)) y κ μ ν = 0
  rw [h_hi, h_lo, sub_self]

private theorem tsum_mul_d2StarZ4_singleCube3 (ω : PlaquetteZ4 → ℝ) (c₀ : Cube3Z4) :
    (∑' p : PlaquetteZ4, ω p * d2StarZ4 (singleCube3 c₀) p) = d2Z4 ω c₀ := by
  have hzero : ∀ p ∉ cubeFaces6 c₀, ω p * d2StarZ4 (singleCube3 c₀) p = 0 := fun p hp => by
    rw [d2StarZ4_singleCube3_eq_zero_of_notMem c₀ hp, mul_zero]
  rw [tsum_eq_sum hzero]
  rcases c₀ with ⟨x₀, ⟨⟨α, β, γ⟩, h1, h2⟩⟩
  dsimp only at h1 h2
  let c : Cube3Z4 := mkCube3 x₀ α β γ h1 h2
  change (∑ p ∈ cubeFaces6 c, ω p * d2StarZ4 (singleCube3 c) p) = d2Z4 ω c
  have h13 : α < γ := lt_trans h1 h2
  -- Pairwise distinctness of the 6 faces of `c`:
  have hne_bc : cubeFace_bc_hi c ≠ cubeFace_bc_lo c :=
    fun h => shiftSiteZ4_ne_self x₀ α (congrArg (fun p => p.1.1) h)
  have hne_ac : cubeFace_ac_hi c ≠ cubeFace_ac_lo c :=
    fun h => shiftSiteZ4_ne_self x₀ β (congrArg (fun p => p.1.1) h)
  have hne_ab : cubeFace_ab_hi c ≠ cubeFace_ab_lo c :=
    fun h => shiftSiteZ4_ne_self x₀ γ (congrArg (fun p => p.1.1) h)
  have hdir_bc_ac : ∀ p₁ ∈ ({cubeFace_bc_hi c, cubeFace_bc_lo c} : Finset PlaquetteZ4),
      ∀ p₂ ∈ ({cubeFace_ac_hi c, cubeFace_ac_lo c} : Finset PlaquetteZ4), p₁ ≠ p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hd1 : p₁.1.2.1 = β := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁
      rcases hp₁ with rfl | rfl <;> rfl
    have hd2 : p₂.1.2.1 = α := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₂
      rcases hp₂ with rfl | rfl <;> rfl
    exact ne_of_lt h1 (hd2.symm.trans ((congrArg (fun p => p.1.2.1) heq).symm.trans hd1))
  have hdir_ab : ∀ p₁ ∈ ({cubeFace_bc_hi c, cubeFace_bc_lo c, cubeFace_ac_hi c, cubeFace_ac_lo c} :
      Finset PlaquetteZ4),
      ∀ p₂ ∈ ({cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4), p₁ ≠ p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hd1 : p₁.1.2.2 = γ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁
      rcases hp₁ with rfl | rfl | rfl | rfl <;> rfl
    have hd2 : p₂.1.2.2 = β := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₂
      rcases hp₂ with rfl | rfl <;> rfl
    exact ne_of_lt h2 (hd2.symm.trans ((congrArg (fun p => p.1.2.2) heq).symm.trans hd1))
  have hsum6 : (∑ p ∈ cubeFaces6 c, ω p * d2StarZ4 (singleCube3 c) p) =
      ω (cubeFace_bc_hi c) * d2StarZ4 (singleCube3 c) (cubeFace_bc_hi c) +
      ω (cubeFace_bc_lo c) * d2StarZ4 (singleCube3 c) (cubeFace_bc_lo c) +
      ω (cubeFace_ac_hi c) * d2StarZ4 (singleCube3 c) (cubeFace_ac_hi c) +
      ω (cubeFace_ac_lo c) * d2StarZ4 (singleCube3 c) (cubeFace_ac_lo c) +
      ω (cubeFace_ab_hi c) * d2StarZ4 (singleCube3 c) (cubeFace_ab_hi c) +
      ω (cubeFace_ab_lo c) * d2StarZ4 (singleCube3 c) (cubeFace_ab_lo c) := by
    unfold cubeFaces6
    have n1 : cubeFace_bc_hi c ∉ ({cubeFace_bc_lo c, cubeFace_ac_hi c, cubeFace_ac_lo c,
        cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_bc, hdir_bc_ac _ (by simp) _ (by simp), hdir_bc_ac _ (by simp) _ (by simp),
        hdir_ab _ (by simp) _ (by simp), hdir_ab _ (by simp) _ (by simp)⟩
    have n2 : cubeFace_bc_lo c ∉ ({cubeFace_ac_hi c, cubeFace_ac_lo c,
        cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdir_bc_ac _ (by simp) _ (by simp), hdir_bc_ac _ (by simp) _ (by simp),
        hdir_ab _ (by simp) _ (by simp), hdir_ab _ (by simp) _ (by simp)⟩
    have n3 : cubeFace_ac_hi c ∉ ({cubeFace_ac_lo c,
        cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_ac, hdir_ab _ (by simp) _ (by simp), hdir_ab _ (by simp) _ (by simp)⟩
    have n4 : cubeFace_ac_lo c ∉ ({cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdir_ab _ (by simp) _ (by simp), hdir_ab _ (by simp) _ (by simp)⟩
    have n5 : cubeFace_ab_hi c ∉ ({cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
      simp [hne_ab]
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3,
        Finset.sum_insert n4, Finset.sum_insert n5, Finset.sum_singleton]
    ring
  rw [hsum6, d2Z4_eq_faces ω c]
  have hv_bc_hi : d2StarZ4 (singleCube3 c) (cubeFace_bc_hi c) = 1 := by
    change (∑ κ : Fin 4,
      (extCube3Z4 (singleCube3 c) (unShiftSiteZ4 (shiftSiteZ4 x₀ α) κ) κ β γ -
        extCube3Z4 (singleCube3 c) (shiftSiteZ4 x₀ α) κ β γ)) = 1
    rw [Finset.sum_eq_single α
      (fun κ _ hκα => by
        rw [extCube3Z4_singleCube3_of_site_ne c
              (fun h => hκα ((unShiftSiteZ4_shiftSiteZ4_eq_self_iff x₀ α κ).mp h)),
            extCube3Z4_singleCube3_of_site_ne c (shiftSiteZ4_ne_self x₀ α), sub_self])
      (fun h => absurd (Finset.mem_univ α) h)]
    rw [unShiftSiteZ4_shiftSiteZ4, extCube3Z4_of_lt _ _ h1 h2,
        extCube3Z4_singleCube3_of_site_ne c (shiftSiteZ4_ne_self x₀ α)]
    simp [singleCube3, c]
  have hv_bc_lo : d2StarZ4 (singleCube3 c) (cubeFace_bc_lo c) = -1 := by
    change (∑ κ : Fin 4,
      (extCube3Z4 (singleCube3 c) (unShiftSiteZ4 x₀ κ) κ β γ -
        extCube3Z4 (singleCube3 c) x₀ κ β γ)) = -1
    rw [Finset.sum_eq_single α
      (fun κ _ hκα => by
        rw [extCube3Z4_singleCube3_of_site_ne c (unShiftSiteZ4_ne_self x₀ κ)]
        have hz : extCube3Z4 (singleCube3 c) x₀ κ β γ = 0 := by
          by_contra hnz
          rcases extCube3Z4_singleCube3_triple h1 h2 h2 hnz with
              ⟨rfl, _, _⟩ | ⟨_, hβ, _⟩ | ⟨_, hβ, _⟩
          · exact hκα rfl
          · exact ne_of_lt h1 hβ.symm
          · exact ne_of_lt h1 hβ.symm
        rw [hz, sub_self])
      (fun h => absurd (Finset.mem_univ α) h)]
    rw [extCube3Z4_singleCube3_of_site_ne c (unShiftSiteZ4_ne_self x₀ α),
        extCube3Z4_of_lt _ _ h1 h2]
    simp [singleCube3, c]
  have hv_ac_hi : d2StarZ4 (singleCube3 c) (cubeFace_ac_hi c) = -1 := by
    change (∑ κ : Fin 4,
      (extCube3Z4 (singleCube3 c) (unShiftSiteZ4 (shiftSiteZ4 x₀ β) κ) κ α γ -
        extCube3Z4 (singleCube3 c) (shiftSiteZ4 x₀ β) κ α γ)) = -1
    rw [Finset.sum_eq_single β
      (fun κ _ hκβ => by
        rw [extCube3Z4_singleCube3_of_site_ne c
              (fun h => hκβ ((unShiftSiteZ4_shiftSiteZ4_eq_self_iff x₀ β κ).mp h)),
            extCube3Z4_singleCube3_of_site_ne c (shiftSiteZ4_ne_self x₀ β), sub_self])
      (fun h => absurd (Finset.mem_univ β) h)]
    rw [unShiftSiteZ4_shiftSiteZ4, extCube3Z4_swap12 _ x₀ α β γ, extCube3Z4_of_lt _ _ h1 h2,
        extCube3Z4_singleCube3_of_site_ne c (shiftSiteZ4_ne_self x₀ β)]
    simp [singleCube3, c]
  have hv_ac_lo : d2StarZ4 (singleCube3 c) (cubeFace_ac_lo c) = 1 := by
    change (∑ κ : Fin 4,
      (extCube3Z4 (singleCube3 c) (unShiftSiteZ4 x₀ κ) κ α γ -
        extCube3Z4 (singleCube3 c) x₀ κ α γ)) = 1
    rw [Finset.sum_eq_single β
      (fun κ _ hκβ => by
        rw [extCube3Z4_singleCube3_of_site_ne c (unShiftSiteZ4_ne_self x₀ κ)]
        have hz : extCube3Z4 (singleCube3 c) x₀ κ α γ = 0 := by
          by_contra hnz
          rcases extCube3Z4_singleCube3_triple h1 h2 h13 hnz with
              ⟨_, hα, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, hγ⟩
          · exact ne_of_lt h1 hα
          · exact hκβ rfl
          · exact ne_of_lt h2 hγ.symm
        rw [hz, sub_self])
      (fun h => absurd (Finset.mem_univ β) h)]
    rw [extCube3Z4_singleCube3_of_site_ne c (unShiftSiteZ4_ne_self x₀ β),
        extCube3Z4_swap12 _ x₀ α β γ, extCube3Z4_of_lt _ _ h1 h2]
    simp [singleCube3, c]
  have hv_ab_hi : d2StarZ4 (singleCube3 c) (cubeFace_ab_hi c) = 1 := by
    change (∑ κ : Fin 4,
      (extCube3Z4 (singleCube3 c) (unShiftSiteZ4 (shiftSiteZ4 x₀ γ) κ) κ α β -
        extCube3Z4 (singleCube3 c) (shiftSiteZ4 x₀ γ) κ α β)) = 1
    rw [Finset.sum_eq_single γ
      (fun κ _ hκγ => by
        rw [extCube3Z4_singleCube3_of_site_ne c
              (fun h => hκγ ((unShiftSiteZ4_shiftSiteZ4_eq_self_iff x₀ γ κ).mp h)),
            extCube3Z4_singleCube3_of_site_ne c (shiftSiteZ4_ne_self x₀ γ), sub_self])
      (fun h => absurd (Finset.mem_univ γ) h)]
    rw [unShiftSiteZ4_shiftSiteZ4, extCube3Z4_swap12 _ x₀ α γ β,
        extCube3Z4_swap23 _ x₀ α β γ, neg_neg, extCube3Z4_of_lt _ _ h1 h2,
        extCube3Z4_singleCube3_of_site_ne c (shiftSiteZ4_ne_self x₀ γ)]
    simp [singleCube3, c]
  have hv_ab_lo : d2StarZ4 (singleCube3 c) (cubeFace_ab_lo c) = -1 := by
    change (∑ κ : Fin 4,
      (extCube3Z4 (singleCube3 c) (unShiftSiteZ4 x₀ κ) κ α β -
        extCube3Z4 (singleCube3 c) x₀ κ α β)) = -1
    rw [Finset.sum_eq_single γ
      (fun κ _ hκγ => by
        rw [extCube3Z4_singleCube3_of_site_ne c (unShiftSiteZ4_ne_self x₀ κ)]
        have hz : extCube3Z4 (singleCube3 c) x₀ κ α β = 0 := by
          by_contra hnz
          rcases extCube3Z4_singleCube3_triple h1 h2 h1 hnz with
              ⟨_, hα, _⟩ | ⟨_, _, hγ⟩ | ⟨rfl, _, _⟩
          · exact ne_of_lt h1 hα
          · exact ne_of_lt h2 hγ
          · exact hκγ rfl
        rw [hz, sub_self])
      (fun h => absurd (Finset.mem_univ γ) h)]
    rw [extCube3Z4_singleCube3_of_site_ne c (unShiftSiteZ4_ne_self x₀ γ),
        extCube3Z4_swap12 _ x₀ α γ β, extCube3Z4_swap23 _ x₀ α β γ, neg_neg,
        extCube3Z4_of_lt _ _ h1 h2]
    simp [singleCube3, c]
  rw [hv_bc_hi, hv_bc_lo, hv_ac_hi, hv_ac_lo, hv_ab_hi, hv_ab_lo]
  ring

/-- **Exact Finite-Support `(d₂, d₂*)` Adjoint Identity**:
For any 3-cochain `j : Cube3Z4 → ℝ` supported in `S_c : Finset Cube3Z4` and any 2-cochain
`ω : PlaquetteZ4 → ℝ`, `ω * d2StarZ4 j` has finite support and
`∑' p : PlaquetteZ4, ω p * d2StarZ4 j p = ∑ c ∈ S_c, d2Z4 ω c * j c`. -/
theorem tsum_mul_d2StarZ4_eq {j : Cube3Z4 → ℝ} {S_c : Finset Cube3Z4}
    (hj : ∀ c ∉ S_c, j c = 0) (ω : PlaquetteZ4 → ℝ) :
    (∑' p : PlaquetteZ4, ω p * d2StarZ4 j p) = ∑ c ∈ S_c, d2Z4 ω c * j c := by
  have hj_decomp : ∀ c : Cube3Z4, j c = ∑ c₀ ∈ S_c, j c₀ * singleCube3 c₀ c := fun c => by
    unfold singleCube3
    by_cases hc : c ∈ S_c
    · rw [Finset.sum_eq_single c
        (fun b _ hbc => by simp [Ne.symm hbc])
        (fun hnot => absurd hc hnot)]
      simp
    · rw [hj c hc, Finset.sum_eq_zero fun b hb => by
        have hne : c ≠ b := fun h => hc (h ▸ hb)
        simp [hne]]
  have hext_lt : ∀ (z : SiteZ4) {a b c : Fin 4} (h1 : a < b) (h2 : b < c),
      extCube3Z4 j z a b c = ∑ c₀ ∈ S_c, j c₀ * extCube3Z4 (singleCube3 c₀) z a b c := by
    intro z a b c h1 h2
    simp_rw [extCube3Z4_of_lt _ z h1 h2]
    exact hj_decomp (mkCube3 z a b c h1 h2)
  have hext_decomp : ∀ (z : SiteZ4) (α β γ : Fin 4),
      extCube3Z4 j z α β γ = ∑ c₀ ∈ S_c, j c₀ * extCube3Z4 (singleCube3 c₀) z α β γ := by
    intro z α β γ
    rcases lt_trichotomy α β with h12 | rfl | h21
    · rcases lt_trichotomy β γ with h23 | rfl | h32
      · exact hext_lt z h12 h23
      · simp [extCube3Z4_self23]
      · rcases lt_trichotomy α γ with h13 | rfl | h31
        · simp_rw [extCube3Z4_swap23 _ z α γ β, hext_lt z h13 h32, mul_neg, Finset.sum_neg_distrib]
        · simp [extCube3Z4_self13]
        · simp_rw [extCube3Z4_swap23 _ z α γ β, extCube3Z4_swap12 _ z γ α β, neg_neg]
          exact hext_lt z h31 h12
    · simp [extCube3Z4_self12]
    · rcases lt_trichotomy α γ with h13 | rfl | h31
      · simp_rw [extCube3Z4_swap12 _ z β α γ, hext_lt z h21 h13, mul_neg, Finset.sum_neg_distrib]
      · simp [extCube3Z4_self13]
      · rcases lt_trichotomy β γ with h23 | rfl | h32
        · simp_rw [extCube3Z4_swap12 _ z β α γ, extCube3Z4_swap23 _ z β γ α, neg_neg]
          exact hext_lt z h23 h31
        · simp [extCube3Z4_self23]
        · simp_rw [extCube3Z4_swap13 _ z γ β α, hext_lt z h32 h21, mul_neg, Finset.sum_neg_distrib]
  have hd2s_decomp : ∀ p : PlaquetteZ4,
      ω p * d2StarZ4 j p = ∑ c₀ ∈ S_c, j c₀ * (ω p * d2StarZ4 (singleCube3 c₀) p) := fun p => by
    unfold d2StarZ4
    simp_rw [hext_decomp, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    simp only [Fin.sum_univ_four]
    ring
  have hsum_each : ∀ c₀ ∈ S_c,
      Summable (fun p : PlaquetteZ4 => j c₀ * (ω p * d2StarZ4 (singleCube3 c₀) p)) :=
    fun c₀ _ => summable_of_ne_finset_zero (s := cubeFaces6 c₀) fun p hp => by
      rw [d2StarZ4_singleCube3_eq_zero_of_notMem c₀ hp, mul_zero, mul_zero]
  simp_rw [hd2s_decomp]
  rw [Summable.tsum_finsetSum hsum_each]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  rw [tsum_mul_left, tsum_mul_d2StarZ4_singleCube3, mul_comm]

/-! ### 4. Sharp `6`-Face Minimum Closed 2-Cochain Support & Non-Negative Vanishing Theorem -/

private theorem fin_sum_telescope {R : Type} [AddCommGroup R] (f : ℤ → R) (a : ℤ) :
    ∀ n : ℕ, (∑ k : Fin n, (f (a + (k : ℤ) + 1) - f (a + (k : ℤ)))) = f (a + (n : ℤ)) - f a
  | 0 => by simp
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [fin_sum_telescope f a n]
      push_cast
      have h1 : a + ((n : ℤ) + 1) = a + (n : ℤ) + 1 := by ring
      rw [h1]
      abel

/-- Coordinate slice constructor overriding coordinates `(α, μ, ν)` of `x₀` by `(a, u, v)`. -/
def sliceSite (x₀ : SiteZ4) (μ ν α : Fin 4) (a u v : ℤ) : SiteZ4 :=
  Function.update (Function.update (Function.update x₀ α a) μ u) ν v

private theorem sliceSite_coords (x₀ : SiteZ4) {μ ν α : Fin 4}
    (hμν : μ ≠ ν) (hαμ : α ≠ μ) (hαν : α ≠ ν) (a u v : ℤ) :
    sliceSite x₀ μ ν α a u v α = a ∧
      sliceSite x₀ μ ν α a u v μ = u ∧
      sliceSite x₀ μ ν α a u v ν = v := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sliceSite
    rw [Function.update_of_ne hαν, Function.update_of_ne hαμ, Function.update_self]
  · unfold sliceSite
    rw [Function.update_of_ne hμν, Function.update_self]
  · unfold sliceSite
    exact Function.update_self _ _ _

private theorem sliceSite_self (x₀ : SiteZ4) (μ ν α : Fin 4) :
    sliceSite x₀ μ ν α (x₀ α) (x₀ μ) (x₀ ν) = x₀ := by
  unfold sliceSite
  simp

private theorem shift_sliceSite_α (x₀ : SiteZ4) {μ ν α : Fin 4}
    (hαμ : α ≠ μ) (hαν : α ≠ ν) (a u v : ℤ) :
    shiftSiteZ4 (sliceSite x₀ μ ν α a u v) α = sliceSite x₀ μ ν α (a + 1) u v := by
  ext k
  by_cases hkν : k = ν
  · subst hkν; simp [shiftSiteZ4, sliceSite, hαν.symm]
  · by_cases hkμ : k = μ
    · subst hkμ; simp [shiftSiteZ4, sliceSite, hkν, hαμ.symm]
    · by_cases hkα : k = α
      · subst hkα; simp [shiftSiteZ4, sliceSite, hkν, hkμ]
      · simp [shiftSiteZ4, sliceSite, hkν, hkμ, hkα]

private theorem shift_sliceSite_μ (x₀ : SiteZ4) {μ ν α : Fin 4}
    (hμν : μ ≠ ν) (a u v : ℤ) :
    shiftSiteZ4 (sliceSite x₀ μ ν α a u v) μ = sliceSite x₀ μ ν α a (u + 1) v := by
  ext k
  by_cases hkν : k = ν
  · subst hkν; simp [shiftSiteZ4, sliceSite, hμν.symm]
  · by_cases hkμ : k = μ
    · subst hkμ; simp [shiftSiteZ4, sliceSite, hkν]
    · simp [shiftSiteZ4, sliceSite, hkν, hkμ]

private theorem shift_sliceSite_ν (x₀ : SiteZ4) (μ ν α : Fin 4) (a u v : ℤ) :
    shiftSiteZ4 (sliceSite x₀ μ ν α a u v) ν = sliceSite x₀ μ ν α a u (v + 1) := by
  ext k
  by_cases hkν : k = ν
  · subst hkν; simp [shiftSiteZ4, sliceSite]
  · simp [shiftSiteZ4, sliceSite, hkν]

/-- **2D Plane-Slice Conservation Law for Finitely Supported Closed 2-Cochains on `ℤ⁴`**:
If `m : PlaquetteZ4 → R` vanishes outside `S : Finset PlaquetteZ4` and `d2Z4 m = 0`, then on
every 2D coordinate plane `(μ < ν)` through `x₀`, the finite sum of `m` over the `(μ, ν)`-slice
 vanishes identically (`0 : R`). -/
theorem sum_plane_slice_eq_zero_of_d2Z4_eq_zero {R : Type} [AddCommGroup R]
    {m : PlaquetteZ4 → R} {S : Finset PlaquetteZ4}
    (hsupp : ∀ p ∉ S, m p = 0) (hd2 : ∀ c : Cube3Z4, d2Z4 m c = 0)
    (x₀ : SiteZ4) {μ ν α : Fin 4} (hμν : μ < ν) (hαμ : α ≠ μ) (hαν : α ≠ ν) :
    let M : ℕ := S.sup (fun p => (p.1.1 α).natAbs + (p.1.1 μ).natAbs + (p.1.1 ν).natAbs) +
        ((x₀ α).natAbs + (x₀ μ).natAbs + (x₀ ν).natAbs) + 1
    let N : ℕ := 2 * M + 1
    (∑ ku : Fin N, ∑ kv : Fin N,
      m (mkPlaq (sliceSite x₀ μ ν α (x₀ α) (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ)))
        μ ν hμν)) = 0 := by
  intro M N
  have hμν_ne : μ ≠ ν := ne_of_lt hμν
  have hbound_S : ∀ p ∈ S,
      (p.1.1 α).natAbs < M ∧ (p.1.1 μ).natAbs < M ∧ (p.1.1 ν).natAbs < M := by
    intro p hp
    have hsup : (p.1.1 α).natAbs + (p.1.1 μ).natAbs + (p.1.1 ν).natAbs ≤
        S.sup (fun q => (q.1.1 α).natAbs + (q.1.1 μ).natAbs + (q.1.1 ν).natAbs) :=
      Finset.le_sup (f := fun q : PlaquetteZ4 =>
        (q.1.1 α).natAbs + (q.1.1 μ).natAbs + (q.1.1 ν).natAbs) hp
    dsimp only [M]
    omega
  have hext_zero_of_coord : ∀ (z : SiteZ4) (κ : Fin 4),
      (κ = α ∨ κ = μ ∨ κ = ν) →
      M ≤ (z κ).natAbs → ∀ γ₁ γ₂ : Fin 4, extPlaqZ4 m z γ₁ γ₂ = 0 := by
    intro z κ hκ_in hκ γ₁ γ₂
    have hm_zero : ∀ {a b : Fin 4} (hab : a < b), m ⟨(z, a, b), hab⟩ = 0 := by
      intro a b hab
      refine hsupp _ fun hmem => ?_
      have hb := hbound_S _ hmem
      rcases hκ_in with rfl | rfl | rfl
      · exact absurd hb.1 (not_lt.mpr hκ)
      · exact absurd hb.2.1 (not_lt.mpr hκ)
      · exact absurd hb.2.2 (not_lt.mpr hκ)
    unfold extPlaqZ4
    split_ifs with h1 h2
    · exact hm_zero h1
    · rw [hm_zero h2, neg_zero]
    · rfl
  let Φ (a : ℤ) : R :=
    ∑ ku : Fin N, ∑ kv : Fin N,
      m (mkPlaq (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ))) μ ν hμν)
  have hΦ_step : ∀ a : ℤ, Φ (a + 1) = Φ a := by
    intro a
    have hdiff_zero : Φ (a + 1) - Φ a = 0 := by
      dsimp only [Φ]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      have hcell : ∀ (u v : ℤ),
          m (mkPlaq (sliceSite x₀ μ ν α (a + 1) u v) μ ν hμν) -
            m (mkPlaq (sliceSite x₀ μ ν α a u v) μ ν hμν) =
          (extPlaqZ4 m (sliceSite x₀ μ ν α a (u + 1) v) α ν -
            extPlaqZ4 m (sliceSite x₀ μ ν α a u v) α ν) -
          (extPlaqZ4 m (sliceSite x₀ μ ν α a u (v + 1)) α μ -
            extPlaqZ4 m (sliceSite x₀ μ ν α a u v) α μ) := by
        intro u v
        let z := sliceSite x₀ μ ν α a u v
        have h0 : extCube3Z4 (d2Z4 m) z α μ ν = 0 := by
          unfold extCube3Z4; split_ifs <;> simp [hd2]
        rw [extCube3Z4_d2Z4] at h0
        rw [shift_sliceSite_α x₀ hαμ hαν a u v,
            shift_sliceSite_μ x₀ hμν_ne a u v,
            shift_sliceSite_ν x₀ μ ν α a u v,
            extPlaqZ4_of_lt m _ hμν, extPlaqZ4_of_lt m _ hμν] at h0
        -- `h0 : (m_hi - m_lo) - (du) + (dv) = 0`, so `m_hi - m_lo = du - dv`:
        have heq : m (mkPlaq (sliceSite x₀ μ ν α (a + 1) u v) μ ν hμν) -
            m (mkPlaq (sliceSite x₀ μ ν α a u v) μ ν hμν) =
            (m (mkPlaq (sliceSite x₀ μ ν α (a + 1) u v) μ ν hμν) -
              m (mkPlaq (sliceSite x₀ μ ν α a u v) μ ν hμν)) -
            extCube3Z4 (d2Z4 m) z α μ ν := by
          have hz0 : extCube3Z4 (d2Z4 m) z α μ ν = 0 := by
            unfold extCube3Z4; split_ifs <;> simp [hd2]
          rw [hz0, sub_zero]
        rw [heq, extCube3Z4_d2Z4,
            shift_sliceSite_α x₀ hαμ hαν a u v,
            shift_sliceSite_μ x₀ hμν_ne a u v,
            shift_sliceSite_ν x₀ μ ν α a u v,
            extPlaqZ4_of_lt m _ hμν, extPlaqZ4_of_lt m _ hμν]
        unfold mkPlaq z
        abel
      simp_rw [hcell]
      have hsplit : (∑ ku : Fin N, ∑ kv : Fin N,
          ((extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ) + 1) (-(M : ℤ) + (kv : ℤ))) α ν -
            extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ))) α ν) -
           (extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ) + 1)) α μ -
            extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ))) α μ))) =
          (∑ ku : Fin N, ∑ kv : Fin N,
            (extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ) + 1) (-(M : ℤ) + (kv : ℤ))) α ν -
              extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ))) α ν)) -
          (∑ ku : Fin N, ∑ kv : Fin N,
            (extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ) + 1)) α μ -
              extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ))) α μ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_sub_distrib _ _
      rw [hsplit]
      have hsum_u : (∑ ku : Fin N, ∑ kv : Fin N,
          (extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ) + 1) (-(M : ℤ) + (kv : ℤ))) α ν -
            extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ))) α ν)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun kv _ => ?_
        let v := -(M : ℤ) + (kv : ℤ)
        rw [fin_sum_telescope (fun u => extPlaqZ4 m (sliceSite x₀ μ ν α a u v) α ν) (-(M : ℤ)) N]
        have hhi : extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (N : ℤ)) v) α ν = 0 := by
          refine hext_zero_of_coord _ μ (Or.inr (Or.inl rfl)) ?_ α ν
          rw [(sliceSite_coords x₀ hμν_ne hαμ hαν a _ v).2.1]
          dsimp only [N]; omega
        have hlo : extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ)) v) α ν = 0 := by
          refine hext_zero_of_coord _ μ (Or.inr (Or.inl rfl)) ?_ α ν
          rw [(sliceSite_coords x₀ hμν_ne hαμ hαν a _ v).2.1]
          omega
        rw [hhi, hlo, sub_self]
      have hsum_v : (∑ ku : Fin N, ∑ kv : Fin N,
          (extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ) + 1)) α μ -
            extPlaqZ4 m (sliceSite x₀ μ ν α a (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ))) α μ)) = 0 := by
        refine Finset.sum_eq_zero fun ku _ => ?_
        let u := -(M : ℤ) + (ku : ℤ)
        rw [fin_sum_telescope (fun v => extPlaqZ4 m (sliceSite x₀ μ ν α a u v) α μ) (-(M : ℤ)) N]
        have hhi : extPlaqZ4 m (sliceSite x₀ μ ν α a u (-(M : ℤ) + (N : ℤ))) α μ = 0 := by
          refine hext_zero_of_coord _ ν (Or.inr (Or.inr rfl)) ?_ α μ
          rw [(sliceSite_coords x₀ hμν_ne hαμ hαν a u _).2.2]
          dsimp only [N]; omega
        have hlo : extPlaqZ4 m (sliceSite x₀ μ ν α a u (-(M : ℤ))) α μ = 0 := by
          refine hext_zero_of_coord _ ν (Or.inr (Or.inr rfl)) ?_ α μ
          rw [(sliceSite_coords x₀ hμν_ne hαμ hαν a u _).2.2]
          omega
        rw [hhi, hlo, sub_self]
      rw [hsum_u, hsum_v, sub_self]
    exact sub_eq_zero.mp hdiff_zero
  have hΦ_shift : ∀ d : ℕ, Φ (x₀ α + (d : ℤ)) = Φ (x₀ α) := by
    intro d
    induction d with
    | zero => simp
    | succ k ih =>
        have hadd : x₀ α + ((k + 1 : ℕ) : ℤ) = (x₀ α + (k : ℤ)) + 1 := by push_cast; ring
        rw [hadd, hΦ_step, ih]
  let d₀ : ℕ := M + (x₀ α).natAbs
  change Φ (x₀ α) = 0
  rw [← hΦ_shift d₀]
  dsimp only [Φ]
  refine Finset.sum_eq_zero fun ku _ => Finset.sum_eq_zero fun kv _ => ?_
  have hz := hext_zero_of_coord
    (sliceSite x₀ μ ν α (x₀ α + (d₀ : ℤ)) (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ)))
    α (Or.inl rfl) (by
      rw [(sliceSite_coords x₀ hμν_ne hαμ hαν _ _ _).1]
      dsimp only [d₀]; omega) μ ν
  rwa [extPlaqZ4_of_lt _ _ hμν] at hz

private def orthPair (μ ν : Fin 4) : Fin 4 × Fin 4 :=
  match μ, ν with
  | 0, 1 => (2, 3)
  | 0, 2 => (1, 3)
  | 0, 3 => (1, 2)
  | 1, 2 => (0, 3)
  | 1, 3 => (0, 2)
  | _, _ => (0, 1)

private theorem orthPair_spec {μ ν : Fin 4} (hμν : μ < ν) :
    (orthPair μ ν).1 < (orthPair μ ν).2 ∧
      (orthPair μ ν).1 ≠ μ ∧ (orthPair μ ν).1 ≠ ν ∧
      (orthPair μ ν).2 ≠ μ ∧ (orthPair μ ν).2 ≠ ν := by
  revert hμν; fin_cases μ <;> fin_cases ν <;> decide

/-- **Non-Negative Closed 2-Cochain Vanishing Theorem**:
Every finitely supported non-negative 2-cochain `m : PlaquetteZ4 → ℝ` (`∀ p, 0 ≤ m p`) with
`d2Z4 m = 0` vanishes identically (`∀ p, m p = 0`). -/
theorem eq_zero_of_nonneg_of_d2Z4_eq_zero
    {m : PlaquetteZ4 → ℝ} {S : Finset PlaquetteZ4}
    (hsupp : ∀ p ∉ S, m p = 0) (hnn : ∀ p, 0 ≤ m p)
    (hd2 : ∀ c : Cube3Z4, d2Z4 m c = 0) (p₀ : PlaquetteZ4) :
    m p₀ = 0 := by
  rcases p₀ with ⟨⟨x₀, μ, ν⟩, hμν⟩
  let α := (orthPair μ ν).1
  rcases orthPair_spec hμν with ⟨_, hαμ, hαν, _, _⟩
  have hsum0 := sum_plane_slice_eq_zero_of_d2Z4_eq_zero hsupp hd2 x₀ hμν hαμ hαν
  dsimp only at hsum0
  let M : ℕ := S.sup (fun p => (p.1.1 α).natAbs + (p.1.1 μ).natAbs + (p.1.1 ν).natAbs) +
      ((x₀ α).natAbs + (x₀ μ).natAbs + (x₀ ν).natAbs) + 1
  let N : ℕ := 2 * M + 1
  change (∑ ku : Fin N, ∑ kv : Fin N,
    m (mkPlaq (sliceSite x₀ μ ν α (x₀ α) (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ)))
      μ ν hμν)) = 0 at hsum0
  have hu_lt : (x₀ μ).natAbs < M := by dsimp [M]; omega
  have hv_lt : (x₀ ν).natAbs < M := by dsimp [M]; omega
  let ku₀ : Fin N := ⟨(x₀ μ + (M : ℤ)).toNat, by dsimp [N]; omega⟩
  let kv₀ : Fin N := ⟨(x₀ ν + (M : ℤ)).toNat, by dsimp [N]; omega⟩
  have hku₀ : -(M : ℤ) + (ku₀ : ℤ) = x₀ μ := by dsimp [ku₀]; omega
  have hkv₀ : -(M : ℤ) + (kv₀ : ℤ) = x₀ ν := by dsimp [kv₀]; omega
  have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun ku _ =>
    Finset.sum_nonneg fun kv _ => hnn _)).mp hsum0 ku₀ (Finset.mem_univ ku₀)
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun kv _ => hnn _)).mp
    houter kv₀ (Finset.mem_univ kv₀)
  rw [hku₀, hkv₀, sliceSite_self] at hinner
  exact hinner

private def cubeOfPlaqAxis (z : SiteZ4) {μ ν : Fin 4} (hμν : μ < ν)
    (κ : Fin 4) (hκμ : κ ≠ μ) (hκν : κ ≠ ν) : Cube3Z4 :=
  if h1 : κ < μ then mkCube3 z κ μ ν h1 hμν
  else if h2 : κ < ν then mkCube3 z μ κ ν (lt_of_le_of_ne (not_lt.mp h1) hκμ.symm) h2
  else mkCube3 z μ ν κ hμν (lt_of_le_of_ne (not_lt.mp h2) hκν.symm)

private theorem exists_other_cubeFace_ne_zero {R : Type} [AddCommGroup R]
    {m : PlaquetteZ4 → R} (c : Cube3Z4) (hdc : d2Z4 m c = 0)
    {p : PlaquetteZ4} (hp_mem : p ∈ cubeFaces6 c) (hp_nz : m p ≠ 0) :
    ∃ q ∈ (cubeFaces6 c).erase p, m q ≠ 0 := by
  by_contra hnone
  simp only [not_exists, not_and, Classical.not_not] at hnone
  rcases c with ⟨x, ⟨⟨α, β, γ⟩, h1, h2⟩⟩
  let c₀ : Cube3Z4 := mkCube3 x α β γ h1 h2
  change d2Z4 m c₀ = 0 at hdc
  change p ∈ cubeFaces6 c₀ at hp_mem
  have hne_bc : cubeFace_bc_hi c₀ ≠ cubeFace_bc_lo c₀ :=
    fun h => shiftSiteZ4_ne_self x α (congrArg (fun q => q.1.1) h)
  have hne_ac : cubeFace_ac_hi c₀ ≠ cubeFace_ac_lo c₀ :=
    fun h => shiftSiteZ4_ne_self x β (congrArg (fun q => q.1.1) h)
  have hne_ab : cubeFace_ab_hi c₀ ≠ cubeFace_ab_lo c₀ :=
    fun h => shiftSiteZ4_ne_self x γ (congrArg (fun q => q.1.1) h)
  have hdir12 : ∀ q₁ ∈ ({cubeFace_bc_hi c₀, cubeFace_bc_lo c₀} : Finset PlaquetteZ4),
      ∀ q₂ ∈ ({cubeFace_ac_hi c₀, cubeFace_ac_lo c₀} : Finset PlaquetteZ4), q₁ ≠ q₂ := by
    intro q₁ hq₁ q₂ hq₂ heq
    have d1 : q₁.1.2.1 = β := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁; rcases hq₁ with rfl | rfl <;> rfl
    have d2 : q₂.1.2.1 = α := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₂; rcases hq₂ with rfl | rfl <;> rfl
    exact ne_of_lt h1 (d2.symm.trans ((congrArg (fun q => q.1.2.1) heq).symm.trans d1))
  have hdir3 : ∀ q₁ ∈ ({cubeFace_bc_hi c₀, cubeFace_bc_lo c₀, cubeFace_ac_hi c₀, cubeFace_ac_lo c₀} :
      Finset PlaquetteZ4),
      ∀ q₂ ∈ ({cubeFace_ab_hi c₀, cubeFace_ab_lo c₀} : Finset PlaquetteZ4), q₁ ≠ q₂ := by
    intro q₁ hq₁ q₂ hq₂ heq
    have d1 : q₁.1.2.2 = γ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁
      rcases hq₁ with rfl | rfl | rfl | rfl <;> rfl
    have d2 : q₂.1.2.2 = β := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₂; rcases hq₂ with rfl | rfl <;> rfl
    exact ne_of_lt h2 (d2.symm.trans ((congrArg (fun q => q.1.2.2) heq).symm.trans d1))
  have hz : ∀ q ∈ cubeFaces6 c₀, q ≠ p → m q = 0 :=
    fun q hq hne => hnone q (Finset.mem_erase.mpr ⟨hne, hq⟩)
  rw [d2Z4_eq_faces] at hdc
  unfold cubeFaces6 at hp_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hz (cubeFace_bc_lo c₀) (by simp [cubeFaces6]) hne_bc.symm,
        hz (cubeFace_ac_hi c₀) (by simp [cubeFaces6]) (hdir12 _ (by simp) _ (by simp)).symm,
        hz (cubeFace_ac_lo c₀) (by simp [cubeFaces6]) (hdir12 _ (by simp) _ (by simp)).symm,
        hz (cubeFace_ab_hi c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)).symm,
        hz (cubeFace_ab_lo c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)).symm] at hdc
    simp at hdc; exact hp_nz hdc
  · rw [hz (cubeFace_bc_hi c₀) (by simp [cubeFaces6]) hne_bc,
        hz (cubeFace_ac_hi c₀) (by simp [cubeFaces6]) (hdir12 _ (by simp) _ (by simp)).symm,
        hz (cubeFace_ac_lo c₀) (by simp [cubeFaces6]) (hdir12 _ (by simp) _ (by simp)).symm,
        hz (cubeFace_ab_hi c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)).symm,
        hz (cubeFace_ab_lo c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)).symm] at hdc
    simp at hdc; exact hp_nz hdc
  · rw [hz (cubeFace_bc_hi c₀) (by simp [cubeFaces6]) (hdir12 _ (by simp) _ (by simp)),
        hz (cubeFace_bc_lo c₀) (by simp [cubeFaces6]) (hdir12 _ (by simp) _ (by simp)),
        hz (cubeFace_ac_lo c₀) (by simp [cubeFaces6]) hne_ac.symm,
        hz (cubeFace_ab_hi c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)).symm,
        hz (cubeFace_ab_lo c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)).symm] at hdc
    simp at hdc; exact hp_nz hdc
  · rw [hz (cubeFace_bc_hi c₀) (by simp [cubeFaces6]) (hdir12 _ (by simp) _ (by simp)),
        hz (cubeFace_bc_lo c₀) (by simp [cubeFaces6]) (hdir12 _ (by simp) _ (by simp)),
        hz (cubeFace_ac_hi c₀) (by simp [cubeFaces6]) hne_ac,
        hz (cubeFace_ab_hi c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)).symm,
        hz (cubeFace_ab_lo c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)).symm] at hdc
    simp at hdc; exact hp_nz hdc
  · rw [hz (cubeFace_bc_hi c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)),
        hz (cubeFace_bc_lo c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)),
        hz (cubeFace_ac_hi c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)),
        hz (cubeFace_ac_lo c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)),
        hz (cubeFace_ab_lo c₀) (by simp [cubeFaces6]) hne_ab.symm] at hdc
    simp at hdc; exact hp_nz hdc
  · rw [hz (cubeFace_bc_hi c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)),
        hz (cubeFace_bc_lo c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)),
        hz (cubeFace_ac_hi c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)),
        hz (cubeFace_ac_lo c₀) (by simp [cubeFaces6]) (hdir3 _ (by simp) _ (by simp)),
        hz (cubeFace_ab_hi c₀) (by simp [cubeFaces6]) hne_ab] at hdc
    simp at hdc; exact hp_nz hdc

private theorem cubeOfPlaqAxis_faces_props (z : SiteZ4) {μ ν : Fin 4} (hμν : μ < ν)
    (κ : Fin 4) (hκμ : κ ≠ μ) (hκν : κ ≠ ν) :
    let c := cubeOfPlaqAxis z hμν κ hκμ hκν
    mkPlaq z μ ν hμν ∈ cubeFaces6 c ∧
    mkPlaq (shiftSiteZ4 z κ) μ ν hμν ∈ cubeFaces6 c ∧
    (∀ q ∈ cubeFaces6 c,
      ((q.1.2.1 = μ ∧ q.1.2.2 = ν ∧
        (q = mkPlaq z μ ν hμν ∨ q = mkPlaq (shiftSiteZ4 z κ) μ ν hμν)) ∨
       ((q.1.2.1 = κ ∨ q.1.2.2 = κ) ∧ q.1.1 κ = z κ)) ∧
      (∀ η : Fin 4, η ≠ κ → η ≠ μ → η ≠ ν → q.1.1 η = z η)) := by
  have hμν_ne : μ ≠ ν := ne_of_lt hμν
  unfold cubeOfPlaqAxis
  split_ifs with h1 h2
  · refine ⟨by simp [cubeFaces6, cubeFace_bc_lo, mkCube3],
      by simp [cubeFaces6, cubeFace_bc_hi, mkCube3], ?_⟩
    intro q hq
    unfold cubeFaces6 at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi, cubeFace_ac_lo,
        cubeFace_ab_hi, cubeFace_ab_lo, mkCube3, mkPlaq, shiftSiteZ4,
        hκμ, hκν, hκμ.symm, hκν.symm] <;>
      intro η h1' h2' h3' <;> simp [Function.update_of_ne h1', Function.update_of_ne h2',
        Function.update_of_ne h3']
  · refine ⟨by simp [cubeFaces6, cubeFace_ac_lo, mkCube3],
      by simp [cubeFaces6, cubeFace_ac_hi, mkCube3], ?_⟩
    intro q hq
    unfold cubeFaces6 at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi, cubeFace_ac_lo,
        cubeFace_ab_hi, cubeFace_ab_lo, mkCube3, mkPlaq, shiftSiteZ4,
        hκμ, hκν, hκμ.symm, hκν.symm] <;>
      intro η h1' h2' h3' <;> simp [Function.update_of_ne h1', Function.update_of_ne h2',
        Function.update_of_ne h3']
  · refine ⟨by simp [cubeFaces6, cubeFace_ab_lo, mkCube3],
      by simp [cubeFaces6, cubeFace_ab_hi, mkCube3], ?_⟩
    intro q hq
    unfold cubeFaces6 at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi, cubeFace_ac_lo,
        cubeFace_ab_hi, cubeFace_ab_lo, mkCube3, mkPlaq, shiftSiteZ4,
        hκμ, hκν, hκμ.symm, hκν.symm] <;>
      intro η h1' h2' h3' <;> simp [Function.update_of_ne h1', Function.update_of_ne h2',
        Function.update_of_ne h3']

private theorem cubeOfPlaqAxis_dirs_mem (z : SiteZ4) {μ ν : Fin 4} (hμν : μ < ν)
    (κ : Fin 4) (hκμ : κ ≠ μ) (hκν : κ ≠ ν)
    {q : PlaquetteZ4} (hq : q ∈ cubeFaces6 (cubeOfPlaqAxis z hμν κ hκμ hκν)) :
    (q.1.2.1 = κ ∨ q.1.2.1 = μ ∨ q.1.2.1 = ν) ∧
      (q.1.2.2 = κ ∨ q.1.2.2 = μ ∨ q.1.2.2 = ν) := by
  unfold cubeOfPlaqAxis at hq
  split_ifs at hq <;>
    (unfold cubeFaces6 at hq;
     simp only [Finset.mem_insert, Finset.mem_singleton] at hq;
     rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
       simp [cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi, cubeFace_ac_lo,
         cubeFace_ab_hi, cubeFace_ab_lo, mkCube3, mkPlaq])

/-- **Sharp `6`-Plaquette Minimum Closed 2-Cochain Support Theorem on `ℤ⁴`**:
Every non-zero finitely supported closed 2-cochain `m : PlaquetteZ4 → R` (`d2Z4 m = 0`, over
any commutative additive group `R`, including `ℤ`, `ℝ`, and `ZMod 2`) has at least `6` non-zero
plaquettes (`6 ≤ (S.filter (fun p => m p ≠ 0)).card`, attained sharply by `d1Z4` of a single link). -/
theorem six_le_card_support_of_d2Z4_eq_zero {R : Type} [AddCommGroup R] [DecidableEq R]
    {m : PlaquetteZ4 → R} {S : Finset PlaquetteZ4}
    (hsupp : ∀ p ∉ S, m p = 0) (hd2 : ∀ c : Cube3Z4, d2Z4 m c = 0)
    (hne : ∃ p₀ : PlaquetteZ4, m p₀ ≠ 0) :
    6 ≤ (S.filter (fun p => m p ≠ 0)).card := by
  obtain ⟨⟨⟨x₀, μ, ν⟩, hμν⟩, hp₀_nz⟩ := hne
  dsimp only at hμν
  let p₀ : PlaquetteZ4 := mkPlaq x₀ μ ν hμν
  change m p₀ ≠ 0 at hp₀_nz
  have hμν_ne : μ ≠ ν := ne_of_lt hμν
  let α := (orthPair μ ν).1
  let β := (orthPair μ ν).2
  rcases orthPair_spec hμν with ⟨hαβ_lt, hαμ, hαν, hβμ, hβν⟩
  have hαβ : α ≠ β := ne_of_lt hαβ_lt
  -- Four incident 3-cubes around `p₀`:
  let c₁ := cubeOfPlaqAxis x₀ hμν α hαμ hαν
  let c₂ := cubeOfPlaqAxis (unShiftSiteZ4 x₀ α) hμν α hαμ hαν
  let c₃ := cubeOfPlaqAxis x₀ hμν β hβμ hβν
  let c₄ := cubeOfPlaqAxis (unShiftSiteZ4 x₀ β) hμν β hβμ hβν
  have pr₁ := cubeOfPlaqAxis_faces_props x₀ hμν α hαμ hαν
  have pr₂ := cubeOfPlaqAxis_faces_props (unShiftSiteZ4 x₀ α) hμν α hαμ hαν
  have pr₃ := cubeOfPlaqAxis_faces_props x₀ hμν β hβμ hβν
  have pr₄ := cubeOfPlaqAxis_faces_props (unShiftSiteZ4 x₀ β) hμν β hβμ hβν
  have hp₀_c₂ : p₀ ∈ cubeFaces6 c₂ := by
    have hsh : shiftSiteZ4 (unShiftSiteZ4 x₀ α) α = x₀ := shiftSiteZ4_unShiftSiteZ4 x₀ α
    simpa [p₀, c₂, hsh] using pr₂.2.1
  have hp₀_c₄ : p₀ ∈ cubeFaces6 c₄ := by
    have hsh : shiftSiteZ4 (unShiftSiteZ4 x₀ β) β = x₀ := shiftSiteZ4_unShiftSiteZ4 x₀ β
    simpa [p₀, c₄, hsh] using pr₄.2.1
  obtain ⟨p₁, hp₁_er, hp₁_nz⟩ := exists_other_cubeFace_ne_zero c₁ (hd2 c₁) pr₁.1 hp₀_nz
  obtain ⟨p₂, hp₂_er, hp₂_nz⟩ := exists_other_cubeFace_ne_zero c₂ (hd2 c₂) hp₀_c₂ hp₀_nz
  obtain ⟨p₃, hp₃_er, hp₃_nz⟩ := exists_other_cubeFace_ne_zero c₃ (hd2 c₃) pr₃.1 hp₀_nz
  obtain ⟨p₄, hp₄_er, hp₄_nz⟩ := exists_other_cubeFace_ne_zero c₄ (hd2 c₄) hp₀_c₄ hp₀_nz
  rcases Finset.mem_erase.mp hp₁_er with ⟨hp₁_ne0, hp₁_in⟩
  rcases Finset.mem_erase.mp hp₂_er with ⟨hp₂_ne0, hp₂_in⟩
  rcases Finset.mem_erase.mp hp₃_er with ⟨hp₃_ne0, hp₃_in⟩
  rcases Finset.mem_erase.mp hp₄_er with ⟨hp₄_ne0, hp₄_in⟩
  -- Fifth neighbor `p₅` in the `(μ, ν)`-plane slice through `x₀`:
  have hsum0 := sum_plane_slice_eq_zero_of_d2Z4_eq_zero hsupp hd2 x₀ hμν hαμ hαν
  dsimp only at hsum0
  let M : ℕ := S.sup (fun p => (p.1.1 α).natAbs + (p.1.1 μ).natAbs + (p.1.1 ν).natAbs) +
      ((x₀ α).natAbs + (x₀ μ).natAbs + (x₀ ν).natAbs) + 1
  let N : ℕ := 2 * M + 1
  change (∑ ku : Fin N, ∑ kv : Fin N,
    m (mkPlaq (sliceSite x₀ μ ν α (x₀ α) (-(M : ℤ) + (ku : ℤ)) (-(M : ℤ) + (kv : ℤ)))
      μ ν hμν)) = 0 at hsum0
  let ku₀ : Fin N := ⟨(x₀ μ + (M : ℤ)).toNat, by dsimp [N, M]; omega⟩
  let kv₀ : Fin N := ⟨(x₀ ν + (M : ℤ)).toNat, by dsimp [N, M]; omega⟩
  have hku₀ : -(M : ℤ) + (ku₀ : ℤ) = x₀ μ := by dsimp [ku₀, M]; omega
  have hkv₀ : -(M : ℤ) + (kv₀ : ℤ) = x₀ ν := by dsimp [kv₀, M]; omega
  have hex5 : ∃ quv : Fin N × Fin N, quv ≠ (ku₀, kv₀) ∧
      m (mkPlaq (sliceSite x₀ μ ν α (x₀ α) (-(M : ℤ) + (quv.1 : ℤ)) (-(M : ℤ) + (quv.2 : ℤ)))
        μ ν hμν) ≠ 0 := by
    by_contra hnone5
    simp only [not_exists, not_and, Classical.not_not] at hnone5
    rw [← Fintype.sum_prod_type'] at hsum0
    rw [Finset.sum_eq_single (ku₀, kv₀)
      (fun quv _ hne => hnone5 quv hne)
      (fun h => absurd (Finset.mem_univ _) h)] at hsum0
    dsimp only at hsum0
    rw [hku₀, hkv₀, sliceSite_self] at hsum0
    exact hp₀_nz hsum0
  obtain ⟨⟨ku₅, kv₅⟩, hne_uv5, hp₅_nz⟩ := hex5
  dsimp only at hp₅_nz
  let u₅ : ℤ := -(M : ℤ) + (ku₅ : ℤ)
  let v₅ : ℤ := -(M : ℤ) + (kv₅ : ℤ)
  let p₅ : PlaquetteZ4 := mkPlaq (sliceSite x₀ μ ν α (x₀ α) u₅ v₅) μ ν hμν
  change m p₅ ≠ 0 at hp₅_nz
  have huv5_ne : u₅ ≠ x₀ μ ∨ v₅ ≠ x₀ ν := by
    by_contra hboth
    simp only [not_or, Classical.not_not] at hboth
    apply hne_uv5
    have h1 : (ku₅ : ℤ) = (ku₀ : ℤ) := by
      have h : -(M : ℤ) + (ku₅ : ℤ) = -(M : ℤ) + (ku₀ : ℤ) := hboth.1.trans hku₀.symm
      linarith
    have h2 : (kv₅ : ℤ) = (kv₀ : ℤ) := by
      have h : -(M : ℤ) + (kv₅ : ℤ) = -(M : ℤ) + (kv₀ : ℤ) := hboth.2.trans hkv₀.symm
      linarith
    exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2))
  -- Coordinate separation proofs for `{p₀, p₁, p₂, p₃, p₄, p₅}`:
  have hp₁_α : x₀ α ≤ p₁.1.1 α := by
    rcases (pr₁.2.2 p₁ hp₁_in).1 with ⟨_, _, rfl | rfl⟩ | ⟨_, hα⟩
    · exact absurd rfl hp₁_ne0
    · simp [mkPlaq, shiftSiteZ4]
    · omega
  have hp₂_α : p₂.1.1 α = x₀ α - 1 := by
    have hsh : shiftSiteZ4 (unShiftSiteZ4 x₀ α) α = x₀ := shiftSiteZ4_unShiftSiteZ4 x₀ α
    rcases (pr₂.2.2 p₂ hp₂_in).1 with ⟨_, _, rfl | hhi⟩ | ⟨_, hα⟩
    · simp [mkPlaq, unShiftSiteZ4]
    · rw [hsh] at hhi; exact absurd hhi hp₂_ne0
    · simpa [unShiftSiteZ4] using hα
  have hp₃_β : x₀ β ≤ p₃.1.1 β := by
    rcases (pr₃.2.2 p₃ hp₃_in).1 with ⟨_, _, rfl | rfl⟩ | ⟨_, hβ⟩
    · exact absurd rfl hp₃_ne0
    · simp [mkPlaq, shiftSiteZ4]
    · omega
  have hp₄_β : p₄.1.1 β = x₀ β - 1 := by
    have hsh : shiftSiteZ4 (unShiftSiteZ4 x₀ β) β = x₀ := shiftSiteZ4_unShiftSiteZ4 x₀ β
    rcases (pr₄.2.2 p₄ hp₄_in).1 with ⟨_, _, rfl | hhi⟩ | ⟨_, hβ⟩
    · simp [mkPlaq, unShiftSiteZ4]
    · rw [hsh] at hhi; exact absurd hhi hp₄_ne0
    · simpa [unShiftSiteZ4] using hβ
  have hp₃_α_eq : p₃.1.1 α = x₀ α := (pr₃.2.2 p₃ hp₃_in).2 α hαβ hαμ hαν
  have hp₄_α_eq : p₄.1.1 α = x₀ α := by
    have h := (pr₄.2.2 p₄ hp₄_in).2 α hαβ hαμ hαν
    simpa [unShiftSiteZ4, Function.update_of_ne hαβ] using h
  have h12 : p₁ ≠ p₂ := fun h => by have hc := congrArg (fun q => q.1.1 α) h; omega
  have h34 : p₃ ≠ p₄ := fun h => by have hc := congrArg (fun q => q.1.1 β) h; omega
  -- Direct check for `{p₁, p₂}` vs `{p₃, p₄}` using `α`-coord when plane=(μ,ν) and plane-set otherwise:
  have h_α_vs_β : ∀ q ∈ ({p₁, p₂} : Finset PlaquetteZ4),
      ∀ r ∈ ({p₃, p₄} : Finset PlaquetteZ4), q ≠ r := by
    intro q hq r hr heq
    have hr_α : r.1.1 α = x₀ α := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl; exact hp₃_α_eq; exact hp₄_α_eq
    have hr_mem_dirs :
        (r.1.2.1 = β ∨ r.1.2.1 = μ ∨ r.1.2.1 = ν) ∧
          (r.1.2.2 = β ∨ r.1.2.2 = μ ∨ r.1.2.2 = ν) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact cubeOfPlaqAxis_dirs_mem x₀ hμν β hβμ hβν hp₃_in
      · exact cubeOfPlaqAxis_dirs_mem (unShiftSiteZ4 x₀ β) hμν β hβμ hβν hp₄_in
    have hno_α_in_r : r.1.2.1 ≠ α ∧ r.1.2.2 ≠ α := by
      refine ⟨?_, ?_⟩
      · rcases hr_mem_dirs.1 with h | h | h <;> rw [h]
        · exact hαβ.symm
        · exact hαμ.symm
        · exact hαν.symm
      · rcases hr_mem_dirs.2 with h | h | h <;> rw [h]
        · exact hαβ.symm
        · exact hαμ.symm
        · exact hαν.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq_eq | hq_eq
    · rcases (pr₁.2.2 p₁ hp₁_in).1 with ⟨_, _, h10 | h1hi⟩ | ⟨hα_dir, _⟩
      · exact hp₁_ne0 h10
      · have hq_r : p₁ = r := hq_eq ▸ heq
        rw [← hq_r, h1hi] at hr_α
        simp [mkPlaq, shiftSiteZ4] at hr_α
      · have hq_r : p₁ = r := hq_eq ▸ heq
        rw [← hq_r] at hno_α_in_r
        rcases hα_dir with h1 | h2
        · exact hno_α_in_r.1 h1
        · exact hno_α_in_r.2 h2
    · have hq_r : p₂ = r := hq_eq ▸ heq
      rw [← hq_r] at hr_α
      linarith [hp₂_α, hr_α]
  -- `p₅` differs from `p₀, p₁, p₂, p₃, p₄` on `(coord μ, coord ν)` whenever plane=(μ, ν):
  have hp₅_coords : p₅.1.1 μ = u₅ ∧ p₅.1.1 ν = v₅ := by
    have hc := sliceSite_coords x₀ hμν_ne hαμ hαν (x₀ α) u₅ v₅
    exact ⟨hc.2.1, hc.2.2⟩
  have h5_ne : ∀ q ∈ ({p₀, p₁, p₂, p₃, p₄} : Finset PlaquetteZ4), q ≠ p₅ := by
    intro q hq heq
    have hq_plane : q.1.2.1 = μ ∧ q.1.2.2 = ν := by
      rw [heq]; exact ⟨rfl, rfl⟩
    have hq_uv : q.1.1 μ = x₀ μ ∧ q.1.1 ν = x₀ ν := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq_eq | hq_eq | hq_eq | hq_eq | hq_eq <;> rw [hq_eq] at hq_plane ⊢
      · exact ⟨rfl, rfl⟩
      · rcases (pr₁.2.2 p₁ hp₁_in).1 with ⟨_, _, h | h⟩ | ⟨hd, _⟩
        · rw [h]; exact ⟨rfl, rfl⟩
        · rw [h]; dsimp [mkPlaq, shiftSiteZ4]
          exact ⟨Function.update_of_ne hαμ.symm _ _, Function.update_of_ne hαν.symm _ _⟩
        · rcases hd with h1 | h2
          · exact absurd (h1.symm.trans hq_plane.1) hαμ
          · exact absurd (h2.symm.trans hq_plane.2) hαν
      · rcases (pr₂.2.2 p₂ hp₂_in).1 with ⟨_, _, h | h⟩ | ⟨hd, _⟩
        · rw [h]; dsimp [mkPlaq, unShiftSiteZ4]
          exact ⟨Function.update_of_ne hαμ.symm _ _, Function.update_of_ne hαν.symm _ _⟩
        · rw [h]; simp [mkPlaq, shiftSiteZ4_unShiftSiteZ4]
        · rcases hd with h1 | h2
          · exact absurd (h1.symm.trans hq_plane.1) hαμ
          · exact absurd (h2.symm.trans hq_plane.2) hαν
      · rcases (pr₃.2.2 p₃ hp₃_in).1 with ⟨_, _, h | h⟩ | ⟨hd, _⟩
        · rw [h]; exact ⟨rfl, rfl⟩
        · rw [h]; dsimp [mkPlaq, shiftSiteZ4]
          exact ⟨Function.update_of_ne hβμ.symm _ _, Function.update_of_ne hβν.symm _ _⟩
        · rcases hd with h1 | h2
          · exact absurd (h1.symm.trans hq_plane.1) hβμ
          · exact absurd (h2.symm.trans hq_plane.2) hβν
      · rcases (pr₄.2.2 p₄ hp₄_in).1 with ⟨_, _, h | h⟩ | ⟨hd, _⟩
        · rw [h]; dsimp [mkPlaq, unShiftSiteZ4]
          exact ⟨Function.update_of_ne hβμ.symm _ _, Function.update_of_ne hβν.symm _ _⟩
        · rw [h]; simp [mkPlaq, shiftSiteZ4_unShiftSiteZ4]
        · rcases hd with h1 | h2
          · exact absurd (h1.symm.trans hq_plane.1) hβμ
          · exact absurd (h2.symm.trans hq_plane.2) hβν
    rw [heq] at hq_uv
    rcases huv5_ne with hu | hv
    · exact hu (hp₅_coords.1.symm.trans hq_uv.1)
    · exact hv (hp₅_coords.2.symm.trans hq_uv.2)
  let W : Finset PlaquetteZ4 := {p₀, p₁, p₂, p₃, p₄, p₅}
  have hW_sub : W ⊆ S.filter (fun p => m p ≠ 0) := by
    intro q hq
    have hnz : m q ≠ 0 := by
      dsimp only [W] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact Finset.mem_filter.mpr ⟨by_contra fun hnot => hnz (hsupp q hnot), hnz⟩
  have hW_card : W.card = 6 := by
    dsimp only [W]
    have n0 : p₀ ∉ ({p₁, p₂, p₃, p₄, p₅} : Finset PlaquetteZ4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hp₁_ne0.symm, hp₂_ne0.symm, hp₃_ne0.symm, hp₄_ne0.symm, h5_ne p₀ (by simp)⟩
    have n1 : p₁ ∉ ({p₂, p₃, p₄, p₅} : Finset PlaquetteZ4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h_α_vs_β p₁ (by simp) p₃ (by simp),
        h_α_vs_β p₁ (by simp) p₄ (by simp), h5_ne p₁ (by simp)⟩
    have n2 : p₂ ∉ ({p₃, p₄, p₅} : Finset PlaquetteZ4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h_α_vs_β p₂ (by simp) p₃ (by simp),
        h_α_vs_β p₂ (by simp) p₄ (by simp), h5_ne p₂ (by simp)⟩
    have n3 : p₃ ∉ ({p₄, p₅} : Finset PlaquetteZ4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h34, h5_ne p₃ (by simp)⟩
    have n4 : p₄ ∉ ({p₅} : Finset PlaquetteZ4) := by
      simp [h5_ne p₄ (by simp)]
    rw [Finset.card_insert_of_notMem n0, Finset.card_insert_of_notMem n1,
        Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n3,
        Finset.card_insert_of_notMem n4, Finset.card_singleton]
  rw [← hW_card]
  exact Finset.card_le_card hW_sub

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support
