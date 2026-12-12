import TruthMines.NoThreeInLine.Defs
import Mathlib.Tactic.Tauto

/-!
# Odd-Order Symmetry Obstructions for the No-Three-In-Line Problem

Proves universal cardinality and minimal-defect obstructions across the dihedral symmetry
hierarchy (`rot2`, `rct4`, `rot4`, `ort1`, `ort2`, `full`) on odd `(2 * m + 1) × (2 * m + 1)`
Cartesian grids:

1. `center_not_mem_of_halfTurnInvariant`: any half-turn (`180°`, `rot2`) invariant
   no-three-in-line set containing a non-central point excludes the grid center `(m, m)`.
2. `not_odd_card_gt_one_of_halfTurnInvariant`: every half-turn-invariant (hence also every
   `rct4`) no-three-in-line set with cardinality `> 1` has strictly even cardinality (`2 ∣ S.card`),
   ruling out all `(2 * n - 1)`-point configurations (such as `149` at `n = 75` and `153` at `n = 77`).
3. `card_le_four_mul_of_quarterTurnInvariant`: every quarter-turn (`90°`, `rot4`) invariant
   no-three-in-line set on `(2 * m + 1) × (2 * m + 1)` (`m ≥ 1`) satisfies `S.card ≤ 4 * m = 2 * n - 2`
   (minimal defect `≥ 2`).
4. `card_le_four_mul_add_one_of_horizReflectInvariant`: every single-orthogonal-reflection
   (`ort1`) invariant no-three-in-line set on `(2 * m + 1) × (2 * m + 1)` satisfies
   `S.card ≤ 4 * m + 1 = 2 * n - 1` (minimal defect `≥ 1`, excluding `2 * n` at every odd order).
5. `card_le_four_mul_of_doubleOrthoInvariant`: every doubly-orthogonal-reflection (`ort2` and
   `full`) invariant no-three-in-line set on `(2 * m + 1) × (2 * m + 1)` (`m ≥ 1`) satisfies
   `S.card ≤ 4 * m = 2 * n - 2` (minimal defect `≥ 2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NoThreeInLine

open scoped BigOperators

/-- Injective natural-number encoding `(x, y) ↦ x * n + y` on `Fin n × Fin n`. -/
def pointCode {n : ℕ} (p : Fin n × Fin n) : ℕ :=
  p.1.1 * n + p.2.1

theorem pointCode_injective (n : ℕ) : Function.Injective (@pointCode n) := by
  rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ heq
  unfold pointCode at heq
  dsimp at heq
  have hx : x₁ = x₂ := by nlinarith
  have hy : y₁ = y₂ := by nlinarith
  ext <;> assumption

/-- Horizontal reflection `(x, y) ↦ (n - 1 - x, y)` across the horizontal mid-perpendicular. -/
def horizReflect {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n :=
  (⟨n - 1 - p.1.1, by omega⟩, p.2)

/-- Vertical reflection `(x, y) ↦ (x, n - 1 - y)` across the vertical mid-perpendicular. -/
def vertReflect {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n :=
  (p.1, ⟨n - 1 - p.2.1, by omega⟩)

/-- Main-diagonal reflection `(x, y) ↦ (y, x)`. -/
def diagSwap {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n :=
  (p.2, p.1)

/-- Invariance under horizontal reflection (`ort1` horizontal axis). -/
def IsHorizReflectInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, horizReflect p ∈ S

/-- Invariance under vertical reflection (`ort1` vertical axis). -/
def IsVertReflectInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, vertReflect p ∈ S

/-- Invariance under both orthogonal reflections (`ort2` or `full`). -/
def IsDoubleOrthoInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  IsHorizReflectInvariant S ∧ IsVertReflectInvariant S

/-- Invariance under main-diagonal reflection. -/
def IsDiagSwapInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, diagSwap p ∈ S

/-- Flammenkamp's strict `ort2` (`+`) symmetry class: invariant under both orthogonal reflections
and not invariant under main-diagonal reflection (hence not `full` `D₄`-invariant). -/
def IsStrictlyDoubleOrthoInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  IsDoubleOrthoInvariant S ∧ ¬ IsDiagSwapInvariant S

theorem horizReflect_involutive {n : ℕ} (p : Fin n × Fin n) :
    horizReflect (horizReflect p) = p := by
  rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  unfold horizReflect
  ext
  · dsimp; omega
  · rfl

theorem vertReflect_involutive {n : ℕ} (p : Fin n × Fin n) :
    vertReflect (vertReflect p) = p := by
  rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  unfold vertReflect
  ext
  · rfl
  · dsimp; omega

/-- Grid center `(m, m)` of `Fin (2 * m + 1) × Fin (2 * m + 1)`. -/
def gridCenter (m : ℕ) : Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨m, by omega⟩, ⟨m, by omega⟩)

/-- Half-turn (`180°`) rotation `(x, y) ↦ (2m - x, 2m - y)` on `Fin (2 * m + 1) × Fin (2 * m + 1)`. -/
def halfTurn (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨2 * m - p.1.1, by omega⟩, ⟨2 * m - p.2.1, by omega⟩)

/-- Quarter-turn (`90°`) rotation `(x, y) ↦ (2m - y, x)` on `Fin (2 * m + 1) × Fin (2 * m + 1)`. -/
def quarterTurn (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨2 * m - p.2.1, by omega⟩, p.1)

theorem horizReflect_vertReflect_eq_halfTurn (m : ℕ)
    (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    horizReflect (vertReflect p) = halfTurn m p := by
  rfl

theorem halfTurn_involutive (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    halfTurn m (halfTurn m p) = p := by
  rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  unfold halfTurn
  ext <;> dsimp <;> omega

theorem quarterTurn_twice (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    quarterTurn m (quarterTurn m p) = halfTurn m p := by
  rfl

theorem halfTurn_fixed_iff_center (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    halfTurn m p = p ↔ p = gridCenter m := by
  rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  unfold halfTurn gridCenter
  simp only [Prod.mk.injEq, Fin.mk.injEq]
  omega

theorem quarterTurn_fixed_iff_center (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    quarterTurn m p = p ↔ p = gridCenter m := by
  rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  unfold quarterTurn gridCenter
  simp only [Prod.mk.injEq, Fin.mk.injEq]
  omega

/-- Every point `p`, the grid center `(m, m)`, and its half-turn image `halfTurn m p` are collinear. -/
theorem areCollinear_center_halfTurn (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    AreCollinear p (gridCenter m) (halfTurn m p) := by
  rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  unfold AreCollinear gridCenter halfTurn
  dsimp
  have hx_sub : ((2 * m - x : ℕ) : ℤ) = 2 * (m : ℤ) - (x : ℤ) := by omega
  have hy_sub : ((2 * m - y : ℕ) : ℤ) = 2 * (m : ℤ) - (y : ℤ) := by omega
  rw [hx_sub, hy_sub]
  ring

/-- **Half-Turn Center-Exclusion Obstruction**: if `S` is half-turn invariant and no-three-in-line,
and `S` contains any point `p ≠ gridCenter m`, then `gridCenter m ∉ S`. -/
theorem center_not_mem_of_halfTurnInvariant {m : ℕ}
    {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))}
    (hS : IsNoThreeInLine S)
    (hinv : ∀ p ∈ S, halfTurn m p ∈ S)
    {p : Fin (2 * m + 1) × Fin (2 * m + 1)} (hp : p ∈ S) (hne : p ≠ gridCenter m) :
    gridCenter m ∉ S := by
  intro hc
  have hhp : halfTurn m p ∈ S := hinv p hp
  have hp_ne_hp : p ≠ halfTurn m p := fun heq =>
    hne ((halfTurn_fixed_iff_center m p).mp heq.symm)
  have hc_ne_hp : gridCenter m ≠ halfTurn m p := by
    intro heq
    apply hne
    have h1 := congrArg (halfTurn m) heq
    rw [halfTurn_involutive] at h1
    have hc_fix : halfTurn m (gridCenter m) = gridCenter m :=
      (halfTurn_fixed_iff_center m (gridCenter m)).mpr rfl
    rw [hc_fix] at h1
    exact h1.symm
  exact hS p hp (gridCenter m) hc (halfTurn m p) hhp hne hp_ne_hp hc_ne_hp
    (areCollinear_center_halfTurn m p)

/-- Fixed-point-free involution parity via an injective `ℕ`-key. -/
theorem even_card_of_involution_no_fixed {α : Type*} [DecidableEq α]
    (key : α → ℕ) (hkey : Function.Injective key)
    (f : α → α) (hinv_f : ∀ x, f (f x) = x)
    (S : Finset α) (hclosed : ∀ x ∈ S, f x ∈ S) (hnofix : ∀ x ∈ S, f x ≠ x) :
    2 ∣ S.card := by
  let Slt := S.filter (fun x => key x < key (f x))
  let Sgt := S.filter (fun x => key (f x) < key x)
  have hunion : S = Slt ∪ Sgt := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Slt, Sgt]
    constructor
    · intro hx
      rcases lt_trichotomy (key x) (key (f x)) with hlt | heq | hgt
      · left; exact ⟨hx, hlt⟩
      · exfalso; exact hnofix x hx (hkey heq.symm)
      · right; exact ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  have hbij : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hlt⟩
      refine Finset.mem_filter.mpr ⟨hclosed x hxS, ?_⟩
      rwa [hinv_f]
    · intro x₁ _ x₂ _ hfeq
      have h1 := congrArg f hfeq
      rwa [hinv_f, hinv_f] at h1
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hlt⟩
      refine ⟨f y, Finset.mem_filter.mpr ⟨hclosed y hyS, ?_⟩, hinv_f y⟩
      rwa [hinv_f]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
  exact ⟨Sgt.card, by omega⟩

/-- **Half-Turn Parity Obstruction**: any half-turn-invariant no-three-in-line subset of
`Fin (2 * m + 1) × Fin (2 * m + 1)` with cardinality `> 1` has strictly even cardinality. -/
theorem not_odd_card_gt_one_of_halfTurnInvariant {m : ℕ}
    {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))}
    (hS : IsNoThreeInLine S)
    (hinv : ∀ p ∈ S, halfTurn m p ∈ S)
    (hgt : 1 < S.card) :
    2 ∣ S.card := by
  rcases Finset.one_lt_card.mp hgt with ⟨p, hp, q, hq, hpq⟩
  have hnotc : gridCenter m ∉ S := by
    by_cases hpc : p = gridCenter m
    · subst hpc
      exact center_not_mem_of_halfTurnInvariant hS hinv hq hpq.symm
    · exact center_not_mem_of_halfTurnInvariant hS hinv hp hpc
  refine even_card_of_involution_no_fixed pointCode (pointCode_injective (2 * m + 1))
    (halfTurn m) (halfTurn_involutive m) S hinv ?_
  intro x hx hfix
  exact hnotc (((halfTurn_fixed_iff_center m x).mp hfix) ▸ hx)

/-- Free `ℤ/4ℤ`-action divisibility via an injective `ℕ`-key. -/
theorem four_dvd_card_of_order_four_action {α : Type*} [DecidableEq α]
    (key : α → ℕ) (hkey : Function.Injective key)
    (g : α → α)
    (hg_four : ∀ x, g (g (g (g x))) = x)
    (S : Finset α)
    (hclosed : ∀ x ∈ S, g x ∈ S)
    (hno_two : ∀ x ∈ S, g (g x) ≠ x) :
    4 ∣ S.card := by
  have horb_distinct : ∀ x ∈ S,
      x ≠ g x ∧ x ≠ g (g x) ∧ x ≠ g (g (g x)) := by
    intro x hx
    have h2 : g (g x) ≠ x := hno_two x hx
    have h1 : x ≠ g x := by
      intro h
      apply h2
      calc g (g x) = g x := congrArg g h.symm
        _ = x := h.symm
    have h3 : x ≠ g (g (g x)) := by
      intro h
      apply h1
      calc x = g (g (g (g x))) := (hg_four x).symm
        _ = g x := congrArg g h.symm
    exact ⟨h1, h2.symm, h3⟩
  let Smin := S.filter (fun x =>
    key x < key (g x) ∧ key x < key (g (g x)) ∧ key x < key (g (g (g x))))
  let g1 := Smin.image g
  let g2 := Smin.image (fun x => g (g x))
  let g3 := Smin.image (fun x => g (g (g x)))
  have hinj1 : Set.InjOn g S := by
    intro x _ y _ hxy
    calc x = g (g (g (g x))) := (hg_four x).symm
      _ = g (g (g (g y))) := by rw [hxy]
      _ = y := hg_four y
  have hinj2 : Set.InjOn (fun x => g (g x)) S := fun x hx y hy h =>
    hinj1 hx hy (hinj1 (hclosed x hx) (hclosed y hy) h)
  have hinj3 : Set.InjOn (fun x => g (g (g x))) S := fun x hx y hy h =>
    hinj2 hx hy (hinj1 (hclosed _ (hclosed x hx)) (hclosed _ (hclosed y hy)) h)
  have hsub_min : (Smin : Set α) ⊆ S := Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hc1 : g1.card = Smin.card := Finset.card_image_of_injOn (hinj1.mono hsub_min)
  have hc2 : g2.card = Smin.card := Finset.card_image_of_injOn (hinj2.mono hsub_min)
  have hc3 : g3.card = Smin.card := Finset.card_image_of_injOn (hinj3.mono hsub_min)
  have hmin_lt : ∀ {y : α}, y ∈ Smin →
      key y < key (g y) ∧ key y < key (g (g y)) ∧ key y < key (g (g (g y))) :=
    fun hy => (Finset.mem_filter.mp hy).2
  have hd01 : Disjoint Smin g1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    have h1 := (hmin_lt hx).1
    have h2 : key (g x) < key x := by simpa [hg_four x] using (hmin_lt hz0).2.2
    omega
  have hd02 : Disjoint Smin g2 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    rcases Finset.mem_image.mp hz2 with ⟨x, hx, rfl⟩
    have h1 := (hmin_lt hx).2.1
    have h2 : key (g (g x)) < key x := by simpa [hg_four x] using (hmin_lt hz0).2.1
    omega
  have hd03 : Disjoint Smin g3 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz3
    rcases Finset.mem_image.mp hz3 with ⟨x, hx, rfl⟩
    have h1 := (hmin_lt hx).2.2
    have h2 : key (g (g (g x))) < key x := by simpa [hg_four x] using (hmin_lt hz0).1
    omega
  have hd12 : Disjoint g1 g2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, heq⟩
    have hxy : x = g y := hinj1 (hsub_min hx) (hclosed y (hsub_min hy)) heq.symm
    subst hxy
    have h1 := (hmin_lt hy).1
    have h2 : key (g y) < key y := by simpa [hg_four y] using (hmin_lt hx).2.2
    omega
  have hd13 : Disjoint g1 g3 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz3
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz3 with ⟨y, hy, heq⟩
    have hxy : x = g (g y) :=
      hinj1 (hsub_min hx) (hclosed _ (hclosed y (hsub_min hy))) heq.symm
    subst hxy
    have h1 := (hmin_lt hy).2.1
    have h2 : key (g (g y)) < key y := by simpa [hg_four y] using (hmin_lt hx).2.1
    omega
  have hd23 : Disjoint g2 g3 := by
    rw [Finset.disjoint_left]
    intro z hz2 hz3
    rcases Finset.mem_image.mp hz2 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz3 with ⟨y, hy, heq⟩
    have hxy : x = g y := hinj2 (hsub_min hx) (hclosed y (hsub_min hy)) heq.symm
    subst hxy
    have h1 := (hmin_lt hy).1
    have h2 : key (g y) < key y := by simpa [hg_four y] using (hmin_lt hx).2.2
    omega
  have hunion : S = (Smin ∪ g1) ∪ (g2 ∪ g3) := by
    ext z
    constructor
    · intro hz
      let a0 := z
      let a1 := g z
      let a2 := g (g z)
      let a3 := g (g (g z))
      have ha1S : a1 ∈ S := hclosed z hz
      have ha2S : a2 ∈ S := hclosed a1 ha1S
      have ha3S : a3 ∈ S := hclosed a2 ha2S
      have hcheck_min : ∀ u ∈ S,
          key u ≤ key (g u) → key u ≤ key (g (g u)) → key u ≤ key (g (g (g u))) →
          u ∈ Smin := by
        intro u hu hle1 hle2 hle3
        rcases horb_distinct u hu with ⟨hne1, hne2, hne3⟩
        have hk1 : key u ≠ key (g u) := fun h => hne1 (hkey h)
        have hk2 : key u ≠ key (g (g u)) := fun h => hne2 (hkey h)
        have hk3 : key u ≠ key (g (g (g u))) := fun h => hne3 (hkey h)
        exact Finset.mem_filter.mpr ⟨hu, by omega, by omega, by omega⟩
      by_cases h0_min : key a0 ≤ key a1 ∧ key a0 ≤ key a2 ∧ key a0 ≤ key a3
      · have hm : a0 ∈ Smin := hcheck_min a0 hz h0_min.1 h0_min.2.1 h0_min.2.2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
      · by_cases h1_min : key a1 ≤ key a0 ∧ key a1 ≤ key a2 ∧ key a1 ≤ key a3
        · have hm : a1 ∈ Smin := by
            refine hcheck_min a1 ha1S h1_min.2.1 h1_min.2.2 ?_
            dsimp [a0, a1]; rw [hg_four z]; exact h1_min.1
          have hz_im : z ∈ g3 := Finset.mem_image.mpr ⟨a1, hm, hg_four z⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ hz_im)
        · by_cases h2_min : key a2 ≤ key a0 ∧ key a2 ≤ key a1 ∧ key a2 ≤ key a3
          · have hm : a2 ∈ Smin := by
              refine hcheck_min a2 ha2S h2_min.2.2 ?_ ?_
              · dsimp [a0, a2]; rw [hg_four z]; exact h2_min.1
              · dsimp [a1, a2]; rw [hg_four z]; exact h2_min.2.1
            have hz_im : z ∈ g2 := Finset.mem_image.mpr ⟨a2, hm, hg_four z⟩
            exact Finset.mem_union_right _ (Finset.mem_union_left _ hz_im)
          · have h3_min : key a3 ≤ key a0 ∧ key a3 ≤ key a1 ∧ key a3 ≤ key a2 := by omega
            have hm : a3 ∈ Smin := by
              refine hcheck_min a3 ha3S ?_ ?_ ?_
              · dsimp [a0, a3]; rw [hg_four z]; exact h3_min.1
              · dsimp [a1, a3]; rw [hg_four z]; exact h3_min.2.1
              · dsimp [a2, a3]; rw [hg_four z]; exact h3_min.2.2
            have hz_im : z ∈ g1 := Finset.mem_image.mpr ⟨a3, hm, hg_four z⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hz_im)
    · intro hz
      rcases Finset.mem_union.mp hz with h01 | h23
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exact hsub_min h0
        · rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
          exact hclosed x (hsub_min hx)
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
          exact hclosed _ (hclosed x (hsub_min hx))
        · rcases Finset.mem_image.mp h3 with ⟨x, hx, rfl⟩
          exact hclosed _ (hclosed _ (hclosed x (hsub_min hx)))
  have hdisj_big : Disjoint (Smin ∪ g1) (g2 ∪ g3) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hd02, hd03⟩, ⟨hd12, hd13⟩⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj_big,
      Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd23,
      hc1, hc2, hc3]
  exact ⟨Smin.card, by omega⟩

theorem quarterTurn_four (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    quarterTurn m (quarterTurn m (quarterTurn m (quarterTurn m p))) = p :=
  halfTurn_involutive m p

/-- **Quarter-Turn (`rot4`) Odd-Order Obstruction**: for every `m ≥ 1`, any quarter-turn-invariant
no-three-in-line subset of `Fin (2 * m + 1) × Fin (2 * m + 1)` has cardinality at most `4 * m`
(`= 2 * (2 * m + 1) - 2`, minimal defect `≥ 2`). -/
theorem card_le_four_mul_of_quarterTurnInvariant {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))}
    (hS : IsNoThreeInLine S)
    (hinv : ∀ p ∈ S, quarterTurn m p ∈ S) :
    S.card ≤ 4 * m := by
  by_cases hle1 : S.card ≤ 1
  · omega
  · have hgt1 : 1 < S.card := by omega
    have hinv2 : ∀ p ∈ S, halfTurn m p ∈ S := fun p hp => hinv (quarterTurn m p) (hinv p hp)
    rcases Finset.one_lt_card.mp hgt1 with ⟨p, hp, q, hq, hpq⟩
    have hnotc : gridCenter m ∉ S := by
      by_cases hpc : p = gridCenter m
      · subst hpc; exact center_not_mem_of_halfTurnInvariant hS hinv2 hq hpq.symm
      · exact center_not_mem_of_halfTurnInvariant hS hinv2 hp hpc
    have hdvd4 : 4 ∣ S.card :=
      four_dvd_card_of_order_four_action pointCode (pointCode_injective (2 * m + 1))
        (quarterTurn m) (quarterTurn_four m) S hinv
        (fun x hx hfix => hnotc (((halfTurn_fixed_iff_center m x).mp hfix) ▸ hx))
    have hub : S.card ≤ 2 * (2 * m + 1) := card_le_two_mul_of_isNoThreeInLine hS
    rcases hdvd4 with ⟨k, hk⟩
    omega

/-- Vertical slice of `S` at first coordinate `x : Fin n`. -/
def colSlice {n : ℕ} (S : Finset (Fin n × Fin n)) (x : Fin n) : Finset (Fin n × Fin n) :=
  S.filter (fun p => p.1 = x)

/-- Any three points sharing the same first coordinate `x` are collinear. -/
theorem areCollinear_of_same_col {n : ℕ} {p q r : Fin n × Fin n}
    (hpq : p.1 = q.1) (hpr : p.1 = r.1) : AreCollinear p q r := by
  unfold AreCollinear
  have h1 : (q.1 : ℤ) - (p.1 : ℤ) = 0 := by rw [hpq]; ring
  have h2 : (r.1 : ℤ) - (p.1 : ℤ) = 0 := by rw [hpr]; ring
  rw [h1, h2]
  ring

/-- Every vertical column slice of a no-three-in-line configuration has cardinality at most `2`. -/
theorem card_colSlice_le_two {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsNoThreeInLine S) (x : Fin n) : (colSlice S x).card ≤ 2 := by
  by_contra hgt
  have htwo : 2 < (colSlice S x).card := by omega
  rcases Finset.one_lt_card.mp (lt_trans Nat.one_lt_two htwo) with ⟨p, hp, q, hq, hpq⟩
  have hsub : 1 ≤ ((colSlice S x).erase p |>.erase q).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
        Finset.card_erase_of_mem hp]
    omega
  rcases Finset.card_pos.mp hsub with ⟨r, hr⟩
  have hr1 := Finset.mem_erase.mp hr
  have hr2 := Finset.mem_erase.mp hr1.2
  have hpS := (Finset.mem_filter.mp hp).1
  have hqS := (Finset.mem_filter.mp hq).1
  have hrS := (Finset.mem_filter.mp hr2.2).1
  have hpx := (Finset.mem_filter.mp hp).2
  have hqx := (Finset.mem_filter.mp hq).2
  have hrx := (Finset.mem_filter.mp hr2.2).2
  exact hS p hpS q hqS r hrS hpq hr2.1.symm hr1.1.symm
    (areCollinear_of_same_col (hpx.trans hqx.symm) (hpx.trans hrx.symm))

/-- Under horizontal reflection `(x, y) ↦ (2m - x, y)`, any horizontal slice `y` containing the
axis point `(m, y)` has cardinality `1` (no off-axis point can share slice `y`). -/
theorem card_rowSlice_eq_one_of_axis_mem {m : ℕ}
    {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))}
    (hS : IsNoThreeInLine S)
    (hinv : IsHorizReflectInvariant S)
    (y : Fin (2 * m + 1))
    (hax : ((⟨m, by omega⟩ : Fin (2 * m + 1)), y) ∈ S) :
    (rowSlice S y).card = 1 := by
  let ax : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨m, by omega⟩, y)
  suffices hsub : rowSlice S y = {ax} by
    rw [hsub, Finset.card_singleton]
  ext p
  simp only [rowSlice, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hpS, hpy⟩
    by_contra hpne
    have hpx : p.1.1 ≠ m := by
      intro hxm
      apply hpne
      rcases p with ⟨⟨px, hpxlt⟩, py⟩
      dsimp at hxm hpy
      subst hxm; subst hpy
      rfl
    have hrpS : horizReflect p ∈ S := hinv p hpS
    have hrpy : (horizReflect p).2 = y := hpy
    have hne_p_rp : p ≠ horizReflect p := by
      intro heq
      have h1 := congrArg (fun q => q.1.1) heq
      rcases p with ⟨⟨px, hpxlt⟩, py⟩
      dsimp [horizReflect] at h1 hpx
      omega
    have hne_ax_rp : ax ≠ horizReflect p := by
      intro heq
      have h1 := congrArg (fun q => q.1.1) heq
      rcases p with ⟨⟨px, hpxlt⟩, py⟩
      dsimp [horizReflect, ax] at h1 hpx
      omega
    exact hS p hpS ax hax (horizReflect p) hrpS hpne hne_p_rp hne_ax_rp
      (areCollinear_of_same_row hpy (hpy.trans hrpy.symm))
  · rintro rfl
    exact ⟨hax, rfl⟩

/-- **Single-Orthogonal-Reflection (`ort1`) Odd-Order Obstruction**: on every odd
`(2 * m + 1) × (2 * m + 1)` grid, any horizontally reflection-invariant no-three-in-line
configuration satisfies `S.card ≤ 4 * m + 1 = 2 * (2 * m + 1) - 1` (minimal defect `≥ 1`,
excluding `2 * n`-point `ort1` solutions for every odd `n = 2 * m + 1`). -/
theorem card_le_four_mul_add_one_of_horizReflectInvariant {m : ℕ}
    {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))}
    (hS : IsNoThreeInLine S)
    (hinv : IsHorizReflectInvariant S) :
    S.card ≤ 4 * m + 1 := by
  let xm : Fin (2 * m + 1) := ⟨m, by omega⟩
  by_cases hax_ex : ∃ y : Fin (2 * m + 1), (xm, y) ∈ S
  · rcases hax_ex with ⟨y₀, hy₀⟩
    have hpart : S.card = ∑ y : Fin (2 * m + 1), (rowSlice S y).card := by
      unfold rowSlice
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro y₁ _ y₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_filter]
        intro p _ h1 h2; exact hne (h1.symm.trans h2)
    rw [hpart]
    have hsplit : ∑ y : Fin (2 * m + 1), (rowSlice S y).card =
        (rowSlice S y₀).card + ∑ y ∈ Finset.univ.erase y₀, (rowSlice S y).card :=
      (Finset.add_sum_erase Finset.univ (fun y => (rowSlice S y).card) (Finset.mem_univ y₀)).symm
    rw [hsplit, card_rowSlice_eq_one_of_axis_mem hS hinv y₀ hy₀]
    have hrest : ∑ y ∈ Finset.univ.erase y₀, (rowSlice S y).card ≤
        ∑ _y ∈ Finset.univ.erase y₀, 2 :=
      Finset.sum_le_sum fun y _ => card_rowSlice_le_two hS y
    have herase_card : (Finset.univ.erase y₀ : Finset (Fin (2 * m + 1))).card = 2 * m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_two : (∑ _y ∈ Finset.univ.erase y₀, (2 : ℕ)) = 4 * m := by
      rw [Finset.sum_const, herase_card]
      dsimp
      omega
    omega
  · have hax_no : ∀ y : Fin (2 * m + 1), (xm, y) ∉ S := fun y hy => hax_ex ⟨y, hy⟩
    have hpart : S.card = ∑ x : Fin (2 * m + 1), (colSlice S x).card := by
      unfold colSlice
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro x₁ _ x₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_filter]
        intro p _ h1 h2; exact hne (h1.symm.trans h2)
    rw [hpart]
    have hsplit : ∑ x : Fin (2 * m + 1), (colSlice S x).card =
        (colSlice S xm).card + ∑ x ∈ Finset.univ.erase xm, (colSlice S x).card :=
      (Finset.add_sum_erase Finset.univ (fun x => (colSlice S x).card) (Finset.mem_univ xm)).symm
    have hxm_empty : colSlice S xm = ∅ := by
      ext p
      simp only [colSlice, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hpS hpx
      rcases p with ⟨px, py⟩
      dsimp at hpx
      subst hpx
      exact hax_no py hpS
    rw [hsplit, hxm_empty, Finset.card_empty]
    have hrest : ∑ x ∈ Finset.univ.erase xm, (colSlice S x).card ≤
        ∑ _x ∈ Finset.univ.erase xm, 2 :=
      Finset.sum_le_sum fun x _ => card_colSlice_le_two hS x
    have herase_card : (Finset.univ.erase xm : Finset (Fin (2 * m + 1))).card = 2 * m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ xm), Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_two : (∑ _x ∈ Finset.univ.erase xm, (2 : ℕ)) = 4 * m := by
      rw [Finset.sum_const, herase_card]
      dsimp
      omega
    omega

/-- **Doubly-Orthogonal-Reflection (`ort2` / `full`) Odd-Order Obstruction**: for every `m ≥ 1`,
any doubly-orthogonally reflection-invariant no-three-in-line subset of
`Fin (2 * m + 1) × Fin (2 * m + 1)` satisfies `S.card ≤ 4 * m = 2 * (2 * m + 1) - 2`
(minimal defect `≥ 2`). -/
theorem card_le_four_mul_of_doubleOrthoInvariant {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))}
    (hS : IsNoThreeInLine S)
    (hinv : IsDoubleOrthoInvariant S) :
    S.card ≤ 4 * m := by
  by_cases hle1 : S.card ≤ 1
  · omega
  · have hgt1 : 1 < S.card := by omega
    have hht : ∀ p ∈ S, halfTurn m p ∈ S := by
      intro p hp
      rw [← horizReflect_vertReflect_eq_halfTurn m p]
      exact hinv.1 (vertReflect p) (hinv.2 p hp)
    have heven : 2 ∣ S.card := not_odd_card_gt_one_of_halfTurnInvariant hS hht hgt1
    have hub : S.card ≤ 4 * m + 1 := card_le_four_mul_add_one_of_horizReflectInvariant hS hinv.1
    rcases heven with ⟨k, hk⟩
    omega

end TruthMines.NoThreeInLine
