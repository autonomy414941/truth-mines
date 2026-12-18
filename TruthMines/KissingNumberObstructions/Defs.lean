import Mathlib.Analysis.Real.Sqrt
import TruthMines.Core.Analysis.HarmonicTensors

/-!
# Kissing Configurations, Projective Codes, and Near-Antipodal Bisector Reduction

Core Euclidean definitions and geometric reductions for kissing configurations on `S^(d-1) ⊂ ℝ^d`
(represented as `Finset (Fin d → ℝ)` with standard inner product `TruthMines.Core.euclidDot`):

* `IsKissingConfiguration d X`: unit vectors in `ℝ^d` with pairwise inner product at most `1 / 2`.
* `IsAntipodal X` and `antipodalPart X = {x ∈ X | -x ∈ X}`: exact two-to-one reduction from
  antipodal kissing subsets `P ⊆ X` to projective half-codes `L` (`|P| = 2 * |L|`,
  `|⟨u, v⟩| ≤ 1 / 2` for distinct `u, v ∈ L`).
* `no_obtuse_triangle`: no three unit vectors have pairwise inner products strictly below `-1 / 2`.
* `near_antipodal_unique_partner`: the graph of pairs `{x, y} ⊆ X` with `⟨x, y⟩ < -√3 / 2` in any
  kissing configuration is a vertex-disjoint matching (maximum degree at most `1`).
* `near_antipodal_bisectors_projectiveCode`: `p` distinct unordered near-antipodal pairs
  `{x_i, y_i} ⊆ X` with `⟨x_i, y_i⟩ ≤ -1 + ε` (`0 ≤ ε ≤ 1 / 10`) are automatically vertex-disjoint
  and their unit bisectors `(x_i - y_i) / ‖x_i - y_i‖` form a `p`-element projective spherical code
  with maximum absolute inner product `(1 + ε) / (2 - ε)`.
-/

set_option autoImplicit false

noncomputable section

namespace TruthMines.KissingNumberObstructions

open TruthMines.Core
open scoped BigOperators Classical

theorem euclidDot_comm {d : ℕ} (x y : Fin d → ℝ) : euclidDot x y = euclidDot y x := by
  simp only [euclidDot, mul_comm]

@[simp]
theorem euclidDot_zero_left {d : ℕ} (y : Fin d → ℝ) : euclidDot 0 y = 0 := by
  simp [euclidDot]

@[simp]
theorem euclidDot_zero_right {d : ℕ} (x : Fin d → ℝ) : euclidDot x 0 = 0 := by
  simp [euclidDot]

theorem euclidDot_add_left {d : ℕ} (x₁ x₂ y : Fin d → ℝ) :
    euclidDot (x₁ + x₂) y = euclidDot x₁ y + euclidDot x₂ y := by
  simp [euclidDot, add_mul, Finset.sum_add_distrib]

theorem euclidDot_add_right {d : ℕ} (x y₁ y₂ : Fin d → ℝ) :
    euclidDot x (y₁ + y₂) = euclidDot x y₁ + euclidDot x y₂ := by
  simp [euclidDot, mul_add, Finset.sum_add_distrib]

theorem euclidDot_sub_left {d : ℕ} (x₁ x₂ y : Fin d → ℝ) :
    euclidDot (x₁ - x₂) y = euclidDot x₁ y - euclidDot x₂ y := by
  simp [euclidDot, sub_mul, Finset.sum_sub_distrib]

theorem euclidDot_sub_right {d : ℕ} (x y₁ y₂ : Fin d → ℝ) :
    euclidDot x (y₁ - y₂) = euclidDot x y₁ - euclidDot x y₂ := by
  simp [euclidDot, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem euclidDot_neg_left {d : ℕ} (x y : Fin d → ℝ) :
    euclidDot (-x) y = -euclidDot x y := by
  simp [euclidDot, Finset.sum_neg_distrib]

@[simp]
theorem euclidDot_neg_right {d : ℕ} (x y : Fin d → ℝ) :
    euclidDot x (-y) = -euclidDot x y := by
  simp [euclidDot, Finset.sum_neg_distrib]

theorem euclidDot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    euclidDot (c • x) y = c * euclidDot x y := by
  simp [euclidDot, Finset.mul_sum, mul_assoc]

theorem euclidDot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    euclidDot x (c • y) = c * euclidDot x y := by
  rw [euclidDot_comm, euclidDot_smul_left, euclidDot_comm]

theorem euclidDot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidDot x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem eq_zero_of_euclidDot_self_eq_zero {d : ℕ} {x : Fin d → ℝ}
    (h : euclidDot x x = 0) : x = 0 := by
  ext i
  have hle : x i * x i ≤ ∑ j : Fin d, x j * x j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h0 : x i * x i = 0 := le_antisymm (h ▸ hle) (mul_self_nonneg (x i))
  exact mul_self_eq_zero.mp h0

/-- Cauchy–Schwarz inequality `(⟨x, y⟩)² ≤ ⟨x, x⟩ ⟨y, y⟩` on `Fin d → ℝ`. -/
theorem sq_euclidDot_le {d : ℕ} (x y : Fin d → ℝ) :
    (euclidDot x y) ^ 2 ≤ euclidDot x x * euclidDot y y := by
  by_cases hy : euclidDot y y = 0
  · rw [eq_zero_of_euclidDot_self_eq_zero hy]
    simp
  · have hy_pos : 0 < euclidDot y y :=
      lt_of_le_of_ne (euclidDot_self_nonneg y) (Ne.symm hy)
    let v : Fin d → ℝ := euclidDot y y • x - euclidDot x y • y
    have hv : 0 ≤ euclidDot v v := euclidDot_self_nonneg v
    have hexp : euclidDot v v =
        euclidDot y y * (euclidDot x x * euclidDot y y - (euclidDot x y) ^ 2) := by
      dsimp [v]
      simp only [euclidDot_sub_left, euclidDot_sub_right,
        euclidDot_smul_left, euclidDot_smul_right, euclidDot_comm y x]
      ring
    rw [hexp] at hv
    nlinarith

/-- A finite set `X ⊂ S^(d-1) ⊂ ℝ^d` is a kissing configuration if every vector in `X` has unit
Euclidean norm and distinct vectors in `X` have inner product at most `1 / 2`. -/
def IsKissingConfiguration (d : ℕ) (X : Finset (Fin d → ℝ)) : Prop :=
  (∀ x ∈ X, euclidDot x x = 1) ∧
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → euclidDot x y ≤ 1 / 2

theorem IsKissingConfiguration.subset {d : ℕ} {X Y : Finset (Fin d → ℝ)}
    (hY : IsKissingConfiguration d Y) (hXY : X ⊆ Y) :
    IsKissingConfiguration d X :=
  ⟨fun x hx => hY.1 x (hXY hx), fun x hx y hy hne => hY.2 x (hXY hx) y (hXY hy) hne⟩

/-- A finite set `X ⊂ ℝ^d` is antipodal (centrally symmetric) if `-x ∈ X` whenever `x ∈ X`. -/
def IsAntipodal {d : ℕ} (X : Finset (Fin d → ℝ)) : Prop :=
  ∀ x ∈ X, -x ∈ X

/-- The maximal antipodal subset `{x ∈ X | -x ∈ X}` of a finite configuration `X`. -/
def antipodalPart {d : ℕ} (X : Finset (Fin d → ℝ)) : Finset (Fin d → ℝ) :=
  X.filter fun x => -x ∈ X

/-- The unpaired subset `X \ antipodalPart X` of `X`. -/
def unpairedPart {d : ℕ} (X : Finset (Fin d → ℝ)) : Finset (Fin d → ℝ) :=
  X.filter fun x => -x ∉ X

theorem antipodalPart_subset {d : ℕ} (X : Finset (Fin d → ℝ)) :
    antipodalPart X ⊆ X :=
  Finset.filter_subset _ X

theorem isAntipodal_antipodalPart {d : ℕ} (X : Finset (Fin d → ℝ)) :
    IsAntipodal (antipodalPart X) := by
  intro x hx
  rw [antipodalPart, Finset.mem_filter] at hx ⊢
  exact ⟨hx.2, by simpa using hx.1⟩

theorem card_antipodalPart_add_unpairedPart {d : ℕ} (X : Finset (Fin d → ℝ)) :
    (antipodalPart X).card + (unpairedPart X).card = X.card :=
  Finset.card_filter_add_card_filter_not _

/-- Whenever `p ∈ antipodalPart X` and `y ∈ X` satisfies `y ≠ p` and `y ≠ -p`,
both `⟨p, y⟩ ≤ 1 / 2` and `-⟨p, y⟩ ≤ 1 / 2`, so `|⟨p, y⟩| ≤ 1 / 2`. -/
theorem abs_euclidDot_le_half_of_mem_antipodalPart {d : ℕ} {X : Finset (Fin d → ℝ)}
    (hX : IsKissingConfiguration d X) {p y : Fin d → ℝ}
    (hp : p ∈ antipodalPart X) (hy : y ∈ X) (hne1 : y ≠ p) (hne2 : y ≠ -p) :
    |euclidDot p y| ≤ 1 / 2 := by
  rw [antipodalPart, Finset.mem_filter] at hp
  have h1 : euclidDot p y ≤ 1 / 2 := hX.2 p hp.1 y hy (Ne.symm hne1)
  have h2 : euclidDot (-p) y ≤ 1 / 2 := hX.2 (-p) hp.2 y hy (Ne.symm hne2)
  rw [euclidDot_neg_left] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- A projective spherical code on `S^(d-1)` with inner-product threshold `s`: unit vectors whose
distinct pairwise inner products satisfy `|⟨u, v⟩| ≤ s`. -/
def IsProjectiveCode (d : ℕ) (s : ℝ) (L : Finset (Fin d → ℝ)) : Prop :=
  (∀ u ∈ L, euclidDot u u = 1) ∧
  ∀ u ∈ L, ∀ v ∈ L, u ≠ v → |euclidDot u v| ≤ s

/-- A projective half-code on `S^(d-1)`: unit vectors representing lines at pairwise acute angle
at least `π / 3` (`|⟨u, v⟩| ≤ 1 / 2`). -/
def IsProjectiveHalfCode (d : ℕ) (L : Finset (Fin d → ℝ)) : Prop :=
  IsProjectiveCode d (1 / 2) L

/-- Lexicographic half-space predicate selecting exactly one representative from each nonzero
antipodal pair `{x, -x}` in `ℝ^d`. -/
def lexPos : {d : ℕ} → (Fin d → ℝ) → Prop
  | 0, _ => False
  | _ + 1, x => 0 < x 0 ∨ (x 0 = 0 ∧ lexPos (fun i => x i.succ))

private lemma not_lexPos_and_neg : ∀ {d : ℕ} (x : Fin d → ℝ), ¬ (lexPos x ∧ lexPos (-x))
  | 0, _, h => h.1
  | n + 1, x, ⟨hx, hnx⟩ => by
      simp only [lexPos, Pi.neg_apply] at hx hnx
      rcases hx with hpos | ⟨hz, htail⟩
      · rcases hnx with hnpos | ⟨hnz, _⟩ <;> linarith
      · rcases hnx with hnpos | ⟨_, hntail⟩
        · linarith
        · exact not_lexPos_and_neg (d := n) (fun i => x i.succ) ⟨htail, hntail⟩

private lemma lexPos_or_neg_of_ne_zero :
    ∀ {d : ℕ} {x : Fin d → ℝ}, x ≠ 0 → lexPos x ∨ lexPos (-x)
  | 0, x, hx => False.elim (hx (Subsingleton.elim x 0))
  | n + 1, x, hx => by
      simp only [lexPos, Pi.neg_apply]
      rcases lt_trichotomy 0 (x 0) with hgt | heq | hlt
      · exact Or.inl (Or.inl hgt)
      · have htail_ne : (fun i : Fin n => x i.succ) ≠ 0 := by
          intro h0
          apply hx
          ext i
          refine Fin.cases ?_ ?_ i
          · exact heq.symm
          · intro j; exact congrFun h0 j
        rcases lexPos_or_neg_of_ne_zero htail_ne with ht | hnt
        · exact Or.inl (Or.inr ⟨heq.symm, ht⟩)
        · exact Or.inr (Or.inr ⟨by linarith, hnt⟩)
      · exact Or.inr (Or.inl (by linarith))

/-- Every antipodal kissing configuration `P ⊂ S^(d-1)` splits into `P.card = 2 * L.card` where
`L` is a projective half-code (`IsProjectiveHalfCode d L`). -/
theorem exists_projectiveHalfCode_of_antipodal {d : ℕ} {P : Finset (Fin d → ℝ)}
    (hP : IsKissingConfiguration d P) (hant : IsAntipodal P) :
    ∃ L : Finset (Fin d → ℝ), IsProjectiveHalfCode d L ∧ P.card = 2 * L.card := by
  let L : Finset (Fin d → ℝ) := P.filter lexPos
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    exact hP.1 u (Finset.mem_of_mem_filter u hu)
  · intro u hu v hv hne
    rw [Finset.mem_filter] at hu hv
    have hne_neg : u ≠ -v := by
      intro hEq
      subst hEq
      exact not_lexPos_and_neg v ⟨hv.2, hu.2⟩
    have h1 : euclidDot u v ≤ 1 / 2 := hP.2 u hu.1 v hv.1 hne
    have h2 : euclidDot u (-v) ≤ 1 / 2 := hP.2 u hu.1 (-v) (hant v hv.1) hne_neg
    rw [euclidDot_neg_right] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · have hpart : P = L ∪ L.image (fun x => -x) := by
      ext x
      simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      constructor
      · intro hx
        have hx_ne : x ≠ 0 := by
          intro h0
          have h1 := hP.1 x hx
          rw [h0, euclidDot_zero_left] at h1
          norm_num at h1
        rcases lexPos_or_neg_of_ne_zero hx_ne with hpos | hnpos
        · exact Or.inl ⟨hx, hpos⟩
        · exact Or.inr ⟨-x, ⟨hant x hx, hnpos⟩, neg_neg x⟩
      · rintro (⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
        · exact hx
        · exact hant y hy
    have hdisj : Disjoint L (L.image (fun x => -x)) := by
      rw [Finset.disjoint_left]
      intro x hx hneg
      rw [Finset.mem_image] at hneg
      rcases hneg with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hx hy
      exact not_lexPos_and_neg y ⟨hy.2, hx.2⟩
    have hinj : Set.InjOn (fun x : Fin d → ℝ => -x) ↑L :=
      fun _ _ _ _ h => neg_injective h
    calc
      P.card = (L ∪ L.image (fun x => -x)).card := by rw [← hpart]
      _ = L.card + (L.image (fun x => -x)).card := Finset.card_union_of_disjoint hdisj
      _ = L.card + L.card := by rw [Finset.card_image_of_injOn hinj]
      _ = 2 * L.card := by ring

/-- No three unit vectors in `ℝ^d` can have all three pairwise inner products strictly below
`-1 / 2`. -/
theorem no_obtuse_triangle {d : ℕ} {x y z : Fin d → ℝ}
    (hx : euclidDot x x = 1) (hy : euclidDot y y = 1) (hz : euclidDot z z = 1)
    (hxy : euclidDot x y < -1 / 2) (hxz : euclidDot x z < -1 / 2) :
    ¬ (euclidDot y z < -1 / 2) := by
  intro hyz
  have hnn : 0 ≤ euclidDot (x + y + z) (x + y + z) := euclidDot_self_nonneg _
  have hexp : euclidDot (x + y + z) (x + y + z) =
      euclidDot x x + euclidDot y y + euclidDot z z +
        2 * (euclidDot x y + euclidDot x z + euclidDot y z) := by
    simp only [euclidDot_add_left, euclidDot_add_right,
      euclidDot_comm y x, euclidDot_comm z x, euclidDot_comm z y]
    ring
  linarith

/-- **Near-antipodal matching theorem**: in any kissing configuration `X ⊂ S^(d-1)`, no vector
`x ∈ X` can have two distinct partners `y₁, y₂ ∈ X` with `⟨x, y₁⟩ < -√3 / 2` and
`⟨x, y₂⟩ ≤ -√3 / 2`. -/
theorem near_antipodal_unique_partner {d : ℕ} {X : Finset (Fin d → ℝ)}
    (hX : IsKissingConfiguration d X) {x y₁ y₂ : Fin d → ℝ}
    (hx : x ∈ X) (hy₁ : y₁ ∈ X) (hy₂ : y₂ ∈ X)
    (h₁ : euclidDot x y₁ < -Real.sqrt 3 / 2)
    (h₂ : euclidDot x y₂ ≤ -Real.sqrt 3 / 2) :
    y₁ = y₂ := by
  by_contra hne
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hx_norm : euclidDot x x = 1 := hX.1 x hx
  have hy₁_norm : euclidDot y₁ y₁ = 1 := hX.1 y₁ hy₁
  have hy₂_norm : euclidDot y₂ y₂ = 1 := hX.1 y₂ hy₂
  have hy₁₂ : euclidDot y₁ y₂ ≤ 1 / 2 := hX.2 y₁ hy₁ y₂ hy₂ hne
  let a₁ : ℝ := -euclidDot x y₁
  let a₂ : ℝ := -euclidDot x y₂
  have ha₁ : Real.sqrt 3 / 2 < a₁ := by dsimp [a₁]; linarith
  have ha₂ : Real.sqrt 3 / 2 ≤ a₂ := by dsimp [a₂]; linarith
  have ha₁_sq : 3 / 4 < a₁ ^ 2 := by
    have h0 : 0 < Real.sqrt 3 / 2 := by positivity
    nlinarith [hsq3]
  have ha₂_sq : 3 / 4 ≤ a₂ ^ 2 := by
    have h0 : 0 < Real.sqrt 3 / 2 := by positivity
    nlinarith [hsq3]
  have ha₁₂ : 3 / 4 < a₁ * a₂ := by
    have h0 : 0 < Real.sqrt 3 / 2 := by positivity
    nlinarith [hsq3]
  let w₁ : Fin d → ℝ := y₁ + a₁ • x
  let w₂ : Fin d → ℝ := y₂ + a₂ • x
  have hw₁ : euclidDot w₁ w₁ = 1 - a₁ ^ 2 := by
    dsimp [w₁, a₁]
    simp only [euclidDot_add_left, euclidDot_add_right,
      euclidDot_smul_left, euclidDot_smul_right, euclidDot_comm y₁ x, hx_norm, hy₁_norm]
    ring
  have hw₂ : euclidDot w₂ w₂ = 1 - a₂ ^ 2 := by
    dsimp [w₂, a₂]
    simp only [euclidDot_add_left, euclidDot_add_right,
      euclidDot_smul_left, euclidDot_smul_right, euclidDot_comm y₂ x, hx_norm, hy₂_norm]
    ring
  have hw₁₂ : euclidDot w₁ w₂ = euclidDot y₁ y₂ - a₁ * a₂ := by
    dsimp [w₁, w₂, a₁, a₂]
    simp only [euclidDot_add_left, euclidDot_add_right,
      euclidDot_smul_left, euclidDot_smul_right, euclidDot_comm y₁ x, hx_norm]
    ring
  have hcs := sq_euclidDot_le w₁ w₂
  have hw₁_nn : 0 ≤ 1 - a₁ ^ 2 := by rw [← hw₁]; exact euclidDot_self_nonneg w₁
  have hw₂_nn : 0 ≤ 1 - a₂ ^ 2 := by rw [← hw₂]; exact euclidDot_self_nonneg w₂
  rw [hw₁, hw₂, hw₁₂] at hcs
  nlinarith

/-- **Near-antipodal bisector projective-code reduction**: if `(x_i, y_i)` (`i : Fin p`) are
pairs in a kissing configuration `X ⊂ S^(d-1)` satisfying `⟨x_i, y_i⟩ ≤ -1 + ε` with
`0 ≤ ε ≤ 1 / 10` whose unordered pairs `{x_i, y_i}` are pairwise distinct, then the pairs are
automatically vertex-disjoint and their unit bisectors `(x_i - y_i) / ‖x_i - y_i‖` form a
`p`-point projective spherical code with threshold `(1 + ε) / (2 - ε)`. -/
theorem near_antipodal_bisectors_projectiveCode {d p : ℕ} {X : Finset (Fin d → ℝ)}
    (hX : IsKissingConfiguration d X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10)
    (x y : Fin p → Fin d → ℝ)
    (hx : ∀ i : Fin p, x i ∈ X) (hy : ∀ i : Fin p, y i ∈ X)
    (hnear : ∀ i : Fin p, euclidDot (x i) (y i) ≤ -1 + ε)
    (hdistinct : Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin d → ℝ)))) :
    ∃ L : Finset (Fin d → ℝ),
      L.card = p ∧ IsProjectiveCode d ((1 + ε) / (2 - ε)) L := by
  have hlt_sqrt3 : -1 + ε < -Real.sqrt 3 / 2 := by
    have hsq3 : Real.sqrt 3 < 9 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hdiff_norm : ∀ i : Fin p, 4 - 2 * ε ≤ euclidDot (x i - y i) (x i - y i) := by
    intro i
    have hexp : euclidDot (x i - y i) (x i - y i) =
        euclidDot (x i) (x i) + euclidDot (y i) (y i) - 2 * euclidDot (x i) (y i) := by
      simp only [euclidDot_sub_left, euclidDot_sub_right, euclidDot_comm (y i) (x i)]
      ring
    linarith [hX.1 (x i) (hx i), hX.1 (y i) (hy i), hnear i]
  have hsum_norm : ∀ i : Fin p, euclidDot (x i + y i) (x i + y i) ≤ 2 * ε := by
    intro i
    have hexp : euclidDot (x i + y i) (x i + y i) =
        euclidDot (x i) (x i) + euclidDot (y i) (y i) + 2 * euclidDot (x i) (y i) := by
      simp only [euclidDot_add_left, euclidDot_add_right, euclidDot_comm (y i) (x i)]
      ring
    linarith [hX.1 (x i) (hx i), hX.1 (y i) (hy i), hnear i]
  let u : Fin p → Fin d → ℝ := fun i =>
    (1 / Real.sqrt (euclidDot (x i - y i) (x i - y i))) • (x i - y i)
  have hu_unit : ∀ i : Fin p, euclidDot (u i) (u i) = 1 := by
    intro i
    have hpos : 0 < euclidDot (x i - y i) (x i - y i) := by linarith [hdiff_norm i]
    dsimp [u]
    rw [euclidDot_smul_left, euclidDot_smul_right]
    have hsq := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (euclidDot (x i - y i) (x i - y i)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hne]
    linarith
  have hu_pair : ∀ i j : Fin p, i ≠ j → |euclidDot (u i) (u j)| ≤ (1 + ε) / (2 - ε) := by
    intro i j hij
    have hni : euclidDot (x i) (y i) < -Real.sqrt 3 / 2 := lt_of_le_of_lt (hnear i) hlt_sqrt3
    have hnj : euclidDot (x j) (y j) < -Real.sqrt 3 / 2 := lt_of_le_of_lt (hnear j) hlt_sqrt3
    have h_xi_xj : x i ≠ x j := by
      intro hEq
      have hyEq : y i = y j :=
        near_antipodal_unique_partner hX (hx i) (hy i) (hy j) hni
          (le_of_lt (hEq ▸ hnj))
      apply hij (hdistinct _)
      simp [hEq, hyEq]
    have h_xi_yj : x i ≠ y j := by
      intro hEq
      have hyEq : y i = x j :=
        near_antipodal_unique_partner hX (hx i) (hy i) (hx j) hni
          (le_of_lt (by rw [hEq, euclidDot_comm]; exact hnj))
      apply hij (hdistinct _)
      dsimp only
      rw [hEq, hyEq, Finset.pair_comm]
    have h_yi_xj : y i ≠ x j := by
      intro hEq
      have hxEq : x i = y j :=
        near_antipodal_unique_partner hX (hy i) (hx i) (hy j)
          (by rw [euclidDot_comm]; exact hni) (le_of_lt (hEq ▸ hnj))
      apply hij (hdistinct _)
      dsimp only
      rw [hEq, hxEq, Finset.pair_comm]
    have h_yi_yj : y i ≠ y j := by
      intro hEq
      have hxEq : x i = x j :=
        near_antipodal_unique_partner hX (hy i) (hx i) (hx j)
          (by rw [euclidDot_comm]; exact hni)
          (le_of_lt (by rw [hEq, euclidDot_comm]; exact hnj))
      apply hij (hdistinct _)
      simp [hEq, hxEq]
    have h1 : euclidDot (x i) (x j) ≤ 1 / 2 := hX.2 (x i) (hx i) (x j) (hx j) h_xi_xj
    have h2 : euclidDot (y i) (y j) ≤ 1 / 2 := hX.2 (y i) (hy i) (y j) (hy j) h_yi_yj
    have h3 : euclidDot (x i) (y j) ≤ 1 / 2 := hX.2 (x i) (hx i) (y j) (hy j) h_xi_yj
    have h4 : euclidDot (y i) (x j) ≤ 1 / 2 := hX.2 (y i) (hy i) (x j) (hx j) h_yi_xj
    have hsum_bounds :
        -(2 * ε) ≤ euclidDot (x i + y i) (x j + y j) ∧
          euclidDot (x i + y i) (x j + y j) ≤ 2 * ε := by
      have hcs := sq_euclidDot_le (x i + y i) (x j + y j)
      have hprod : euclidDot (x i + y i) (x i + y i) *
          euclidDot (x j + y j) (x j + y j) ≤ (2 * ε) ^ 2 := by
        have ha := hsum_norm i
        have hb := hsum_norm j
        have ha0 := euclidDot_self_nonneg (x i + y i)
        have hb0 := euclidDot_self_nonneg (x j + y j)
        nlinarith
      exact abs_le_of_sq_le_sq' (hcs.trans hprod) (by linarith)
    have hid_pos : euclidDot (x i - y i) (x j - y j) =
        2 * euclidDot (x i) (x j) + 2 * euclidDot (y i) (y j) -
          euclidDot (x i + y i) (x j + y j) := by
      simp only [euclidDot_sub_left, euclidDot_sub_right,
        euclidDot_add_left, euclidDot_add_right]
      ring
    have hid_neg : -euclidDot (x i - y i) (x j - y j) =
        2 * euclidDot (x i) (y j) + 2 * euclidDot (y i) (x j) -
          euclidDot (x i + y i) (x j + y j) := by
      simp only [euclidDot_sub_left, euclidDot_sub_right,
        euclidDot_add_left, euclidDot_add_right]
      ring
    have hnum : |euclidDot (x i - y i) (x j - y j)| ≤ 2 + 2 * ε :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hden_i : Real.sqrt (4 - 2 * ε) ≤ Real.sqrt (euclidDot (x i - y i) (x i - y i)) :=
      Real.sqrt_le_sqrt (hdiff_norm i)
    have hden_j : Real.sqrt (4 - 2 * ε) ≤ Real.sqrt (euclidDot (x j - y j) (x j - y j)) :=
      Real.sqrt_le_sqrt (hdiff_norm j)
    have hden_pos : 0 < Real.sqrt (4 - 2 * ε) := Real.sqrt_pos.mpr (by linarith)
    have hden_prod : 4 - 2 * ε ≤
        Real.sqrt (euclidDot (x i - y i) (x i - y i)) *
          Real.sqrt (euclidDot (x j - y j) (x j - y j)) := by
      calc
        4 - 2 * ε = Real.sqrt (4 - 2 * ε) * Real.sqrt (4 - 2 * ε) :=
          (Real.mul_self_sqrt (by linarith)).symm
        _ ≤ Real.sqrt (euclidDot (x i - y i) (x i - y i)) *
              Real.sqrt (euclidDot (x j - y j) (x j - y j)) :=
          mul_le_mul hden_i hden_j (le_of_lt hden_pos) (le_trans (le_of_lt hden_pos) hden_i)
    have hsi : 0 < Real.sqrt (euclidDot (x i - y i) (x i - y i)) :=
      lt_of_lt_of_le hden_pos hden_i
    have hsj : 0 < Real.sqrt (euclidDot (x j - y j) (x j - y j)) :=
      lt_of_lt_of_le hden_pos hden_j
    have hu_ij : |euclidDot (u i) (u j)| =
        |euclidDot (x i - y i) (x j - y j)| /
          (Real.sqrt (euclidDot (x i - y i) (x i - y i)) *
            Real.sqrt (euclidDot (x j - y j) (x j - y j))) := by
      dsimp [u]
      rw [euclidDot_smul_left, euclidDot_smul_right, abs_mul, abs_mul]
      rw [abs_of_pos (one_div_pos.mpr hsi), abs_of_pos (one_div_pos.mpr hsj)]
      ring
    rw [hu_ij]
    calc
      |euclidDot (x i - y i) (x j - y j)| /
          (Real.sqrt (euclidDot (x i - y i) (x i - y i)) *
            Real.sqrt (euclidDot (x j - y j) (x j - y j)))
          ≤ (2 + 2 * ε) / (4 - 2 * ε) := by
            rw [div_le_div_iff₀ (mul_pos hsi hsj) (by linarith)]
            nlinarith [abs_nonneg (euclidDot (x i - y i) (x j - y j))]
      _ = (1 + ε) / (2 - ε) := by
            have h2e : (2 : ℝ) - ε ≠ 0 := by linarith
            have h4e : (4 : ℝ) - 2 * ε ≠ 0 := by linarith
            field_simp [h2e, h4e]
            ring
  have hu_inj : Function.Injective u := by
    intro i j hEq
    by_contra hij
    have hp := hu_pair i j hij
    rw [hEq, hu_unit j, abs_of_pos zero_lt_one] at hp
    have hlt1 : (1 + ε) / (2 - ε) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  refine ⟨Finset.univ.image u, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact hu_unit i
  · intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_image.mp hw₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨j, _, rfl⟩
    exact hu_pair i j fun h => hne (congrArg u h)

end TruthMines.KissingNumberObstructions
