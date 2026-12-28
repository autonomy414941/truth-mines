module

public import TruthMines.Results.DiagonalRamsey.Bands
public import TruthMines.Results.DiagonalRamsey.Rates
public import TruthMines.Results.ThreeColorDiagonalRamsey.Statement

/-!
# Three-color two-set weighted induction and stratified terminal bounds

This module bridges symmetric `3`-colorings of `K_n` to pairwise-disjoint edge-partitioning
simple graphs `(G₀, G₁, G₂)`, proves the two-color concave Hölder aggregation inequality
for exponent `0 < s ≤ 1`, and adapts `TruthMines.Results.DiagonalRamsey.Local.restrictions` to three
colors with one active book color and two non-active colors.

Applying this one-color two-set engine across three stratified levels produces:
* **Level 0 (`level0_bound`)**: weighted Erdős–Szekeres bound with weights `(0.21, 0.387, 0.403)`;
* **Level 1 (`level1_bound`)**: density-`0.59` weighted two-set bound for general `(r, j, m)`;
* **Level 2 (`level2_bound`)**: density-`0.41` weighted two-set terminal bound
  `R(i, k, k) ≤ exp (a₂ * i + b₂ * k + C₂)` feeding both Case A and Case B;
* **Case A (`caseA_bound`)**: high-degree (`p ≥ 0.353` on `|X| ≥ |S| / 6`) exponential bound
  with rate `3.15758570075 < log (118 / 5)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.ThreeColorDiagonalRamsey

open Finset Real Filter Topology
open scoped Classical
open TruthMines.Results.MulticolorRamsey
open TruthMines.Results.DiagonalRamsey
open TruthMines.Results.DiagonalRamsey.Twin

/-! ## Edge-partitioning simple graphs from a symmetric 3-coloring -/

/-- Exact pairwise-disjoint off-diagonal edge partition into three simple graphs. -/
def TriPartition {ι : Type} (G₀ G₁ G₂ : SimpleGraph ι) : Prop :=
  ∀ u v : ι, u ≠ v →
    (G₀.Adj u v ∧ ¬ G₁.Adj u v ∧ ¬ G₂.Adj u v) ∨
    (¬ G₀.Adj u v ∧ G₁.Adj u v ∧ ¬ G₂.Adj u v) ∨
    (¬ G₀.Adj u v ∧ ¬ G₁.Adj u v ∧ G₂.Adj u v)

theorem TriPartition.rot1 {ι : Type} {G₀ G₁ G₂ : SimpleGraph ι}
    (h : TriPartition G₀ G₁ G₂) : TriPartition G₁ G₂ G₀ := by
  intro u v huv
  rcases h u v huv with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inr (Or.inr ⟨h1, h2, h0⟩)
  · exact Or.inl ⟨h1, h2, h0⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h0⟩)

theorem TriPartition.rot2 {ι : Type} {G₀ G₁ G₂ : SimpleGraph ι}
    (h : TriPartition G₀ G₁ G₂) : TriPartition G₂ G₀ G₁ :=
  h.rot1.rot1

theorem TriPartition.swap12 {ι : Type} {G₀ G₁ G₂ : SimpleGraph ι}
    (h : TriPartition G₀ G₁ G₂) : TriPartition G₀ G₂ G₁ := by
  intro u v huv
  rcases h u v huv with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl ⟨h0, h2, h1⟩
  · exact Or.inr (Or.inr ⟨h0, h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h0, h2, h1⟩)

theorem TriPartition.swap01 {ι : Type} {G₀ G₁ G₂ : SimpleGraph ι}
    (h : TriPartition G₀ G₁ G₂) : TriPartition G₁ G₀ G₂ :=
  h.rot1.swap12

/-- Color-`col` simple graph associated to a symmetric `3`-coloring of `K_n`. -/
def colorGraph {n : ℕ} (c : Fin n → Fin n → Fin 3) (hsym : IsSymmetricColoring c)
    (col : Fin 3) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ c u v = col
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (hsym _ _).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem colorGraph_triPartition {n : ℕ} (c : Fin n → Fin n → Fin 3)
    (hsym : IsSymmetricColoring c) :
    TriPartition (colorGraph c hsym 0) (colorGraph c hsym 1) (colorGraph c hsym 2) := by
  intro u v huv
  rcases hcol : c u v with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl ⟨⟨huv, hcol⟩, fun h ↦ by simp [colorGraph, hcol] at h,
      fun h ↦ by simp [colorGraph, hcol] at h⟩
  · exact Or.inr (Or.inl ⟨fun h ↦ by simp [colorGraph, hcol] at h, ⟨huv, hcol⟩,
      fun h ↦ by simp [colorGraph, hcol] at h⟩)
  · exact Or.inr (Or.inr ⟨fun h ↦ by simp [colorGraph, hcol] at h,
      fun h ↦ by simp [colorGraph, hcol] at h, ⟨huv, hcol⟩⟩)
  · omega

theorem avoid_colorGraph_of_isAvoiding {n : ℕ} {c : Fin n → Fin n → Fin 3}
    {t : Fin 3 → ℕ} (havoid : IsAvoidingColoring c t) (col : Fin 3) :
    Avoid (colorGraph c havoid.1 col) univ (t col) := by
  intro K _ hclq
  refine havoid.2 col ⟨K, hclq.2, ?_⟩
  intro u hu v hv huv
  exact (hclq.1 hu hv huv).2

theorem nb_compl_eq_union {ι : Type} [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    (hpart : TriPartition G₀ G₁ G₂) (X : Finset ι) (v : ι) :
    nb G₀ᶜ X v = nb G₁ X v ∪ nb G₂ X v := by
  ext u
  simp only [mem_nb, mem_union, SimpleGraph.compl_adj]
  constructor
  · rintro ⟨hu, hne, hn0⟩
    rcases hpart v u hne with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
    · exact (hn0 h0).elim
    · exact Or.inl ⟨hu, h1⟩
    · exact Or.inr ⟨hu, h2⟩
  · rintro (⟨hu, h1⟩ | ⟨hu, h2⟩)
    · have hne : v ≠ u := fun h ↦ G₁.loopless.irrefl v (h ▸ h1)
      rcases hpart v u hne with ⟨_, hn1, _⟩ | ⟨hn0, _, _⟩ | ⟨hn0, _, _⟩
      · exact (hn1 h1).elim
      · exact ⟨hu, hne, hn0⟩
      · exact ⟨hu, hne, hn0⟩
    · have hne : v ≠ u := fun h ↦ G₂.loopless.irrefl v (h ▸ h2)
      rcases hpart v u hne with ⟨_, _, hn2⟩ | ⟨_, _, hn2⟩ | ⟨hn0, _, _⟩
      · exact (hn2 h2).elim
      · exact (hn2 h2).elim
      · exact ⟨hu, hne, hn0⟩

theorem nb_disjoint {ι : Type} {G₀ G₁ G₂ : SimpleGraph ι}
    (hpart : TriPartition G₀ G₁ G₂) (X : Finset ι) (v : ι) :
    Disjoint (nb G₁ X v) (nb G₂ X v) := by
  rw [disjoint_left]
  intro u hu1 hu2
  have h1 := (mem_nb.mp hu1).2
  have h2 := (mem_nb.mp hu2).2
  have hne : v ≠ u := fun h ↦ G₁.loopless.irrefl v (h ▸ h1)
  rcases hpart v u hne with ⟨_, hn1, _⟩ | ⟨_, _, hn2⟩ | ⟨_, hn1, _⟩
  · exact hn1 h1
  · exact hn2 h2
  · exact hn1 h1

theorem degree_triple_sum {ι : Type} [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    (hpart : TriPartition G₀ G₁ G₂) {S : Finset ι} {v : ι} (hv : v ∈ S) :
    ((nb G₀ S v).card : ℝ) + (nb G₁ S v).card + (nb G₂ S v).card + 1 = S.card := by
  have hp := degree_pair G₀ hv
  rw [nb_compl_eq_union hpart, card_union_of_disjoint (nb_disjoint hpart S v), Nat.cast_add] at hp
  linarith

/-! ## Two-color Hölder aggregation for `0 < s ≤ 1` -/

/-- Concave two-color Hölder aggregation for exponent `0 < s ≤ 1`:
`h₁ ^ (1 - s) * A₁ ^ s + h₂ ^ (1 - s) * A₂ ^ s ≤ (h₁ + h₂) ^ (1 - s) * (A₁ + A₂) ^ s`. -/
theorem two_color_holder {s h₁ h₂ A₁ A₂ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hh1 : 0 < h₁) (hh2 : 0 < h₂) (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂) :
    h₁ ^ (1 - s) * A₁ ^ s + h₂ ^ (1 - s) * A₂ ^ s ≤
      (h₁ + h₂) ^ (1 - s) * (A₁ + A₂) ^ s := by
  have hsum : 0 < h₁ + h₂ := add_pos hh1 hh2
  let x₁ := (A₁ / h₁) ^ s
  let x₂ := (A₂ / h₂) ^ s
  have hx1_nn : 0 ≤ x₁ := Real.rpow_nonneg (div_nonneg hA1 hh1.le) s
  have hx2_nn : 0 ≤ x₂ := Real.rpow_nonneg (div_nonneg hA2 hh2.le) s
  have hc := (convexOn_rpow ((one_le_inv₀ hs).mpr hs1)).2
    (Set.mem_Ici.mpr hx1_nn) (Set.mem_Ici.mpr hx2_nn)
    (div_nonneg hh1.le hsum.le) (div_nonneg hh2.le hsum.le) (by field_simp)
  simp only [smul_eq_mul] at hc
  have hx1_inv : x₁ ^ s⁻¹ = A₁ / h₁ := by
    unfold x₁; rw [← Real.rpow_mul (div_nonneg hA1 hh1.le), mul_inv_cancel₀ hs.ne', Real.rpow_one]
  have hx2_inv : x₂ ^ s⁻¹ = A₂ / h₂ := by
    unfold x₂; rw [← Real.rpow_mul (div_nonneg hA2 hh2.le), mul_inv_cancel₀ hs.ne', Real.rpow_one]
  rw [hx1_inv, hx2_inv] at hc
  have hrhs_eq : h₁ / (h₁ + h₂) * (A₁ / h₁) + h₂ / (h₁ + h₂) * (A₂ / h₂) =
      (A₁ + A₂) / (h₁ + h₂) := by field_simp
  rw [hrhs_eq] at hc
  have hmid_nn : 0 ≤ h₁ / (h₁ + h₂) * x₁ + h₂ / (h₁ + h₂) * x₂ := by positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hmid_nn s⁻¹) hc hs.le
  rw [← Real.rpow_mul hmid_nn, inv_mul_cancel₀ hs.ne', Real.rpow_one,
      Real.div_rpow (add_nonneg hA1 hA2) hsum.le] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hsum.le
  have hlhs : (h₁ + h₂) * (h₁ / (h₁ + h₂) * x₁ + h₂ / (h₁ + h₂) * x₂) =
      h₁ ^ (1 - s) * A₁ ^ s + h₂ ^ (1 - s) * A₂ ^ s := by
    unfold x₁ x₂
    rw [Real.div_rpow hA1 hh1.le, Real.div_rpow hA2 hh2.le]
    have e1 : h₁ = h₁ ^ (1 - s) * h₁ ^ s := by
      rw [← Real.rpow_add hh1, sub_add_cancel, Real.rpow_one]
    have e2 : h₂ = h₂ ^ (1 - s) * h₂ ^ s := by
      rw [← Real.rpow_add hh2, sub_add_cancel, Real.rpow_one]
    have p1 : (h₁ ^ s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh1 s).ne'
    have p2 : (h₂ ^ s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh2 s).ne'
    calc (h₁ + h₂) * (h₁ / (h₁ + h₂) * (A₁ ^ s / h₁ ^ s) +
          h₂ / (h₁ + h₂) * (A₂ ^ s / h₂ ^ s))
        = h₁ * (A₁ ^ s / h₁ ^ s) + h₂ * (A₂ ^ s / h₂ ^ s) := by field_simp
      _ = (h₁ ^ (1 - s) * h₁ ^ s) * (A₁ ^ s / h₁ ^ s) +
          (h₂ ^ (1 - s) * h₂ ^ s) * (A₂ ^ s / h₂ ^ s) := by nth_rw 1 [e1]; nth_rw 1 [e2]
      _ = h₁ ^ (1 - s) * A₁ ^ s + h₂ ^ (1 - s) * A₂ ^ s := by field_simp
  have hrhs : (h₁ + h₂) * ((A₁ + A₂) ^ s / (h₁ + h₂) ^ s) =
      (h₁ + h₂) ^ (1 - s) * (A₁ + A₂) ^ s := by
    have es : h₁ + h₂ = (h₁ + h₂) ^ (1 - s) * (h₁ + h₂) ^ s := by
      rw [← Real.rpow_add hsum, sub_add_cancel, Real.rpow_one]
    have ps : ((h₁ + h₂) ^ s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hsum s).ne'
    calc (h₁ + h₂) * ((A₁ + A₂) ^ s / (h₁ + h₂) ^ s)
        = ((h₁ + h₂) ^ (1 - s) * (h₁ + h₂) ^ s) * ((A₁ + A₂) ^ s / (h₁ + h₂) ^ s) := by
            nth_rw 1 [es]
      _ = (h₁ + h₂) ^ (1 - s) * (A₁ + A₂) ^ s := by field_simp
  linarith only [hmul, hlhs, hrhs]

theorem matrixBound_compl_of_two_colors {ι : Type} [DecidableEq ι]
    {G₀ G₁ G₂ : SimpleGraph ι} {X Y : Finset ι} {v : ι}
    {d e w h P b_eff b₁ b₂ : ℝ}
    (hpart : TriPartition G₀ G₁ G₂)
    (he : 0 < e) (hw : 0 < w) (hew : e * w < 1) (hP : 0 ≤ P)
    (hsplit : exp (-b₁ / w) + exp (-b₂ / w) ≤ exp (-b_eff / w))
    (hm1 : MatrixBound G₀ d (1 - e * w) h (nb G₁ X v) Y (P * exp (-e * b₁)))
    (hm2 : MatrixBound G₀ d (1 - e * w) h (nb G₂ X v) Y (P * exp (-e * b₂))) :
    MatrixBound G₀ d (1 - e * w) h (nb G₀ᶜ X v) Y (P * exp (-e * b_eff)) := by
  intro α β hα hβ
  rw [nb_compl_eq_union hpart]
  have hdisj := nb_disjoint hpart X v
  have hsc : score G₀ d (1 - e * w) h α β (nb G₁ X v ∪ nb G₂ X v) Y =
      score G₀ d (1 - e * w) h α β (nb G₁ X v) Y +
      score G₀ d (1 - e * w) h α β (nb G₂ X v) Y := by
    unfold score
    exact sum_union hdisj
  have hsumα : ∑ i ∈ nb G₁ X v ∪ nb G₂ X v, α i =
      (∑ i ∈ nb G₁ X v, α i) + (∑ i ∈ nb G₂ X v, α i) :=
    sum_union hdisj
  rw [hsc, hsumα]
  let s := 1 - e * w
  have hs0 : 0 < s := by unfold s; linarith
  have hs1 : s ≤ 1 := by unfold s; nlinarith
  have h1_pos : 0 < exp (-b₁ / w) := exp_pos _
  have h2_pos : 0 < exp (-b₂ / w) := exp_pos _
  have h1_pow : exp (-b₁ / w) ^ (1 - s) = exp (-e * b₁) := by
    unfold s; rw [sub_sub_cancel, ← exp_mul]; congr 1; field_simp
  have h2_pow : exp (-b₂ / w) ^ (1 - s) = exp (-e * b₂) := by
    unfold s; rw [sub_sub_cancel, ← exp_mul]; congr 1; field_simp
  have heff_pow : (exp (-b₁ / w) + exp (-b₂ / w)) ^ (1 - s) ≤ exp (-e * b_eff) := by
    have hs_sub_nn : 0 ≤ 1 - s := by dsimp only [s]; nlinarith
    have hp := Real.rpow_le_rpow (by positivity) hsplit hs_sub_nn
    refine hp.trans_eq ?_
    unfold s; rw [sub_sub_cancel, ← exp_mul]; congr 1; field_simp
  have A1_nn : 0 ≤ ∑ i ∈ nb G₁ X v, α i := sum_nonneg fun i _ ↦ hα i
  have A2_nn : 0 ≤ ∑ i ∈ nb G₂ X v, α i := sum_nonneg fun i _ ↦ hα i
  have B_nn : 0 ≤ (∑ j ∈ Y, β j) ^ h := Real.rpow_nonneg (sum_nonneg fun j _ ↦ hβ j) h
  have hh := two_color_holder hs0 hs1 h1_pos h2_pos A1_nn A2_nn
  rw [h1_pow, h2_pow] at hh
  have b1 := hm1 α β hα hβ
  have b2 := hm2 α β hα hβ
  calc score G₀ d s h α β (nb G₁ X v) Y + score G₀ d s h α β (nb G₂ X v) Y
      ≤ P * (exp (-e * b₁) * (∑ i ∈ nb G₁ X v, α i) ^ s +
             exp (-e * b₂) * (∑ i ∈ nb G₂ X v, α i) ^ s) * (∑ j ∈ Y, β j) ^ h := by
          linarith only [b1, b2]
    _ ≤ P * ((exp (-b₁ / w) + exp (-b₂ / w)) ^ (1 - s) *
          ((∑ i ∈ nb G₁ X v, α i) + (∑ i ∈ nb G₂ X v, α i)) ^ s) * (∑ j ∈ Y, β j) ^ h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hP) B_nn
    _ ≤ P * (exp (-e * b_eff) *
          ((∑ i ∈ nb G₁ X v, α i) + (∑ i ∈ nb G₂ X v, α i)) ^ s) * (∑ j ∈ Y, β j) ^ h :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right heff_pow (Real.rpow_nonneg (by positivity) s)) hP) B_nn
    _ = _ := by ring

/-! ## Three-color two-set game and degree projection -/

/-- Three-color two-set game on `(X, Y)` with active book color `G₀` and fixed non-active
targets `(l₁, l₂)` on `Y`. -/
structure Game3 {ι : Type} [DecidableEq ι] (G₀ G₁ G₂ : SimpleGraph ι)
    (X Y : Finset ι) (k m₁ m₂ l₁ l₂ : ℕ) : Prop where
  col0 : Avoid G₀ (X ∪ Y) k
  col1X : Avoid G₁ X m₁
  col2X : Avoid G₂ X m₂
  col1Y : Avoid G₁ Y l₁
  col2Y : Avoid G₂ Y l₂

theorem Game3.restrict {ι : Type} [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {X Y S T : Finset ι} {k m₁ m₂ l₁ l₂ : ℕ}
    (g : Game3 G₀ G₁ G₂ X Y k m₁ m₂ l₁ l₂) (hS : S ⊆ X) (hT : T ⊆ Y) :
    Game3 G₀ G₁ G₂ S T k m₁ m₂ l₁ l₂ :=
  ⟨g.col0.mono (union_subset_union hS hT), g.col1X.mono hS, g.col2X.mono hS,
   g.col1Y.mono hT, g.col2Y.mono hT⟩

theorem Game3.move0 {ι : Type} [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {X Y : Finset ι} {k m₁ m₂ l₁ l₂ : ℕ} {v : ι}
    (g : Game3 G₀ G₁ G₂ X Y (k + 1) m₁ m₂ l₁ l₂) (hv : v ∈ X) :
    Game3 G₀ G₁ G₂ (nb G₀ X v) (nb G₀ Y v) k m₁ m₂ l₁ l₂ := by
  refine ⟨?_, g.col1X.mono nb_sub, g.col2X.mono nb_sub, g.col1Y.mono nb_sub, g.col2Y.mono nb_sub⟩
  rw [← nb_union]; exact g.col0.step (mem_union_left _ hv)

theorem Game3.move1 {ι : Type} [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {X Y : Finset ι} {k m₁ m₂ l₁ l₂ : ℕ} {v : ι}
    (g : Game3 G₀ G₁ G₂ X Y k (m₁ + 1) m₂ l₁ l₂) (hv : v ∈ X) :
    Game3 G₀ G₁ G₂ (nb G₁ X v) Y k m₁ m₂ l₁ l₂ :=
  ⟨g.col0.mono (union_subset_union nb_sub Subset.rfl), g.col1X.step hv,
   g.col2X.mono nb_sub, g.col1Y, g.col2Y⟩

theorem Game3.move2 {ι : Type} [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {X Y : Finset ι} {k m₁ m₂ l₁ l₂ : ℕ} {v : ι}
    (g : Game3 G₀ G₁ G₂ X Y k m₁ (m₂ + 1) l₁ l₂) (hv : v ∈ X) :
    Game3 G₀ G₁ G₂ (nb G₂ X v) Y k m₁ m₂ l₁ l₂ :=
  ⟨g.col0.mono (union_subset_union nb_sub Subset.rfl), g.col1X.mono nb_sub,
   g.col2X.step hv, g.col1Y, g.col2Y⟩

def budget3 (a b₁ b₂ D : ℝ) (k m₁ m₂ : ℕ) : ℝ :=
  a * k + b₁ * m₁ + b₂ * m₂ + D

def allowance3 {ι : Type} (e j a b₁ b₂ D : ℝ) (k m₁ m₂ : ℕ) (Y : Finset ι) : ℝ :=
  exp (e * budget3 a b₁ b₂ D k m₁ m₂) * (Y.card : ℝ) ^ (e * (j - 1))

private lemma allowance3_pos {ι : Type} (e j a b₁ b₂ D : ℝ) (k m₁ m₂ : ℕ)
    {Y : Finset ι} (hY : Y.Nonempty) :
    0 < allowance3 e j a b₁ b₂ D k m₁ m₂ Y := by
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  exact mul_pos (exp_pos _) (Real.rpow_pos_of_pos hy _)

private lemma after_move0 {ι : Type} {e j a b₁ b₂ D : ℝ} {k m₁ m₂ : ℕ} {T Y : Finset ι}
    (ht : 0 < e * (j - 1)) (hT : T ⊆ Y) :
    allowance3 e j a b₁ b₂ D k m₁ m₂ T ≤
      allowance3 e j a b₁ b₂ D (k + 1) m₁ m₂ Y * exp (-e * a) := by
  unfold allowance3
  rw [mul_right_comm _ ((Y.card : ℝ) ^ _) _, ← exp_add]
  have he : e * budget3 a b₁ b₂ D (k + 1) m₁ m₂ + -e * a = e * budget3 a b₁ b₂ D k m₁ m₂ := by
    simp only [budget3, Nat.cast_add, Nat.cast_one]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hT) ht.le) (exp_pos _).le

private lemma after_move1 {ι : Type} {e j a b₁ b₂ D : ℝ} {k m₁ m₂ : ℕ} {Y : Finset ι} :
    allowance3 e j a b₁ b₂ D k m₁ m₂ Y =
      allowance3 e j a b₁ b₂ D k (m₁ + 1) m₂ Y * exp (-e * b₁) := by
  unfold allowance3
  rw [mul_right_comm _ ((Y.card : ℝ) ^ _) _, ← exp_add]
  congr 2; simp only [budget3, Nat.cast_add, Nat.cast_one]; ring

private lemma after_move2 {ι : Type} {e j a b₁ b₂ D : ℝ} {k m₁ m₂ : ℕ} {Y : Finset ι} :
    allowance3 e j a b₁ b₂ D k m₁ m₂ Y =
      allowance3 e j a b₁ b₂ D k m₁ (m₂ + 1) Y * exp (-e * b₂) := by
  unfold allowance3
  rw [mul_right_comm _ ((Y.card : ℝ) ^ _) _, ← exp_add]
  congr 2; simp only [budget3, Nat.cast_add, Nat.cast_one]; ring

theorem three_color_run {p d j e w a b_eff b₁ b₂ : ℝ}
    (hl : Local p j e w a b_eff 0) (hp : 0 < p) (hd : 0 < d)
    (he : 0 < e) (hw : 0 < w)
    (hs : 0 < 1 - e * w) (hh : 0 < 1 - e * j) (hh' : 1 - e * j < 1)
    (ht : 0 < e * (j - 1)) (win : Window p d (1 - e * j) (e * (j - 1)))
    (hsplit : exp (-b₁ / w) + exp (-b₂ / w) ≤ exp (-b_eff / w)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {G₀ G₁ G₂ : SimpleGraph ι} {l₁ l₂ : ℕ} (D : ℝ),
        TriPartition G₀ G₁ G₂ →
        (∀ (X Y : Finset ι) (k m₁ m₂ : ℕ), Game3 G₀ G₁ G₂ X Y k m₁ m₂ l₁ l₂ →
          (Y.card : ℝ) ^ (1 - (1 - e * j)) ≤ allowance3 e j a b₁ b₂ D k m₁ m₂ Y * δ) →
        ∀ (X Y : Finset ι) (k m₁ m₂ : ℕ), Game3 G₀ G₁ G₂ X Y k m₁ m₂ l₁ l₂ →
          MatrixBound G₀ d (1 - e * w) (1 - e * j) X Y (allowance3 e j a b₁ b₂ D k m₁ m₂ Y) := by
  obtain ⟨δ, hδ, step⟩ := hl.restrictions hp hd hs hh hh' ht win
  refine ⟨δ, hδ, ?_⟩
  intro ι _ _ G₀ G₁ G₂ l₁ l₂ D hpart terminal X Y k m₁ m₂ g
  generalize heq : k + m₁ + m₂ + Y.card = N
  induction N using Nat.strong_induction_on generalizing k m₁ m₂ X Y with
  | h N ih =>
    by_contra hf
    obtain ⟨_, hy, μ, ν, o, hfail⟩ := failed_bound hs hh
      (show 0 ≤ allowance3 e j a b₁ b₂ D k m₁ m₂ Y from
        mul_nonneg (exp_pos _).le (Real.rpow_nonneg (by positivity) _)) hf
    have hpos := (allowance3_pos e j a b₁ b₂ D k m₁ m₂ hy).trans hfail
    have spread : Diffuse ν Y (1 - e * j) (e * (j - 1)) := by
      refine o.diffuse hh (exp_pos _) hfail.le ?_
      intro T hT
      have hcard := card_lt_card hT
      exact ih (k + m₁ + m₂ + T.card) (by omega) X T k m₁ m₂ (g.restrict Subset.rfl hT.1) rfl
    obtain ⟨v, hv_mem, hne⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne o.rows one_ne_zero)
    have hμ : 0 < μ v := (o.row_nn v).lt_of_ne (Ne.symm hne)
    have hQ : 0 ≤ ∑ i ∈ nb G₀ᶜ X v, μ i := sum_nonneg fun i _ ↦ o.row_nn i
    have small := step G₀ X Y μ ν v o hy hpos spread hv_mem hμ hQ
    apply (not_lt_of_ge (terminal X Y k m₁ m₂ g))
    refine (mul_lt_mul_of_pos_right hfail hδ).trans_le (small ?_ ?_)
    · cases k with
      | zero => exact (Nat.not_lt_zero _ g.col0.pos).elim
      | succ k =>
        have hc := card_le_card (nb_sub (G := G₀) (X := Y) (v := v))
        have m0 := ih (k + m₁ + m₂ + (nb G₀ Y v).card) (by omega) _ _ _ _ _ (g.move0 hv_mem) rfl
        exact m0.mono ((after_move0 ht nb_sub).trans
          (mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le))
    · refine matrixBound_compl_of_two_colors hpart he hw (by linarith) hpos.le hsplit ?_ ?_
      · cases m₁ with
        | zero => exact (Nat.not_lt_zero _ g.col1X.pos).elim
        | succ m₁ =>
          have m1 := ih (k + m₁ + m₂ + Y.card) (by omega) _ _ _ _ _ (g.move1 hv_mem) rfl
          exact m1.mono (after_move1.le.trans
            (mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le))
      · cases m₂ with
        | zero => exact (Nat.not_lt_zero _ g.col2X.pos).elim
        | succ m₂ =>
          have m2 := ih (k + m₁ + m₂ + Y.card) (by omega) _ _ _ _ _ (g.move2 hv_mem) rfl
          exact m2.mono (after_move2.le.trans
            (mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le))

/-- General three-color degree-band projection:
whenever `X ⊆ S` of density `ε * |S| ≤ |X|` has color-`G₀` degree `≥ p * |S|` into `S`
and vertex sets `Y'` avoiding `(G₀: i, G₁: l₁, G₂: l₂)` obey `|Y'| ≤ exp (a * i + B_Y)`,
we obtain `|S| ≤ exp ((a * k + b₁ * m₁ + b₂ * m₂ + B_Y) / (1 + w) + K_const)`. -/
theorem three_color_degree_bound {p w a b_eff b₁ b₂ ε : ℝ}
    (hp0 : 0 < p) (hw : 0 < w)
    (hfe : Feasible p w a b_eff 0)
    (hb1 : 0 ≤ b₁) (hb2 : 0 ≤ b₂)
    (hsplit : exp (-b₁ / w) + exp (-b₂ / w) ≤ exp (-b_eff / w))
    (hε : 0 < ε) :
    ∃ K_const : ℝ, 0 ≤ K_const ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {G₀ G₁ G₂ : SimpleGraph ι} {X S : Finset ι} {k m₁ m₂ l₁ l₂ : ℕ} {B_Y : ℝ},
        TriPartition G₀ G₁ G₂ →
        X ⊆ S →
        Avoid G₀ S k → Avoid G₁ S l₁ → Avoid G₂ S l₂ →
        Avoid G₁ X m₁ → Avoid G₂ X m₂ →
        (∀ Y' : Finset ι, ∀ i : ℕ, Avoid G₀ Y' i → Avoid G₁ Y' l₁ → Avoid G₂ Y' l₂ →
          (Y'.card : ℝ) ≤ exp (a * i + B_Y)) →
        ε * S.card ≤ X.card →
        Degrees G₀ X S p →
        (S.card : ℝ) ≤ exp ((a * k + b₁ * m₁ + b₂ * m₂ + B_Y) / (1 + w) + K_const) := by
  obtain ⟨r, ⟨hr, hrp⟩, hloc0⟩ :=
    (((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp0))).and
      (hfe.local_gain hp0 hw le_rfl zero_lt_one)).exists
  have hp' : 0 < p - r := by linarith
  have hd : p - r < p - r / 2 := by linarith
  have hj : 1 < 1 + r := by linarith
  obtain ⟨e, ⟨⟨⟨he, hew⟩, hej⟩, hl⟩, win⟩ :=
    (((((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hw)))).and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr (by linarith : 0 < 1 + r))))).and
        hloc0).and (eventually_window hp' hd hj)).exists
  have hs : 0 < 1 - e * w := sub_pos.mpr ((lt_div_iff₀ hw).mp hew)
  have hh : 0 < 1 - e * (1 + r) := sub_pos.mpr ((lt_div_iff₀ (by linarith)).mp hej)
  have hh' : 1 - e * (1 + r) < 1 := sub_lt_self _ (by positivity)
  have ht : 0 < e * (1 + r - 1) := mul_pos he (sub_pos.mpr hj)
  obtain ⟨δ, hδ, run⟩ := three_color_run hl hp' (hp'.trans hd) he hw hs hh hh' ht win hsplit
  let K_raw := (-log δ - log (r / 2) - e * w * log ε) / (e * (1 + w))
  refine ⟨max 0 K_raw, le_max_left .., ?_⟩
  intro ι _ _ G₀ G₁ G₂ X S k m₁ m₂ l₁ l₂ B_Y hpart hXS hk0 hl1 hl2 hm1 hm2 hYbound hx hdeg
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [(exp_pos _).le]
  have hN : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hSne
  have hXpos : 0 < (X.card : ℝ) := (mul_pos hε hN).trans_le hx
  let D := B_Y - log δ / e
  have g0 : Game3 G₀ G₁ G₂ X S k m₁ m₂ l₁ l₂ :=
    ⟨hk0.mono (union_subset hXS Subset.rfl), hm1, hm2, hl1, hl2⟩
  have hterm : ∀ (X' Y' : Finset ι) (i j₁ j₂ : ℕ),
      Game3 G₀ G₁ G₂ X' Y' i j₁ j₂ l₁ l₂ →
      (Y'.card : ℝ) ^ (1 - (1 - e * (1 + r))) ≤
        allowance3 e (1 + r) a b₁ b₂ D i j₁ j₂ Y' * δ := by
    intro X' Y' i j₁ j₂ g
    have hy := hYbound Y' i (g.col0.mono subset_union_right) g.col1Y g.col2Y
    unfold allowance3
    rw [show 1 - (1 - e * (1 + r)) = e + e * (1 + r - 1) by ring,
        Real.rpow_add_of_nonneg (by positivity) he.le ht.le, mul_right_comm _ _ δ]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    refine (Real.rpow_le_rpow (by positivity) hy he.le).trans ?_
    rw [← exp_mul, ← exp_log hδ, ← exp_add, exp_le_exp]
    unfold budget3 D
    have he_cancel : e * (log δ / e) = log δ := by field_simp [he.ne']
    have hj1_nn : 0 ≤ e * (b₁ * j₁) := by positivity
    have hj2_nn : 0 ≤ e * (b₂ * j₂) := by positivity
    linarith
  have hmb := run D hpart hterm X S k m₁ m₂ g0 (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
  have hcardX : (∑ _ ∈ X, (1 : ℝ)) = (X.card : ℝ) := by simp
  have hcardS : (∑ _ ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  rw [hcardX, hcardS] at hmb
  have hscore_low : (r / 2) * (X.card : ℝ) * (S.card : ℝ) ≤
      score G₀ (p - r / 2) (1 - e * w) (1 - e * (1 + r)) (fun _ ↦ 1) (fun _ ↦ 1) X S := by
    unfold score
    simp only [Real.one_rpow, one_mul]
    calc (r / 2) * (X.card : ℝ) * (S.card : ℝ)
        = ∑ _ ∈ X, (r / 2) * (S.card : ℝ) := by
            rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ X, ∑ j ∈ S, (link G₀ i j - (p - r / 2)) := by
            refine sum_le_sum fun i hi ↦ ?_
            rw [sum_sub_distrib, sum_link, sum_const, nsmul_eq_mul]
            linarith only [hdeg i hi]
  have hineq := hscore_low.trans hmb
  unfold allowance3 at hineq
  have hlog := log_le_log (by positivity) hineq
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_exp, Real.log_rpow hN, Real.log_rpow hXpos, Real.log_rpow hN] at hlog
  have hlogX : log ε + log (S.card : ℝ) ≤ log (X.card : ℝ) := by
    rw [← log_mul hε.ne' hN.ne']
    exact log_le_log (by positivity) hx
  have hew_pos : 0 < e * w := mul_pos he hw
  have hew_log := mul_le_mul_of_nonneg_left hlogX hew_pos.le
  unfold budget3 D at hlog
  have he_cancel : e * (log δ / e) = log δ := by field_simp [he.ne']
  have hkey : e * (1 + w) * log (S.card : ℝ) ≤
      e * (a * k + b₁ * m₁ + b₂ * m₂ + B_Y) - log δ - log (r / 2) - e * w * log ε := by
    linarith only [hlog, hew_log, he_cancel]
  have hdiv : log (S.card : ℝ) ≤
      (a * k + b₁ * m₁ + b₂ * m₂ + B_Y) / (1 + w) + K_raw := by
    apply le_of_mul_le_mul_left _ (show 0 < e * (1 + w) by positivity)
    have hrew : e * (1 + w) * ((a * k + b₁ * m₁ + b₂ * m₂ + B_Y) / (1 + w) + K_raw) =
        e * (a * k + b₁ * m₁ + b₂ * m₂ + B_Y) - log δ - log (r / 2) - e * w * log ε := by
      unfold K_raw
      have : 1 + w ≠ 0 := by positivity
      have : e ≠ 0 := he.ne'
      field_simp
      ring
    linarith only [hkey, hrew]
  exact (log_le_iff_le_exp hN).mp (by linarith [le_max_right (0 : ℝ) K_raw])

/-! ## Certified integer arithmetic helpers and stratified bounds -/

theorem exp_neg_lt_of_plus {n d x : ℕ} (h : Cert.plus d n x) (hn : 0 < n) (hd : 0 < d) :
    exp (-Cert.val x) < (n : ℝ) / d := by
  have hp := Cert.plus_sound h hn
  rw [exp_neg]
  have hpos_nd : (0 : ℝ) < (n : ℝ) / d := div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
  have hinv : ((n : ℝ) / d)⁻¹ < exp (Cert.val x) := by simpa [inv_div] using hp
  exact (inv_lt_comm₀ hpos_nd (exp_pos _)).mp hinv

theorem split_of_cert {w b b₁ b₂ l₁ l₂ l_sum hn1 hn2 hd : ℕ}
    (hw : 0 < w) (hn1_pos : 0 < hn1) (hn2_pos : 0 < hn2) (hd_pos : 0 < hd)
    (hp1 : Cert.plus hd hn1 l₁) (hp2 : Cert.plus hd hn2 l₂)
    (hm : Cert.minus (hn1 + hn2) hd l_sum)
    (hb1 : w * l₁ ≤ b₁ * Cert.scale) (hb2 : w * l₂ ≤ b₂ * Cert.scale)
    (hb : b * Cert.scale ≤ w * l_sum) :
    exp (-Cert.val b₁ / Cert.val w) + exp (-Cert.val b₂ / Cert.val w) ≤
      exp (-Cert.val b / Cert.val w) := by
  have hw_pos : 0 < Cert.val w := Cert.val_pos hw
  have hs_pos := Cert.scale_pos
  have e1 : -Cert.val b₁ / Cert.val w ≤ -Cert.val l₁ := by
    rw [div_le_iff₀ hw_pos]
    have h1 : (w : ℝ) * l₁ ≤ (b₁ : ℝ) * Cert.scale := by exact_mod_cast hb1
    unfold Cert.val
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (Cert.scale : ℝ) ^ 2 by positivity)
    field_simp
    linarith
  have e2 : -Cert.val b₂ / Cert.val w ≤ -Cert.val l₂ := by
    rw [div_le_iff₀ hw_pos]
    have h1 : (w : ℝ) * l₂ ≤ (b₂ : ℝ) * Cert.scale := by exact_mod_cast hb2
    unfold Cert.val
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (Cert.scale : ℝ) ^ 2 by positivity)
    field_simp
    linarith
  have e3 : -Cert.val l_sum ≤ -Cert.val b / Cert.val w := by
    rw [le_div_iff₀ hw_pos]
    have h1 : (b : ℝ) * Cert.scale ≤ (w : ℝ) * l_sum := by exact_mod_cast hb
    unfold Cert.val
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (Cert.scale : ℝ) ^ 2 by positivity)
    field_simp
    linarith
  have p1 := (exp_le_exp.mpr e1).trans (exp_neg_lt_of_plus hp1 hn1_pos hd_pos).le
  have p2 := (exp_le_exp.mpr e2).trans (exp_neg_lt_of_plus hp2 hn2_pos hd_pos).le
  have pm := (Cert.minus_sound hm hd_pos).le.trans (exp_le_exp.mpr e3)
  push_cast at pm
  linarith [add_div (hn1 : ℝ) (hn2 : ℝ) (hd : ℝ)]

private lemma proj_coeff_le {x w u : ℕ} (h : x * Cert.scale ≤ (Cert.scale + w) * u) :
    Cert.val x / (1 + Cert.val w) ≤ Cert.val u := by
  have hs := Cert.scale_pos
  have hw1 : 0 < 1 + Cert.val w := add_pos_of_pos_of_nonneg one_pos (Cert.val_nn w)
  rw [div_le_iff₀ hw1]
  have hh : (x : ℝ) * Cert.scale ≤ (Cert.scale + w : ℝ) * u := by exact_mod_cast h
  unfold Cert.val
  field_simp
  linarith

def c0_r : ℕ := 156064774827
def c0_j : ℕ := 94933058596
def c0_m : ℕ := 90881871704

private lemma level0_aux {ι : Type} [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {S : Finset ι} {r j m : ℕ}
    (hpart : TriPartition G₀ G₁ G₂)
    (hr : Avoid G₀ S r) (hj : Avoid G₁ S j) (hm : Avoid G₂ S m) :
    (S.card : ℝ) + 1 / 2 ≤ exp (Cert.val c0_r * r + Cert.val c0_j * j + Cert.val c0_m * m) := by
  have hc_r : exp (-Cert.val c0_r) ≤ 21 / 100 := by
    simpa using (exp_neg_lt_of_plus (n := 21) (d := 100) (x := c0_r)
      (by decide +kernel) (by decide) (by decide)).le
  have hc_j : exp (-Cert.val c0_j) ≤ 387 / 1000 := by
    simpa using (exp_neg_lt_of_plus (n := 387) (d := 1000) (x := c0_j)
      (by decide +kernel) (by decide) (by decide)).le
  have hc_m : exp (-Cert.val c0_m) ≤ 403 / 1000 := by
    simpa using (exp_neg_lt_of_plus (n := 403) (d := 1000) (x := c0_m)
      (by decide +kernel) (by decide) (by decide)).le
  generalize hN : r + j + m = N
  induction N using Nat.strong_induction_on generalizing r j m S with
  | h N ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · have h1 : (1 : ℝ) ≤ exp (Cert.val c0_r * r + Cert.val c0_j * j + Cert.val c0_m * m) :=
        Real.one_le_exp_iff.mpr (by
          have := Cert.val_nn c0_r; have := Cert.val_nn c0_j; have := Cert.val_nn c0_m
          positivity)
      simp only [card_empty, Nat.cast_zero, zero_add]
      linarith
    obtain ⟨v, hv⟩ := hSne
    rcases r with _ | r
    · exact (Nat.not_lt_zero _ hr.pos).elim
    rcases j with _ | j
    · exact (Nat.not_lt_zero _ hj.pos).elim
    rcases m with _ | m
    · exact (Nat.not_lt_zero _ hm.pos).elim
    have b0 := ih (r + (j + 1) + (m + 1)) (by omega)
      (hr.step hv) (hj.mono nb_sub) (hm.mono nb_sub) rfl
    have b1 := ih ((r + 1) + j + (m + 1)) (by omega)
      (hr.mono nb_sub) (hj.step hv) (hm.mono nb_sub) rfl
    have b2 := ih ((r + 1) + (j + 1) + m) (by omega)
      (hr.mono nb_sub) (hj.mono nb_sub) (hm.step hv) rfl
    let E := exp (Cert.val c0_r * ↑(r + 1) + Cert.val c0_j * ↑(j + 1) + Cert.val c0_m * ↑(m + 1))
    have hE : 0 < E := exp_pos _
    have e0 : exp (Cert.val c0_r * r + Cert.val c0_j * ↑(j + 1) + Cert.val c0_m * ↑(m + 1)) =
        exp (-Cert.val c0_r) * E := by
      unfold E; rw [← exp_add]; congr 1; push_cast; ring
    have e1 : exp (Cert.val c0_r * ↑(r + 1) + Cert.val c0_j * j + Cert.val c0_m * ↑(m + 1)) =
        exp (-Cert.val c0_j) * E := by
      unfold E; rw [← exp_add]; congr 1; push_cast; ring
    have e2 : exp (Cert.val c0_r * ↑(r + 1) + Cert.val c0_j * ↑(j + 1) + Cert.val c0_m * m) =
        exp (-Cert.val c0_m) * E := by
      unfold E; rw [← exp_add]; congr 1; push_cast; ring
    rw [e0] at b0; rw [e1] at b1; rw [e2] at b2
    have hdeg := degree_triple_sum hpart hv
    linarith [mul_le_mul_of_nonneg_right hc_r hE.le,
              mul_le_mul_of_nonneg_right hc_j hE.le,
              mul_le_mul_of_nonneg_right hc_m hE.le]

/-- **Level 0 (Weighted Erdős–Szekeres)**:
every subset `S` avoiding `(G₀: r, G₁: j, G₂: m)` has cardinality at most
`exp (val c0_r * r + val c0_j * j + val c0_m * m)`. -/
theorem level0_bound {ι : Type} [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {S : Finset ι} {r j m : ℕ}
    (hpart : TriPartition G₀ G₁ G₂)
    (hr : Avoid G₀ S r) (hj : Avoid G₁ S j) (hm : Avoid G₂ S m) :
    (S.card : ℝ) ≤ exp (Cert.val c0_r * r + Cert.val c0_j * j + Cert.val c0_m * m) :=
  (by linarith : (S.card : ℝ) ≤ S.card + 1 / 2).trans (level0_aux hpart hr hj hm)

def p1_int : ℕ := 59000000000
def b1_j_int : ℕ := 450560747954
def b1_m_int : ℕ := 440842080811
def B1_int : ℕ := 46036806734
def A1_j_int : ℕ := 160912627301
def A1_m_int : ℕ := 156850723456

def term1 : Cert.Term where
  w := 239000000000
  a := 156064774827
  b := 279989841789
  y := 27340000000
  z := 70880000000
  lp := 52763274209
  ly := 129681935470
  lc := 31937915920
  lg := 40049004110
  ld := 123374496265

/-- **Level 1 (`p = 0.59`)**:
uniform three-color bound `|S| ≤ exp (val B1_int * r + val A1_j_int * j + val A1_m_int * m + C₁)`. -/
theorem level1_bound :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {G₀ G₁ G₂ : SimpleGraph ι} {S : Finset ι} {r j m : ℕ},
        TriPartition G₀ G₁ G₂ →
        Avoid G₀ S r → Avoid G₁ S j → Avoid G₂ S m →
        (S.card : ℝ) ≤
          exp (Cert.val B1_int * r + Cert.val A1_j_int * j + Cert.val A1_m_int * m + C₁) := by
  obtain ⟨hp1_pos, _, _, hw1_pos, hfe1⟩ :=
    Cert.Term.sound (t := term1) (p := p1_int) (Q := 0) (by decide +kernel)
  have hz0 : Cert.val 0 = 0 := by simp [Cert.val]
  rw [hz0] at hfe1
  have hsp1 : exp (-Cert.val b1_j_int / Cert.val term1.w) +
      exp (-Cert.val b1_m_int / Cert.val term1.w) ≤
      exp (-Cert.val term1.b / Cert.val term1.w) :=
    split_of_cert (l₁ := 188519141403) (l₂ := 184452753477) (l_sum := 117150561418)
      (hn1 := 1518) (hn2 := 1581) (hd := 10000)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  obtain ⟨K₁, hK1_nn, hdeg1⟩ :=
    three_color_degree_bound (ε := 1) hp1_pos hw1_pos hfe1
      (Cert.val_nn b1_j_int) (Cert.val_nn b1_m_int) hsp1 one_pos
  have hg1 : exp (-Cert.val A1_j_int) ≤ 20010 / 100000 := by
    simpa using (exp_neg_lt_of_plus (n := 20010) (d := 100000) (x := A1_j_int)
      (by decide +kernel) (by decide) (by decide)).le
  have hg2 : exp (-Cert.val A1_m_int) ≤ 20840 / 100000 := by
    simpa using (exp_neg_lt_of_plus (n := 20840) (d := 100000) (x := A1_m_int)
      (by decide +kernel) (by decide) (by decide)).le
  let C₁ := max (log 2000) (K₁ + 1)
  have hC1_nn : 0 ≤ C₁ := le_trans (by positivity) (le_max_right (log 2000) (K₁ + 1))
  refine ⟨C₁, hC1_nn, ?_⟩
  intro ι _ _ G₀ G₁ G₂ S r j m hpart hr hj hm
  generalize hN : j + m = N
  induction N using Nat.strong_induction_on generalizing j m S with
  | h N ih =>
    rcases j with _ | j
    · exact (Nat.not_lt_zero _ hj.pos).elim
    rcases m with _ | m
    · exact (Nat.not_lt_zero _ hm.pos).elim
    by_contra! hgt
    let E := exp (Cert.val B1_int * r + Cert.val A1_j_int * ↑(j + 1) +
        Cert.val A1_m_int * ↑(m + 1) + C₁)
    have hE_ge : 2000 ≤ E := by
      have hlog2000 : log 2000 ≤ C₁ := le_max_left ..
      have h1 : exp (log 2000) ≤ E := exp_le_exp.mpr (by
        have := Cert.val_nn B1_int; have := Cert.val_nn A1_j_int; have := Cert.val_nn A1_m_int
        have : 0 ≤ Cert.val B1_int * r + Cert.val A1_j_int * ↑(j + 1) +
          Cert.val A1_m_int * ↑(m + 1) := by positivity
        linarith)
      rwa [exp_log (by norm_num)] at h1
    have hS_ge : (2000 : ℝ) < S.card := hE_ge.trans_lt hgt
    have hdegS : Degrees G₀ S S (Cert.val p1_int) := by
      intro v hv
      have b1 : ((nb G₁ S v).card : ℝ) ≤ exp (-Cert.val A1_j_int) * E := by
        have hsub := ih (j + (m + 1)) (by omega) (hr.mono nb_sub) (hj.step hv) (hm.mono nb_sub) rfl
        refine hsub.trans_eq ?_
        unfold E; rw [← exp_add]; congr 1; push_cast; ring
      have b2 : ((nb G₂ S v).card : ℝ) ≤ exp (-Cert.val A1_m_int) * E := by
        have hsub := ih ((j + 1) + m) (by omega) (hr.mono nb_sub) (hj.mono nb_sub) (hm.step hv) rfl
        refine hsub.trans_eq ?_
        unfold E; rw [← exp_add]; congr 1; push_cast; ring
      have b1' : ((nb G₁ S v).card : ℝ) ≤ (20010 / 100000) * S.card :=
        b1.trans ((mul_le_mul_of_nonneg_right hg1 (exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hgt.le (by norm_num)))
      have b2' : ((nb G₂ S v).card : ℝ) ≤ (20840 / 100000) * S.card :=
        b2.trans ((mul_le_mul_of_nonneg_right hg2 (exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hgt.le (by norm_num)))
      have hsum := degree_triple_sum hpart hv
      have hp1_val : Cert.val p1_int = 59 / 100 := by norm_num [Cert.val, p1_int, Cert.scale]
      rw [hp1_val]
      linarith
    have hproj := hdeg1 (B_Y := Cert.val c0_j * ↑(j + 1) + Cert.val c0_m * ↑(m + 1))
      hpart Subset.rfl hr hj hm hj hm
      (fun Y' i hi0 hi1 hi2 ↦ by
        have h0 := level0_bound hpart hi0 hi1 hi2
        simpa only [term1, c0_r, add_assoc] using h0)
      (by simp) hdegS
    have c_r_le : Cert.val term1.a / (1 + Cert.val term1.w) ≤ Cert.val B1_int :=
      proj_coeff_le (by decide)
    have c_j_le : Cert.val (b1_j_int + c0_j) / (1 + Cert.val term1.w) ≤ Cert.val A1_j_int :=
      proj_coeff_le (by decide)
    have c_m_le : Cert.val (b1_m_int + c0_m) / (1 + Cert.val term1.w) ≤ Cert.val A1_m_int :=
      proj_coeff_le (by decide)
    rw [Cert.val_add] at c_j_le c_m_le
    have hexp_le :
        (Cert.val term1.a * r + Cert.val b1_j_int * ↑(j + 1) +
         Cert.val b1_m_int * ↑(m + 1) +
         (Cert.val c0_j * ↑(j + 1) + Cert.val c0_m * ↑(m + 1))) /
          (1 + Cert.val term1.w) + K₁ <
        Cert.val B1_int * r + Cert.val A1_j_int * ↑(j + 1) +
          Cert.val A1_m_int * ↑(m + 1) + C₁ := by
      have hK_lt : K₁ < C₁ := lt_of_lt_of_le (by linarith) (le_max_right ..)
      have hsplit_div :
          (Cert.val term1.a * r + Cert.val b1_j_int * ↑(j + 1) +
           Cert.val b1_m_int * ↑(m + 1) +
           (Cert.val c0_j * ↑(j + 1) + Cert.val c0_m * ↑(m + 1))) /
            (1 + Cert.val term1.w) =
          (Cert.val term1.a / (1 + Cert.val term1.w)) * r +
          ((Cert.val b1_j_int + Cert.val c0_j) / (1 + Cert.val term1.w)) * ↑(j + 1) +
          ((Cert.val b1_m_int + Cert.val c0_m) / (1 + Cert.val term1.w)) * ↑(m + 1) := by
        ring
      rw [hsplit_div]
      linarith [mul_le_mul_of_nonneg_right c_r_le (Nat.cast_nonneg (α := ℝ) r),
                mul_le_mul_of_nonneg_right c_j_le (Nat.cast_nonneg (α := ℝ) (j + 1)),
                mul_le_mul_of_nonneg_right c_m_le (Nat.cast_nonneg (α := ℝ) (m + 1))]
    exact (hproj.trans_lt (exp_lt_exp.mpr hexp_le)).not_gt hgt

def p2_int : ℕ := 41000000000
def b2_k_int : ℕ := 56672379581
def b2_free_int : ℕ := 112109161648
def B2_int : ℕ := 167911983195
def A2_int : ℕ := 171600000000

def term2 : Cert.Term where
  w := 57000000000
  a := 160912627301
  b := 38391817102
  y := 42720000000
  z := 37920000000
  lp := 89159811929
  ly := 85050299134
  lc := 55721866334
  lg := 43546268061
  ld := 47674631011

/-- **Level 2 (`p = 0.41`)**:
off-diagonal terminal bound `|S| ≤ exp (val A2_int * i + val B2_int * k + C₂)` for any subset
`S` avoiding `(G₀: i, G₁: k, G₂: k)`. -/
theorem level2_bound :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {G₀ G₁ G₂ : SimpleGraph ι} {S : Finset ι} {i k : ℕ},
        TriPartition G₀ G₁ G₂ →
        Avoid G₀ S i → Avoid G₁ S k → Avoid G₂ S k →
        (S.card : ℝ) ≤ exp (Cert.val A2_int * i + Cert.val B2_int * k + C₂) := by
  obtain ⟨C₁, hC1_nn, hlvl1⟩ := level1_bound
  obtain ⟨hp2_pos, _, _, hw2_pos, hfe2⟩ :=
    Cert.Term.sound (t := term2) (p := p2_int) (Q := 0) (by decide +kernel)
  have hz0 : Cert.val 0 = 0 := by simp [Cert.val]
  rw [hz0] at hfe2
  have hsp2 : exp (-Cert.val b2_k_int / Cert.val term2.w) +
      exp (-Cert.val b2_free_int / Cert.val term2.w) ≤
      exp (-Cert.val term2.b / Cert.val term2.w) :=
    split_of_cert (l₁ := 99425227335) (l₂ := 196682739732) (l_sum := 67354065092)
      (hn1 := 3700) (hn2 := 1399) (hd := 10000)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  obtain ⟨K₂, hK2_nn, hdeg2⟩ :=
    three_color_degree_bound (ε := 1 / 2) hp2_pos hw2_pos hfe2
      (Cert.val_nn b2_k_int) (Cert.val_nn b2_free_int) hsp2 (by norm_num)
  have hg2 : exp (-Cert.val A2_int) ≤ 1799 / 10000 := by
    simpa using (exp_neg_lt_of_plus (n := 1799) (d := 10000) (x := A2_int)
      (by decide +kernel) (by decide) (by decide)).le
  let C₂ := max (log 10000) (C₁ / (1 + Cert.val term2.w) + K₂ + 1)
  have hC2_nn : 0 ≤ C₂ := le_trans (by
    have := Cert.val_nn term2.w
    positivity) (le_max_right ..)
  refine ⟨C₂, hC2_nn, ?_⟩
  intro ι _ _ G₀ G₁ G₂ S i k hpart hi hk1 hk2
  induction i generalizing S with
  | zero => exact (Nat.not_lt_zero _ hi.pos).elim
  | succ i ih =>
    by_contra! hgt
    let E := exp (Cert.val A2_int * ↑(i + 1) + Cert.val B2_int * k + C₂)
    have hE_ge : 10000 ≤ E := by
      have h1 : exp (log 10000) ≤ E := exp_le_exp.mpr (by
        have : log 10000 ≤ C₂ := le_max_left ..
        have := Cert.val_nn A2_int; have := Cert.val_nn B2_int
        have : 0 ≤ Cert.val A2_int * ↑(i + 1) + Cert.val B2_int * k := by positivity
        linarith)
      rwa [exp_log (by norm_num)] at h1
    have hS_ge : (10000 : ℝ) < S.card := hE_ge.trans_lt hgt
    have hsum12 : ∀ v ∈ S,
        2 * Cert.val p2_int * S.card ≤ ((nb G₁ S v).card : ℝ) + (nb G₂ S v).card := by
      intro v hv
      have b0 : ((nb G₀ S v).card : ℝ) ≤ (1799 / 10000) * S.card := by
        rcases i with _ | i'
        · exact (Nat.not_lt_zero _ (hi.step hv).pos).elim
        · have hsub := ih (hi.step hv) (hk1.mono nb_sub) (hk2.mono nb_sub)
          have hsub' : ((nb G₀ S v).card : ℝ) ≤ exp (-Cert.val A2_int) * E := by
            refine hsub.trans_eq ?_
            unfold E; rw [← exp_add]; congr 1; push_cast; ring
          exact hsub'.trans ((mul_le_mul_of_nonneg_right hg2 (exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left hgt.le (by norm_num)))
      have hsum := degree_triple_sum hpart hv
      have hp2_val : Cert.val p2_int = 41 / 100 := by norm_num [Cert.val, p2_int, Cert.scale]
      rw [hp2_val]
      linarith
    let X₁ := S.filter fun v ↦ Cert.val p2_int * S.card ≤ ((nb G₁ S v).card : ℝ)
    have hX1_sub : X₁ ⊆ S := filter_subset _ _
    have c_k_le : Cert.val (term2.a + b2_k_int + B1_int) / (1 + Cert.val term2.w) ≤ Cert.val B2_int :=
      proj_coeff_le (by decide)
    have c_i_le : Cert.val (b2_free_int + A1_m_int) / (1 + Cert.val term2.w) ≤ Cert.val A2_int :=
      proj_coeff_le (by decide)
    rw [Cert.val_add, Cert.val_add] at c_k_le
    rw [Cert.val_add] at c_i_le
    have hexp_lt :
        (Cert.val term2.a * k + Cert.val b2_k_int * k +
         Cert.val b2_free_int * ↑(i + 1) +
         (Cert.val B1_int * k + Cert.val A1_m_int * ↑(i + 1) + C₁)) /
          (1 + Cert.val term2.w) + K₂ <
        Cert.val A2_int * ↑(i + 1) + Cert.val B2_int * k + C₂ := by
      have hC_lt : C₁ / (1 + Cert.val term2.w) + K₂ < C₂ :=
        lt_of_lt_of_le (by linarith) (le_max_right ..)
      have hsplit_div :
          (Cert.val term2.a * k + Cert.val b2_k_int * k +
           Cert.val b2_free_int * ↑(i + 1) +
           (Cert.val B1_int * k + Cert.val A1_m_int * ↑(i + 1) + C₁)) /
            (1 + Cert.val term2.w) =
          ((Cert.val term2.a + Cert.val b2_k_int + Cert.val B1_int) / (1 + Cert.val term2.w)) * k +
          ((Cert.val b2_free_int + Cert.val A1_m_int) / (1 + Cert.val term2.w)) * ↑(i + 1) +
          C₁ / (1 + Cert.val term2.w) := by
        ring
      rw [hsplit_div]
      linarith [mul_le_mul_of_nonneg_right c_k_le (Nat.cast_nonneg (α := ℝ) k),
                mul_le_mul_of_nonneg_right c_i_le (Nat.cast_nonneg (α := ℝ) (i + 1))]
    rcases le_total ((1 / 2 : ℝ) * S.card) X₁.card with hhalf | hhalf
    · have hproj := hdeg2 (G₀ := G₁) (G₁ := G₂) (G₂ := G₀) (X := X₁) (S := S)
        (B_Y := Cert.val B1_int * k + Cert.val A1_m_int * ↑(i + 1) + C₁)
        hpart.rot1 hX1_sub hk1 hk2 hi (hk2.mono hX1_sub) (hi.mono hX1_sub)
        (fun Y' j hj1 hj2 hj0 ↦ by
          refine (hlvl1 hpart.rot1.swap01 hj2 hj1 hj0).trans_eq ?_
          unfold term2 A1_j_int; congr 1; ring)
        hhalf (fun v hv ↦ (mem_filter.mp hv).2)
      exact (hproj.trans_lt (exp_lt_exp.mpr hexp_lt)).not_gt hgt
    · let X₂ := S \ X₁
      have hX2_sub : X₂ ⊆ S := sdiff_subset
      have hX2_card : (1 / 2 : ℝ) * S.card ≤ X₂.card := by
        rw [card_sdiff_of_subset hX1_sub, Nat.cast_sub (card_le_card hX1_sub)]
        linarith
      have hX2_deg : Degrees G₂ X₂ S (Cert.val p2_int) := by
        intro v hv
        obtain ⟨hvS, hnot1⟩ := mem_sdiff.mp hv
        have hlt1 : ((nb G₁ S v).card : ℝ) < Cert.val p2_int * S.card :=
          lt_of_not_ge fun hge ↦ hnot1 (mem_filter.mpr ⟨hvS, hge⟩)
        linarith [hsum12 v hvS]
      have hproj := hdeg2 (G₀ := G₂) (G₁ := G₁) (G₂ := G₀) (X := X₂) (S := S)
        (B_Y := Cert.val B1_int * k + Cert.val A1_m_int * ↑(i + 1) + C₁)
        hpart.rot1.swap01 hX2_sub hk2 hk1 hi (hk1.mono hX2_sub) (hi.mono hX2_sub)
        (fun Y' j hj2 hj1 hj0 ↦ by
          refine (hlvl1 hpart.rot1 hj1 hj2 hj0).trans_eq ?_
          unfold term2 A1_j_int; congr 1; ring)
        hX2_card hX2_deg
      exact (hproj.trans_lt (exp_lt_exp.mpr hexp_lt)).not_gt hgt

def pA_int : ℕ := 35300000000
def bA_each_int : ℕ := 38537798184
def UA_int : ℕ := 315758570075

def termA : Cert.Term where
  w := 32000000000
  a := 171813732936
  b := 16357088405
  y := 49900000000
  z := 26040000000
  lp := 104128722205
  ly := 69514918324
  lc := 69114917790
  lg := 39020056472
  ld := 30164577946

/-- **Case A (`p_hi = 0.353`)**:
if a subset `X ⊆ S` of size `|X| ≥ |S| / 6` sends color-`G₀` degree at least `0.353 * |S|`
into an avoiding `(k, k, k)` host `S`, then `|S| ≤ exp (val UA_int * k + C_A)`
with `val UA_int = 3.15758570075 < log (118 / 5)`. -/
theorem caseA_bound :
    ∃ C_A : ℝ, 0 ≤ C_A ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {G₀ G₁ G₂ : SimpleGraph ι} {X S : Finset ι} {k : ℕ},
        TriPartition G₀ G₁ G₂ →
        X ⊆ S →
        Avoid G₀ S k → Avoid G₁ S k → Avoid G₂ S k →
        (1 / 6 : ℝ) * S.card ≤ X.card →
        Degrees G₀ X S (Cert.val pA_int) →
        (S.card : ℝ) ≤ exp (Cert.val UA_int * k + C_A) := by
  obtain ⟨C₂, hC2_nn, hlvl2⟩ := level2_bound
  obtain ⟨hpA_pos, _, _, hwA_pos, hfeA⟩ :=
    Cert.Term.sound (t := termA) (p := pA_int) (Q := 0) (by decide +kernel)
  have hz0 : Cert.val 0 = 0 := by simp [Cert.val]
  rw [hz0] at hfeA
  have hspA : exp (-Cert.val bA_each_int / Cert.val termA.w) +
      exp (-Cert.val bA_each_int / Cert.val termA.w) ≤
      exp (-Cert.val termA.b / Cert.val termA.w) :=
    split_of_cert (l₁ := 120430619323) (l₂ := 120430619323) (l_sum := 51115901266)
      (hn1 := 2999) (hn2 := 2999) (hd := 10000)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  obtain ⟨K_A, hKA_nn, hdegA⟩ :=
    three_color_degree_bound (ε := 1 / 6) hpA_pos hwA_pos hfeA
      (Cert.val_nn bA_each_int) (Cert.val_nn bA_each_int) hspA (by norm_num)
  let C_A := C₂ / (1 + Cert.val termA.w) + K_A
  have hCA_nn : 0 ≤ C_A := by
    have := Cert.val_nn termA.w
    unfold C_A; positivity
  refine ⟨C_A, hCA_nn, ?_⟩
  intro ι _ _ G₀ G₁ G₂ X S k hpart hXS hk0 hk1 hk2 hx hdeg
  have ha_ge : Cert.val A2_int ≤ Cert.val termA.a := Cert.val_mono (by decide)
  have hproj := hdegA (B_Y := Cert.val B2_int * k + C₂)
    hpart hXS hk0 hk1 hk2 (hk1.mono hXS) (hk2.mono hXS)
    (fun Y' j hj0 hj1 hj2 ↦ by
      refine (hlvl2 hpart hj0 hj1 hj2).trans (exp_le_exp.mpr ?_)
      have hj_le := mul_le_mul_of_nonneg_right ha_ge (Nat.cast_nonneg (α := ℝ) j)
      linarith)
    hx hdeg
  have c_u_le : Cert.val (termA.a + bA_each_int + bA_each_int + B2_int) /
      (1 + Cert.val termA.w) ≤ Cert.val UA_int :=
    proj_coeff_le (by decide)
  rw [Cert.val_add, Cert.val_add, Cert.val_add] at c_u_le
  refine hproj.trans (exp_le_exp.mpr ?_)
  have hsplit_div :
      (Cert.val termA.a * k + Cert.val bA_each_int * k + Cert.val bA_each_int * k +
       (Cert.val B2_int * k + C₂)) / (1 + Cert.val termA.w) + K_A =
      ((Cert.val termA.a + Cert.val bA_each_int + Cert.val bA_each_int + Cert.val B2_int) /
        (1 + Cert.val termA.w)) * k + C_A := by
    unfold C_A; ring
  rw [hsplit_div]
  linarith [mul_le_mul_of_nonneg_right c_u_le (Nat.cast_nonneg (α := ℝ) k)]

end TruthMines.Results.ThreeColorDiagonalRamsey
