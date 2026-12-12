import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Exact Simplicial Minkowski Expansion and Weighted Torus Covering Entropy Barriers

This module establishes two unconditional combinatorial-geometric foundations underlying the
barriers for single-center multivariable Padé / binomial determinant methods on the `abc`
conjecture (Zhang, Nov 2026; Pasten, Dec 2026; and the number-field development in
`TruthMines.NumberFieldSubexponentialAbc`):

1. **Exact Discrete Simplex Cardinality & Simplicial Expansion (`card_simplexLe_eq_choose`,
   `card_add_simplex_mul_choose_ge`, `card_add_simplex_mul_pow_ge`)**:
   For the discrete `m`-simplex `Δ_B^{(m)} = {y : Fin m → ℕ | ∑ i, y i ≤ B}`, proves
   `#(Δ_B^{(m)}) = Nat.choose (B + m) m` and proves that **every** finite subset
   `F ⊆ Δ_B^{(m)}` (without convexity, downward-closure, or symmetry assumptions) expands under
   Minkowski addition with `Δ_L^{(m)}` at least as fast as the full simplex:
   `F.card * Nat.choose (B + L + m) m ≤ (multiIndexAdd F (simplexLe m L)).card * Nat.choose (B + m) m`,
   and consequently `F.card * (B + L + m) ^ m ≤ (multiIndexAdd F (simplexLe m L)).card * (B + m) ^ m`.

2. **Weighted `ℓ¹` Torus Fractional-Part Covering Entropy Barrier
   (`weighted_torus_l1_partition_card_ge`, `weighted_torus_l1_partition_log_card_ge`)**:
   For arbitrary positive generator weights `w : Fin r → ℝ` (`0 < w i`) and **any** (not
   necessarily measurable or convex) partition/bucketing `Φ : (Fin r → ℝ) → Fin B` of the
   half-open unit cube `[-1 / 2, 1 / 2)^r` whose fibers have `w`-weighted `ℓ¹`-diameter at most
   `D_diam`, proves the sharp cross-polytope volume lower bound
   `(∏ i, w i) * (r.factorial : ℝ) ≤ (2 * D_diam) ^ r * (B : ℝ)`.
   When `r` active generators carry weights `≥ w₀ > 0` at weighted `ℓ¹` diameter budget `D_diam > 0`,
   this yields `Real.log B ≥ r * Real.log ((r : ℝ) * w₀ / (2 * Real.exp 1 * D_diam))`. In
   particular, whenever a bucketing regime simultaneously has `r ≍ W / log W` active coordinates
   and per-coordinate resolution ratio `r * w₀ / D_diam ≥ (log W)^δ` (`δ > 0`, e.g. uniform weights
   `w₀ = 1` with total `ℓ¹` budget `D_diam = O(r / log W)` when each coordinate residual is capped
   at `O(1 / log W)`), this lower bound evaluates to `Ω(W * log (log W) / log W)` (whereas coarse
   diameters such as `w_i = 1, D_diam = r` allow `B = 1`).
-/

set_option autoImplicit false

namespace TruthMines.AbcSingleCenterPadeBarrier

open scoped Classical Finset BigOperators

/-! ## Section 1: Exact Cardinality of the Discrete `m`-Simplex -/

/-- Discrete `m`-simplex `Δ_B^{(m)} = {y : Fin m → ℕ | ∑ i, y i ≤ B}`. -/
def simplexLe (m B : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (B + 1)).filter fun y => ∑ i, y i ≤ B

lemma mem_simplexLe {m B : ℕ} {y : Fin m → ℕ} :
    y ∈ simplexLe m B ↔ ∑ i, y i ≤ B := by
  simp only [simplexLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hi : y i ≤ ∑ j, y j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma zero_mem_simplexLe (m B : ℕ) : (0 : Fin m → ℕ) ∈ simplexLe m B := by
  rw [mem_simplexLe]
  simp

lemma simplexLe_mono {m B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    simplexLe m B₁ ⊆ simplexLe m B₂ := by
  intro y hy
  rw [mem_simplexLe] at hy ⊢
  exact hy.trans h

/-- Hockey-stick binomial sum `∑ k ∈ range (B + 1), C(B - k + m, m) = C(B + m + 1, m + 1)`. -/
lemma sum_choose_sub_add_eq (m B : ℕ) :
    ∑ k ∈ Finset.range (B + 1), Nat.choose (B - k + m) m =
      Nat.choose (B + m + 1) (m + 1) := by
  induction B with
  | zero =>
    simp
  | succ B ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have htail :
        ∑ x ∈ Finset.range (B + 1), Nat.choose (B + 1 - (x + 1) + m) m =
          ∑ x ∈ Finset.range (B + 1), Nat.choose (B - x + m) m :=
      Finset.sum_congr rfl fun x _ => by congr 1; omega
    rw [htail, ih, show B + 1 + m = B + m + 1 by omega, add_comm, ← Nat.choose_succ_succ]

/-- Exact closed-form cardinality `#(Δ_B^{(m)}) = C(B + m, m)`. -/
theorem card_simplexLe_eq_choose (m B : ℕ) :
    (simplexLe m B).card = Nat.choose (B + m) m := by
  revert B
  induction m with
  | zero =>
    intro B
    have heq : simplexLe 0 B = Finset.univ := by
      ext y
      simp only [mem_simplexLe, Finset.mem_univ, iff_true]
      simp
    rw [heq]
    simp
  | succ m ih =>
    intro B
    let Fib := (Finset.range (B + 1)).sigma fun k => simplexLe m (B - k)
    have hbij : (simplexLe (m + 1) B).card = Fib.card := by
      symm
      refine Finset.card_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hk, hz⟩
        rw [Finset.mem_range] at hk
        rw [mem_simplexLe] at hz ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · rintro ⟨k₁, z₁⟩ _ ⟨k₂, z₂⟩ _ heq
        have h0 : k₁ = k₂ := by
          have := congr_fun heq 0
          simpa using this
        subst h0
        congr 1
        ext i
        have := congr_fun heq i.succ
        simpa using this
      · intro y hy
        rw [mem_simplexLe, Fin.sum_univ_succ] at hy
        refine ⟨⟨y 0, Fin.tail y⟩, ?_, Fin.cons_self_tail y⟩
        rw [Finset.mem_sigma, Finset.mem_range, mem_simplexLe]
        dsimp only [Fin.tail]
        exact ⟨by omega, by omega⟩
    rw [hbij, Finset.card_sigma]
    have hsum :
        ∑ k ∈ Finset.range (B + 1), (simplexLe m (B - k)).card =
          ∑ k ∈ Finset.range (B + 1), Nat.choose (B - k + m) m :=
      Finset.sum_congr rfl fun k _ => ih (B - k)
    rw [hsum, sum_choose_sub_add_eq, Nat.add_assoc]

/-! ## Section 2: Minkowski Sumsets and Exact Simplicial Expansion Theorem -/

/-- Minkowski sumset `F + G = {x + y | x ∈ F, y ∈ G}` of finite multi-index sets in `ℕ^m`. -/
def multiIndexAdd {m : ℕ} (F G : Finset (Fin m → ℕ)) : Finset (Fin m → ℕ) :=
  (F ×ˢ G).image fun p => p.1 + p.2

lemma mem_multiIndexAdd {m : ℕ} {F G : Finset (Fin m → ℕ)} {z : Fin m → ℕ} :
    z ∈ multiIndexAdd F G ↔ ∃ x ∈ F, ∃ y ∈ G, x + y = z := by
  simp only [multiIndexAdd, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, hxy⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, y, ⟨hx, hy⟩, hxy⟩

lemma subset_multiIndexAdd_of_zero_mem {m : ℕ} {F G : Finset (Fin m → ℕ)}
    (h0 : (0 : Fin m → ℕ) ∈ G) :
    F ⊆ multiIndexAdd F G := by
  intro x hx
  rw [mem_multiIndexAdd]
  exact ⟨x, hx, 0, h0, add_zero x⟩

lemma multiIndexAdd_assoc {m : ℕ} (F G H : Finset (Fin m → ℕ)) :
    multiIndexAdd (multiIndexAdd F G) H = multiIndexAdd F (multiIndexAdd G H) := by
  ext z
  simp only [mem_multiIndexAdd]
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
    exact ⟨x, hx, y + w, ⟨y, hy, w, hw, rfl⟩, (add_assoc x y w).symm⟩
  · rintro ⟨x, hx, v, ⟨y, hy, w, hw, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, w, hw, add_assoc x y w⟩

lemma multiIndexAdd_subset_simplexLe {m B L : ℕ} {F G : Finset (Fin m → ℕ)}
    (hF : F ⊆ simplexLe m B) (hG : G ⊆ simplexLe m L) :
    multiIndexAdd F G ⊆ simplexLe m (B + L) := by
  intro z hz
  rcases mem_multiIndexAdd.mp hz with ⟨x, hx, y, hy, rfl⟩
  have hxB := mem_simplexLe.mp (hF hx)
  have hyL := mem_simplexLe.mp (hG hy)
  rw [mem_simplexLe]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

/-- Decomposing the `(L + 1)`-simplex as the Minkowski sum `Δ_L^{(m)} + Δ_1^{(m)}`. -/
lemma multiIndexAdd_simplexLe_one (m L : ℕ) :
    multiIndexAdd (simplexLe m L) (simplexLe m 1) = simplexLe m (L + 1) := by
  apply Finset.Subset.antisymm
  · exact multiIndexAdd_subset_simplexLe Finset.Subset.rfl Finset.Subset.rfl
  · intro z hz
    rw [mem_simplexLe] at hz
    rw [mem_multiIndexAdd]
    by_cases hle : ∑ i, z i ≤ L
    · exact ⟨z, mem_simplexLe.mpr hle, 0, zero_mem_simplexLe m 1, add_zero z⟩
    · have heq : ∑ i, z i = L + 1 := by omega
      have hpos : 0 < ∑ i, z i := by omega
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hi₀_pos : 0 < z i₀ := Nat.pos_of_ne_zero hi₀
      let x : Fin m → ℕ := Function.update z i₀ (z i₀ - 1)
      let y : Fin m → ℕ := Pi.single i₀ 1
      have hxy : x + y = z := by
        ext j
        by_cases hj : j = i₀
        · subst hj
          simp only [x, y, Pi.add_apply, Function.update_self, Pi.single_eq_same]
          omega
        · simp [x, y, hj]
      have hy1 : y ∈ simplexLe m 1 := by
        rw [mem_simplexLe]
        simp [y]
      have hxL : x ∈ simplexLe m L := by
        rw [mem_simplexLe]
        have hsum_eq : ∑ i, x i + ∑ i, y i = ∑ i, z i := by
          rw [← Finset.sum_add_distrib, ← Pi.add_def, hxy]
        have hsum_y : ∑ i, y i = 1 := by simp [y]
        omega
      exact ⟨x, hxL, y, hy1, hxy⟩

/-- Coordinate-`0` slice `{Fin.tail y | y ∈ S ∧ y 0 = k}` of a multi-index set `S ⊆ ℕ^{m+1}`. -/
private def slice0 {m : ℕ} (S : Finset (Fin (m + 1) → ℕ)) (k : ℕ) : Finset (Fin m → ℕ) :=
  (S.filter fun y => y 0 = k).image Fin.tail

private lemma mem_slice0 {m : ℕ} {S : Finset (Fin (m + 1) → ℕ)} {k : ℕ} {u : Fin m → ℕ} :
    u ∈ slice0 S k ↔ Fin.cons k u ∈ S := by
  simp only [slice0, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨hyS, hy0⟩, rfl⟩
    have hcons : Fin.cons k (Fin.tail y) = y := by
      rw [← hy0]
      exact Fin.cons_self_tail y
    rwa [hcons]
  · intro hcons
    refine ⟨Fin.cons k u, ⟨hcons, by simp⟩, ?_⟩
    ext i
    simp [Fin.tail]

private lemma card_eq_sum_card_slice0 {m : ℕ} (S : Finset (Fin (m + 1) → ℕ)) (M : ℕ)
    (hM : ∀ y ∈ S, y 0 ≤ M) :
    S.card = ∑ k ∈ Finset.range (M + 1), (slice0 S k).card := by
  have hmaps : ∀ y ∈ S, y 0 ∈ Finset.range (M + 1) := fun y hy =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hM y hy))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [slice0]
  symm
  refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ htail => ?_
  rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
  rw [← Fin.cons_self_tail y₁, ← Fin.cons_self_tail y₂, hy₁.2, hy₂.2, htail]

/-- **One-Step Simplicial Expansion Inequality**:
Every finite subset `F ⊆ Δ_B^{(m)}` satisfies `(B + m + 1) * #F ≤ (B + 1) * #(F + Δ_1^{(m)})`. -/
theorem card_multiIndexAdd_one_ge {m B : ℕ} {F : Finset (Fin m → ℕ)}
    (hF : F ⊆ simplexLe m B) :
    (B + m + 1) * F.card ≤ (B + 1) * (multiIndexAdd F (simplexLe m 1)).card := by
  revert F
  revert B
  induction m with
  | zero =>
    intro B F _
    by_cases hne : F.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hcard_F : F.card ≤ 1 := by
        have h1 : F.card ≤ (Finset.univ : Finset (Fin 0 → ℕ)).card := Finset.card_le_univ F
        simpa using h1
      have hmem_G : x₀ ∈ multiIndexAdd F (simplexLe 0 1) :=
        subset_multiIndexAdd_of_zero_mem (zero_mem_simplexLe 0 1) hx₀
      have hcard_G : 1 ≤ (multiIndexAdd F (simplexLe 0 1)).card :=
        Finset.card_pos.mpr ⟨x₀, hmem_G⟩
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  | succ m ih =>
    intro B F hF
    let G := multiIndexAdd F (simplexLe (m + 1) 1)
    have hG_sub : G ⊆ simplexLe (m + 1) (B + 1) :=
      multiIndexAdd_subset_simplexLe hF Finset.Subset.rfl
    have hF_y0 : ∀ y ∈ F, y 0 ≤ B := by
      intro y hy
      have hsum := mem_simplexLe.mp (hF hy)
      rw [Fin.sum_univ_succ] at hsum
      omega
    have hG_z0 : ∀ z ∈ G, z 0 ≤ B + 1 := by
      intro z hz
      have hsum := mem_simplexLe.mp (hG_sub hz)
      rw [Fin.sum_univ_succ] at hsum
      omega
    have hslice_sub : ∀ k ≤ B, slice0 F k ⊆ simplexLe m (B - k) := by
      intro k _ u hu
      have hcons := mem_slice0.mp hu
      have hsum := mem_simplexLe.mp (hF hcons)
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum
      rw [mem_simplexLe]
      omega
    have hslice_stay :
        ∀ k ≤ B, multiIndexAdd (slice0 F k) (simplexLe m 1) ⊆ slice0 G k := by
      intro k _ w hw
      rcases mem_multiIndexAdd.mp hw with ⟨u, hu, v, hv, rfl⟩
      rw [mem_slice0] at hu ⊢
      rw [mem_multiIndexAdd]
      refine ⟨Fin.cons k u, hu, Fin.cons 0 v, ?_, ?_⟩
      · rw [mem_simplexLe, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
        exact mem_simplexLe.mp hv
      · ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp
    have hslice_up : ∀ k ≤ B, slice0 F k ⊆ slice0 G (k + 1) := by
      intro k _ u hu
      rw [mem_slice0] at hu ⊢
      rw [mem_multiIndexAdd]
      refine ⟨Fin.cons k u, hu, Fin.cons 1 0, ?_, ?_⟩
      · rw [mem_simplexLe, Fin.sum_univ_succ]
        simp
      · ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp
    have hG_sum :
        (B + 1) * G.card =
          (∑ j ∈ Finset.range (B + 2), (B + 1 - j) * (slice0 G j).card) +
            ∑ j ∈ Finset.range (B + 2), j * (slice0 G j).card := by
      rw [card_eq_sum_card_slice0 G (B + 1) hG_z0, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ B + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hsplit : (B + 1 - j) + j = B + 1 := Nat.sub_add_cancel hj_le
      nlinarith
    have hpart1 :
        ∑ k ∈ Finset.range (B + 1), (B - k + m + 1) * (slice0 F k).card ≤
          ∑ j ∈ Finset.range (B + 2), (B + 1 - j) * (slice0 G j).card := by
      rw [Finset.sum_range_succ _ (B + 1)]
      simp only [Nat.sub_self, zero_mul, add_zero]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hsub_eq : B + 1 - k = (B - k) + 1 := by omega
      rw [hsub_eq]
      have hcard_le :
          (multiIndexAdd (slice0 F k) (simplexLe m 1)).card ≤ (slice0 G k).card :=
        Finset.card_le_card (hslice_stay k hk_le)
      have hih := ih (hslice_sub k hk_le)
      exact hih.trans (Nat.mul_le_mul_left _ hcard_le)
    have hpart2 :
        ∑ k ∈ Finset.range (B + 1), (k + 1) * (slice0 F k).card ≤
          ∑ j ∈ Finset.range (B + 2), j * (slice0 G j).card := by
      rw [show B + 2 = (B + 1) + 1 by omega,
        Finset.sum_range_succ' (fun j => j * (slice0 G j).card) (B + 1), zero_mul, add_zero]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact Nat.mul_le_mul_left (k + 1) (Finset.card_le_card (hslice_up k hk_le))
    have hF_sum :
        (B + (m + 1) + 1) * F.card =
          (∑ k ∈ Finset.range (B + 1), (B - k + m + 1) * (slice0 F k).card) +
            ∑ k ∈ Finset.range (B + 1), (k + 1) * (slice0 F k).card := by
      rw [card_eq_sum_card_slice0 F B hF_y0, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hcoef : (B - k + m + 1) + (k + 1) = B + (m + 1) + 1 := by omega
      nlinarith
    rw [hF_sum, hG_sum]
    exact Nat.add_le_add hpart1 hpart2

/-- Binomial absorption `(k + 1) * C(k + 1 + m, m) = (k + m + 1) * C(k + m, m)`. -/
lemma succ_mul_choose_add_eq (k m : ℕ) :
    (k + 1) * Nat.choose (k + 1 + m) m = (k + m + 1) * Nat.choose (k + m) m := by
  have h1 : Nat.choose (k + 1 + m) m = Nat.choose (k + m + 1) (k + 1) := by
    rw [show k + 1 + m = m + (k + 1) by omega, Nat.choose_symm_add]
    congr 1
    omega
  have h2 : Nat.choose (k + m) m = Nat.choose (k + m) k := by
    rw [add_comm k m, Nat.choose_symm_add, add_comm m k]
  rw [h1, h2, Nat.add_one_mul_choose_eq, mul_comm]

/-- **Exact Simplicial Expansion Theorem**:
For every dimension `m : ℕ`, degree cap `B : ℕ`, dilation radius `L : ℕ`, and arbitrary finite
subset `F ⊆ Δ_B^{(m)}`,
`#F * C(B + L + m, m) ≤ #(F + Δ_L^{(m)}) * C(B + m, m)`. -/
theorem card_add_simplex_mul_choose_ge {m B L : ℕ} {F : Finset (Fin m → ℕ)}
    (hF : F ⊆ simplexLe m B) :
    F.card * Nat.choose (B + L + m) m ≤
      (multiIndexAdd F (simplexLe m L)).card * Nat.choose (B + m) m := by
  induction L with
  | zero =>
    simp only [Nat.add_zero]
    exact Nat.mul_le_mul_right _
      (Finset.card_le_card (subset_multiIndexAdd_of_zero_mem (zero_mem_simplexLe m 0)))
  | succ L ih =>
    let FL := multiIndexAdd F (simplexLe m L)
    have hFL_sub : FL ⊆ simplexLe m (B + L) :=
      multiIndexAdd_subset_simplexLe hF Finset.Subset.rfl
    have hstep := card_multiIndexAdd_one_ge hFL_sub
    have hassoc :
        multiIndexAdd FL (simplexLe m 1) = multiIndexAdd F (simplexLe m (L + 1)) := by
      dsimp only [FL]
      rw [multiIndexAdd_assoc, multiIndexAdd_simplexLe_one]
    rw [hassoc] at hstep
    have habs := succ_mul_choose_add_eq (B + L) m
    rw [show B + (L + 1) + m = (B + L) + 1 + m by omega]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (B + L))
    calc
      (B + L + 1) * (F.card * Nat.choose (B + L + 1 + m) m)
        = F.card * ((B + L + 1) * Nat.choose (B + L + 1 + m) m) := by ring
      _ = F.card * ((B + L + m + 1) * Nat.choose (B + L + m) m) := by rw [habs]
      _ = (B + L + m + 1) * (F.card * Nat.choose (B + L + m) m) := by ring
      _ ≤ (B + L + m + 1) * (FL.card * Nat.choose (B + m) m) :=
          Nat.mul_le_mul_left _ ih
      _ = ((B + L + m + 1) * FL.card) * Nat.choose (B + m) m := by ring
      _ ≤ ((B + L + 1) * (multiIndexAdd F (simplexLe m (L + 1))).card) * Nat.choose (B + m) m :=
          Nat.mul_le_mul_right _ hstep
      _ = (B + L + 1) * ((multiIndexAdd F (simplexLe m (L + 1))).card * Nat.choose (B + m) m) := by
          ring

/-- Universal binomial-to-power ratio bound `C(B + m, m) * (M + L) ^ m ≤ C(B + L + m, m) * M ^ m`
whenever `B + m ≤ M`. -/
lemma choose_mul_pow_le {m B L M : ℕ} (hM : B + m ≤ M) :
    Nat.choose (B + m) m * (M + L) ^ m ≤ Nat.choose (B + L + m) m * M ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hM_prev : B + m ≤ M := by omega
    have hih := ih hM_prev
    have h1 : (m + 1) * Nat.choose (B + (m + 1)) (m + 1) =
        (B + m + 1) * Nat.choose (B + m) m := by
      rw [show B + (m + 1) = (B + m) + 1 by omega, mul_comm (m + 1), ← Nat.add_one_mul_choose_eq]
    have h2 : (m + 1) * Nat.choose (B + L + (m + 1)) (m + 1) =
        (B + L + m + 1) * Nat.choose (B + L + m) m := by
      rw [show B + L + (m + 1) = (B + L + m) + 1 by omega, mul_comm (m + 1),
        ← Nat.add_one_mul_choose_eq]
    have hlin : (B + m + 1) * (M + L) ≤ (B + L + m + 1) * M := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
    calc
      (m + 1) * (Nat.choose (B + (m + 1)) (m + 1) * (M + L) ^ (m + 1))
        = ((m + 1) * Nat.choose (B + (m + 1)) (m + 1)) * (M + L) ^ m * (M + L) := by
          rw [pow_succ]; ring
      _ = (B + m + 1) * (Nat.choose (B + m) m * (M + L) ^ m) * (M + L) := by
          rw [h1]; ring
      _ ≤ (B + m + 1) * (Nat.choose (B + L + m) m * M ^ m) * (M + L) := by
          exact Nat.mul_le_mul_right (M + L) (Nat.mul_le_mul_left (B + m + 1) hih)
      _ = ((B + m + 1) * (M + L)) * (Nat.choose (B + L + m) m * M ^ m) := by ring
      _ ≤ ((B + L + m + 1) * M) * (Nat.choose (B + L + m) m * M ^ m) :=
          Nat.mul_le_mul_right _ hlin
      _ = ((B + L + m + 1) * Nat.choose (B + L + m) m) * M ^ (m + 1) := by
          rw [pow_succ]; ring
      _ = (m + 1) * (Nat.choose (B + L + (m + 1)) (m + 1) * M ^ (m + 1)) := by
          rw [← h2]; ring

/-- **Power-Ratio Simplicial Expansion Corollary**:
Every finite subset `F ⊆ Δ_B^{(m)}` satisfies
`#F * (B + L + m) ^ m ≤ #(F + Δ_L^{(m)}) * (B + m) ^ m`. -/
theorem card_add_simplex_mul_pow_ge {m B L : ℕ} {F : Finset (Fin m → ℕ)}
    (hF : F ⊆ simplexLe m B) :
    F.card * (B + L + m) ^ m ≤ (multiIndexAdd F (simplexLe m L)).card * (B + m) ^ m := by
  have h1 := card_add_simplex_mul_choose_ge (L := L) hF
  have h2 := choose_mul_pow_le (m := m) (B := B) (L := L) (M := B + m) le_rfl
  have hpos : 0 < Nat.choose (B + L + m) m :=
    Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    Nat.choose (B + L + m) m * (F.card * (B + L + m) ^ m)
      = (F.card * Nat.choose (B + L + m) m) * (B + L + m) ^ m := by ring
    _ ≤ ((multiIndexAdd F (simplexLe m L)).card * Nat.choose (B + m) m) * (B + L + m) ^ m :=
        Nat.mul_le_mul_right _ h1
    _ = (multiIndexAdd F (simplexLe m L)).card * (Nat.choose (B + m) m * (B + m + L) ^ m) := by
        rw [show B + L + m = B + m + L by omega]; ring
    _ ≤ (multiIndexAdd F (simplexLe m L)).card * (Nat.choose (B + L + m) m * (B + m) ^ m) :=
        Nat.mul_le_mul_left _ h2
    _ = Nat.choose (B + L + m) m * ((multiIndexAdd F (simplexLe m L)).card * (B + m) ^ m) := by
        ring

/-- Elementary factorial-choose upper bound `m! * C(n + m, m) ≤ (n + m) ^ m`. -/
lemma factorial_mul_choose_le_pow (m n : ℕ) :
    Nat.factorial m * Nat.choose (n + m) m ≤ (n + m) ^ m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow (n + m) m

/-! ## Section 3: Discrete Cross-Polytope Bound and Weighted `ℓ¹` Torus Covering Barrier -/

/-- Discrete integer `ℓ¹`-ball `{d : Fin r → ℤ | ∑ i, d.natAbs ≤ M}` has cardinality at most
`2 ^ r * C(M + r, r)`. -/
lemma card_int_l1Ball_le (r M : ℕ) :
    ((Fintype.piFinset fun _ : Fin r => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun d =>
      ∑ i : Fin r, (d i).natAbs ≤ M).card ≤
      2 ^ r * Nat.choose (M + r) r := by
  let Signs : Finset (Fin r → Bool) := Finset.univ
  let Target := Signs ×ˢ simplexLe r M
  have hTarget : Target.card = 2 ^ r * Nat.choose (M + r) r := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_pi]
    simp [card_simplexLe_eq_choose]
  rw [← hTarget]
  refine Finset.card_le_card_of_injOn
    (fun d => (fun i => decide (d i < 0), fun i => (d i).natAbs))
    (fun d hd => ?_)
    (fun d₁ _ d₂ _ heq => ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hd
    rw [Finset.mem_coe, Finset.mem_product, mem_simplexLe]
    exact ⟨Finset.mem_univ _, hd.2⟩
  · have hsign : ∀ i, decide (d₁ i < 0) = decide (d₂ i < 0) :=
      congr_fun (Prod.mk.inj heq).1
    have habs : ∀ i, (d₁ i).natAbs = (d₂ i).natAbs :=
      congr_fun (Prod.mk.inj heq).2
    ext i
    have hs := hsign i
    have ha := habs i
    by_cases h1 : d₁ i < 0 <;> by_cases h2 : d₂ i < 0 <;> simp [h1, h2] at hs <;> omega

/-- **Measure-Free Weighted `ℓ¹` Torus Fractional-Part Covering Barrier**:
Let `w : Fin r → ℝ` (`0 < w i`) be positive generator weights, `0 ≤ D_diam`, and `B : ℕ`.
Suppose `Φ : (Fin r → ℝ) → Fin B` is **any** (not necessarily measurable) bucketing map on
`[-1 / 2, 1 / 2)^r` such that any two points `x, y ∈ [-1 / 2, 1 / 2)^r` with `Φ x = Φ y` satisfy
`∑ i, w i * |x i - y i| ≤ D_diam`. Then
`(∏ i : Fin r, w i) * (Nat.factorial r : ℝ) ≤ (2 * D_diam) ^ r * (B : ℝ)`. -/
theorem weighted_torus_l1_partition_card_ge {r B : ℕ}
    (w : Fin r → ℝ) (hw : ∀ i : Fin r, 0 < w i)
    {D_diam : ℝ} (hD : 0 ≤ D_diam)
    (Φ : (Fin r → ℝ) → Fin B)
    (hdiam : ∀ x y : Fin r → ℝ,
      (∀ i : Fin r, -1 / 2 ≤ x i ∧ x i < 1 / 2) →
      (∀ i : Fin r, -1 / 2 ≤ y i ∧ y i < 1 / 2) →
      Φ x = Φ y →
      ∑ i : Fin r, w i * |x i - y i| ≤ D_diam) :
    (∏ i : Fin r, w i) * (Nat.factorial r : ℝ) ≤ (2 * D_diam) ^ r * (B : ℝ) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one,
      mul_one, pow_zero, one_mul]
    have hB_pos : 0 < B := Fin.pos (Φ 0)
    exact_mod_cast hB_pos
  have hprod_pos : 0 < ∏ i : Fin r, w i := Finset.prod_pos fun i _ => hw i
  let S_inv : ℝ := ∑ i : Fin r, (w i)⁻¹
  have hinv_le : ∀ i : Fin r, (w i)⁻¹ ≤ S_inv := fun i =>
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hw j).le) (Finset.mem_univ i)
  have hS_pos : 0 < S_inv := by
    have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr0)
    obtain ⟨i₀⟩ := ‹Nonempty (Fin r)›
    exact lt_of_lt_of_le (inv_pos.mpr (hw i₀)) (hinv_le i₀)
  have hgrid_bound :
      ∀ K_grid : ℕ, 1 ≤ K_grid →
        (K_grid : ℝ) ^ r * ((∏ i : Fin r, w i) * (Nat.factorial r : ℝ)) ≤
          (B : ℝ) * (2 : ℝ) ^ r * (((K_grid : ℝ) + S_inv) * D_diam + (r : ℝ)) ^ r := by
    intro K_grid hK_pos
    have hKr_pos : (0 : ℝ) < (K_grid : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hK_pos)
    let N_coord : Fin r → ℕ := fun i => Nat.ceil ((K_grid : ℝ) * w i)
    have hN_ge : ∀ i : Fin r, (K_grid : ℝ) * w i ≤ (N_coord i : ℝ) :=
      fun _ => Nat.le_ceil _
    have hN_pos : ∀ i : Fin r, 1 ≤ N_coord i := by
      intro i
      have hpos : 0 < (K_grid : ℝ) * w i := mul_pos hKr_pos (hw i)
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hN_le : ∀ i : Fin r, (N_coord i : ℝ) ≤ ((K_grid : ℝ) + S_inv) * w i := by
      intro i
      have hlt : (N_coord i : ℝ) ≤ (K_grid : ℝ) * w i + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hKr_pos.le (hw i).le)).le
      have h1 : (1 : ℝ) ≤ S_inv * w i := by
        have := mul_le_mul_of_nonneg_right (hinv_le i) (hw i).le
        rwa [inv_mul_cancel₀ (hw i).ne'] at this
      nlinarith
    let Grid : Finset (Fin r → ℕ) := Fintype.piFinset fun i : Fin r => Finset.range (N_coord i)
    have hGrid_card : (Grid.card : ℝ) = ∏ i : Fin r, (N_coord i : ℝ) := by
      simp [Grid, Fintype.card_piFinset]
    let pt : (Fin r → ℕ) → (Fin r → ℝ) :=
      fun c i => ((c i : ℝ) / (N_coord i : ℝ)) - 1 / 2
    have hpt_in : ∀ c ∈ Grid, ∀ i : Fin r, -1 / 2 ≤ pt c i ∧ pt c i < 1 / 2 := by
      intro c hc i
      have hci : c i < N_coord i := Finset.mem_range.mp (Fintype.mem_piFinset.mp hc i)
      have hNi_pos : (0 : ℝ) < (N_coord i : ℝ) := by
        exact_mod_cast (zero_lt_one.trans_le (hN_pos i))
      dsimp only [pt]
      constructor
      · have hnn : (0 : ℝ) ≤ (c i : ℝ) / (N_coord i : ℝ) := by positivity
        linarith
      · have hlt1 : (c i : ℝ) / (N_coord i : ℝ) < 1 := by
          rw [div_lt_one hNi_pos]
          exact_mod_cast hci
        linarith
    let M : ℕ := Nat.floor (((K_grid : ℝ) + S_inv) * D_diam)
    have hM_le : (M : ℝ) ≤ ((K_grid : ℝ) + S_inv) * D_diam :=
      Nat.floor_le (by positivity)
    have hfiber_le :
        ∀ b : Fin B, ({c ∈ Grid | Φ (pt c) = b}).card ≤ 2 ^ r * Nat.choose (M + r) r := by
      intro b
      by_cases hne : ({c ∈ Grid | Φ (pt c) = b}).Nonempty
      · obtain ⟨c₀, hc₀⟩ := hne
        have hc₀_mem : c₀ ∈ Grid := (Finset.mem_filter.mp hc₀).1
        have hc₀_eq : Φ (pt c₀) = b := (Finset.mem_filter.mp hc₀).2
        refine (Finset.card_le_card_of_injOn
          (fun c => fun i : Fin r => (c i : ℤ) - (c₀ i : ℤ))
          (fun c hc => ?_)
          (fun c₁ _ c₂ _ heq => ?_)).trans (card_int_l1Ball_le r M)
        · rw [Finset.mem_coe, Finset.mem_filter] at hc
          have hsum_real :
              (∑ i : Fin r, (((c i : ℤ) - (c₀ i : ℤ)).natAbs : ℝ)) ≤
                ((K_grid : ℝ) + S_inv) * D_diam := by
            have hKS_pos : 0 < (K_grid : ℝ) + S_inv := by linarith
            have hd := hdiam (pt c) (pt c₀) (hpt_in c hc.1) (hpt_in c₀ hc₀_mem)
              (hc.2.trans hc₀_eq.symm)
            have hterm :
                ∀ i : Fin r,
                  (((c i : ℤ) - (c₀ i : ℤ)).natAbs : ℝ) ≤
                    ((K_grid : ℝ) + S_inv) * (w i * |pt c i - pt c₀ i|) := by
              intro i
              have hNi_pos : (0 : ℝ) < (N_coord i : ℝ) := by
                exact_mod_cast (zero_lt_one.trans_le (hN_pos i))
              have hdiff_pt :
                  |pt c i - pt c₀ i| =
                    (((c i : ℤ) - (c₀ i : ℤ)).natAbs : ℝ) / (N_coord i : ℝ) := by
                dsimp only [pt]
                have hsub :
                    ((c i : ℝ) / (N_coord i : ℝ) - 1 / 2) -
                      ((c₀ i : ℝ) / (N_coord i : ℝ) - 1 / 2) =
                    ((c i : ℝ) - (c₀ i : ℝ)) / (N_coord i : ℝ) := by ring
                rw [hsub, abs_div, abs_of_pos hNi_pos]
                congr 1
                have hcast : ((c i : ℝ) - (c₀ i : ℝ)) = (((c i : ℤ) - (c₀ i : ℤ) : ℤ) : ℝ) := by
                  push_cast; ring
                rw [hcast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
              rw [hdiff_pt, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hNi_pos]
              have hNi_bound := hN_le i
              have hnn : (0 : ℝ) ≤ (((c i : ℤ) - (c₀ i : ℤ)).natAbs : ℝ) := Nat.cast_nonneg _
              calc
                (((c i : ℤ) - (c₀ i : ℤ)).natAbs : ℝ) * (N_coord i : ℝ)
                  ≤ (((c i : ℤ) - (c₀ i : ℤ)).natAbs : ℝ) * (((K_grid : ℝ) + S_inv) * w i) :=
                    mul_le_mul_of_nonneg_left hNi_bound hnn
                _ = ((K_grid : ℝ) + S_inv) * (w i * (((c i : ℤ) - (c₀ i : ℤ)).natAbs : ℝ)) := by
                    ring
            calc
              (∑ i : Fin r, (((c i : ℤ) - (c₀ i : ℤ)).natAbs : ℝ))
                ≤ ∑ i : Fin r, ((K_grid : ℝ) + S_inv) * (w i * |pt c i - pt c₀ i|) :=
                  Finset.sum_le_sum fun i _ => hterm i
              _ = ((K_grid : ℝ) + S_inv) * ∑ i : Fin r, w i * |pt c i - pt c₀ i| := by
                  rw [← Finset.mul_sum]
              _ ≤ ((K_grid : ℝ) + S_inv) * D_diam :=
                  mul_le_mul_of_nonneg_left hd hKS_pos.le
          have hsum_nat : ∑ i : Fin r, ((c i : ℤ) - (c₀ i : ℤ)).natAbs ≤ M := by
            refine Nat.le_floor ?_
            simpa using hsum_real
          rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun i => ?_, hsum_nat⟩
          rw [Finset.mem_Icc]
          have hi_le : ((c i : ℤ) - (c₀ i : ℤ)).natAbs ≤ M :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum_nat
          have habs : |(c i : ℤ) - (c₀ i : ℤ)| ≤ (M : ℤ) := by
            have h1 : (((c i : ℤ) - (c₀ i : ℤ)).natAbs : ℤ) ≤ (M : ℤ) :=
              Int.ofNat_le.mpr hi_le
            rwa [Int.natCast_natAbs] at h1
          exact abs_le.mp habs
        · dsimp only at heq
          ext i
          have hi : (c₁ i : ℤ) - (c₀ i : ℤ) = (c₂ i : ℤ) - (c₀ i : ℤ) := congr_fun heq i
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hGrid_le : Grid.card ≤ B * (2 ^ r * Nat.choose (M + r) r) := by
      have hmaps : ∀ c ∈ Grid, Φ (pt c) ∈ (Finset.univ : Finset (Fin B)) :=
        fun _ _ => Finset.mem_univ _
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc
        ∑ b ∈ (Finset.univ : Finset (Fin B)), ({c ∈ Grid | Φ (pt c) = b}).card
          ≤ ∑ _b ∈ (Finset.univ : Finset (Fin B)), (2 ^ r * Nat.choose (M + r) r) :=
            Finset.sum_le_sum fun b _ => hfiber_le b
        _ = B * (2 ^ r * Nat.choose (M + r) r) := by simp
    have hGrid_mul_fact :
        Grid.card * Nat.factorial r ≤ B * 2 ^ r * (M + r) ^ r := by
      calc
        Grid.card * Nat.factorial r
          ≤ (B * (2 ^ r * Nat.choose (M + r) r)) * Nat.factorial r :=
            Nat.mul_le_mul_right _ hGrid_le
        _ = B * 2 ^ r * (Nat.factorial r * Nat.choose (M + r) r) := by ring
        _ ≤ B * 2 ^ r * (M + r) ^ r :=
            Nat.mul_le_mul_left _ (factorial_mul_choose_le_pow r M)
    have hGrid_real :
        (Grid.card : ℝ) * (Nat.factorial r : ℝ) ≤
          (B : ℝ) * (2 : ℝ) ^ r * ((M : ℝ) + (r : ℝ)) ^ r := by
      exact_mod_cast hGrid_mul_fact
    have hprod_ge :
        (K_grid : ℝ) ^ r * (∏ i : Fin r, w i) ≤ (Grid.card : ℝ) := by
      rw [hGrid_card]
      calc
        (K_grid : ℝ) ^ r * (∏ i : Fin r, w i)
          = ∏ i : Fin r, ((K_grid : ℝ) * w i) := by
              simp [Finset.prod_mul_distrib]
        _ ≤ ∏ i : Fin r, (N_coord i : ℝ) :=
              Finset.prod_le_prod₀ (fun i _ => mul_nonneg hKr_pos.le (hw i).le)
                (fun i _ => hN_ge i)
    calc
      (K_grid : ℝ) ^ r * ((∏ i : Fin r, w i) * (Nat.factorial r : ℝ))
        = ((K_grid : ℝ) ^ r * (∏ i : Fin r, w i)) * (Nat.factorial r : ℝ) := by ring
      _ ≤ (Grid.card : ℝ) * (Nat.factorial r : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_ge (Nat.cast_nonneg _)
      _ ≤ (B : ℝ) * (2 : ℝ) ^ r * ((M : ℝ) + (r : ℝ)) ^ r := hGrid_real
      _ ≤ (B : ℝ) * (2 : ℝ) ^ r * (((K_grid : ℝ) + S_inv) * D_diam + (r : ℝ)) ^ r := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith) r
  let LHS_const : ℝ := (∏ i : Fin r, w i) * (Nat.factorial r : ℝ)
  have hdiv_le :
      ∀ n : ℕ, LHS_const ≤
        (B : ℝ) * (2 : ℝ) ^ r *
          ((1 + S_inv / ((n + 1 : ℕ) : ℝ)) * D_diam + (r : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ r := by
    intro n
    have hKn_pos : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hKn_rpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hgb := hgrid_bound (n + 1) hKn_pos
    rw [← le_div_iff₀' (pow_pos hKn_rpos r)] at hgb
    refine hgb.trans (le_of_eq ?_)
    have hpow_div :
        (((n + 1 : ℕ) : ℝ) + S_inv) * D_diam + (r : ℝ) =
          ((n + 1 : ℕ) : ℝ) *
            ((1 + S_inv / ((n + 1 : ℕ) : ℝ)) * D_diam + (r : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hKn_rpos.ne']
    rw [hpow_div, mul_pow]
    field_simp [(pow_pos hKn_rpos r).ne']
  have htend :
      Filter.Tendsto
        (fun n : ℕ =>
          (B : ℝ) * (2 : ℝ) ^ r *
            ((1 + S_inv / ((n + 1 : ℕ) : ℝ)) * D_diam + (r : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ r)
        Filter.atTop
        (nhds ((2 * D_diam) ^ r * (B : ℝ))) := by
    have hinv0 : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
        (Filter.tendsto_add_atTop_nat 1)
    have hS_div :
        Filter.Tendsto (fun n : ℕ => S_inv / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv0.const_mul S_inv
    have hr_div :
        Filter.Tendsto (fun n : ℕ => (r : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv0.const_mul (r : ℝ)
    have hinner :
        Filter.Tendsto
          (fun n : ℕ =>
            (1 + S_inv / ((n + 1 : ℕ) : ℝ)) * D_diam + (r : ℝ) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds D_diam) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hS_div).mul_const D_diam).add hr_div
      simpa using h1
    have hfull := (hinner.pow r).const_mul ((B : ℝ) * (2 : ℝ) ^ r)
    have hlim_eq : (B : ℝ) * (2 : ℝ) ^ r * D_diam ^ r = (2 * D_diam) ^ r * (B : ℝ) := by
      rw [mul_pow]
      ring
    rwa [hlim_eq] at hfull
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hdiv_le)

/-- Elementary Stirling lower bound `(r : ℝ) ^ r ≤ (Nat.factorial r : ℝ) * Real.exp (r : ℝ)` for
all `r : ℕ`, proved directly from the `r`-th Taylor term `(r ^ r) / r! ≤ exp r`. -/
lemma pow_self_le_factorial_mul_exp (r : ℕ) :
    (r : ℝ) ^ r ≤ (Nat.factorial r : ℝ) * Real.exp (r : ℝ) := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hterm := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  rwa [div_le_iff₀ hfact_pos, mul_comm] at hterm

/-- **Logarithmic Entropy Form of the Weighted `ℓ¹` Torus Covering Barrier**:
Under the hypotheses of `weighted_torus_l1_partition_card_ge`, if `1 ≤ r`, `0 < D_diam`, and
`∀ i, w₀ ≤ w i` with `0 < w₀`, then `1 ≤ B` and
`(r : ℝ) * Real.log ((r : ℝ) * w₀ / (2 * Real.exp 1 * D_diam)) ≤ Real.log (B : ℝ)`. -/
theorem weighted_torus_l1_partition_log_card_ge {r B : ℕ} (hr : 1 ≤ r)
    (w : Fin r → ℝ) {w₀ D_diam : ℝ} (hw₀ : 0 < w₀) (hw_ge : ∀ i : Fin r, w₀ ≤ w i)
    (hD : 0 < D_diam)
    (Φ : (Fin r → ℝ) → Fin B)
    (hdiam : ∀ x y : Fin r → ℝ,
      (∀ i : Fin r, -1 / 2 ≤ x i ∧ x i < 1 / 2) →
      (∀ i : Fin r, -1 / 2 ≤ y i ∧ y i < 1 / 2) →
      Φ x = Φ y →
      ∑ i : Fin r, w i * |x i - y i| ≤ D_diam) :
    1 ≤ B ∧
      (r : ℝ) * Real.log ((r : ℝ) * w₀ / (2 * Real.exp 1 * D_diam)) ≤ Real.log (B : ℝ) := by
  have hw_pos : ∀ i : Fin r, 0 < w i := fun i => hw₀.trans_le (hw_ge i)
  have hmain := weighted_torus_l1_partition_card_ge w hw_pos hD.le Φ hdiam
  have hprod_ge : w₀ ^ r ≤ ∏ i : Fin r, w i := by
    calc
      w₀ ^ r = ∏ _i : Fin r, w₀ := by simp
      _ ≤ ∏ i : Fin r, w i := Finset.prod_le_prod₀ (fun _ _ => hw₀.le) (fun i _ => hw_ge i)
  have hB_pos : 0 < B := by
    by_contra h0
    have hB0 : B = 0 := Nat.eq_zero_of_not_pos h0
    subst hB0
    simp only [Nat.cast_zero, mul_zero] at hmain
    have hpos : 0 < (∏ i : Fin r, w i) * (Nat.factorial r : ℝ) :=
      mul_pos (Finset.prod_pos fun i _ => hw_pos i) (by exact_mod_cast Nat.factorial_pos r)
    linarith
  have hB_ge1 : 1 ≤ B := hB_pos
  refine ⟨hB_ge1, ?_⟩
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
  have hstirling := pow_self_le_factorial_mul_exp r
  have hexp_r : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_r] at hstirling
  have hpow_le :
      ((r : ℝ) * w₀) ^ r ≤ (2 * Real.exp 1 * D_diam) ^ r * (B : ℝ) := by
    calc
      ((r : ℝ) * w₀) ^ r = w₀ ^ r * (r : ℝ) ^ r := by rw [mul_pow, mul_comm]
      _ ≤ (∏ i : Fin r, w i) * ((Nat.factorial r : ℝ) * (Real.exp 1) ^ r) :=
          mul_le_mul hprod_ge hstirling (pow_nonneg hr_rpos.le r)
            (Finset.prod_nonneg fun i _ => (hw_pos i).le)
      _ = ((∏ i : Fin r, w i) * (Nat.factorial r : ℝ)) * (Real.exp 1) ^ r := by ring
      _ ≤ ((2 * D_diam) ^ r * (B : ℝ)) * (Real.exp 1) ^ r :=
          mul_le_mul_of_nonneg_right hmain (pow_nonneg (Real.exp_pos 1).le r)
      _ = (2 * Real.exp 1 * D_diam) ^ r * (B : ℝ) := by
          have hpow_combine : (2 * D_diam) ^ r * (Real.exp 1) ^ r = (2 * Real.exp 1 * D_diam) ^ r := by
            rw [← mul_pow]
            congr 1
            ring
          rw [show ((2 * D_diam) ^ r * (B : ℝ)) * (Real.exp 1) ^ r =
            ((2 * D_diam) ^ r * (Real.exp 1) ^ r) * (B : ℝ) by ring, hpow_combine]
  have hdenom_pos : 0 < (2 * Real.exp 1 * D_diam) ^ r := pow_pos (by positivity) r
  have hquot_le : ((r : ℝ) * w₀ / (2 * Real.exp 1 * D_diam)) ^ r ≤ (B : ℝ) := by
    rw [div_pow, div_le_iff₀' hdenom_pos]
    exact hpow_le
  have hbase_pos : 0 < (r : ℝ) * w₀ / (2 * Real.exp 1 * D_diam) := by positivity
  have hlog := Real.log_le_log (pow_pos hbase_pos r) hquot_le
  rwa [Real.log_pow] at hlog

end TruthMines.AbcSingleCenterPadeBarrier
