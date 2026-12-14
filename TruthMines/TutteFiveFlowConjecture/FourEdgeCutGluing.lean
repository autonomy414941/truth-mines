import TruthMines.TutteFiveFlowConjecture.FourEdgeCutOrbit

/-!
# Degree-`4` Unpaired-Flow Gluing Compatibility Theorem over `ZMod 5`

Uses the exact 4-parameter partition-weight formula (`exists_degreeFour_partition_weights` in
`FourEdgeCutOrbit.lean`) to prove `exists_common_degreeFour_ray_of_unpaired_flows`: if two
degree-`4` boundary systems `(H₁, w₁, e₁)` and `(H₂, w₂, e₂)` each admit nowhere-zero
`(ZMod 5)`-circulations breaking each of the three boundary pairings `(0, 1)`, `(0, 2)`, and
`(0, 3)`, then there exists a nowhere-zero zero-sum vector `r : Fin 4 → ZMod 5` simultaneously
realized by `-r` on `(H₁, w₁, e₁)` and by `r` on `(H₂, w₂, e₂)`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private def mkRay4 (y₀ y₁ y₂ y₃ : ZMod 5) : Fin 4 → ZMod 5
  | ⟨0, _⟩ => y₀
  | ⟨1, _⟩ => y₁
  | ⟨2, _⟩ => y₂
  | ⟨3, _⟩ => y₃

private def negRay4 (y₀ y₁ y₂ y₃ : ZMod 5) : Fin 4 → ZMod 5 :=
  fun i => -(mkRay4 y₀ y₁ y₂ y₃ i)

private lemma four_cut_weights_common_ray
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℤ}
    (ha0 : 0 ≤ a₀) (ha1 : 0 ≤ a₀ + a₁) (ha2 : 0 ≤ a₀ + a₂) (ha3 : 0 ≤ a₀ + a₃)
    (hb0 : 0 ≤ b₀) (hb1 : 0 ≤ b₀ + b₁) (hb2 : 0 ≤ b₀ + b₂) (hb3 : 0 ≤ b₀ + b₃)
    (ha_u1 : 1 ≤ 2 * a₀ + a₂ + a₃)
    (ha_u2 : 1 ≤ 2 * a₀ + a₁ + a₃)
    (ha_u3 : 1 ≤ 2 * a₀ + a₁ + a₂)
    (hb_u1 : 1 ≤ 2 * b₀ + b₂ + b₃)
    (hb_u2 : 1 ≤ 2 * b₀ + b₁ + b₃)
    (hb_u3 : 1 ≤ 2 * b₀ + b₁ + b₂) :
    (1 ≤ a₀ ∧ 1 ≤ b₀) ∨
    (1 ≤ a₀ + a₁ ∧ 1 ≤ b₀ + b₁) ∨
    (1 ≤ a₀ + a₂ ∧ 1 ≤ b₀ + b₂) ∨
    (1 ≤ a₀ + a₃ ∧ 1 ≤ b₀ + b₃) ∨
    (1 ≤ a₀ + a₁ + a₂ ∧ 1 ≤ b₀ + b₁ + b₂) ∨
    (1 ≤ a₀ + a₁ + a₃ ∧ 1 ≤ b₀ + b₁ + b₃) ∨
    (1 ≤ a₀ + a₂ + a₃ ∧ 1 ≤ b₀ + b₂ + b₃) := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨h0, h1, h2, h3, h12, h13, h23⟩
  by_cases ha0_pos : 1 ≤ a₀
  · have hb0_zero : b₀ = 0 := by have := h0 ha0_pos; omega
    have hb_two : (1 ≤ b₁ ∧ 1 ≤ b₂) ∨ (1 ≤ b₁ ∧ 1 ≤ b₃) ∨ (1 ≤ b₂ ∧ 1 ≤ b₃) := by omega
    rcases hb_two with ⟨hb1p, hb2p⟩ | ⟨hb1p, hb3p⟩ | ⟨hb2p, hb3p⟩
    · have : a₀ + a₁ = 0 := by
        by_cases h : 1 ≤ a₀ + a₁
        · have := h1 h; omega
        · omega
      have : a₀ + a₂ = 0 := by
        by_cases h : 1 ≤ a₀ + a₂
        · have := h2 h; omega
        · omega
      have : a₀ + a₁ + a₂ = 0 := by
        by_cases h : 1 ≤ a₀ + a₁ + a₂
        · have := h12 h; omega
        · omega
      omega
    · have : a₀ + a₁ = 0 := by
        by_cases h : 1 ≤ a₀ + a₁
        · have := h1 h; omega
        · omega
      have : a₀ + a₃ = 0 := by
        by_cases h : 1 ≤ a₀ + a₃
        · have := h3 h; omega
        · omega
      have : a₀ + a₁ + a₃ = 0 := by
        by_cases h : 1 ≤ a₀ + a₁ + a₃
        · have := h13 h; omega
        · omega
      omega
    · have : a₀ + a₂ = 0 := by
        by_cases h : 1 ≤ a₀ + a₂
        · have := h2 h; omega
        · omega
      have : a₀ + a₃ = 0 := by
        by_cases h : 1 ≤ a₀ + a₃
        · have := h3 h; omega
        · omega
      have : a₀ + a₂ + a₃ = 0 := by
        by_cases h : 1 ≤ a₀ + a₂ + a₃
        · have := h23 h; omega
        · omega
      omega
  · have ha0_zero : a₀ = 0 := by omega
    have ha_two : (1 ≤ a₁ ∧ 1 ≤ a₂) ∨ (1 ≤ a₁ ∧ 1 ≤ a₃) ∨ (1 ≤ a₂ ∧ 1 ≤ a₃) := by omega
    rcases ha_two with ⟨ha1p, ha2p⟩ | ⟨ha1p, ha3p⟩ | ⟨ha2p, ha3p⟩
    · have := h1 (by omega); have := h2 (by omega); have := h12 (by omega)
      have := h13 (by omega); have := h23 (by omega); omega
    · have := h1 (by omega); have := h3 (by omega); have := h12 (by omega)
      have := h13 (by omega); have := h23 (by omega); omega
    · have := h2 (by omega); have := h3 (by omega); have := h12 (by omega)
      have := h13 (by omega); have := h23 (by omega); omega
/-- **Degree-`4` Unpaired-Flow Gluing Compatibility Theorem**:
if `(H₁, w₁, e₁)` and `(H₂, w₂, e₂)` each admit nowhere-zero `(ZMod 5)`-circulations breaking
each of the three boundary pairings `(0, 1)`, `(0, 2)`, and `(0, 3)`, then there exists a
nowhere-zero zero-sum boundary vector `r : Fin 4 → ZMod 5` simultaneously realized by `(-r)` on
`(H₁, w₁, e₁)` and by `r` on `(H₂, w₂, e₂)`. -/
theorem exists_common_degreeFour_ray_of_unpaired_flows
    {V₁ E₁ V₂ E₂ : Type}
    [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    (H₁ : OrientedGraph V₁ E₁) (w₁ : V₁) (e₁ : Fin 4 → E₁)
    (he₁_inj : Function.Injective e₁)
    (hinc₁ : incidentEdges H₁ w₁ = {e₁ 0, e₁ 1, e₁ 2, e₁ 3})
    (hloop₁ : ∀ i : Fin 4, H₁.src (e₁ i) ≠ H₁.dst (e₁ i))
    (H₂ : OrientedGraph V₂ E₂) (w₂ : V₂) (e₂ : Fin 4 → E₂)
    (he₂_inj : Function.Injective e₂)
    (hinc₂ : incidentEdges H₂ w₂ = {e₂ 0, e₂ 1, e₂ 2, e₂ 3})
    (hloop₂ : ∀ i : Fin 4, H₂.src (e₂ i) ≠ H₂.dst (e₂ i))
    (hunp₁ : ∀ k : Fin 4, k ≠ 0 →
      ∃ φ : E₁ → ZMod 5, IsCirculation H₁ φ ∧ (∀ d : E₁, φ d ≠ 0) ∧
        outFromVertex H₁ w₁ φ (e₁ 0) + outFromVertex H₁ w₁ φ (e₁ k) ≠ 0)
    (hunp₂ : ∀ k : Fin 4, k ≠ 0 →
      ∃ ψ : E₂ → ZMod 5, IsCirculation H₂ ψ ∧ (∀ d : E₂, ψ d ≠ 0) ∧
        outFromVertex H₂ w₂ ψ (e₂ 0) + outFromVertex H₂ w₂ ψ (e₂ k) ≠ 0) :
    ∃ (r : Fin 4 → ZMod 5) (φ : E₁ → ZMod 5) (ψ : E₂ → ZMod 5),
      (∀ i : Fin 4, r i ≠ 0) ∧
      IsCirculation H₁ φ ∧ (∀ d : E₁, φ d ≠ 0) ∧
      IsCirculation H₂ ψ ∧ (∀ d : E₂, ψ d ≠ 0) ∧
      (∀ i : Fin 4, outFromVertex H₁ w₁ φ (e₁ i) = -r i) ∧
      (∀ i : Fin 4, outFromVertex H₂ w₂ ψ (e₂ i) = r i) := by
  rcases exists_degreeFour_partition_weights H₁ w₁ e₁ he₁_inj hinc₁ hloop₁ with
    ⟨a₀, a₁, a₂, a₃, hform₁⟩
  rcases exists_degreeFour_partition_weights H₂ w₂ e₂ he₂_inj hinc₂ hloop₂ with
    ⟨b₀, b₁, b₂, b₃, hform₂⟩
  -- Helper evaluating `hform₁ (negRay4 ...)` and `hform₂ (mkRay4 ...)` cleanly!
  have heval₁ : ∀ y₀ y₁ y₂ y₃ : ZMod 5,
      (∀ i : Fin 4, negRay4 y₀ y₁ y₂ y₃ i ≠ 0) →
      negRay4 y₀ y₁ y₂ y₃ 0 + negRay4 y₀ y₁ y₂ y₃ 1 +
        negRay4 y₀ y₁ y₂ y₃ 2 + negRay4 y₀ y₁ y₂ y₃ 3 = 0 →
      ((rayFlows4 H₁ w₁ e₁ (negRay4 y₀ y₁ y₂ y₃)).card : ℤ) =
        a₀ +
        (if -(y₀ + y₁) = 0 then a₁ else 0) +
        (if -(y₀ + y₂) = 0 then a₂ else 0) +
        (if -(y₀ + y₃) = 0 then a₃ else 0) := by
    intro y₀ y₁ y₂ y₃ hnz hsum
    rw [hform₁ _ hnz hsum]
    have h01 : negRay4 y₀ y₁ y₂ y₃ 0 + negRay4 y₀ y₁ y₂ y₃ 1 = -(y₀ + y₁) := by
      dsimp [negRay4, mkRay4]; ring
    have h02 : negRay4 y₀ y₁ y₂ y₃ 0 + negRay4 y₀ y₁ y₂ y₃ 2 = -(y₀ + y₂) := by
      dsimp [negRay4, mkRay4]; ring
    have h03 : negRay4 y₀ y₁ y₂ y₃ 0 + negRay4 y₀ y₁ y₂ y₃ 3 = -(y₀ + y₃) := by
      dsimp [negRay4, mkRay4]; ring
    rw [h01, h02, h03]
  have heval₂ : ∀ y₀ y₁ y₂ y₃ : ZMod 5,
      (∀ i : Fin 4, mkRay4 y₀ y₁ y₂ y₃ i ≠ 0) →
      mkRay4 y₀ y₁ y₂ y₃ 0 + mkRay4 y₀ y₁ y₂ y₃ 1 +
        mkRay4 y₀ y₁ y₂ y₃ 2 + mkRay4 y₀ y₁ y₂ y₃ 3 = 0 →
      ((rayFlows4 H₂ w₂ e₂ (mkRay4 y₀ y₁ y₂ y₃)).card : ℤ) =
        b₀ +
        (if y₀ + y₁ = 0 then b₁ else 0) +
        (if y₀ + y₂ = 0 then b₂ else 0) +
        (if y₀ + y₃ = 0 then b₃ else 0) := by
    intro y₀ y₁ y₂ y₃ hnz hsum
    exact hform₂ _ hnz hsum
  have hc0  := heval₁ 1 1 1 2 (by decide) (by decide)
  have hc1  := heval₁ 1 4 2 3 (by decide) (by decide)
  have hc2  := heval₁ 1 2 4 3 (by decide) (by decide)
  have hc3  := heval₁ 1 2 3 4 (by decide) (by decide)
  have hc12 := heval₁ 1 4 4 1 (by decide) (by decide)
  have hc13 := heval₁ 1 4 1 4 (by decide) (by decide)
  have hc23 := heval₁ 1 1 4 4 (by decide) (by decide)
  have hd0  := heval₂ 1 1 1 2 (by decide) (by decide)
  have hd1  := heval₂ 1 4 2 3 (by decide) (by decide)
  have hd2  := heval₂ 1 2 4 3 (by decide) (by decide)
  have hd3  := heval₂ 1 2 3 4 (by decide) (by decide)
  have hd12 := heval₂ 1 4 4 1 (by decide) (by decide)
  have hd13 := heval₂ 1 4 1 4 (by decide) (by decide)
  have hd23 := heval₂ 1 1 4 4 (by decide) (by decide)
  simp only [(by decide : -((1 : ZMod 5) + 1) ≠ 0), (by decide : -((1 : ZMod 5) + 2) ≠ 0),
    (by decide : -((1 : ZMod 5) + 3) ≠ 0),
    (by decide : (1 : ZMod 5) + 1 ≠ 0), (by decide : (1 : ZMod 5) + 2 ≠ 0),
    (by decide : (1 : ZMod 5) + 3 ≠ 0), (by decide : (1 : ZMod 5) + 4 = 0),
    neg_zero, ↓reduceIte, add_zero] at hc0 hc1 hc2 hc3 hc12 hc13 hc23 hd0 hd1 hd2 hd3 hd12 hd13 hd23
  have ha0_nn  : 0 ≤ a₀ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₁ w₁ e₁ (negRay4 1 1 1 2)).card]
  have ha1_nn  : 0 ≤ a₀ + a₁ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₁ w₁ e₁ (negRay4 1 4 2 3)).card]
  have ha2_nn  : 0 ≤ a₀ + a₂ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₁ w₁ e₁ (negRay4 1 2 4 3)).card]
  have ha3_nn  : 0 ≤ a₀ + a₃ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₁ w₁ e₁ (negRay4 1 2 3 4)).card]
  have ha12_nn : 0 ≤ a₀ + a₁ + a₂ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₁ w₁ e₁ (negRay4 1 4 4 1)).card]
  have ha13_nn : 0 ≤ a₀ + a₁ + a₃ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₁ w₁ e₁ (negRay4 1 4 1 4)).card]
  have ha23_nn : 0 ≤ a₀ + a₂ + a₃ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₁ w₁ e₁ (negRay4 1 1 4 4)).card]
  have hb0_nn  : 0 ≤ b₀ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₂ w₂ e₂ (mkRay4 1 1 1 2)).card]
  have hb1_nn  : 0 ≤ b₀ + b₁ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₂ w₂ e₂ (mkRay4 1 4 2 3)).card]
  have hb2_nn  : 0 ≤ b₀ + b₂ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₂ w₂ e₂ (mkRay4 1 2 4 3)).card]
  have hb3_nn  : 0 ≤ b₀ + b₃ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₂ w₂ e₂ (mkRay4 1 2 3 4)).card]
  have hb12_nn : 0 ≤ b₀ + b₁ + b₂ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₂ w₂ e₂ (mkRay4 1 4 4 1)).card]
  have hb13_nn : 0 ≤ b₀ + b₁ + b₃ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₂ w₂ e₂ (mkRay4 1 4 1 4)).card]
  have hb23_nn : 0 ≤ b₀ + b₂ + b₃ := by linarith [Nat.cast_nonneg (α := ℤ) (rayFlows4 H₂ w₂ e₂ (mkRay4 1 1 4 4)).card]
  have ha_u1 : 1 ≤ 2 * a₀ + a₂ + a₃ := by
    rcases hunp₁ 1 (by decide) with ⟨φ, hφ_c, hφ_nz, hne01⟩
    let x : Fin 4 → ZMod 5 := fun i => outFromVertex H₁ w₁ φ (e₁ i)
    have hne : x 0 + x 1 ≠ 0 := hne01
    have hx_nz : ∀ i : Fin 4, x i ≠ 0 := fun i => by dsimp [x, outFromVertex]; split_ifs <;> simp [hφ_nz]
    have hx_sum := sum_outFromVertex_degreeFour_eq_zero he₁_inj hinc₁ hloop₁ hφ_c
    have hpos : (1 : ℤ) ≤ ((rayFlows4 H₁ w₁ e₁ x).card : ℤ) :=
      Nat.cast_le.mpr (Finset.card_pos.mpr ⟨φ, by simp [rayFlows4, hφ_c, hφ_nz, x]⟩)
    rw [hform₁ x hx_nz hx_sum] at hpos
    simp only [hne, ↓reduceIte, add_zero] at hpos
    by_cases h02 : x 0 + x 2 = 0 <;> by_cases h03 : x 0 + x 3 = 0 <;>
      simp only [h02, h03, ↓reduceIte, add_zero] at hpos <;> omega
  have ha_u2 : 1 ≤ 2 * a₀ + a₁ + a₃ := by
    rcases hunp₁ 2 (by decide) with ⟨φ, hφ_c, hφ_nz, hne02⟩
    let x : Fin 4 → ZMod 5 := fun i => outFromVertex H₁ w₁ φ (e₁ i)
    have hne : x 0 + x 2 ≠ 0 := hne02
    have hx_nz : ∀ i : Fin 4, x i ≠ 0 := fun i => by dsimp [x, outFromVertex]; split_ifs <;> simp [hφ_nz]
    have hx_sum := sum_outFromVertex_degreeFour_eq_zero he₁_inj hinc₁ hloop₁ hφ_c
    have hpos : (1 : ℤ) ≤ ((rayFlows4 H₁ w₁ e₁ x).card : ℤ) :=
      Nat.cast_le.mpr (Finset.card_pos.mpr ⟨φ, by simp [rayFlows4, hφ_c, hφ_nz, x]⟩)
    rw [hform₁ x hx_nz hx_sum] at hpos
    simp only [hne, ↓reduceIte, add_zero] at hpos
    by_cases h01 : x 0 + x 1 = 0 <;> by_cases h03 : x 0 + x 3 = 0 <;>
      simp only [h01, h03, ↓reduceIte, add_zero] at hpos <;> omega
  have ha_u3 : 1 ≤ 2 * a₀ + a₁ + a₂ := by
    rcases hunp₁ 3 (by decide) with ⟨φ, hφ_c, hφ_nz, hne03⟩
    let x : Fin 4 → ZMod 5 := fun i => outFromVertex H₁ w₁ φ (e₁ i)
    have hne : x 0 + x 3 ≠ 0 := hne03
    have hx_nz : ∀ i : Fin 4, x i ≠ 0 := fun i => by dsimp [x, outFromVertex]; split_ifs <;> simp [hφ_nz]
    have hx_sum := sum_outFromVertex_degreeFour_eq_zero he₁_inj hinc₁ hloop₁ hφ_c
    have hpos : (1 : ℤ) ≤ ((rayFlows4 H₁ w₁ e₁ x).card : ℤ) :=
      Nat.cast_le.mpr (Finset.card_pos.mpr ⟨φ, by simp [rayFlows4, hφ_c, hφ_nz, x]⟩)
    rw [hform₁ x hx_nz hx_sum] at hpos
    simp only [hne, ↓reduceIte, add_zero] at hpos
    by_cases h01 : x 0 + x 1 = 0 <;> by_cases h02 : x 0 + x 2 = 0 <;>
      simp only [h01, h02, ↓reduceIte, add_zero] at hpos <;> omega
  have hb_u1 : 1 ≤ 2 * b₀ + b₂ + b₃ := by
    rcases hunp₂ 1 (by decide) with ⟨ψ, hψ_c, hψ_nz, hne01⟩
    let x : Fin 4 → ZMod 5 := fun i => outFromVertex H₂ w₂ ψ (e₂ i)
    have hne : x 0 + x 1 ≠ 0 := hne01
    have hx_nz : ∀ i : Fin 4, x i ≠ 0 := fun i => by dsimp [x, outFromVertex]; split_ifs <;> simp [hψ_nz]
    have hx_sum := sum_outFromVertex_degreeFour_eq_zero he₂_inj hinc₂ hloop₂ hψ_c
    have hpos : (1 : ℤ) ≤ ((rayFlows4 H₂ w₂ e₂ x).card : ℤ) :=
      Nat.cast_le.mpr (Finset.card_pos.mpr ⟨ψ, by simp [rayFlows4, hψ_c, hψ_nz, x]⟩)
    rw [hform₂ x hx_nz hx_sum] at hpos
    simp only [hne, ↓reduceIte, add_zero] at hpos
    by_cases h02 : x 0 + x 2 = 0 <;> by_cases h03 : x 0 + x 3 = 0 <;>
      simp only [h02, h03, ↓reduceIte, add_zero] at hpos <;> omega
  have hb_u2 : 1 ≤ 2 * b₀ + b₁ + b₃ := by
    rcases hunp₂ 2 (by decide) with ⟨ψ, hψ_c, hψ_nz, hne02⟩
    let x : Fin 4 → ZMod 5 := fun i => outFromVertex H₂ w₂ ψ (e₂ i)
    have hne : x 0 + x 2 ≠ 0 := hne02
    have hx_nz : ∀ i : Fin 4, x i ≠ 0 := fun i => by dsimp [x, outFromVertex]; split_ifs <;> simp [hψ_nz]
    have hx_sum := sum_outFromVertex_degreeFour_eq_zero he₂_inj hinc₂ hloop₂ hψ_c
    have hpos : (1 : ℤ) ≤ ((rayFlows4 H₂ w₂ e₂ x).card : ℤ) :=
      Nat.cast_le.mpr (Finset.card_pos.mpr ⟨ψ, by simp [rayFlows4, hψ_c, hψ_nz, x]⟩)
    rw [hform₂ x hx_nz hx_sum] at hpos
    simp only [hne, ↓reduceIte, add_zero] at hpos
    by_cases h01 : x 0 + x 1 = 0 <;> by_cases h03 : x 0 + x 3 = 0 <;>
      simp only [h01, h03, ↓reduceIte, add_zero] at hpos <;> omega
  have hb_u3 : 1 ≤ 2 * b₀ + b₁ + b₂ := by
    rcases hunp₂ 3 (by decide) with ⟨ψ, hψ_c, hψ_nz, hne03⟩
    let x : Fin 4 → ZMod 5 := fun i => outFromVertex H₂ w₂ ψ (e₂ i)
    have hne : x 0 + x 3 ≠ 0 := hne03
    have hx_nz : ∀ i : Fin 4, x i ≠ 0 := fun i => by dsimp [x, outFromVertex]; split_ifs <;> simp [hψ_nz]
    have hx_sum := sum_outFromVertex_degreeFour_eq_zero he₂_inj hinc₂ hloop₂ hψ_c
    have hpos : (1 : ℤ) ≤ ((rayFlows4 H₂ w₂ e₂ x).card : ℤ) :=
      Nat.cast_le.mpr (Finset.card_pos.mpr ⟨ψ, by simp [rayFlows4, hψ_c, hψ_nz, x]⟩)
    rw [hform₂ x hx_nz hx_sum] at hpos
    simp only [hne, ↓reduceIte, add_zero] at hpos
    by_cases h01 : x 0 + x 1 = 0 <;> by_cases h02 : x 0 + x 2 = 0 <;>
      simp only [h01, h02, ↓reduceIte, add_zero] at hpos <;> omega
  have hunpack : ∀ (y₀ y₁ y₂ y₃ : ZMod 5),
      (∀ i : Fin 4, mkRay4 y₀ y₁ y₂ y₃ i ≠ 0) →
      1 ≤ ((rayFlows4 H₁ w₁ e₁ (negRay4 y₀ y₁ y₂ y₃)).card : ℤ) →
      1 ≤ ((rayFlows4 H₂ w₂ e₂ (mkRay4 y₀ y₁ y₂ y₃)).card : ℤ) →
      ∃ (r : Fin 4 → ZMod 5) (φ : E₁ → ZMod 5) (ψ : E₂ → ZMod 5),
        (∀ i : Fin 4, r i ≠ 0) ∧
        IsCirculation H₁ φ ∧ (∀ d : E₁, φ d ≠ 0) ∧
        IsCirculation H₂ ψ ∧ (∀ d : E₂, ψ d ≠ 0) ∧
        (∀ i : Fin 4, outFromVertex H₁ w₁ φ (e₁ i) = -r i) ∧
        (∀ i : Fin 4, outFromVertex H₂ w₂ ψ (e₂ i) = r i) := by
    intro y₀ y₁ y₂ y₃ hr_nz hp₁z hp₂z
    have hp₁ : 0 < (rayFlows4 H₁ w₁ e₁ (negRay4 y₀ y₁ y₂ y₃)).card := by omega
    have hp₂ : 0 < (rayFlows4 H₂ w₂ e₂ (mkRay4 y₀ y₁ y₂ y₃)).card := by omega
    rcases Finset.card_pos.mp hp₁ with ⟨φ, hφ_mem⟩
    rcases Finset.card_pos.mp hp₂ with ⟨ψ, hψ_mem⟩
    have hφ_p : IsCirculation H₁ φ ∧ (∀ d : E₁, φ d ≠ 0) ∧
        ∀ i : Fin 4, outFromVertex H₁ w₁ φ (e₁ i) = negRay4 y₀ y₁ y₂ y₃ i := by
      simpa [rayFlows4] using hφ_mem
    have hψ_p : IsCirculation H₂ ψ ∧ (∀ d : E₂, ψ d ≠ 0) ∧
        ∀ i : Fin 4, outFromVertex H₂ w₂ ψ (e₂ i) = mkRay4 y₀ y₁ y₂ y₃ i := by
      simpa [rayFlows4] using hψ_mem
    exact ⟨mkRay4 y₀ y₁ y₂ y₃, φ, ψ, hr_nz, hφ_p.1, hφ_p.2.1, hψ_p.1, hψ_p.2.1, hφ_p.2.2, hψ_p.2.2⟩
  rcases four_cut_weights_common_ray
      ha0_nn ha1_nn ha2_nn ha3_nn
      hb0_nn hb1_nn hb2_nn hb3_nn
      ha_u1 ha_u2 ha_u3 hb_u1 hb_u2 hb_u3 with
    h | h | h | h | h | h | h
  · exact hunpack 1 1 1 2 (by decide) (by linarith) (by linarith)
  · exact hunpack 1 4 2 3 (by decide) (by linarith) (by linarith)
  · exact hunpack 1 2 4 3 (by decide) (by linarith) (by linarith)
  · exact hunpack 1 2 3 4 (by decide) (by linarith) (by linarith)
  · exact hunpack 1 4 4 1 (by decide) (by linarith) (by linarith)
  · exact hunpack 1 4 1 4 (by decide) (by linarith) (by linarith)
  · exact hunpack 1 1 4 4 (by decide) (by linarith) (by linarith)

end TruthMines.TutteFiveFlowConjecture
