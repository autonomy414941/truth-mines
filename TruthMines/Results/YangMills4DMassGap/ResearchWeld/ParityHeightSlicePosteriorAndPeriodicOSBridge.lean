/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Order.Basic

/-!
# Parity-Height Zero-Sum Anchored Coercivity, Multiscale Posterior SNR Dichotomy, and Diagonal Periodic-Torus Continuum OS Gap Bridge

This module resolves three structural bottlenecks connecting multiscale ultraviolet 2-stout
blocking, Bayesian fiber mass-gap transfer without coarse reflection positivity, and diagonal
periodic-torus continuum Osterwalder–Schrader limits in four-dimensional lattice gauge theory
(Osterwalder–Seiler, *Ann. Physics* **110** (1978), 440–471; Bałaban, *Commun. Math. Phys.* **109**
(1987), 249–301; Morningstar–Peardon, *Phys. Rev. D* **69** (2004), 054501):

1. **All-Volume Real-Space `W(B₄)` Parity-Height Zero-Sum Coercivity & Centerless Secondary Saddles**:
   - Establishes the canonical shift-intertwining bijection `(ZMod m × Bool) ≃ ZMod (2 * m)` for
     even periodic 4-tori `Λ(L) = ∏_{μ=1}^4 (ℤ / 2 L_μ ℤ)` and proves the complete multipartite
     octahedral spoke-curl inequality `(2k - 2) ∑_{μ ∈ A} (u_{μ,-}² + u_{μ,+}²) ≤ ∑_{μ<ν ∈ A} ∑_{σ,τ} (u_{μ,σ} - u_{ν,τ})²`
     under the parity-height zero-sum slice condition `∑_{μ ∈ A} (u_{μ,-} + u_{μ,+}) = 0`.
   - Cascades across heights `k = 1 → 2 → 3 → 4` without Fourier or Bloch transforms to prove
     exact height-1 blocking `S₁(a) = (1/2) ‖P a‖₂²`, straight-block anchored Poincaré coercivity
     `‖a‖₂² ≤ 21 ‖d a‖₂² + (43/2) ‖P a‖₂²`, the 2-stout curl perturbation bound
     `‖(Q - P) a‖₂² ≤ (147/64) ‖d a‖₂²`, and volume- and Lie-dimension-uniform 2-stout anchored
     coercivity `‖a‖₂² ≤ 120 (‖d a‖₂² + ‖Q a‖₂²)` across all `L_μ ≥ 1` and all `D ∈ ℕ`.
   - Proves that even on centerless gauge groups (`Z(G) = {1}`), any non-identity involution
     `h ∈ G` (`h² = 1`, `ρ(h) ≠ I`) placed at a single coarse anchor produces a flat fine pure-gauge
     configuration (`∀ p, plaquetteHolonomy = 1`) with strictly positive coarse blocking excess
     `8 (1 - Re Tr ρ(h) / d) > 0` and vanishing directional trace gradient `Re Tr(ρ(h) X) = 0` on
     every skew-Hermitian generator `X^H = -X`.

2. **4D Multiscale Posterior Coulomb Cancellation, SNR Collapse No-Go, & Matched-Stiffness Localization**:
   - Proves exact Schur-complement cancellation of the 4D directional Coulomb discontinuity
     `(P_μ² + P_ν²) / (b_N ‖P‖²)` upon conditioning on noisy coarse curvature, yielding the
     Yukawa-screened posterior density `σ_W (P_μ² + P_ν²) / (1 + b_N σ_W ‖P‖²)` and mean kernel
     `1 / (1 + b_N σ_W ‖P‖²)`.
   - Proves the unrenormalized/Abelian posterior signal-to-noise collapse no-go: whenever `b_N → ∞`
     at fixed coarse noise floor `σ_{W,N} ≥ b_*⁻¹ > 0` and physical scale `s_N ≥ s_- > 0`, the
     physical Yukawa screening mass `κ_post(N) = 1 / (s_N √(b_N σ_{W,N}))` collapses to `0` at rate
     `O(b_N⁻¹/²)`.
   - Proves that under matched running stiffness across arbitrarily many dyadic steps `K ≥ 1`,
     allocating physical radii `ρ_m = (1/4) (3/4)^m R` keeps `∑_{m=0}^{K-1} ρ_m < R` while
     bounding the `K`-step telescoping backward-Markov localization error uniformly in `K` by
     `C₁ / (1 - exp(-κ₀ R / (8 s_+))) * exp(-(κ₀ / (4 s_+)) R)`.

3. **Dimension-Free Diagonal Periodic-Torus Thermal-Trace to Continuum OS Spectral-Gap Bridge**:
   - Proves Hilbert-space-dimension-free thermal-mean and connected 2-point wrap-around bounds
     controlled solely by row-`ℓ²` operator scale `B`, gap `Δ > 0`, and half-torus excited trace `ε_M`.
   - Transfers the lattice spectral gap `Δ > 0` along diagonal periodic-torus scaling sequences
     (`a_k → 0`, `B_k² exp(-Δ a_k M_k) → 0`) to the continuum OS semigroup bound
     `C(t + u) ≤ exp(-Δ u) C(t)`, and proves sharpness via an explicit `2`-state `a_k⁻ᵖ`-renormalized
     slow-torus counterexample (`a_k L_k = (c / Δ) log(a_k⁻¹) → +∞`, `0 < c < 2p`) whose periodic
     connected covariance diverges to `+∞`.
-/

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.ParityHeightPosteriorOSBridge

open Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: 4D Even Periodic Torus `W(B₄)` Parity-Height Slice & Real-Space Anchored Coercivity -/

/-- Fine 1D periodic coordinate `(X, parity)` representing `2 * X + parity ∈ ℤ / (2 m) ℤ`. -/
public abbrev FineCoord (m : ℕ) : Type := ZMod m × Bool

/-- Unit forward shift `+1` on `FineCoord m`. -/
public def shiftFine {m : ℕ} : FineCoord m → FineCoord m
  | (X, false) => (X, true)
  | (X, true) => (X + 1, false)

/-- Unit backward shift `-1` on `FineCoord m`. -/
public def unshiftFine {m : ℕ} : FineCoord m → FineCoord m
  | (X, true) => (X, false)
  | (X, false) => (X - 1, true)

/-- `shiftFine` and `unshiftFine` form a bijection on `FineCoord m`. -/
public def shiftFineEquiv (m : ℕ) : FineCoord m ≃ FineCoord m where
  toFun := shiftFine
  invFun := unshiftFine
  left_inv := by rintro ⟨X, (_ | _)⟩ <;> simp [shiftFine, unshiftFine]
  right_inv := by rintro ⟨X, (_ | _)⟩ <;> simp [shiftFine, unshiftFine]

/-- Canonical map `FineCoord m → ZMod (2 * m)` sending `(X, b)` to `2 * X.val + b.toNat`. -/
public def fineCoordToZMod {m : ℕ} (z : FineCoord m) : ZMod (2 * m) :=
  ((2 * z.1.val + (if z.2 = true then 1 else 0) : ℕ) : ZMod (2 * m))

/-- Inverse map `ZMod (2 * m) → FineCoord m` extracting coarse cell `v / 2` and parity `v % 2 == 1`. -/
public def zmodToFineCoord {m : ℕ} (w : ZMod (2 * m)) : FineCoord m :=
  (((w.val / 2 : ℕ) : ZMod m), decide (w.val % 2 = 1))

/-- Canonical equivalence `(ZMod m × Bool) ≃ ZMod (2 * m)` intertwining `shiftFine` with `(+ 1)`. -/
public theorem fineCoord_shift_intertwines_zmod {m : ℕ} [NeZero m] :
    ∃ e : FineCoord m ≃ ZMod (2 * m), ∀ z : FineCoord m, e (shiftFine z) = e z + 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let e : FineCoord m ≃ ZMod (2 * m) :=
    { toFun := fineCoordToZMod
      invFun := zmodToFineCoord
      left_inv := by
        rintro ⟨X, b⟩
        have hXv : X.val < m := ZMod.val_lt X
        cases b
        · dsimp [fineCoordToZMod, zmodToFineCoord]

          have hv : (((2 * X.val : ℕ) : ZMod (2 * m))).val = 2 * X.val :=
            ZMod.val_natCast_of_lt (by omega)
          rw [hv]
          have hdiv : (2 * X.val) / 2 = X.val := by omega
          have hmod : (2 * X.val) % 2 = 0 := by omega
          rw [hdiv, ZMod.natCast_zmod_val]
          have hdec : decide ((2 * X.val) % 2 = 1) = false := decide_eq_false (by omega)
          rw [hdec]
        · dsimp [fineCoordToZMod, zmodToFineCoord]
          have hv : (((2 * X.val + 1 : ℕ) : ZMod (2 * m))).val = 2 * X.val + 1 :=
            ZMod.val_natCast_of_lt (by omega)
          rw [hv]
          have hdiv : (2 * X.val + 1) / 2 = X.val := by omega
          have hmod : (2 * X.val + 1) % 2 = 1 := by omega
          rw [hdiv, ZMod.natCast_zmod_val]
          have hdec : decide ((2 * X.val + 1) % 2 = 1) = true := decide_eq_true hmod
          rw [hdec]
      right_inv := by
        intro w
        have hw : w.val < 2 * m := ZMod.val_lt w
        have hdiv_lt : w.val / 2 < m := by omega
        dsimp [zmodToFineCoord, fineCoordToZMod]
        have hv : (((w.val / 2 : ℕ) : ZMod m)).val = w.val / 2 :=
          ZMod.val_natCast_of_lt hdiv_lt
        rw [hv]
        rcases Nat.mod_two_eq_zero_or_one w.val with h0 | h1
        · have hdec : decide (w.val % 2 = 1) = false := decide_eq_false (by omega)
          have hsum : 2 * (w.val / 2) = w.val := by omega
          rw [hdec]; dsimp; rw [hsum, ZMod.natCast_zmod_val]
        · have hdec : decide (w.val % 2 = 1) = true := decide_eq_true h1
          have hsum : 2 * (w.val / 2) + 1 = w.val := by omega
          rw [hdec]; dsimp; rw [hsum, ZMod.natCast_zmod_val] }
  refine ⟨e, ?_⟩
  rintro ⟨X, (_ | _)⟩
  · change fineCoordToZMod (X, true) = fineCoordToZMod (X, false) + 1
    dsimp [fineCoordToZMod]
    push_cast; ring
  · change fineCoordToZMod (X + 1, false) = fineCoordToZMod (X, true) + 1
    dsimp [fineCoordToZMod]

    have hXv : X.val < m := ZMod.val_lt X
    by_cases hlast : X.val + 1 < m
    · have hv1 : (X + 1).val = X.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
        have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, Nat.mod_eq_of_lt hlast]
      rw [hv1]
      push_cast
      ring
    · have hm_eq : X.val + 1 = m := by omega
      have hv1 : (X + 1).val = 0 := by
        have hX1 : X + 1 = 0 := by
          have : ((X.val + 1 : ℕ) : ZMod m) = (m : ZMod m) := by rw [hm_eq]
          simpa [ZMod.natCast_zmod_val, ZMod.natCast_self] using this
        simp [hX1]
      rw [hv1]
      have h2m_eq : 2 * X.val + 1 + 1 = 2 * m := by omega
      have hcast : ((2 * X.val + 1 : ℕ) : ZMod (2 * m)) + 1 = 0 := by
        calc
          ((2 * X.val + 1 : ℕ) : ZMod (2 * m)) + 1
              = ((2 * X.val + 1 + 1 : ℕ) : ZMod (2 * m)) := by push_cast; ring
          _ = ((2 * m : ℕ) : ZMod (2 * m)) := by rw [h2m_eq]
          _ = 0 := ZMod.natCast_self (2 * m)
      simpa using hcast.symm

/-- Subset-filtered complete multipartite octahedral zero-sum spoke inequality on `Fin 4`:
for any subset `A = {μ : p μ = true}` of size `k` and spokes `u : Fin 4 → Bool → ℝ` satisfying
`∑_{μ ∈ A} (u μ false + u μ true) = 0`, the unordered `μ < ν` spoke-difference sum dominates
`(2k - 2) ∑_{μ ∈ A} (u_{μ,false}² + u_{μ,true}²)`. -/
public theorem octahedral_zero_sum_spoke_filtered (p : Fin 4 → Bool) (u : Fin 4 → Bool → ℝ)
    (hsum : (∑ μ : Fin 4, if p μ = true then (u μ false + u μ true) else 0) = 0) :
    (2 * (((Finset.univ.filter fun μ : Fin 4 => p μ = true).card : ℝ)) - 2) *
        (∑ μ : Fin 4, if p μ = true then ((u μ false) ^ 2 + (u μ true) ^ 2) else 0) ≤
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν ∧ p μ = true ∧ p ν = true then
          (u μ false - u ν false) ^ 2 + (u μ false - u ν true) ^ 2 +
            (u μ true - u ν false) ^ 2 + (u μ true - u ν true) ^ 2
        else 0 := by
  let A : Finset (Fin 4) := Finset.univ.filter fun μ : Fin 4 => p μ = true
  let N : ℝ := ∑ μ ∈ A, ((u μ false) ^ 2 + (u μ true) ^ 2)
  let S : ℝ := ∑ μ ∈ A, (u μ false + u μ true)
  let pairSq (μ ν : Fin 4) : ℝ :=
    (u μ false - u ν false) ^ 2 + (u μ false - u ν true) ^ 2 +
      (u μ true - u ν false) ^ 2 + (u μ true - u ν true) ^ 2
  have hS : S = 0 := by simpa [S, A, Finset.sum_filter] using hsum
  have hN_eq : (∑ μ : Fin 4, if p μ = true then ((u μ false) ^ 2 + (u μ true) ^ 2) else 0) = N := by
    simp [N, A, Finset.sum_filter]
  rw [hN_eq]
  change (2 * (A.card : ℝ) - 2) * N ≤
    ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ p μ = true ∧ p ν = true then pairSq μ ν else 0
  have h_all : (∑ μ ∈ A, ∑ ν ∈ A, pairSq μ ν) = 4 * (A.card : ℝ) * N - 2 * S ^ 2 := by
    have h_inner : ∀ μ ∈ A, (∑ ν ∈ A, pairSq μ ν) =
        2 * (A.card : ℝ) * ((u μ false) ^ 2 + (u μ true) ^ 2) + 2 * N -
          2 * (u μ false + u μ true) * S := by
      intro μ _
      calc
        (∑ ν ∈ A, pairSq μ ν)
            = ∑ ν ∈ A, (2 * ((u μ false) ^ 2 + (u μ true) ^ 2) +
                2 * ((u ν false) ^ 2 + (u ν true) ^ 2) -
                2 * (u μ false + u μ true) * (u ν false + u ν true)) :=
              Finset.sum_congr rfl (fun ν _ => by dsimp [pairSq]; ring)
        _ = (∑ _ν ∈ A, 2 * ((u μ false) ^ 2 + (u μ true) ^ 2)) +
              (∑ ν ∈ A, 2 * ((u ν false) ^ 2 + (u ν true) ^ 2)) -
              (∑ ν ∈ A, 2 * (u μ false + u μ true) * (u ν false + u ν true)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = 2 * (A.card : ℝ) * ((u μ false) ^ 2 + (u μ true) ^ 2) + 2 * N -
              2 * (u μ false + u μ true) * S := by
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, N, S]
              ring
    calc
      (∑ μ ∈ A, ∑ ν ∈ A, pairSq μ ν)
          = ∑ μ ∈ A, (2 * (A.card : ℝ) * ((u μ false) ^ 2 + (u μ true) ^ 2) + 2 * N -
              2 * (u μ false + u μ true) * S) := Finset.sum_congr rfl h_inner
      _ = (∑ μ ∈ A, 2 * (A.card : ℝ) * ((u μ false) ^ 2 + (u μ true) ^ 2)) +
            (∑ _μ ∈ A, 2 * N) - (∑ μ ∈ A, 2 * (u μ false + u μ true) * S) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 4 * (A.card : ℝ) * N - 2 * S ^ 2 := by
            have h3 : (∑ μ ∈ A, 2 * (u μ false + u μ true) * S) = 2 * S * S := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, N, h3]
            ring
  have h_diag_le : (∑ μ ∈ A, pairSq μ μ) ≤ 4 * N := by
    dsimp [N]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun μ _ => ?_)
    dsimp [pairSq]
    nlinarith [sq_nonneg (u μ false + u μ true)]
  have h_symm_off :
      (∑ μ ∈ A, ∑ ν ∈ A, pairSq μ ν) - (∑ μ ∈ A, pairSq μ μ) =
        2 * (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ p μ = true ∧ p ν = true then pairSq μ ν else 0) := by
    have h_off :
        (∑ μ ∈ A, ∑ ν ∈ A, pairSq μ ν) - (∑ μ ∈ A, pairSq μ μ) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, if μ ≠ ν ∧ p μ = true ∧ p ν = true then pairSq μ ν else 0 := by
      have h1 : (∑ μ ∈ A, ∑ ν ∈ A, pairSq μ ν) =
          (∑ μ ∈ A, pairSq μ μ) + ∑ μ ∈ A, ∑ ν ∈ A, if μ ≠ ν then pairSq μ ν else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun μ hμ => ?_)
        rw [← Finset.add_sum_erase A (fun ν => pairSq μ ν) hμ]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ν
        simp [eq_comm, and_comm]
      have h2 : (∑ μ ∈ A, ∑ ν ∈ A, if μ ≠ ν then pairSq μ ν else 0) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, if μ ≠ ν ∧ p μ = true ∧ p ν = true then pairSq μ ν else 0 := by
        simp only [A, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun μ _ => ?_)
        by_cases hμ : p μ = true
        · simp only [hμ, ↓reduceIte]
          refine Finset.sum_congr rfl (fun ν _ => ?_)
          by_cases hν : p ν = true <;> simp [hν]
        · simp [hμ]
      linarith
    rw [h_off]
    let ltSum := ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ p μ = true ∧ p ν = true then pairSq μ ν else 0
    let gtSum := ∑ μ : Fin 4, ∑ ν : Fin 4, if ν < μ ∧ p μ = true ∧ p ν = true then pairSq μ ν else 0
    have h_split_ne :
        (∑ μ : Fin 4, ∑ ν : Fin 4, if μ ≠ ν ∧ p μ = true ∧ p ν = true then pairSq μ ν else 0) =
          ltSum + gtSum := by
      dsimp [ltSum, gtSum]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
      rcases lt_trichotomy μ ν with hlt | rfl | hgt
      · have hne : μ ≠ ν := ne_of_lt hlt
        have hng : ¬ ν < μ := not_lt.mpr (le_of_lt hlt)
        by_cases hp : p μ = true ∧ p ν = true <;> simp [hlt, hne, hng, hp]
      · simp
      · have hne : μ ≠ ν := ne_of_gt hgt
        have hnl : ¬ μ < ν := not_lt.mpr (le_of_lt hgt)
        by_cases hp : p μ = true ∧ p ν = true <;> simp [hgt, hne, hnl, hp]
    have h_gt_eq_lt : gtSum = ltSum := by
      dsimp [gtSum, ltSum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
      by_cases h : μ < ν ∧ p ν = true ∧ p μ = true
      · rcases h with ⟨hlt, hpν, hpμ⟩
        have hsym : pairSq ν μ = pairSq μ ν := by dsimp [pairSq]; ring
        simp [hlt, hpμ, hpν, hsym]
      · have h' : ¬ (μ < ν ∧ p μ = true ∧ p ν = true) := by tauto
        simp [h, h']
    linarith
  have hS2 : S ^ 2 = 0 := by rw [hS]; ring
  linarith

/-- Even periodic 4D lattice sites `∏_{μ=1}^4 (ZMod (L μ) × Bool)`. -/
public abbrev Site4DEven (L : Fin 4 → ℕ) : Type := ∀ μ : Fin 4, FineCoord (L μ)

/-- Coarse 4D anchor sites `∏_{μ=1}^4 ZMod (L μ)`. -/
public abbrev CoarseSite4D (L : Fin 4 → ℕ) : Type := ∀ μ : Fin 4, ZMod (L μ)

/-- Scalar 1-form on the even periodic 4D fine torus. -/
public abbrev LinkField4DEven (L : Fin 4 → ℕ) : Type := Site4DEven L → Fin 4 → ℝ

/-- Multi-component `ℝ^D`-valued Lie-algebra 1-form on the even periodic 4D fine torus. -/
public abbrev LieLinkField4DEven (L : Fin 4 → ℕ) (D : ℕ) : Type := Fin D → LinkField4DEven L

/-- Unit forward shift along coordinate axis `μ` on `Site4DEven L`. -/
public def shiftSite4DEven {L : Fin 4 → ℕ} (x : Site4DEven L) (μ : Fin 4) : Site4DEven L :=
  Function.update x μ (shiftFine (x μ))

/-- Unit backward shift along coordinate axis `μ` on `Site4DEven L`. -/
public def unshiftSite4DEven {L : Fin 4 → ℕ} (x : Site4DEven L) (μ : Fin 4) : Site4DEven L :=
  Function.update x μ (unshiftFine (x μ))

/-- Bijection `shiftSite4DEven · μ` with inverse `unshiftSite4DEven · μ`. -/
public def shiftSite4DEvenEquiv (L : Fin 4 → ℕ) (μ : Fin 4) : Site4DEven L ≃ Site4DEven L where
  toFun x := shiftSite4DEven x μ
  invFun x := unshiftSite4DEven x μ
  left_inv x := by
    funext ν
    by_cases h : ν = μ
    · subst h
      simp only [shiftSite4DEven, unshiftSite4DEven, Function.update_self]
      exact (shiftFineEquiv (L ν)).left_inv (x ν)
    · simp [shiftSite4DEven, unshiftSite4DEven, h]
  right_inv x := by
    funext ν
    by_cases h : ν = μ
    · subst h
      simp only [shiftSite4DEven, unshiftSite4DEven, Function.update_self]
      exact (shiftFineEquiv (L ν)).right_inv (x ν)
    · simp [shiftSite4DEven, unshiftSite4DEven, h]

private theorem shift_unshift_site {L : Fin 4 → ℕ} (x : Site4DEven L) (μ : Fin 4) :
    shiftSite4DEven (unshiftSite4DEven x μ) μ = x :=
  (shiftSite4DEvenEquiv L μ).right_inv x

private theorem unshift_shift_site {L : Fin 4 → ℕ} (x : Site4DEven L) (μ : Fin 4) :
    unshiftSite4DEven (shiftSite4DEven x μ) μ = x :=
  (shiftSite4DEvenEquiv L μ).left_inv x

private theorem shift_unshift_comm {L : Fin 4 → ℕ} (x : Site4DEven L) {μ ν : Fin 4} (h : μ ≠ ν) :
    shiftSite4DEven (unshiftSite4DEven x μ) ν = unshiftSite4DEven (shiftSite4DEven x ν) μ := by
  funext ρ
  by_cases hρμ : ρ = μ
  · subst hρμ; simp [shiftSite4DEven, unshiftSite4DEven, h]
  · by_cases hρν : ρ = ν
    · subst hρν; simp [shiftSite4DEven, unshiftSite4DEven, hρμ]
    · simp [shiftSite4DEven, unshiftSite4DEven, hρμ, hρν]

private theorem unshift_unshift_comm {L : Fin 4 → ℕ} (x : Site4DEven L) {μ ν : Fin 4} (h : μ ≠ ν) :
    unshiftSite4DEven (unshiftSite4DEven x μ) ν = unshiftSite4DEven (unshiftSite4DEven x ν) μ := by
  funext ρ
  by_cases hρμ : ρ = μ
  · subst hρμ; simp [unshiftSite4DEven, h]
  · by_cases hρν : ρ = ν
    · subst hρν; simp [unshiftSite4DEven, hρμ]
    · simp [unshiftSite4DEven, hρμ, hρν]

/-- Parity height `k(x) = #{μ : (x μ).2 = true} ∈ {0, 1, 2, 3, 4}` of a fine vertex `x`. -/
public def siteParityHeight {L : Fin 4 → ℕ} (x : Site4DEven L) : ℕ :=
  (Finset.univ.filter fun μ : Fin 4 => (x μ).2 = true).card

private theorem shiftFine_snd {m : ℕ} (z : FineCoord m) : (shiftFine z).2 = !z.2 := by
  rcases z with ⟨X, (_ | _)⟩ <;> rfl

private theorem unshiftFine_snd {m : ℕ} (z : FineCoord m) : (unshiftFine z).2 = !z.2 := by
  rcases z with ⟨X, (_ | _)⟩ <;> rfl

private theorem height_of_shift_false {L : Fin 4 → ℕ} (z : Site4DEven L) (μ : Fin 4)
    (hz : (z μ).2 = false) :
    siteParityHeight (shiftSite4DEven z μ) = siteParityHeight z + 1 ∧
      siteParityHeight (unshiftSite4DEven z μ) = siteParityHeight z + 1 := by
  have h1 : (Finset.univ.filter fun ρ : Fin 4 => (shiftSite4DEven z μ ρ).2 = true) =
      insert μ (Finset.univ.filter fun ρ : Fin 4 => (z ρ).2 = true) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : ρ = μ
    · subst h; simp [shiftSite4DEven, shiftFine_snd, hz]
    · simp [shiftSite4DEven, h]
  have h2 : (Finset.univ.filter fun ρ : Fin 4 => (unshiftSite4DEven z μ ρ).2 = true) =
      insert μ (Finset.univ.filter fun ρ : Fin 4 => (z ρ).2 = true) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : ρ = μ
    · subst h; simp [unshiftSite4DEven, unshiftFine_snd, hz]
    · simp [unshiftSite4DEven, h]
  have hnot : μ ∉ Finset.univ.filter (fun ρ : Fin 4 => (z ρ).2 = true) := by simp [hz]
  unfold siteParityHeight
  rw [h1, h2, Finset.card_insert_of_notMem hnot]
  exact ⟨rfl, rfl⟩

/-- Descending spoke value from an odd-coordinate vertex `x` (`(x μ).2 = true`) along `(μ, σ)`:
`+a x μ` for forward step `σ = true` and `-a (unshiftSite4DEven x μ) μ` for backward `σ = false`. -/
public def descendingSpoke {L : Fin 4 → ℕ} (a : LinkField4DEven L) (x : Site4DEven L)
    (μ : Fin 4) (σ : Bool) : ℝ :=
  if σ = true then a x μ else -a (unshiftSite4DEven x μ) μ

/-- Squared Euclidean norm of the two antipodal descending spokes from `x` along axis `μ`. -/
public def spokePairSq {L : Fin 4 → ℕ} (a : LinkField4DEven L) (x : Site4DEven L) (μ : Fin 4) : ℝ :=
  (descendingSpoke a x μ false) ^ 2 + (descendingSpoke a x μ true) ^ 2

/-- The `W(B₄)`-equivariant parity-height zero-sum gauge slice `𝒳_fl`: at every fine vertex `x`,
the sum of descending spokes across all odd axes `(x μ).2 = true` vanishes. -/
public def InParityHeightZeroSumSlice {L : Fin 4 → ℕ} (a : LinkField4DEven L) : Prop :=
  ∀ x : Site4DEven L,
    (∑ μ : Fin 4, if (x μ).2 = true then (descendingSpoke a x μ false + descendingSpoke a x μ true)
      else 0) = 0

/-- Linearized plaquette exterior curl `(d a)(x, μ, ν)` on `Site4DEven L`. -/
public def curl4DEven {L : Fin 4 → ℕ} (a : LinkField4DEven L) (x : Site4DEven L)
    (μ ν : Fin 4) : ℝ :=
  a x μ + a (shiftSite4DEven x μ) ν - a (shiftSite4DEven x ν) μ - a x ν

/-- Straight factor-2 coarse link blocking `(P a)(X, μ) = a(2X, μ) + a(2X + e_μ, μ)`. -/
public def straightBlock4D {L : Fin 4 → ℕ} (a : LinkField4DEven L) (X : CoarseSite4D L)
    (μ : Fin 4) : ℝ :=
  let x0 : Site4DEven L := fun ν => (X ν, false)
  a x0 μ + a (shiftSite4DEven x0 μ) μ

/-- Adjoint curl codifferential `(d* F)(x, μ) = ∑_{ν ≠ μ} (F(x, μ, ν) - F(x - e_ν, μ, ν))`. -/
public def codiff4DEven {L : Fin 4 → ℕ} (F : Site4DEven L → Fin 4 → Fin 4 → ℝ) :
    LinkField4DEven L :=
  fun x μ => ∑ ν : Fin 4, if ν ≠ μ then (F x μ ν - F (unshiftSite4DEven x ν) μ ν) else 0

/-- Single linearized stout smearing step `(I - (1/16) d* d) a`. -/
public noncomputable def stoutStep4D {L : Fin 4 → ℕ} (a : LinkField4DEven L) : LinkField4DEven L :=
  fun x μ => a x μ - (1 / 16 : ℝ) * codiff4DEven (curl4DEven a) x μ

/-- Linearized 2-stout factor-2 blocking operator `Q a = P ((I - (1/16) d* d)² a)`. -/
public noncomputable def twoStoutBlock4D {L : Fin 4 → ℕ} (a : LinkField4DEven L) :
    CoarseSite4D L → Fin 4 → ℝ :=
  straightBlock4D (stoutStep4D (stoutStep4D a))

/-- Total fine link `ℓ²` norm squared `‖a‖₂²`. -/
public def linkNormSq4D {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (a : LinkField4DEven L) : ℝ :=
  ∑ x : Site4DEven L, ∑ μ : Fin 4, (a x μ) ^ 2

/-- Fine link `ℓ²` norm squared restricted to descending spokes from upper vertices of height `k`. -/
public def heightLayerNormSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (a : LinkField4DEven L) (k : ℕ) : ℝ :=
  ∑ x : Site4DEven L,
    if siteParityHeight x = k then
      ∑ μ : Fin 4, if (x μ).2 = true then spokePairSq a x μ else 0
    else 0

/-- Total unordered plaquette curl `ℓ²` norm squared `‖d a‖₂² = ∑_x ∑_{μ < ν} (curl a x μ ν)²`. -/
public def curlNormSq4D {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (a : LinkField4DEven L) : ℝ :=
  ∑ x : Site4DEven L, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then (curl4DEven a x μ ν) ^ 2 else 0

/-- Coarse blocked link `ℓ²` norm squared `‖B‖₂²` on `CoarseSite4D L`. -/
public def coarseNormSq4D {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (B : CoarseSite4D L → Fin 4 → ℝ) : ℝ :=
  ∑ X : CoarseSite4D L, ∑ μ : Fin 4, (B X μ) ^ 2

/-- Exact partition of total fine link `ℓ²` norm squared across the four parity-height layers
`S₁(a) + S₂(a) + S₃(a) + S₄(a) = ‖a‖₂²`. -/
public theorem linkNormSq4D_eq_sum_heightLayers {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (a : LinkField4DEven L) :
    linkNormSq4D a =
      heightLayerNormSq a 1 + heightLayerNormSq a 2 +
        heightLayerNormSq a 3 + heightLayerNormSq a 4 := by
  have h_axis : ∀ μ : Fin 4,
      (∑ y : Site4DEven L, (a y μ) ^ 2) =
        ∑ x : Site4DEven L, if (x μ).2 = true then spokePairSq a x μ else 0 := by
    intro μ
    have h_split : (∑ y : Site4DEven L, (a y μ) ^ 2) =
        (∑ y : Site4DEven L, if (y μ).2 = false then (a y μ) ^ 2 else 0) +
        (∑ y : Site4DEven L, if (y μ).2 = true then (a y μ) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      cases (y μ).2 <;> simp
    have h_false :
        (∑ y : Site4DEven L, if (y μ).2 = false then (a y μ) ^ 2 else 0) =
          ∑ x : Site4DEven L, if (x μ).2 = true then (descendingSpoke a x μ false) ^ 2 else 0 := by
      rw [← Equiv.sum_comp (shiftSite4DEvenEquiv L μ).symm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change (if ((unshiftSite4DEven x μ μ).2 = false) then (a (unshiftSite4DEven x μ) μ) ^ 2 else 0) = _
      have h_un : (unshiftSite4DEven x μ μ).2 = !(x μ).2 := by
        simp [unshiftSite4DEven, unshiftFine_snd]
      rw [h_un]
      cases (x μ).2 <;> simp [descendingSpoke]
    rw [h_split, h_false, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    cases (x μ).2 <;> simp [spokePairSq, descendingSpoke]
  have h_tot : linkNormSq4D a =
      ∑ x : Site4DEven L, ∑ μ : Fin 4, if (x μ).2 = true then spokePairSq a x μ else 0 := by
    unfold linkNormSq4D
    rw [Finset.sum_comm]
    calc
      (∑ μ : Fin 4, ∑ x : Site4DEven L, (a x μ) ^ 2)
          = ∑ μ : Fin 4, ∑ x : Site4DEven L,
              if (x μ).2 = true then spokePairSq a x μ else 0 :=
            Finset.sum_congr rfl (fun μ _ => h_axis μ)
      _ = _ := Finset.sum_comm
  rw [h_tot]
  unfold heightLayerNormSq
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hk_le : siteParityHeight x ≤ 4 := by
    unfold siteParityHeight
    exact le_trans (Finset.card_le_univ _) (by simp)
  rcases h_cases : siteParityHeight x with _ | k1
  · have h_no_odd : ∀ μ : Fin 4, (x μ).2 ≠ true := by
      intro μ hμ
      have hmem : μ ∈ Finset.univ.filter (fun ν : Fin 4 => (x ν).2 = true) := by simp [hμ]
      have hpos : 0 < siteParityHeight x := Finset.card_pos.mpr ⟨μ, hmem⟩
      omega
    simp [h_no_odd]
  · rcases k1 with _ | k2
    · simp
    · rcases k2 with _ | k3
      · simp
      · rcases k3 with _ | k4
        · simp
        · have hk4 : k4 = 0 := by omega
          subst hk4; simp

/-- Split equivalence `Site4DEven L ≃ CoarseSite4D L × (Fin 4 → Bool)`. -/
private def siteSplitEquiv (L : Fin 4 → ℕ) : Site4DEven L ≃ CoarseSite4D L × (Fin 4 → Bool) where
  toFun x := (fun μ => (x μ).1, fun μ => (x μ).2)
  invFun p μ := (p.1 μ, p.2 μ)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Height-1 exact identity: on `𝒳_fl`, the height-1 layer norm squared equals `(1/2) ‖P a‖₂²`. -/
public theorem parity_height_one_norm_eq_half_straight_block {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (a : LinkField4DEven L) (hslice : InParityHeightZeroSumSlice a) :
    heightLayerNormSq a 1 = (1 / 2 : ℝ) * coarseNormSq4D (straightBlock4D a) := by
  let x1 (X : CoarseSite4D L) (μ : Fin 4) : Site4DEven L :=
    fun ν => (X ν, decide (ν = μ))
  have hx1_term : ∀ (X : CoarseSite4D L) (μ : Fin 4),
      (∑ ν : Fin 4, if (x1 X μ ν).2 = true then spokePairSq a (x1 X μ) ν else 0) =
        (1 / 2 : ℝ) * (straightBlock4D a X μ) ^ 2 := by
    intro X μ
    have h_zero := hslice (x1 X μ)
    have h_single_zero : descendingSpoke a (x1 X μ) μ false + descendingSpoke a (x1 X μ) μ true = 0 := by
      have h_filt : (∑ ν : Fin 4, if (x1 X μ ν).2 = true then
          (descendingSpoke a (x1 X μ) ν false + descendingSpoke a (x1 X μ) ν true) else 0) =
          descendingSpoke a (x1 X μ) μ false + descendingSpoke a (x1 X μ) μ true := by
        rw [Finset.sum_eq_single μ]
        · simp [x1]
        · intro ν _ hν; simp [x1, hν]
        · simp
      linarith
    have h_sq : (∑ ν : Fin 4, if (x1 X μ ν).2 = true then spokePairSq a (x1 X μ) ν else 0) =
        spokePairSq a (x1 X μ) μ := by
      rw [Finset.sum_eq_single μ]
      · simp [x1]
      · intro ν _ hν; simp [x1, hν]
      · simp
    rw [h_sq]
    let x0 : Site4DEven L := fun ν => (X ν, false)
    have hun : unshiftSite4DEven (x1 X μ) μ = x0 := by
      funext ν
      by_cases h : ν = μ
      · subst h; simp [unshiftSite4DEven, x1, unshiftFine, x0]
      · simp [unshiftSite4DEven, x1, h, x0]
    have hsh : shiftSite4DEven x0 μ = x1 X μ := by
      funext ν
      by_cases h : ν = μ
      · subst h; simp [shiftSite4DEven, x1, shiftFine, x0]
      · simp [shiftSite4DEven, x1, h, x0]
    dsimp [spokePairSq, descendingSpoke] at h_single_zero ⊢
    rw [hun] at h_single_zero ⊢
    have h_blk : straightBlock4D a X μ = a x0 μ + a (x1 X μ) μ := by
      simp [straightBlock4D, x0, hsh]
    rw [h_blk]
    nlinarith
  unfold heightLayerNormSq coarseNormSq4D
  rw [← Equiv.sum_comp (siteSplitEquiv L).symm, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [Finset.mul_sum]
  -- For fixed `X`, sum over the 16 Boolean masks `ε : Fin 4 → Bool` reduces to the 4 height-1 masks `x1 X μ`!
  let f (ε : Fin 4 → Bool) : ℝ :=
    if siteParityHeight (fun ν => (X ν, ε ν)) = 1 then
      ∑ μ : Fin 4, if ε μ = true then spokePairSq a (fun ν => (X ν, ε ν)) μ else 0
    else 0
  change (∑ ε : Fin 4 → Bool, f ε) = ∑ μ : Fin 4, (1 / 2 : ℝ) * (straightBlock4D a X μ) ^ 2
  have h_mask_sum : (∑ ε : Fin 4 → Bool, f ε) = ∑ μ : Fin 4, f (fun ν => decide (ν = μ)) := by
    have h_singleton : ∀ ε : Fin 4 → Bool,
        siteParityHeight (fun ν => (X ν, ε ν)) = 1 →
          ∃! μ : Fin 4, ε = fun ν => decide (ν = μ) := by
      intro ε hcard
      unfold siteParityHeight at hcard
      obtain ⟨μ, hμ_set⟩ := Finset.card_eq_one.mp hcard
      refine ⟨μ, ?_, ?_⟩
      · funext ν
        have hmem : ν ∈ Finset.univ.filter (fun ρ : Fin 4 => ε ρ = true) ↔ ν = μ := by
          simp [hμ_set]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        by_cases hν : ν = μ
        · subst hν; simp [hmem.mpr rfl]
        · have hne_t : ¬ (ε ν = true) := fun ht => hν (hmem.mp ht)
          cases hε : ε ν
          · simp [hν]
          · exact False.elim (hne_t hε)
      · intro μ' hμ'
        have : (fun ν => decide (ν = μ')) μ' = true := by simp
        rw [← hμ'] at this
        have hmem : μ' ∈ Finset.univ.filter (fun ρ : Fin 4 => ε ρ = true) := by simp [this]
        rw [hμ_set] at hmem
        exact Finset.mem_singleton.mp hmem
    let ι (μ : Fin 4) : Fin 4 → Bool := fun ν => decide (ν = μ)
    have hι_inj : Function.Injective ι := by
      intro μ₁ μ₂ h12
      have : ι μ₁ μ₁ = ι μ₂ μ₁ := congrFun h12 μ₁
      simpa [ι] using this
    rw [← Finset.sum_image (f := f) (s := Finset.univ) (fun μ₁ _ μ₂ _ h => hι_inj h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun ε _ hnot => ?_)
    dsimp [f]
    by_cases h1 : siteParityHeight (fun ν => (X ν, ε ν)) = 1
    · obtain ⟨μ, hμ_eq, _⟩ := h_singleton ε h1
      exact False.elim (hnot (Finset.mem_image.mpr ⟨μ, Finset.mem_univ μ, hμ_eq.symm⟩))
    · simp [h1]
  rw [h_mask_sum]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  have h1_card : siteParityHeight (x1 X μ) = 1 := by
    unfold siteParityHeight
    have hset : (Finset.univ.filter fun ν : Fin 4 => (x1 X μ ν).2 = true) = {μ} := by
      ext ν; simp [x1]
    rw [hset, Finset.card_singleton]
  dsimp [f]
  change (if siteParityHeight (x1 X μ) = 1 then
      ∑ ν : Fin 4, if (x1 X μ ν).2 = true then spokePairSq a (x1 X μ) ν else 0 else 0) = _
  simp only [h1_card, ↓reduceIte]
  exact hx1_term X μ

/-- Sum of the four fine plaquette curls squared meeting at an odd-odd corner `(x, μ, ν)`. -/
private def quadCurlSq {L : Fin 4 → ℕ} (a : LinkField4DEven L) (x : Site4DEven L)
    (μ ν : Fin 4) : ℝ :=
  (curl4DEven a x μ ν) ^ 2 +
    (curl4DEven a (unshiftSite4DEven x μ) μ ν) ^ 2 +
    (curl4DEven a (unshiftSite4DEven x ν) μ ν) ^ 2 +
    (curl4DEven a (unshiftSite4DEven (unshiftSite4DEven x ν) μ) μ ν) ^ 2

/-- Fine plaquette curl norm squared grouped by the height `k ∈ {2, 3, 4}` of each plaquette's
unique odd-odd corner. -/
private def curlLayerSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (a : LinkField4DEven L) (k : ℕ) : ℝ :=
  ∑ x : Site4DEven L,
    if siteParityHeight x = k then
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then quadCurlSq a x μ ν else 0
    else 0

private theorem curlNormSq4D_eq_sum_curlLayers {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (a : LinkField4DEven L) :
    curlNormSq4D a = curlLayerSq a 2 + curlLayerSq a 3 + curlLayerSq a 4 := by
  have h_plane : ∀ μ ν : Fin 4, μ ≠ ν →
      (∑ y : Site4DEven L, (curl4DEven a y μ ν) ^ 2) =
        ∑ x : Site4DEven L, if (x μ).2 = true ∧ (x ν).2 = true then quadCurlSq a x μ ν else 0 := by
    intro μ ν hne
    have h4 : (∑ y : Site4DEven L, (curl4DEven a y μ ν) ^ 2) =
        (∑ y : Site4DEven L, if (y μ).2 = true ∧ (y ν).2 = true then (curl4DEven a y μ ν) ^ 2 else 0) +
        (∑ y : Site4DEven L, if (y μ).2 = false ∧ (y ν).2 = true then (curl4DEven a y μ ν) ^ 2 else 0) +
        (∑ y : Site4DEven L, if (y μ).2 = true ∧ (y ν).2 = false then (curl4DEven a y μ ν) ^ 2 else 0) +
        (∑ y : Site4DEven L, if (y μ).2 = false ∧ (y ν).2 = false then (curl4DEven a y μ ν) ^ 2 else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      cases (y μ).2 <;> cases (y ν).2 <;> simp
    have h_ft :
        (∑ y : Site4DEven L, if (y μ).2 = false ∧ (y ν).2 = true then (curl4DEven a y μ ν) ^ 2 else 0) =
          ∑ x : Site4DEven L, if (x μ).2 = true ∧ (x ν).2 = true then
            (curl4DEven a (unshiftSite4DEven x μ) μ ν) ^ 2 else 0 := by
      rw [← Equiv.sum_comp (shiftSite4DEvenEquiv L μ).symm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change (if (unshiftSite4DEven x μ μ).2 = false ∧ (unshiftSite4DEven x μ ν).2 = true then _ else 0) = _
      have hm : (unshiftSite4DEven x μ μ).2 = !(x μ).2 := by simp [unshiftSite4DEven, unshiftFine_snd]
      have hn : (unshiftSite4DEven x μ ν).2 = (x ν).2 := by simp [unshiftSite4DEven, hne.symm]
      rw [hm, hn]; cases (x μ).2 <;> cases (x ν).2 <;> simp [shiftSite4DEvenEquiv]
    have h_tf :
        (∑ y : Site4DEven L, if (y μ).2 = true ∧ (y ν).2 = false then (curl4DEven a y μ ν) ^ 2 else 0) =
          ∑ x : Site4DEven L, if (x μ).2 = true ∧ (x ν).2 = true then
            (curl4DEven a (unshiftSite4DEven x ν) μ ν) ^ 2 else 0 := by
      rw [← Equiv.sum_comp (shiftSite4DEvenEquiv L ν).symm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change (if (unshiftSite4DEven x ν μ).2 = true ∧ (unshiftSite4DEven x ν ν).2 = false then _ else 0) = _
      have hm : (unshiftSite4DEven x ν μ).2 = (x μ).2 := by simp [unshiftSite4DEven, hne]
      have hn : (unshiftSite4DEven x ν ν).2 = !(x ν).2 := by simp [unshiftSite4DEven, unshiftFine_snd]
      rw [hm, hn]; cases (x μ).2 <;> cases (x ν).2 <;> simp [shiftSite4DEvenEquiv]
    have h_ff :
        (∑ y : Site4DEven L, if (y μ).2 = false ∧ (y ν).2 = false then (curl4DEven a y μ ν) ^ 2 else 0) =
          ∑ x : Site4DEven L, if (x μ).2 = true ∧ (x ν).2 = true then
            (curl4DEven a (unshiftSite4DEven (unshiftSite4DEven x ν) μ) μ ν) ^ 2 else 0 := by
      rw [← Equiv.sum_comp ((shiftSite4DEvenEquiv L ν).symm.trans (shiftSite4DEvenEquiv L μ).symm)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      let y := unshiftSite4DEven (unshiftSite4DEven x ν) μ
      change (if (y μ).2 = false ∧ (y ν).2 = false then (curl4DEven a y μ ν) ^ 2 else 0) = _
      have hm : (y μ).2 = !(x μ).2 := by simp [y, unshiftSite4DEven, unshiftFine_snd, hne]
      have hn : (y ν).2 = !(x ν).2 := by simp [y, unshiftSite4DEven, unshiftFine_snd, hne.symm]
      rw [hm, hn]; cases (x μ).2 <;> cases (x ν).2 <;> simp [y]
    rw [h4, h_ft, h_tf, h_ff]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : (x μ).2 = true ∧ (x ν).2 = true
    · simp [h, quadCurlSq]
    · simp [h]
  have h_tot : curlNormSq4D a =
      ∑ x : Site4DEven L, ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then quadCurlSq a x μ ν else 0 := by
    unfold curlNormSq4D
    rw [Finset.sum_comm]
    calc
      (∑ μ : Fin 4, ∑ x : Site4DEven L, ∑ ν : Fin 4, if μ < ν then (curl4DEven a x μ ν) ^ 2 else 0)
          = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : Site4DEven L, if μ < ν then (curl4DEven a x μ ν) ^ 2 else 0 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ x : Site4DEven L,
            if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then quadCurlSq a x μ ν else 0 := by
            refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
            by_cases hlt : μ < ν
            · simp only [hlt, true_and]
              exact h_plane μ ν (ne_of_lt hlt)
            · simp [hlt]
      _ = ∑ μ : Fin 4, ∑ x : Site4DEven L, ∑ ν : Fin 4,
            if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then quadCurlSq a x μ ν else 0 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [h_tot]
  unfold curlLayerSq
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hk_le : siteParityHeight x ≤ 4 := by
    unfold siteParityHeight; exact le_trans (Finset.card_le_univ _) (by simp)
  have h_lt2 : siteParityHeight x < 2 →
      ∀ μ ν : Fin 4, ¬ (μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true) := by
    intro hlt2 μ ν ⟨hμν, hμ, hν⟩
    have hsub : ({μ, ν} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun ρ : Fin 4 => (x ρ).2 = true) := by
      intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρ'
      · simp [hμ]
      · rw [Finset.mem_singleton.mp hρ']; simp [hν]
    have hcard2 : 2 ≤ siteParityHeight x := by
      have hc : ({μ, ν} : Finset (Fin 4)).card = 2 := Finset.card_pair (ne_of_lt hμν)
      rw [← hc]; exact Finset.card_le_card hsub
    omega
  rcases h_c : siteParityHeight x with _ | _ | _ | _ | k4
  · have h0 := h_lt2 (by omega); simp [h0]
  · have h1 := h_lt2 (by omega); simp [h1]
  · simp
  · simp
  · have hk4 : k4 = 0 := by omega
    subst hk4; simp

private theorem three_term_sq_bound (c e1 e2 t : ℝ) (ht : 0 < t) :
    (c + e1 + e2) ^ 2 ≤ (1 + t) * c ^ 2 + 2 * (1 + 1 / t) * (e1 ^ 2 + e2 ^ 2) := by
  have h1 : 0 ≤ t * c ^ 2 - 2 * c * (e1 + e2) + (1 / t) * (e1 + e2) ^ 2 := by
    have hmul : t * (t * c ^ 2 - 2 * c * (e1 + e2) + (1 / t) * (e1 + e2) ^ 2) =
        (t * c - (e1 + e2)) ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg (t * c - (e1 + e2)), hmul]
  have h2 : (e1 + e2) ^ 2 ≤ 2 * (e1 ^ 2 + e2 ^ 2) := by nlinarith [sq_nonneg (e1 - e2)]
  have h1t : 0 ≤ 1 + 1 / t := by positivity
  nlinarith

/-- Single parity-height step inequality (`k ∈ {2, 3, 4}`, `t > 0`):
`(2k - 2) S_k(a) ≤ (1 + t) D_k(a) + 4 (1 + 1/t) (5 - k) S_{k-1}(a)`. -/
private theorem parity_height_step_bound {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (a : LinkField4DEven L)
    (hslice : InParityHeightZeroSumSlice a) (k : ℕ) (hk_lo : 2 ≤ k) (hk_hi : k ≤ 4)
    (t : ℝ) (ht : 0 < t) :
    (2 * (k : ℝ) - 2) * heightLayerNormSq a k ≤
      (1 + t) * curlLayerSq a k +
        4 * (1 + 1 / t) * (5 - (k : ℝ)) * heightLayerNormSq a (k - 1) := by
  let spokeDiffQuad (x : Site4DEven L) (μ ν : Fin 4) : ℝ :=
    (descendingSpoke a x μ false - descendingSpoke a x ν false) ^ 2 +
      (descendingSpoke a x μ false - descendingSpoke a x ν true) ^ 2 +
      (descendingSpoke a x μ true - descendingSpoke a x ν false) ^ 2 +
      (descendingSpoke a x μ true - descendingSpoke a x ν true) ^ 2
  have h_oct : (2 * (k : ℝ) - 2) * heightLayerNormSq a k ≤
      ∑ x : Site4DEven L,
        if siteParityHeight x = k then
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then spokeDiffQuad x μ ν else 0
        else 0 := by
    unfold heightLayerNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    by_cases hk : siteParityHeight x = k
    · simp only [hk, ↓reduceIte]
      have hcard : ((Finset.univ.filter fun μ : Fin 4 => (x μ).2 = true).card : ℝ) = (k : ℝ) := by
        exact_mod_cast hk
      have ho := octahedral_zero_sum_spoke_filtered (fun μ => (x μ).2)
        (fun μ σ => descendingSpoke a x μ σ) (hslice x)
      rw [hcard] at ho
      simpa [spokePairSq, spokeDiffQuad] using ho
    · simp [hk]
  have h_quad_pt : ∀ (x : Site4DEven L) (μ ν : Fin 4), μ ≠ ν →
      spokeDiffQuad x μ ν ≤ (1 + t) * quadCurlSq a x μ ν +
        2 * (1 + 1 / t) * (spokePairSq a (shiftSite4DEven x μ) ν +
          spokePairSq a (unshiftSite4DEven x μ) ν +
          spokePairSq a (shiftSite4DEven x ν) μ +
          spokePairSq a (unshiftSite4DEven x ν) μ) := by
    intro x μ ν hne
    have id_tt : descendingSpoke a x μ true - descendingSpoke a x ν true =
        curl4DEven a x μ ν + (-descendingSpoke a (shiftSite4DEven x μ) ν true) +
          descendingSpoke a (shiftSite4DEven x ν) μ true := by
      simp [descendingSpoke, curl4DEven]; ring
    have id_ft : descendingSpoke a x μ false - descendingSpoke a x ν true =
        (-curl4DEven a (unshiftSite4DEven x μ) μ ν) +
          (-descendingSpoke a (unshiftSite4DEven x μ) ν true) +
          descendingSpoke a (shiftSite4DEven x ν) μ false := by
      have hsh : shiftSite4DEven (unshiftSite4DEven x μ) ν =
          unshiftSite4DEven (shiftSite4DEven x ν) μ := shift_unshift_comm x hne
      simp [descendingSpoke, curl4DEven, shift_unshift_site, hsh]; ring
    have id_tf : descendingSpoke a x μ true - descendingSpoke a x ν false =
        (-curl4DEven a (unshiftSite4DEven x ν) μ ν) +
          (-descendingSpoke a (shiftSite4DEven x μ) ν false) +
          descendingSpoke a (unshiftSite4DEven x ν) μ true := by
      have hsh : shiftSite4DEven (unshiftSite4DEven x ν) μ =
          unshiftSite4DEven (shiftSite4DEven x μ) ν := shift_unshift_comm x hne.symm
      simp [descendingSpoke, curl4DEven, shift_unshift_site, hsh]; ring
    have id_ff : descendingSpoke a x μ false - descendingSpoke a x ν false =
        curl4DEven a (unshiftSite4DEven (unshiftSite4DEven x ν) μ) μ ν +
          (-descendingSpoke a (unshiftSite4DEven x μ) ν false) +
          descendingSpoke a (unshiftSite4DEven x ν) μ false := by
      have huu : unshiftSite4DEven (unshiftSite4DEven x ν) μ =
          unshiftSite4DEven (unshiftSite4DEven x μ) ν := unshift_unshift_comm x hne.symm
      have h1 : shiftSite4DEven (unshiftSite4DEven (unshiftSite4DEven x ν) μ) μ =
          unshiftSite4DEven x ν := shift_unshift_site _ _
      have h2 : shiftSite4DEven (unshiftSite4DEven (unshiftSite4DEven x ν) μ) ν =
          unshiftSite4DEven x μ := by rw [huu, shift_unshift_site]
      dsimp [descendingSpoke, curl4DEven]
      rw [h1, h2, ← huu]
      ring
    dsimp [spokeDiffQuad, quadCurlSq, spokePairSq]
    have b1 := three_term_sq_bound (curl4DEven a x μ ν)
      (-descendingSpoke a (shiftSite4DEven x μ) ν true)
      (descendingSpoke a (shiftSite4DEven x ν) μ true) t ht
    have b2 := three_term_sq_bound (-curl4DEven a (unshiftSite4DEven x μ) μ ν)
      (-descendingSpoke a (unshiftSite4DEven x μ) ν true)
      (descendingSpoke a (shiftSite4DEven x ν) μ false) t ht
    have b3 := three_term_sq_bound (-curl4DEven a (unshiftSite4DEven x ν) μ ν)
      (-descendingSpoke a (shiftSite4DEven x μ) ν false)
      (descendingSpoke a (unshiftSite4DEven x ν) μ true) t ht
    have b4 := three_term_sq_bound (curl4DEven a (unshiftSite4DEven (unshiftSite4DEven x ν) μ) μ ν)
      (-descendingSpoke a (unshiftSite4DEven x μ) ν false)
      (descendingSpoke a (unshiftSite4DEven x ν) μ false) t ht
    rw [← id_tt] at b1; rw [← id_ft] at b2; rw [← id_tf] at b3; rw [← id_ff] at b4
    linarith
  let nbrTerm (x : Site4DEven L) (μ ν : Fin 4) : ℝ :=
    spokePairSq a (shiftSite4DEven x μ) ν + spokePairSq a (unshiftSite4DEven x μ) ν
  have h_nbr_sum :
      (∑ x : Site4DEven L,
        if siteParityHeight x = k then
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then
              (nbrTerm x μ ν + nbrTerm x ν μ)
            else 0
        else 0) = 2 * (5 - (k : ℝ)) * heightLayerNormSq a (k - 1) := by
    have h_sym : ∀ x : Site4DEven L,
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then (nbrTerm x μ ν + nbrTerm x ν μ) else 0) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ ≠ ν ∧ (x μ).2 = true ∧ (x ν).2 = true then nbrTerm x μ ν else 0 := by
      intro x
      have h_dist : (∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then (nbrTerm x μ ν + nbrTerm x ν μ) else 0) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then nbrTerm x μ ν else 0) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then nbrTerm x ν μ else 0) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
        by_cases h : μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true <;> simp [h]
      rw [h_dist]
      have h_swap :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then nbrTerm x ν μ else 0) =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            if ν < μ ∧ (x μ).2 = true ∧ (x ν).2 = true then nbrTerm x μ ν else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
        by_cases h : ν < μ ∧ (x ν).2 = true ∧ (x μ).2 = true
        · rcases h with ⟨h1, h2, h3⟩; simp only [h1, h2, h3, and_self, ↓reduceIte]
        · have h' : ¬ (ν < μ ∧ (x μ).2 = true ∧ (x ν).2 = true) := by tauto
          simp [h, h']
      rw [h_swap]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
      rcases lt_trichotomy μ ν with hlt | rfl | hgt
      · have hne : μ ≠ ν := ne_of_lt hlt
        have hng : ¬ ν < μ := not_lt.mpr (le_of_lt hlt)
        by_cases hp : (x μ).2 = true ∧ (x ν).2 = true <;> simp [hlt, hne, hng, hp]
      · simp
      · have hne : μ ≠ ν := ne_of_gt hgt
        have hnl : ¬ μ < ν := not_lt.mpr (le_of_lt hgt)
        by_cases hp : (x μ).2 = true ∧ (x ν).2 = true <;> simp [hgt, hne, hnl, hp]
    have h_step1 :
        (∑ x : Site4DEven L,
          if siteParityHeight x = k then
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then (nbrTerm x μ ν + nbrTerm x ν μ) else 0
          else 0) =
        ∑ μ : Fin 4, ∑ x : Site4DEven L,
          if siteParityHeight x = k ∧ (x μ).2 = true then
            ∑ ν : Fin 4, if μ ≠ ν ∧ (x ν).2 = true then nbrTerm x μ ν else 0
          else 0 := by
      calc
        _ = ∑ x : Site4DEven L,
              if siteParityHeight x = k then
                ∑ μ : Fin 4, ∑ ν : Fin 4,
                  if μ ≠ ν ∧ (x μ).2 = true ∧ (x ν).2 = true then nbrTerm x μ ν else 0
              else 0 := Finset.sum_congr rfl (fun x _ => by by_cases hk : siteParityHeight x = k <;> simp [hk, h_sym x])
        _ = ∑ x : Site4DEven L, ∑ μ : Fin 4,
              if siteParityHeight x = k ∧ (x μ).2 = true then
                ∑ ν : Fin 4, if μ ≠ ν ∧ (x ν).2 = true then nbrTerm x μ ν else 0
              else 0 := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases hk : siteParityHeight x = k
              · simp only [hk, true_and, ↓reduceIte]
                refine Finset.sum_congr rfl (fun μ _ => ?_)
                by_cases hμ : (x μ).2 = true <;> simp [hμ]
              · simp only [hk, false_and, ↓reduceIte]; symm; exact Finset.sum_const_zero
        _ = _ := Finset.sum_comm
    rw [h_step1]
    have h_per_mu : ∀ μ : Fin 4,
        (∑ x : Site4DEven L,
          if siteParityHeight x = k ∧ (x μ).2 = true then
            ∑ ν : Fin 4, if μ ≠ ν ∧ (x ν).2 = true then nbrTerm x μ ν else 0
          else 0) =
        2 * ∑ z : Site4DEven L,
          if siteParityHeight z = k - 1 ∧ (z μ).2 = false then
            ∑ ν : Fin 4, if (z ν).2 = true then spokePairSq a z ν else 0
          else 0 := by
      intro μ
      dsimp [nbrTerm]
      have h_sh :
          (∑ x : Site4DEven L,
            if siteParityHeight x = k ∧ (x μ).2 = true then
              ∑ ν : Fin 4, if μ ≠ ν ∧ (x ν).2 = true then spokePairSq a (shiftSite4DEven x μ) ν else 0
            else 0) =
          ∑ z : Site4DEven L,
            if siteParityHeight z = k - 1 ∧ (z μ).2 = false then
              ∑ ν : Fin 4, if (z ν).2 = true then spokePairSq a z ν else 0
            else 0 := by
        rw [← Equiv.sum_comp (shiftSite4DEvenEquiv L μ).symm]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        dsimp only [shiftSite4DEvenEquiv, Equiv.coe_fn_symm_mk]
        have h_s : shiftSite4DEven (unshiftSite4DEven z μ) μ = z := shift_unshift_site z μ
        have h_m : (unshiftSite4DEven z μ μ).2 = !(z μ).2 := by simp [unshiftSite4DEven, unshiftFine_snd]
        by_cases hz : (z μ).2 = false
        · have hh := (height_of_shift_false z μ hz).2
          have hk_iff : siteParityHeight (unshiftSite4DEven z μ) = k ↔ siteParityHeight z = k - 1 := by omega
          simp only [h_m, hz, Bool.not_false, and_true, h_s, hk_iff]
          by_cases hk' : siteParityHeight z = k - 1
          · simp only [hk', ↓reduceIte]
            refine Finset.sum_congr rfl (fun ν _ => ?_)
            by_cases hμν : μ = ν
            · subst hμν; simp [hz]
            · have hν_eq : (unshiftSite4DEven z μ ν).2 = (z ν).2 := by simp [unshiftSite4DEven, Ne.symm hμν]
              simp [hμν, hν_eq]
          · simp [hk']
        · have hzt : (z μ).2 = true := by cases hb : (z μ).2 <;> simp_all
          simp [h_m, hzt]
      have h_un :
          (∑ x : Site4DEven L,
            if siteParityHeight x = k ∧ (x μ).2 = true then
              ∑ ν : Fin 4, if μ ≠ ν ∧ (x ν).2 = true then spokePairSq a (unshiftSite4DEven x μ) ν else 0
            else 0) =
          ∑ z : Site4DEven L,
            if siteParityHeight z = k - 1 ∧ (z μ).2 = false then
              ∑ ν : Fin 4, if (z ν).2 = true then spokePairSq a z ν else 0
            else 0 := by
        rw [← Equiv.sum_comp (shiftSite4DEvenEquiv L μ)]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        dsimp only [shiftSite4DEvenEquiv, Equiv.coe_fn_mk]
        have h_u : unshiftSite4DEven (shiftSite4DEven z μ) μ = z := unshift_shift_site z μ
        have h_m : (shiftSite4DEven z μ μ).2 = !(z μ).2 := by simp [shiftSite4DEven, shiftFine_snd]
        by_cases hz : (z μ).2 = false
        · have hh := (height_of_shift_false z μ hz).1
          have hk_iff : siteParityHeight (shiftSite4DEven z μ) = k ↔ siteParityHeight z = k - 1 := by omega
          simp only [h_m, hz, Bool.not_false, and_true, h_u, hk_iff]
          by_cases hk' : siteParityHeight z = k - 1
          · simp only [hk', ↓reduceIte]
            refine Finset.sum_congr rfl (fun ν _ => ?_)
            by_cases hμν : μ = ν
            · subst hμν; simp [hz]
            · have hν_eq : (shiftSite4DEven z μ ν).2 = (z ν).2 := by simp [shiftSite4DEven, Ne.symm hμν]
              simp [hμν, hν_eq]
          · simp [hk']
        · have hzt : (z μ).2 = true := by cases hb : (z μ).2 <;> simp_all
          simp [h_m, hzt]
      have h_split_sum :
          (∑ x : Site4DEven L,
            if siteParityHeight x = k ∧ (x μ).2 = true then
              ∑ ν : Fin 4, if μ ≠ ν ∧ (x ν).2 = true then
                (spokePairSq a (shiftSite4DEven x μ) ν + spokePairSq a (unshiftSite4DEven x μ) ν)
              else 0
            else 0) =
          (∑ x : Site4DEven L,
            if siteParityHeight x = k ∧ (x μ).2 = true then
              ∑ ν : Fin 4, if μ ≠ ν ∧ (x ν).2 = true then spokePairSq a (shiftSite4DEven x μ) ν else 0
            else 0) +
          (∑ x : Site4DEven L,
            if siteParityHeight x = k ∧ (x μ).2 = true then
              ∑ ν : Fin 4, if μ ≠ ν ∧ (x ν).2 = true then spokePairSq a (unshiftSite4DEven x μ) ν else 0
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases h : siteParityHeight x = k ∧ (x μ).2 = true
        · rcases h with ⟨h1, h2⟩
          simp only [h1, h2, and_self, ↓reduceIte]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun ν _ => ?_)
          by_cases hν : μ ≠ ν ∧ (x ν).2 = true
          · rcases hν with ⟨hν1, hν2⟩; simp [hν1, hν2]
          · simp [hν]
        · simp [h]
      linarith
    calc
      (∑ μ : Fin 4, ∑ x : Site4DEven L,
          if siteParityHeight x = k ∧ (x μ).2 = true then
            ∑ ν : Fin 4, if μ ≠ ν ∧ (x ν).2 = true then nbrTerm x μ ν else 0
          else 0)
          = ∑ μ : Fin 4, (2 * ∑ z : Site4DEven L,
              if siteParityHeight z = k - 1 ∧ (z μ).2 = false then
                ∑ ν : Fin 4, if (z ν).2 = true then spokePairSq a z ν else 0
              else 0) := Finset.sum_congr rfl (fun μ _ => h_per_mu μ)
      _ = 2 * ∑ z : Site4DEven L, ∑ μ : Fin 4,
            if siteParityHeight z = k - 1 ∧ (z μ).2 = false then
              ∑ ν : Fin 4, if (z ν).2 = true then spokePairSq a z ν else 0
            else 0 := by
            rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
      _ = 2 * (5 - (k : ℝ)) * heightLayerNormSq a (k - 1) := by
            unfold heightLayerNormSq
            rw [mul_assoc]; congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun z _ => ?_)
            by_cases hk1 : siteParityHeight z = k - 1
            · simp only [hk1, true_and, ↓reduceIte]
              let S_z := ∑ ν : Fin 4, if (z ν).2 = true then spokePairSq a z ν else 0
              change (∑ μ : Fin 4, if (z μ).2 = false then S_z else 0) = (5 - (k : ℝ)) * S_z
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 1
              have h_comp : (Finset.univ.filter fun μ : Fin 4 => (z μ).2 = false).card +
                  (Finset.univ.filter fun μ : Fin 4 => (z μ).2 = true).card = 4 := by
                have h_eq : (Finset.univ.filter fun μ : Fin 4 => (z μ).2 = false) =
                    (Finset.univ.filter fun μ : Fin 4 => ¬ ((z μ).2 = true)) := by
                  ext μ; cases (z μ).2 <;> simp
                rw [h_eq, add_comm]
                simpa using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
                  (p := fun μ : Fin 4 => (z μ).2 = true))
              have h_false_card : (Finset.univ.filter fun μ : Fin 4 => (z μ).2 = false).card = 5 - k := by
                unfold siteParityHeight at hk1
                omega
              rw [h_false_card, Nat.cast_sub (by omega)]
              norm_num
            · simp [hk1]
  have h_mid :
      (∑ x : Site4DEven L,
        if siteParityHeight x = k then
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then spokeDiffQuad x μ ν else 0
        else 0) ≤
      (1 + t) * curlLayerSq a k +
        2 * (1 + 1 / t) *
          (∑ x : Site4DEven L,
            if siteParityHeight x = k then
              ∑ μ : Fin 4, ∑ ν : Fin 4,
                if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then (nbrTerm x μ ν + nbrTerm x ν μ) else 0
            else 0) := by
    unfold curlLayerSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    by_cases hk : siteParityHeight x = k
    · simp only [hk, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun μ _ => Finset.sum_le_sum (fun ν _ => ?_))
      by_cases hc : μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true
      · have hL : (if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then spokeDiffQuad x μ ν else 0) = spokeDiffQuad x μ ν := by simp [hc]
        have hR1 : (if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then quadCurlSq a x μ ν else 0) = quadCurlSq a x μ ν := by simp [hc]
        have hR2 : (if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then nbrTerm x μ ν + nbrTerm x ν μ else 0) = nbrTerm x μ ν + nbrTerm x ν μ := by simp [hc]
        rw [hL, hR1, hR2]
        have hpt := h_quad_pt x μ ν (ne_of_lt hc.1)
        dsimp [nbrTerm]
        linarith
      · simp [hc]
    · simp [hk]
  rw [h_nbr_sum] at h_mid
  linarith

/-- All-volume real-space straight-block anchored Poincaré coercivity on `𝒳_fl`:
`‖a‖₂² ≤ (43 / 2) (‖d a‖₂² + ‖P a‖₂²)` for every periodic 4-torus `(2 L_μ)` (`L_μ ≥ 1`). -/
public theorem parity_height_straight_block_poincare_bound {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (a : LinkField4DEven L) (hslice : InParityHeightZeroSumSlice a) :
    linkNormSq4D a ≤
      (21 : ℝ) * curlNormSq4D a + (43 / 2 : ℝ) * coarseNormSq4D (straightBlock4D a) := by
  have h1 := parity_height_one_norm_eq_half_straight_block a hslice
  have h2 := parity_height_step_bound a hslice 2 (by omega) (by omega) 6 (by norm_num)
  have h3 := parity_height_step_bound a hslice 3 (by omega) (by omega) 4 (by norm_num)
  have h4 := parity_height_step_bound a hslice 4 (by omega) (by omega) 2 (by norm_num)
  have h_links := linkNormSq4D_eq_sum_heightLayers a
  have h_curls := curlNormSq4D_eq_sum_curlLayers a
  have hD_nn : ∀ r : ℕ, 0 ≤ curlLayerSq a r := by
    intro r
    unfold curlLayerSq
    refine Finset.sum_nonneg (fun x _ => ?_)
    by_cases hr : siteParityHeight x = r
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_nonneg (fun μ _ => Finset.sum_nonneg (fun ν _ => ?_))
      by_cases hc : μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true
      · have : (if μ < ν ∧ (x μ).2 = true ∧ (x ν).2 = true then quadCurlSq a x μ ν else 0) = quadCurlSq a x μ ν := by simp [hc]
        rw [this]; unfold quadCurlSq; positivity
      · simp [hc]
    · simp [hr]
  have hD2_nn := hD_nn 2
  have hD3_nn := hD_nn 3
  have hD4_nn := hD_nn 4
  norm_num at h2 h3 h4
  linarith



/-! ### Section 1B: 2-Stout vs. Straight-Block Curl Bound & Multi-Component Lie-Algebra Coercivity -/

/-- Unordered `ℓ²` norm squared of an antisymmetric 2-form `F` on `Site4DEven L`. -/
public def twoFormNormSq4D {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (F : Site4DEven L → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ x : Site4DEven L, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then (F x μ ν) ^ 2 else 0

private theorem curl4DEven_norm_le_24 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (v : LinkField4DEven L) :
    curlNormSq4D v ≤ 24 * linkNormSq4D v := by
  have h_pt : ∀ (x : Site4DEven L) (μ ν : Fin 4),
      (curl4DEven v x μ ν) ^ 2 ≤
        4 * ((v x μ) ^ 2 + (v (shiftSite4DEven x μ) ν) ^ 2 +
          (v (shiftSite4DEven x ν) μ) ^ 2 + (v x ν) ^ 2) := by
    intro x μ ν
    unfold curl4DEven
    nlinarith [
      sq_nonneg (v x μ - v (shiftSite4DEven x μ) ν),
      sq_nonneg (v x μ + v (shiftSite4DEven x ν) μ),
      sq_nonneg (v x μ + v x ν),
      sq_nonneg (v (shiftSite4DEven x μ) ν + v (shiftSite4DEven x ν) μ),
      sq_nonneg (v (shiftSite4DEven x μ) ν + v x ν),
      sq_nonneg (v (shiftSite4DEven x ν) μ - v x ν)]
  have h_sh : ∀ (μ ν : Fin 4),
      (∑ x : Site4DEven L, (v (shiftSite4DEven x μ) ν) ^ 2) = ∑ x : Site4DEven L, (v x ν) ^ 2 := by
    intro μ ν
    exact Equiv.sum_comp (shiftSite4DEvenEquiv L μ) (fun x => (v x ν) ^ 2)
  unfold curlNormSq4D
  calc
    (∑ x : Site4DEven L, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (curl4DEven v x μ ν) ^ 2 else 0)
        ≤ ∑ x : Site4DEven L, ∑ μ : Fin 4, ∑ ν : Fin 4,
            if μ < ν then
              4 * ((v x μ) ^ 2 + (v (shiftSite4DEven x μ) ν) ^ 2 +
                (v (shiftSite4DEven x ν) μ) ^ 2 + (v x ν) ^ 2)
            else 0 := by
          refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun μ _ => Finset.sum_le_sum (fun ν _ => ?_)))
          by_cases h : μ < ν
          · simp only [h, ↓reduceIte]; exact h_pt x μ ν
          · simp [h]
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν then
            4 * ((∑ x : Site4DEven L, (v x μ) ^ 2) + (∑ x : Site4DEven L, (v x ν) ^ 2) +
              (∑ x : Site4DEven L, (v x μ) ^ 2) + (∑ x : Site4DEven L, (v x ν) ^ 2))
          else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun μ _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ν _ => ?_)
          by_cases h : μ < ν
          · simp only [h, ↓reduceIte, ← Finset.mul_sum, Finset.sum_add_distrib, h_sh]
          · simp [h]
    _ = 24 * linkNormSq4D v := by
          unfold linkNormSq4D
          simp only [Fin.sum_univ_four, Finset.sum_add_distrib]
          norm_num
          ring

private theorem sq_three_diff_le_six (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    ((a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃)) ^ 2 ≤
      6 * ((a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + (a₃ ^ 2 + b₃ ^ 2)) := by
  nlinarith [
    sq_nonneg (a₁ + b₁), sq_nonneg (a₂ + b₂), sq_nonneg (a₃ + b₃),
    sq_nonneg ((a₁ - b₁) - (a₂ - b₂)),
    sq_nonneg ((a₁ - b₁) - (a₃ - b₃)),
    sq_nonneg ((a₂ - b₂) - (a₃ - b₃))]

private theorem codiff4DEven_norm_le_24 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (F : Site4DEven L → Fin 4 → Fin 4 → ℝ)
    (hanti : ∀ x μ ν, F x ν μ = -F x μ ν) :
    linkNormSq4D (codiff4DEven F) ≤ 24 * twoFormNormSq4D F := by
  have h_pt : ∀ (x : Site4DEven L) (μ : Fin 4),
      (codiff4DEven F x μ) ^ 2 ≤
        6 * ∑ ν : Fin 4, if ν ≠ μ then ((F x μ ν) ^ 2 + (F (unshiftSite4DEven x ν) μ ν) ^ 2) else 0 := by
    intro x μ
    fin_cases μ
    · dsimp [codiff4DEven]; simp only [Fin.sum_univ_four]; norm_num
      simpa [add_assoc] using sq_three_diff_le_six
        (F x 0 1) (F (unshiftSite4DEven x 1) 0 1)
        (F x 0 2) (F (unshiftSite4DEven x 2) 0 2)
        (F x 0 3) (F (unshiftSite4DEven x 3) 0 3)
    · dsimp [codiff4DEven]; simp only [Fin.sum_univ_four]; norm_num
      simpa [add_assoc] using sq_three_diff_le_six
        (F x 1 0) (F (unshiftSite4DEven x 0) 1 0)
        (F x 1 2) (F (unshiftSite4DEven x 2) 1 2)
        (F x 1 3) (F (unshiftSite4DEven x 3) 1 3)
    · dsimp [codiff4DEven]; simp only [Fin.sum_univ_four]; norm_num
      simpa [add_assoc] using sq_three_diff_le_six
        (F x 2 0) (F (unshiftSite4DEven x 0) 2 0)
        (F x 2 1) (F (unshiftSite4DEven x 1) 2 1)
        (F x 2 3) (F (unshiftSite4DEven x 3) 2 3)
    · dsimp [codiff4DEven]; simp only [Fin.sum_univ_four]; norm_num
      simpa [add_assoc] using sq_three_diff_le_six
        (F x 3 0) (F (unshiftSite4DEven x 0) 3 0)
        (F x 3 1) (F (unshiftSite4DEven x 1) 3 1)
        (F x 3 2) (F (unshiftSite4DEven x 2) 3 2)
  have h_un : ∀ (μ ν : Fin 4),
      (∑ x : Site4DEven L, (F (unshiftSite4DEven x ν) μ ν) ^ 2) = ∑ x : Site4DEven L, (F x μ ν) ^ 2 := by
    intro μ ν
    exact Equiv.sum_comp (shiftSite4DEvenEquiv L ν).symm (fun x => (F x μ ν) ^ 2)
  unfold linkNormSq4D
  calc
    (∑ x : Site4DEven L, ∑ μ : Fin 4, (codiff4DEven F x μ) ^ 2)
        ≤ ∑ x : Site4DEven L, ∑ μ : Fin 4,
            6 * ∑ ν : Fin 4, if ν ≠ μ then ((F x μ ν) ^ 2 + (F (unshiftSite4DEven x ν) μ ν) ^ 2) else 0 :=
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun μ _ => h_pt x μ))
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4,
          if ν ≠ μ then 12 * (∑ x : Site4DEven L, (F x μ ν) ^ 2) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun μ _ => ?_)
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ν _ => ?_)
          by_cases h : ν = μ
          · subst h; simp
          · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, h_un]
            ring
    _ = 24 * twoFormNormSq4D F := by
          unfold twoFormNormSq4D
          have h_sq_sym : ∀ (x : Site4DEven L) (μ ν : Fin 4), (F x ν μ) ^ 2 = (F x μ ν) ^ 2 := by
            intro x μ ν; rw [hanti x μ ν]; ring
          rw [Finset.mul_sum]
          simp only [Fin.sum_univ_four]
          norm_num
          simp only [← Finset.mul_sum]
          simp_rw [h_sq_sym _ 0 1, h_sq_sym _ 0 2, h_sq_sym _ 0 3,
                   h_sq_sym _ 1 2, h_sq_sym _ 1 3, h_sq_sym _ 2 3]
          simp only [Finset.sum_add_distrib]
          ring

private theorem straightBlock4D_norm_le_two {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (w : LinkField4DEven L) :
    coarseNormSq4D (straightBlock4D w) ≤ 2 * linkNormSq4D w := by
  unfold coarseNormSq4D linkNormSq4D
  rw [← Equiv.sum_comp (siteSplitEquiv L).symm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum (fun X _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun μ _ => ?_)
  let ε0 : Fin 4 → Bool := fun _ => false
  let ε1 : Fin 4 → Bool := fun ν => decide (ν = μ)
  have hne : ε0 ≠ ε1 := by
    intro h
    have : ε0 μ = ε1 μ := congrFun h μ
    simp [ε0, ε1] at this
  have hsub : ({ε0, ε1} : Finset (Fin 4 → Bool)) ⊆ Finset.univ := Finset.subset_univ _
  have h_pair :
      (w (fun ν => (X ν, false)) μ) ^ 2 + (w (shiftSite4DEven (fun ν => (X ν, false)) μ) μ) ^ 2 ≤
        ∑ ε : Fin 4 → Bool, (w (fun ν => (X ν, ε ν)) μ) ^ 2 := by
    have hsh : shiftSite4DEven (fun ν => (X ν, false)) μ = (fun ν => (X ν, ε1 ν)) := by
      funext ν
      by_cases h : ν = μ
      · subst h; simp [shiftSite4DEven, shiftFine, ε1]
      · simp [shiftSite4DEven, h, ε1]
    rw [hsh]
    calc
      (w (fun ν => (X ν, ε0 ν)) μ) ^ 2 + (w (fun ν => (X ν, ε1 ν)) μ) ^ 2
          = ∑ ε ∈ ({ε0, ε1} : Finset (Fin 4 → Bool)), (w (fun ν => (X ν, ε ν)) μ) ^ 2 := by
            rw [Finset.sum_pair hne]
      _ ≤ ∑ ε : Fin 4 → Bool, (w (fun ν => (X ν, ε ν)) μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have h_cs : (straightBlock4D w X μ) ^ 2 ≤
      2 * ((w (fun ν => (X ν, false)) μ) ^ 2 +
        (w (shiftSite4DEven (fun ν => (X ν, false)) μ) μ) ^ 2) := by
    unfold straightBlock4D
    nlinarith [sq_nonneg (w (fun ν => (X ν, false)) μ - w (shiftSite4DEven (fun ν => (X ν, false)) μ) μ)]
  change (straightBlock4D w X μ) ^ 2 ≤ 2 * ∑ ε : Fin 4 → Bool, (w (fun ν => (X ν, ε ν)) μ) ^ 2
  linarith

/-- Real-space 2-stout vs. straight-block perturbation bound:
`‖Q a - P a‖₂² ≤ (147 / 64) ‖d a‖₂²` for every 1-form `a` on any even periodic 4-torus. -/
public theorem two_stout_minus_straight_block_curl_bound {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (a : LinkField4DEven L) :
    coarseNormSq4D (fun X μ => twoStoutBlock4D a X μ - straightBlock4D a X μ) ≤
      (147 / 64 : ℝ) * curlNormSq4D a := by
  let h1 : LinkField4DEven L := codiff4DEven (curl4DEven a)
  let G : Site4DEven L → Fin 4 → Fin 4 → ℝ :=
    fun x μ ν => curl4DEven a x μ ν - (1 / 32 : ℝ) * curl4DEven h1 x μ ν
  let w : LinkField4DEven L := fun x μ => stoutStep4D (stoutStep4D a) x μ - a x μ
  have hw_eq : ∀ x μ, w x μ = -(1 / 8 : ℝ) * codiff4DEven G x μ := by
    intro x μ
    have h_curl_lin : ∀ y ρ σ,
        curl4DEven (stoutStep4D a) y ρ σ =
          curl4DEven a y ρ σ - (1 / 16 : ℝ) * curl4DEven h1 y ρ σ := by
      intro y ρ σ
      dsimp [curl4DEven, stoutStep4D, h1]
      ring
    dsimp [w, stoutStep4D, codiff4DEven, G, h1]
    simp_rw [h_curl_lin]
    simp only [Fin.sum_univ_four]
    fin_cases μ <;> norm_num <;> ring
  have h_blk_eq : (fun X μ => twoStoutBlock4D a X μ - straightBlock4D a X μ) = straightBlock4D w := by
    funext X μ
    dsimp [twoStoutBlock4D, straightBlock4D, w]
    ring
  have hG_anti : ∀ x μ ν, G x ν μ = -G x μ ν := by
    intro x μ ν
    dsimp [G, curl4DEven]
    ring
  have hc_anti : ∀ x μ ν, curl4DEven a x ν μ = -curl4DEven a x μ ν := by
    intro x μ ν; dsimp [curl4DEven]; ring
  have hh1_norm : linkNormSq4D h1 ≤ 24 * curlNormSq4D a := by
    simpa [h1, twoFormNormSq4D, curlNormSq4D] using codiff4DEven_norm_le_24 (curl4DEven a) hc_anti
  have hch1_norm : curlNormSq4D h1 ≤ 576 * curlNormSq4D a := by
    have := curl4DEven_norm_le_24 h1
    linarith
  have hG_norm : twoFormNormSq4D G ≤ (49 / 16 : ℝ) * curlNormSq4D a := by
    have h_pt : ∀ (x : Site4DEven L) (μ ν : Fin 4),
        (G x μ ν) ^ 2 ≤
          (7 / 4 : ℝ) * (curl4DEven a x μ ν) ^ 2 +
            (7 / 3072 : ℝ) * (curl4DEven h1 x μ ν) ^ 2 := by
      intro x μ ν
      dsimp [G]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * curl4DEven a x μ ν + (1 / 48 : ℝ) * curl4DEven h1 x μ ν)]
    have h_sum : twoFormNormSq4D G ≤
        (7 / 4 : ℝ) * curlNormSq4D a + (7 / 3072 : ℝ) * curlNormSq4D h1 := by
      unfold twoFormNormSq4D curlNormSq4D
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun μ _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun ν _ => ?_)
      by_cases h : μ < ν
      · simp only [h, ↓reduceIte]; exact h_pt x μ ν
      · simp [h]
    linarith
  have hw_norm : linkNormSq4D w ≤ (147 / 128 : ℝ) * curlNormSq4D a := by
    have hw_sq : linkNormSq4D w = (1 / 64 : ℝ) * linkNormSq4D (codiff4DEven G) := by
      unfold linkNormSq4D
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun μ _ => ?_)
      rw [hw_eq x μ]; ring
    have hcod := codiff4DEven_norm_le_24 G hG_anti
    linarith
  rw [h_blk_eq]
  have hP := straightBlock4D_norm_le_two w
  linarith

/-- All-volume real-space 2-stout anchored Poincaré coercivity on `𝒳_fl`:
`‖a‖₂² ≤ (7665 / 64) ‖d a‖₂² + 43 ‖Q a‖₂² ≤ 120 (‖d a‖₂² + ‖Q a‖₂²)` for every periodic 4-torus. -/
public theorem parity_height_two_stout_anchored_coercivity {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (a : LinkField4DEven L) (hslice : InParityHeightZeroSumSlice a) :
    linkNormSq4D a ≤
        (7665 / 64 : ℝ) * curlNormSq4D a + 43 * coarseNormSq4D (twoStoutBlock4D a) ∧
      linkNormSq4D a ≤ 120 * (curlNormSq4D a + coarseNormSq4D (twoStoutBlock4D a)) := by
  have h_str := parity_height_straight_block_poincare_bound a hslice
  have h_diff := two_stout_minus_straight_block_curl_bound a
  have h_tri : coarseNormSq4D (straightBlock4D a) ≤
      2 * coarseNormSq4D (twoStoutBlock4D a) +
        2 * coarseNormSq4D (fun X μ => twoStoutBlock4D a X μ - straightBlock4D a X μ) := by
    unfold coarseNormSq4D
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun X _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun μ _ => ?_)
    dsimp only
    nlinarith [sq_nonneg (2 * twoStoutBlock4D a X μ - straightBlock4D a X μ)]
  have h_Q_nn : 0 ≤ coarseNormSq4D (twoStoutBlock4D a) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h_d_nn : 0 ≤ curlNormSq4D a :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
      split_ifs <;> positivity)))
  refine ⟨by linarith, by linarith⟩

/-- Multi-component `ℝ^D` Lie-algebra lift of all-volume 2-stout anchored Poincaré coercivity:
uniform constant `120` completely independent of both torus sizes `L_μ ≥ 1` and `dim 𝔤 = D`. -/
public theorem lie_parity_height_two_stout_anchored_coercivity {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {D : ℕ} (A : LieLinkField4DEven L D)
    (hslice : ∀ c : Fin D, InParityHeightZeroSumSlice (A c)) :
    (∑ c : Fin D, linkNormSq4D (A c)) ≤
      120 * ((∑ c : Fin D, curlNormSq4D (A c)) +
        (∑ c : Fin D, coarseNormSq4D (twoStoutBlock4D (A c)))) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum (fun c _ => (parity_height_two_stout_anchored_coercivity (A c) (hslice c)).2)

/-! ### Section 1C: Centerless Involution Flat Secondary-Saddle Theorem -/

/-- Group-valued plaquette holonomy on `Site4DEven L`. -/
public def groupPlaquetteHolonomy4DEven {G : Type*} [Group G] {L : Fin 4 → ℕ}
    (U : Site4DEven L → Fin 4 → G) (x : Site4DEven L) (μ ν : Fin 4) : G :=
  U x μ * U (shiftSite4DEven x μ) ν * (U (shiftSite4DEven x ν) μ)⁻¹ * (U x ν)⁻¹

/-- Straight factor-2 group link blocking on `Site4DEven L`. -/
public def groupStraightBlock4DEven {G : Type*} [Group G] {L : Fin 4 → ℕ}
    (U : Site4DEven L → Fin 4 → G) (X : CoarseSite4D L) (μ : Fin 4) : G :=
  let x0 : Site4DEven L := fun ν => (X ν, false)
  U x0 μ * U (shiftSite4DEven x0 μ) μ

/-- Single-anchor pure-gauge link field placing group element `h` at coarse anchor `0` and `1` elsewhere. -/
public def singleAnchorPureGaugeField {G : Type*} [Group G] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (h : G) : Site4DEven L → Fin 4 → G :=
  let g : Site4DEven L → G := fun x => if x = (fun _ => (0, false)) then h else 1
  fun x μ => g x * (g (shiftSite4DEven x μ))⁻¹

/-- Centerless involution secondary-saddle theorem: for **any** group `G` (requiring no nontrivial
center `Z(G)`), unitary representation `ρ : G →* unitaryGroup (Fin d) ℂ` (`d ≥ 1`), and non-identity
involution `h ∈ G` (`h * h = 1`, `ρ h ≠ 1`), the single-anchor pure-gauge configuration on any
torus with `L_μ ≥ 2` has:
1. identically trivial fine plaquette holonomy (`1 ∈ G`) everywhere,
2. strictly positive coarse blocking mismatch action `8 (1 - Re Tr ρ(h) / d) > 0`, and
3. vanishing first-order directional trace variation `Re Tr(ρ(h) X) = 0` along every skew-Hermitian
   tangent generator `X^H = -X`. -/
public theorem centerless_involution_flat_secondary_saddle {G : Type*} [Group G]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ : Fin 4, 2 ≤ L μ)
    {d : ℕ} (hd : 1 ≤ d) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)
    (h : G) (hinv : h * h = 1) (hne : ρ h ≠ 1) :
    (∀ (x : Site4DEven L) (μ ν : Fin 4),
      groupPlaquetteHolonomy4DEven (singleAnchorPureGaugeField (L := L) h) x μ ν = 1) ∧
    (∑ X : CoarseSite4D L, ∑ μ : Fin 4,
      (1 - ((ρ (groupStraightBlock4DEven (singleAnchorPureGaugeField (L := L) h) X μ)).1.trace.re) /
        (d : ℝ))) = 8 * (1 - ((ρ h).1.trace.re) / (d : ℝ)) ∧
    0 < 8 * (1 - ((ρ h).1.trace.re) / (d : ℝ)) ∧
    (∀ X : Matrix (Fin d) (Fin d) ℂ, Xᴴ = -X → (((ρ h).1 * X).trace).re = 0) := by
  have h_shift_comm : ∀ (x : Site4DEven L) (μ ν : Fin 4),
      shiftSite4DEven (shiftSite4DEven x μ) ν = shiftSite4DEven (shiftSite4DEven x ν) μ := by
    intro x μ ν
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · funext σ
      by_cases hσμ : σ = μ
      · subst hσμ; simp [shiftSite4DEven, hμν]
      · by_cases hσν : σ = ν
        · subst hσν; simp [shiftSite4DEven, hσμ]
        · simp [shiftSite4DEven, hσμ, hσν]
  have h_flat : ∀ (x : Site4DEven L) (μ ν : Fin 4),
      groupPlaquetteHolonomy4DEven (singleAnchorPureGaugeField (L := L) h) x μ ν = 1 := by
    intro x μ ν
    dsimp [groupPlaquetteHolonomy4DEven, singleAnchorPureGaugeField]
    rw [h_shift_comm x μ ν]
    group

  have h_herm' : (ρ h).1ᴴ = (ρ h).1 := by
    have h_u : (ρ h).1ᴴ * (ρ h).1 = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ h).2
    have h_sq : (ρ h).1 * (ρ h).1 = 1 := by
      have : (ρ (h * h)).1 = 1 := by rw [hinv, map_one]; rfl
      simpa [map_mul] using this
    calc
      (ρ h).1ᴴ = (ρ h).1ᴴ * ((ρ h).1 * (ρ h).1) := by rw [h_sq, mul_one]
      _ = ((ρ h).1ᴴ * (ρ h).1) * (ρ h).1 := by rw [Matrix.mul_assoc]
      _ = (ρ h).1 := by rw [h_u, one_mul]
  have h_stat : ∀ X : Matrix (Fin d) (Fin d) ℂ, Xᴴ = -X → (((ρ h).1 * X).trace).re = 0 := by
    intro X hX
    have h_conj : star (((ρ h).1 * X).trace) = -(((ρ h).1 * X).trace) := by
      calc
        star (((ρ h).1 * X).trace)
            = (((ρ h).1 * X)ᴴ).trace := (Matrix.trace_conjTranspose ((ρ h).1 * X)).symm
        _ = (Xᴴ * (ρ h).1ᴴ).trace := by rw [Matrix.conjTranspose_mul]
        _ = ((-X) * (ρ h).1).trace := by rw [hX, h_herm']
        _ = -(X * (ρ h).1).trace := by simp
        _ = -((ρ h).1 * X).trace := by rw [Matrix.trace_mul_comm]
    have h_re : (star (((ρ h).1 * X).trace)).re = (-(((ρ h).1 * X).trace)).re :=
      congrArg Complex.re h_conj
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h_re
    linarith
  have h_pos : 0 < 8 * (1 - ((ρ h).1.trace.re) / (d : ℝ)) := by
    let U : Matrix (Fin d) (Fin d) ℂ := (ρ h).1
    have hU_ne : U ≠ 1 := fun h1 => hne (Subtype.ext h1)
    have hU_u : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ h).2
    -- Frobenius norm squared of `U - 1`: `∑ i, ∑ j, ‖U i j - 1_{ij}‖^2 = 2 d - 2 Re Tr U > 0`.
    have h_frob_pos : 0 < ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (U i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j) := by
      by_contra hle
      have hle' : (∑ i' : Fin d, ∑ j' : Fin d,
          Complex.normSq (U i' j' - (1 : Matrix (Fin d) (Fin d) ℂ) i' j')) ≤ 0 := not_lt.mp hle
      have hzero : ∀ i j : Fin d, U i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j = 0 := by
        intro i j
        have h_all0 : ∑ i' : Fin d, ∑ j' : Fin d,
            Complex.normSq (U i' j' - (1 : Matrix (Fin d) (Fin d) ℂ) i' j') = 0 :=
          le_antisymm hle' (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)))
        have hi0 : ∑ j' : Fin d, Complex.normSq (U i j' - (1 : Matrix (Fin d) (Fin d) ℂ) i j') = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp h_all0 i (Finset.mem_univ i)
        have hj0 : Complex.normSq (U i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hi0 j (Finset.mem_univ j)
        exact Complex.normSq_eq_zero.mp hj0
      apply hU_ne
      ext i j
      exact sub_eq_zero.mp (hzero i j)
    have h_col_unit : ∀ i : Fin d, (∑ j : Fin d, Complex.normSq (U j i)) = 1 := by
      intro i
      have h_diag : (Uᴴ * U) i i = 1 := by rw [hU_u]; simp
      have h_re := congrArg Complex.re h_diag
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.one_re, Complex.re_sum] at h_re
      rw [← h_re]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Complex.normSq_apply, Complex.mul_re]
    have h_frob_eq :
        (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (U i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j)) =
          2 * (d : ℝ) - 2 * U.trace.re := by
      have h_sum_U : (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (U i j)) = (d : ℝ) := by
        rw [Finset.sum_comm]
        calc
          (∑ j : Fin d, ∑ i : Fin d, Complex.normSq (U i j))
              = ∑ _j : Fin d, (1 : ℝ) := Finset.sum_congr rfl (fun j _ => h_col_unit j)
          _ = (d : ℝ) := by simp
      have h_exp : ∀ i j : Fin d,
          Complex.normSq (U i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j) =
            Complex.normSq (U i j) + (if i = j then (1 : ℝ) else 0) -
              2 * (if i = j then (U i i).re else 0) := by
        intro i j
        by_cases hij : i = j
        · subst hij
          rw [Matrix.one_apply_eq]
          simp [Complex.normSq_apply]
          ring
        · rw [Matrix.one_apply_ne hij]
          simp [hij]
      calc
        (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (U i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j))
            = ∑ i : Fin d, ∑ j : Fin d,
                (Complex.normSq (U i j) + (if i = j then (1 : ℝ) else 0) -
                  2 * (if i = j then (U i i).re else 0)) :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h_exp i j))
        _ = (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (U i j)) +
              (∑ i : Fin d, (1 : ℝ)) - 2 * (∑ i : Fin d, (U i i).re) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        _ = 2 * (d : ℝ) - 2 * U.trace.re := by
              rw [h_sum_U]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Matrix.trace, Matrix.diag, Complex.re_sum]
              ring
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h_tr_lt : U.trace.re < (d : ℝ) := by linarith
    have h_div_lt : U.trace.re / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr h_tr_lt
    change 0 < 8 * (1 - U.trace.re / (d : ℝ))
    linarith
  have h_inv_eq : h⁻¹ = h := by
    calc
      h⁻¹ = h⁻¹ * (h * h) := by rw [hinv, mul_one]
      _ = (h⁻¹ * h) * h := by rw [mul_assoc]
      _ = h := by rw [inv_mul_cancel, one_mul]
  have h_block_sum :
      (∑ X : CoarseSite4D L, ∑ μ : Fin 4,
        (1 - ((ρ (groupStraightBlock4DEven (singleAnchorPureGaugeField (L := L) h) X μ)).1.trace.re) /
          (d : ℝ))) = 8 * (1 - ((ρ h).1.trace.re) / (d : ℝ)) := by
    let c : ℝ := 1 - ((ρ h).1.trace.re) / (d : ℝ)
    have h_one_val : 1 - ((ρ (1 : G)).1.trace.re) / (d : ℝ) = 0 := by
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      rw [map_one]
      have htr1 : ((1 : Matrix.unitaryGroup (Fin d) ℂ).1.trace.re) = (d : ℝ) := by
        change ((1 : Matrix (Fin d) (Fin d) ℂ).trace.re) = (d : ℝ)
        simp [Matrix.trace]
      rw [htr1, div_self hd_ne, sub_self]
    have h_blk_eval : ∀ (X : CoarseSite4D L) (μ : Fin 4),
        groupStraightBlock4DEven (singleAnchorPureGaugeField (L := L) h) X μ =
          (if X = 0 then h else 1) * (if Function.update X μ (X μ + 1) = 0 then h else 1) := by
      intro X μ
      let x0 : Site4DEven L := fun ν => (X ν, false)
      have h1 : shiftSite4DEven (shiftSite4DEven x0 μ) μ =
          (fun ν => (Function.update X μ (X μ + 1) ν, false)) := by
        funext ν
        by_cases hν : ν = μ
        · subst hν; simp [shiftSite4DEven, shiftFine, x0]
        · simp [shiftSite4DEven, hν, x0]
      have hx0_iff : (x0 = fun _ => (0, false)) ↔ X = 0 := by
        constructor
        · intro hx; funext ν; exact congrArg Prod.fst (congrFun hx ν)
        · intro hX; subst hX; rfl
      have hx2_iff : ((fun ν => (Function.update X μ (X μ + 1) ν, false)) = fun _ => (0, false)) ↔
          Function.update X μ (X μ + 1) = 0 := by
        constructor
        · intro hx; funext ν; exact congrArg Prod.fst (congrFun hx ν)
        · intro hX; rw [hX]; rfl
      dsimp [groupStraightBlock4DEven, singleAnchorPureGaugeField]
      rw [mul_assoc, inv_mul_cancel_left]
      change (if x0 = fun _ => (0, false) then h else 1) *
          (if shiftSite4DEven (shiftSite4DEven x0 μ) μ = fun _ => (0, false) then h else 1)⁻¹ = _
      rw [h1]
      simp only [hx0_iff, hx2_iff]
      by_cases h2 : Function.update X μ (X μ + 1) = 0 <;> simp [h2, h_inv_eq]
    rw [Finset.sum_comm]
    have h_per_mu : ∀ μ : Fin 4,
        (∑ X : CoarseSite4D L,
          (1 - ((ρ (groupStraightBlock4DEven (singleAnchorPureGaugeField (L := L) h) X μ)).1.trace.re) /
            (d : ℝ))) = 2 * c := by
      intro μ
      let X_in : CoarseSite4D L := Function.update 0 μ (-1)
      have h1_ne_0 : (1 : ZMod (L μ)) ≠ 0 := by
        have h2L := hL μ
        intro h0
        have := (ZMod.natCast_eq_zero_iff 1 (L μ)).mp (by simpa using h0)
        have hle := Nat.le_of_dvd (by omega) this
        omega
      have hXin_ne_0 : X_in ≠ 0 := by
        intro h0
        have : X_in μ = 0 := congrFun h0 μ
        simp only [X_in, Function.update_self, neg_eq_zero] at this
        exact h1_ne_0 this
      have h_upd_iff : ∀ X : CoarseSite4D L, Function.update X μ (X μ + 1) = 0 ↔ X = X_in := by
        intro X
        constructor
        · intro hup
          funext ν
          by_cases hν : ν = μ
          · subst hν
            have : X ν + 1 = 0 := by simpa using congrFun hup ν
            have hX : X ν = -1 := eq_neg_of_add_eq_zero_left this
            simp [X_in, hX]
          · have : X ν = 0 := by simpa [hν] using congrFun hup ν
            simp [X_in, hν, this]
        · intro hX
          subst hX
          funext ν
          by_cases hν : ν = μ
          · subst hν; simp [X_in]
          · simp [X_in, hν]
      have h_term : ∀ X : CoarseSite4D L,
          (1 - ((ρ (groupStraightBlock4DEven (singleAnchorPureGaugeField (L := L) h) X μ)).1.trace.re) /
            (d : ℝ)) = if X = 0 ∨ X = X_in then c else 0 := by
        intro X
        have h_ite_upd :
            (if Function.update X μ (X μ + 1) = 0 then h else 1) = (if X = X_in then h else 1) := by
          by_cases hXi : X = X_in
          · have hp : Function.update X μ (X μ + 1) = 0 := (h_upd_iff X).mpr hXi
            subst hXi
            simp [hp]
          · have hnp : ¬ Function.update X μ (X μ + 1) = 0 := fun hp => hXi ((h_upd_iff X).mp hp)
            simp [hnp, hXi]
        rw [h_blk_eval X μ, h_ite_upd]
        by_cases hX0 : X = 0
        · subst hX0
          have hnot : ¬ ((0 : CoarseSite4D L) = X_in) := Ne.symm hXin_ne_0
          simp [hnot, c]
        · by_cases hXi : X = X_in
          · subst hXi; simp [hXin_ne_0, c]
          · simp only [hX0, hXi, or_self, ↓reduceIte, mul_one]
            exact h_one_val
      calc
        _ = ∑ X : CoarseSite4D L, (if X = 0 ∨ X = X_in then c else 0) :=
            Finset.sum_congr rfl (fun X _ => h_term X)
        _ = ∑ X ∈ ({0, X_in} : Finset (CoarseSite4D L)), c := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext X; simp
        _ = 2 * c := by
            rw [Finset.sum_pair (Ne.symm hXin_ne_0)]; ring
    calc
      (∑ μ : Fin 4, ∑ X : CoarseSite4D L,
          (1 - ((ρ (groupStraightBlock4DEven (singleAnchorPureGaugeField (L := L) h) X μ)).1.trace.re) /
            (d : ℝ)))
          = ∑ _μ : Fin 4, (2 * c) := Finset.sum_congr rfl (fun μ _ => h_per_mu μ)
      _ = 8 * c := by simp; ring
  exact ⟨h_flat, h_block_sum, h_pos, h_stat⟩

/-! ## Section 2: 4D Multiscale Posterior Coulomb Cancellation, SNR Collapse, & Matched-Stiffness Localization -/

/-- Exact 4D Schur-complement cancellation of the directional Coulomb non-analyticity
`(P_μ² + P_ν²) / (b_N ‖P‖²)` under noisy coarse observation `Σ_Y(P) = (1 / (b_N ‖P‖²) + σ_W) I`,
producing the smooth Yukawa-screened posterior spectral density and mean transfer multiplier. -/
public theorem posterior_coulomb_singularity_cancellation
    (b_N σ_W p_plane_sq p_norm_sq : ℝ)
    (hb : 0 < b_N) (hσ : 0 < σ_W) (hp_nn : 0 ≤ p_plane_sq)
    (hp_le : p_plane_sq ≤ p_norm_sq) (hp_pos : 0 < p_norm_sq) :
    let S_unc := p_plane_sq / (b_N * p_norm_sq)
    let cross_sq := p_plane_sq / (b_N ^ 2 * p_norm_sq ^ 2)
    let sig_Y := 1 / (b_N * p_norm_sq) + σ_W
    let S_cond := S_unc - cross_sq / sig_Y
    let L_plaq := (1 / (b_N * p_norm_sq)) / sig_Y
    S_cond = (σ_W * p_plane_sq) / (1 + b_N * σ_W * p_norm_sq) ∧
      0 ≤ S_cond ∧ S_cond ≤ σ_W * p_norm_sq ∧
      L_plaq = 1 / (1 + b_N * σ_W * p_norm_sq) := by
  have hden1 : b_N * p_norm_sq ≠ 0 := by positivity
  have hden2 : 1 + b_N * σ_W * p_norm_sq > 0 := by positivity
  have hsig : 1 / (b_N * p_norm_sq) + σ_W ≠ 0 := by positivity
  dsimp only
  have hS : p_plane_sq / (b_N * p_norm_sq) -
      (p_plane_sq / (b_N ^ 2 * p_norm_sq ^ 2)) / (1 / (b_N * p_norm_sq) + σ_W) =
      (σ_W * p_plane_sq) / (1 + b_N * σ_W * p_norm_sq) := by
    field_simp
    ring
  have hL : (1 / (b_N * p_norm_sq)) / (1 / (b_N * p_norm_sq) + σ_W) =
      1 / (1 + b_N * σ_W * p_norm_sq) := by
    field_simp
  refine ⟨hS, ?_, ?_, hL⟩
  · rw [hS]; positivity
  · rw [hS, div_le_iff₀ hden2]
    have h1 : σ_W * p_plane_sq ≤ σ_W * p_norm_sq :=
      mul_le_mul_of_nonneg_left hp_le (le_of_lt hσ)
    have h2 : 0 ≤ (σ_W * p_norm_sq) * (b_N * σ_W * p_norm_sq) := by positivity
    linarith

/-- Unrenormalized / Abelian multiscale posterior signal-to-noise collapse no-go:
whenever the effective fine stiffness `b N → +∞` while the physical coarse spacing `s N ≥ s_min > 0`
and coarse observation noise variance `σ_W N ≥ 1 / b_star > 0` remain bounded below, the physical
Yukawa posterior screening rate `κ_post N = 1 / (s N * √(b N * σ_W N))` collapses to `0` as `N → ∞`,
and the posterior plaquette transfer multiplier drops to `1 / 2` already at `|P_phys| = κ_post N → 0`. -/
public theorem unrenormalized_posterior_snr_collapse_nogo
    (b s σ_W : ℕ → ℝ) (s_min b_star : ℝ)
    (hs_min : 0 < s_min) (hb_star : 0 < b_star)
    (hs : ∀ n, s_min ≤ s n) (hσ : ∀ n, 1 / b_star ≤ σ_W n)
    (hb_pos : ∀ n, 0 < b n) (hb_inf : Tendsto b atTop atTop) :
    let κ_post : ℕ → ℝ := fun n => 1 / (s n * Real.sqrt (b n * σ_W n))
    (∀ n, 0 < κ_post n ∧ κ_post n ≤ Real.sqrt b_star / (s_min * Real.sqrt (b n))) ∧
      (∀ n, 1 / (1 + b n * σ_W n * (s n * κ_post n) ^ 2) = (1 / 2 : ℝ)) ∧
      Tendsto κ_post atTop (𝓝 0) := by
  dsimp only
  have hσ_pos : ∀ n, 0 < σ_W n := fun n => lt_of_lt_of_le (by positivity) (hσ n)
  have hs_pos : ∀ n, 0 < s n := fun n => lt_of_lt_of_le hs_min (hs n)
  have h_bound : ∀ n,
      0 < 1 / (s n * Real.sqrt (b n * σ_W n)) ∧
        1 / (s n * Real.sqrt (b n * σ_W n)) ≤ Real.sqrt b_star / (s_min * Real.sqrt (b n)) := by
    intro n
    have hb_n := hb_pos n
    have hσ_n := hσ_pos n
    have hs_n := hs_pos n
    have hprod_pos : 0 < b n * σ_W n := mul_pos hb_n hσ_n
    have hsq_pos : 0 < Real.sqrt (b n * σ_W n) := Real.sqrt_pos.mpr hprod_pos
    refine ⟨by positivity, ?_⟩
    have h_cmp : b n / b_star ≤ b n * σ_W n := by
      have := mul_le_mul_of_nonneg_left (hσ n) (le_of_lt hb_n)
      simpa [div_eq_mul_inv] using this
    have h_sq_cmp : Real.sqrt (b n) / Real.sqrt b_star ≤ Real.sqrt (b n * σ_W n) := by
      rw [← Real.sqrt_div (le_of_lt hb_n)]
      exact Real.sqrt_le_sqrt h_cmp
    have h_denom : s_min * (Real.sqrt (b n) / Real.sqrt b_star) ≤ s n * Real.sqrt (b n * σ_W n) :=
      mul_le_mul (hs n) h_sq_cmp (by positivity) (le_of_lt hs_n)
    have h_lhs_pos : 0 < s_min * (Real.sqrt (b n) / Real.sqrt b_star) := by positivity
    have h_inv := one_div_le_one_div_of_le h_lhs_pos h_denom
    have h_simp : 1 / (s_min * (Real.sqrt (b n) / Real.sqrt b_star)) =
        Real.sqrt b_star / (s_min * Real.sqrt (b n)) := by
      field_simp
    rwa [h_simp] at h_inv
  have h_half : ∀ n,
      1 / (1 + b n * σ_W n * (s n * (1 / (s n * Real.sqrt (b n * σ_W n)))) ^ 2) = (1 / 2 : ℝ) := by
    intro n
    have hb_n := hb_pos n
    have hσ_n := hσ_pos n
    have hs_ne : s n ≠ 0 := ne_of_gt (hs_pos n)
    have hsq_pos : 0 < b n * σ_W n := mul_pos hb_n hσ_n
    have hsqrt_ne : Real.sqrt (b n * σ_W n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
    have h_cancel : s n * (1 / (s n * Real.sqrt (b n * σ_W n))) = 1 / Real.sqrt (b n * σ_W n) := by
      field_simp
    rw [h_cancel, div_pow, one_pow, Real.sq_sqrt (le_of_lt hsq_pos)]
    have h_one : b n * σ_W n * (1 / (b n * σ_W n)) = 1 := by field_simp
    rw [h_one]
    norm_num
  have h_tendsto : Tendsto (fun n => 1 / (s n * Real.sqrt (b n * σ_W n))) atTop (𝓝 0) := by
    have h_upper_zero : Tendsto (fun n => Real.sqrt b_star / (s_min * Real.sqrt (b n))) atTop (𝓝 0) := by
      have h_sqrt_inf : Tendsto (fun n => Real.sqrt (b n)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        have hM : 0 ≤ max M 0 := le_max_right M 0
        rcases tendsto_atTop_atTop.mp hb_inf ((max M 0) ^ 2) with ⟨N0, hN0⟩
        refine ⟨N0, fun n hn => ?_⟩
        have h1 : max M 0 ≤ Real.sqrt ((max M 0) ^ 2) := by rw [Real.sqrt_sq hM]
        exact le_trans (le_max_left M 0) (le_trans h1 (Real.sqrt_le_sqrt (hN0 n hn)))
      have h_mul_inf : Tendsto (fun n => s_min * Real.sqrt (b n)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hs_min h_sqrt_inf
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.sqrt b_star)).mul h_mul_inf.inv_tendsto_atTop
    exact squeeze_zero (fun n => le_of_lt (h_bound n).1) (fun n => (h_bound n).2) h_upper_zero
  exact ⟨h_bound, h_half, h_tendsto⟩

private theorem three_halves_pow_ge_linear (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ((3 / 2 : ℝ)) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      push_cast
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      calc
        1 + ((m : ℝ) + 1) / 2 ≤ (3 / 2 : ℝ) * (1 + (m : ℝ) / 2) := by linarith
        _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ)) ^ m := by nlinarith
        _ = ((3 / 2 : ℝ)) ^ (m + 1) := by rw [pow_succ']

/-- Matched-stiffness multiscale backward-Markov geometric localization theorem:
across arbitrarily many dyadic blocking steps `K ≥ 1` at physical coarse spacing `s_N ∈ (0, s_+]`,
allocating physical truncation radii `ρ_m = (R / 4) (3 / 4)^m` (`m = 0, …, K - 1`) keeps the total
physical support radius strictly below `R` while bounding the `K`-step telescoping localization
error uniformly in `K` by `C₁ / (1 - exp(-κ₀ R / (8 s_+))) * exp(-(κ₀ / (4 s_+)) R)`. -/
public theorem matched_stiffness_multiscale_posterior_localization
    (K : ℕ) (R s_N s_max C₁ κ₀ : ℝ)
    (hR : 0 < R) (hs_pos : 0 < s_N) (hs_le : s_N ≤ s_max)
    (hC₁ : 0 ≤ C₁) (hκ₀ : 0 < κ₀) :
    let ρ : ℕ → ℝ := fun m => (R / 4) * ((3 / 4 : ℝ)) ^ m
    let s_step : ℕ → ℝ := fun m => ((1 / 2 : ℝ)) ^ m * s_N
    (∑ m ∈ Finset.range K, ρ m) < R ∧
      (∑ m ∈ Finset.range K, C₁ * Real.exp (-κ₀ * (ρ m / s_step m))) ≤
        (C₁ / (1 - Real.exp (-κ₀ * R / (8 * s_max)))) *
          Real.exp (-(κ₀ / (4 * s_max)) * R) := by
  dsimp only
  have hs_max : 0 < s_max := lt_of_lt_of_le hs_pos hs_le
  -- Part 1: geometric physical radius budget `∑_{m < K} (R/4)(3/4)^m = R (1 - (3/4)^K) < R`.
  have h_geom_id : ∀ n : ℕ,
      (1 - (3 / 4 : ℝ)) * (∑ m ∈ Finset.range n, ((3 / 4 : ℝ)) ^ m) = 1 - ((3 / 4 : ℝ)) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have h_rad : (∑ m ∈ Finset.range K, (R / 4) * ((3 / 4 : ℝ)) ^ m) < R := by
    rw [← Finset.mul_sum]
    have h1 := h_geom_id K
    have hpow_pos : (0 : ℝ) < ((3 / 4 : ℝ)) ^ K := by positivity
    nlinarith
  -- Part 2: `K`-uniform exponential decay via `2^m (3/4)^m = (3/2)^m ≥ 1 + m/2`.
  let q : ℝ := Real.exp (-κ₀ * R / (8 * s_max))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < κ₀ * R / (8 * s_max) := by positivity
    have heq : -κ₀ * R / (8 * s_max) = -(κ₀ * R / (8 * s_max)) := by ring
    linarith
  have h_q_geom : (1 - q) * (∑ m ∈ Finset.range K, q ^ m) ≤ 1 := by
    have h_id : ∀ n : ℕ, (1 - q) * (∑ m ∈ Finset.range n, q ^ m) = 1 - q ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [h_id K]
    have : 0 ≤ q ^ K := pow_nonneg (le_of_lt hq_pos) K
    linarith
  have h_sum_q : (∑ m ∈ Finset.range K, q ^ m) ≤ 1 / (1 - q) := by
    have h1mq : 0 < 1 - q := by linarith
    rw [le_div_iff₀ h1mq, mul_comm]
    exact h_q_geom
  have h_term_le : ∀ m : ℕ,
      C₁ * Real.exp (-κ₀ * (((R / 4) * ((3 / 4 : ℝ)) ^ m) / (((1 / 2 : ℝ)) ^ m * s_N))) ≤
        C₁ * Real.exp (-(κ₀ / (4 * s_max)) * R) * q ^ m := by
    intro m
    have h_ratio_eq :
        ((R / 4) * ((3 / 4 : ℝ)) ^ m) / (((1 / 2 : ℝ)) ^ m * s_N) =
          (R / (4 * s_N)) * ((3 / 2 : ℝ)) ^ m := by
      have h2m_ne : (((1 / 2 : ℝ)) ^ m) ≠ 0 := by positivity
      have hs_ne : s_N ≠ 0 := ne_of_gt hs_pos
      have h34 : ((3 / 4 : ℝ)) ^ m / ((1 / 2 : ℝ)) ^ m = ((3 / 2 : ℝ)) ^ m := by
        rw [← div_pow]; norm_num
      calc
        ((R / 4) * ((3 / 4 : ℝ)) ^ m) / (((1 / 2 : ℝ)) ^ m * s_N)
            = (R / (4 * s_N)) * (((3 / 4 : ℝ)) ^ m / ((1 / 2 : ℝ)) ^ m) := by field_simp
        _ = (R / (4 * s_N)) * ((3 / 2 : ℝ)) ^ m := by rw [h34]
    rw [h_ratio_eq]
    have h_s_inv : R / (4 * s_max) ≤ R / (4 * s_N) :=
      div_le_div_of_nonneg_left (le_of_lt hR) (by positivity) (by linarith)
    have h_32 := three_halves_pow_ge_linear m
    have h_prod : (R / (4 * s_max)) * (1 + (m : ℝ) / 2) ≤ (R / (4 * s_N)) * ((3 / 2 : ℝ)) ^ m :=
      mul_le_mul h_s_inv h_32 (by positivity) (by positivity)
    have h_exp_arg :
        -κ₀ * ((R / (4 * s_N)) * ((3 / 2 : ℝ)) ^ m) ≤
          -(κ₀ / (4 * s_max)) * R + (m : ℝ) * (-κ₀ * R / (8 * s_max)) := by
      have hmul := mul_le_mul_of_nonneg_left h_prod (le_of_lt hκ₀)
      have hlhs : -κ₀ * ((R / (4 * s_N)) * ((3 / 2 : ℝ)) ^ m) =
          -(κ₀ * ((R / (4 * s_N)) * ((3 / 2 : ℝ)) ^ m)) := by ring
      have hrhs : -(κ₀ * ((R / (4 * s_max)) * (1 + (m : ℝ) / 2))) =
          -(κ₀ / (4 * s_max)) * R + (m : ℝ) * (-κ₀ * R / (8 * s_max)) := by ring
      linarith
    have h_q_pow : Real.exp (-(κ₀ / (4 * s_max)) * R + (m : ℝ) * (-κ₀ * R / (8 * s_max))) =
        Real.exp (-(κ₀ / (4 * s_max)) * R) * q ^ m := by
      rw [Real.exp_add]
      congr 1
      dsimp [q]
      rw [← Real.exp_nat_mul]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    rw [← h_q_pow]
    exact Real.exp_le_exp.mpr h_exp_arg
  refine ⟨h_rad, ?_⟩
  calc
    (∑ m ∈ Finset.range K, C₁ * Real.exp (-κ₀ * (((R / 4) * ((3 / 4 : ℝ)) ^ m) / (((1 / 2 : ℝ)) ^ m * s_N))))
        ≤ ∑ m ∈ Finset.range K, (C₁ * Real.exp (-(κ₀ / (4 * s_max)) * R) * q ^ m) :=
          Finset.sum_le_sum (fun m _ => h_term_le m)
    _ = (C₁ * Real.exp (-(κ₀ / (4 * s_max)) * R)) * (∑ m ∈ Finset.range K, q ^ m) := by
          rw [← Finset.mul_sum]
    _ ≤ (C₁ * Real.exp (-(κ₀ / (4 * s_max)) * R)) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left h_sum_q (by positivity)
    _ = (C₁ / (1 - q)) * Real.exp (-(κ₀ / (4 * s_max)) * R) := by ring

/-! ## Section 3: Dimension-Free Diagonal Periodic-Torus Thermal-Trace to Continuum OS Gap Bridge -/

/-- Periodic thermal expectation `Tr(T^{2M} A) / Tr(T^{2M})` in an eigenbasis `Fin (d + 1)`
with normalized vacuum `λ_0 = 1` and excited eigenvalues `λ : Fin d → ℝ`. -/
public noncomputable def periodicThermalMean {d : ℕ} (lam : Fin d → ℝ) (A : Fin (d + 1) → Fin (d + 1) → ℝ)
    (M : ℕ) : ℝ :=
  (A 0 0 + ∑ i : Fin d, (lam i) ^ (2 * M) * A i.succ i.succ) /
    (1 + ∑ i : Fin d, (lam i) ^ (2 * M))

/-- Periodic thermal connected two-point covariance `Tr(T^{2M - n} A T^n A) / Tr(T^{2M}) - μ_per(A)²`. -/
public noncomputable def periodicThermalConnectedCov {d : ℕ} (lam : Fin d → ℝ)
    (A : Fin (d + 1) → Fin (d + 1) → ℝ) (M n : ℕ) : ℝ :=
  let Z := 1 + ∑ i : Fin d, (lam i) ^ (2 * M)
  let vacToExc := ∑ i : Fin d, (lam i) ^ n * (A 0 i.succ) ^ 2
  let wrapVac := ∑ i : Fin d, (lam i) ^ (2 * M - n) * (A 0 i.succ) ^ 2
  let excToExc := ∑ i : Fin d, ∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n * (A i.succ j.succ) ^ 2
  ((A 0 0) ^ 2 + vacToExc + wrapVac + excToExc) / Z - (periodicThermalMean lam A M) ^ 2

/-- Infinite-time vacuum two-point correlation function `C_vac(n) = ⟨P_{Ω^⊥} A Ω, T^n P_{Ω^⊥} A Ω⟩`. -/
public def infiniteTimeVacuumCorr {d : ℕ} (lam : Fin d → ℝ)
    (A : Fin (d + 1) → Fin (d + 1) → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin d, (lam i) ^ n * (A 0 i.succ) ^ 2

/-- Hilbert-space-dimension-free periodic thermal-trace vs. infinite-time vacuum approximation:
controlled solely by row-`ℓ²` operator bound `∑_j A_{ij}² ≤ B²`, physical gap `Δ > 0`, and half-torus
excited trace `ε_M = ∑_{i ≥ 1} λ_i^M`, with zero dependence on Hilbert-space dimension `d`. -/
public theorem periodic_thermal_mean_and_wraparound_bound {d : ℕ}
    (lam : Fin d → ℝ) (A : Fin (d + 1) → Fin (d + 1) → ℝ)
    (a Δ B : ℝ) (M n : ℕ)
    (ha : 0 < a) (hΔ : 0 < Δ) (hB : 0 ≤ B)
    (hn_hi : n ≤ M)
    (hlam_nn : ∀ i : Fin d, 0 ≤ lam i)
    (hlam_gap : ∀ i : Fin d, lam i ≤ Real.exp (-a * Δ))
    (hrow : ∀ i : Fin (d + 1), (∑ j : Fin (d + 1), (A i j) ^ 2) ≤ B ^ 2) :
    let ε_M := ∑ i : Fin d, (lam i) ^ M
    |periodicThermalMean lam A M - A 0 0| ≤ 2 * B * ε_M * Real.exp (-a * Δ * (M : ℝ)) ∧
      |periodicThermalConnectedCov lam A M n - infiniteTimeVacuumCorr lam A n| ≤
        B ^ 2 * (Real.exp (-a * Δ * ((2 * M - n : ℕ) : ℝ)) +
          5 * ε_M * Real.exp (-a * Δ * (M : ℝ)) +
          4 * ε_M ^ 2 * Real.exp (-2 * a * Δ * (M : ℝ))) := by
  dsimp only
  set ε_M : ℝ := ∑ i : Fin d, (lam i) ^ M
  set ε_2M : ℝ := ∑ i : Fin d, (lam i) ^ (2 * M)
  set Z : ℝ := 1 + ε_2M
  have hεM_nn : 0 ≤ ε_M := Finset.sum_nonneg (fun i _ => pow_nonneg (hlam_nn i) M)
  have hε2M_nn : 0 ≤ ε_2M := Finset.sum_nonneg (fun i _ => pow_nonneg (hlam_nn i) (2 * M))
  have hZ_ge1 : 1 ≤ Z := by dsimp [Z]; linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ_ge1
  have h_pow_gap : ∀ (i : Fin d) (k : ℕ), (lam i) ^ k ≤ Real.exp (-a * Δ * (k : ℝ)) := by
    intro i k
    calc
      (lam i) ^ k ≤ (Real.exp (-a * Δ)) ^ k := pow_le_pow_left₀ (hlam_nn i) (hlam_gap i) k
      _ = Real.exp (-a * Δ * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h_ε2M_le : ε_2M ≤ ε_M * Real.exp (-a * Δ * (M : ℝ)) := by
    dsimp [ε_2M, ε_M]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h2 : 2 * M = M + M := two_mul M
    rw [h2, pow_add]
    exact mul_le_mul_of_nonneg_left (h_pow_gap i M) (pow_nonneg (hlam_nn i) M)
  have h_diag_le : ∀ i : Fin (d + 1), |A i i| ≤ B := by
    intro i
    have h_sq : (A i i) ^ 2 ≤ B ^ 2 := by
      calc
        (A i i) ^ 2 ≤ ∑ j : Fin (d + 1), (A i j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
        _ ≤ B ^ 2 := hrow i
    exact abs_le.mpr (abs_le_of_sq_le_sq' h_sq hB)
  have h_exc_row : ∀ i : Fin (d + 1), (∑ j : Fin d, (A i j.succ) ^ 2) ≤ B ^ 2 := by
    intro i
    calc
      (∑ j : Fin d, (A i j.succ) ^ 2)
          ≤ (A i 0) ^ 2 + ∑ j : Fin d, (A i j.succ) ^ 2 := by linarith [sq_nonneg (A i 0)]
      _ = ∑ j : Fin (d + 1), (A i j) ^ 2 := (Fin.sum_univ_succ (fun j => (A i j) ^ 2)).symm
      _ ≤ B ^ 2 := hrow i
  -- Part 1: thermal mean bound.
  have h_mean_diff : periodicThermalMean lam A M - A 0 0 =
      (∑ i : Fin d, (lam i) ^ (2 * M) * (A i.succ i.succ - A 0 0)) / Z := by
    unfold periodicThermalMean
    change (A 0 0 + ∑ i : Fin d, (lam i) ^ (2 * M) * A i.succ i.succ) / Z - A 0 0 = _
    rw [div_sub' (ne_of_gt hZ_pos)]
    congr 1
    dsimp [Z, ε_2M]
    rw [add_mul, one_mul, Finset.sum_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have h_mean_abs : |periodicThermalMean lam A M - A 0 0| ≤ 2 * B * ε_M * Real.exp (-a * Δ * (M : ℝ)) := by
    rw [h_mean_diff, abs_div, abs_of_pos hZ_pos]
    have h_num : |∑ i : Fin d, (lam i) ^ (2 * M) * (A i.succ i.succ - A 0 0)| ≤ 2 * B * ε_2M := by
      calc
        |∑ i : Fin d, (lam i) ^ (2 * M) * (A i.succ i.succ - A 0 0)|
            ≤ ∑ i : Fin d, |(lam i) ^ (2 * M) * (A i.succ i.succ - A 0 0)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (lam i) ^ (2 * M) * (2 * B) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              rw [abs_mul, abs_of_nonneg (pow_nonneg (hlam_nn i) (2 * M))]
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hlam_nn i) (2 * M))
              have h1 := h_diag_le i.succ
              have h0 := h_diag_le 0
              linarith [abs_sub (A i.succ i.succ) (A 0 0)]
        _ = 2 * B * ε_2M := by rw [← Finset.sum_mul]; ring
    have h_div_le : |∑ i : Fin d, (lam i) ^ (2 * M) * (A i.succ i.succ - A 0 0)| / Z ≤ 2 * B * ε_2M := by
      rw [div_le_iff₀ hZ_pos]
      have h_lhs_nn : 0 ≤ 2 * B * ε_2M := by positivity
      have h_mul := mul_le_mul_of_nonneg_left hZ_ge1 h_lhs_nn
      linarith
    nlinarith [h_ε2M_le]
  -- Part 2: connected two-point covariance vs. infinite-time vacuum correlator via centering `A_c = A - A_{00} I`.
  let A_c : Fin (d + 1) → Fin (d + 1) → ℝ :=
    fun i j => if i = j then A i j - A 0 0 else A i j
  have h_cov_shift_inv : periodicThermalConnectedCov lam A M n = periodicThermalConnectedCov lam A_c M n := by
    unfold periodicThermalConnectedCov periodicThermalMean
    dsimp [A_c]
    have h_m : (0 + ∑ i : Fin d, (lam i) ^ (2 * M) * (A i.succ i.succ - A 0 0)) =
        (∑ i : Fin d, (lam i) ^ (2 * M) * A i.succ i.succ) - A 0 0 * ∑ i : Fin d, (lam i) ^ (2 * M) := by
      rw [zero_add, mul_comm (A 0 0), Finset.sum_mul]
      simp only [mul_sub, Finset.sum_sub_distrib]
    have h_e :
        (∑ i : Fin d, ∑ j : Fin d,
          (lam i) ^ (2 * M - n) * (lam j) ^ n *
            (if i.succ = j.succ then A i.succ j.succ - A 0 0 else A i.succ j.succ) ^ 2) =
        (∑ i : Fin d, ∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n * (A i.succ j.succ) ^ 2) -
          2 * A 0 0 * (∑ i : Fin d, (lam i) ^ (2 * M) * A i.succ i.succ) +
          (A 0 0) ^ 2 * (∑ i : Fin d, (lam i) ^ (2 * M)) := by
      have h_pow_comb : ∀ i : Fin d, (lam i) ^ (2 * M - n) * (lam i) ^ n = (lam i) ^ (2 * M) := by
        intro i; rw [← pow_add]; congr 1; omega
      have h_pt : ∀ i : Fin d,
          (∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n *
            (if i.succ = j.succ then A i.succ j.succ - A 0 0 else A i.succ j.succ) ^ 2) =
          (∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n * (A i.succ j.succ) ^ 2) -
            2 * A 0 0 * ((lam i) ^ (2 * M) * A i.succ i.succ) +
            (A 0 0) ^ 2 * (lam i) ^ (2 * M) := by
        intro i
        have h_diff : ∀ j : Fin d,
            (lam i) ^ (2 * M - n) * (lam j) ^ n *
              (if i.succ = j.succ then A i.succ j.succ - A 0 0 else A i.succ j.succ) ^ 2 -
            (lam i) ^ (2 * M - n) * (lam j) ^ n * (A i.succ j.succ) ^ 2 =
            if j = i then
              -2 * A 0 0 * ((lam i) ^ (2 * M) * A i.succ i.succ) + (A 0 0) ^ 2 * (lam i) ^ (2 * M)
            else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            have hp := h_pow_comb j
            linear_combination (-2 * A 0 0 * A j.succ j.succ + (A 0 0) ^ 2) * hp
          · have hne : i.succ ≠ j.succ := fun h => hji (Fin.succ_injective _ h).symm
            simp [hji, hne]
        have h_sum_diff :
            (∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n *
              (if i.succ = j.succ then A i.succ j.succ - A 0 0 else A i.succ j.succ) ^ 2) -
            (∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n * (A i.succ j.succ) ^ 2) =
            -2 * A 0 0 * ((lam i) ^ (2 * M) * A i.succ i.succ) + (A 0 0) ^ 2 * (lam i) ^ (2 * M) := by
          rw [← Finset.sum_sub_distrib]
          calc
            _ = ∑ j : Fin d, (if j = i then
                  -2 * A 0 0 * ((lam i) ^ (2 * M) * A i.succ i.succ) + (A 0 0) ^ 2 * (lam i) ^ (2 * M)
                else 0) := Finset.sum_congr rfl (fun j _ => h_diff j)
            _ = _ := by simp
        linarith
      calc
        _ = ∑ i : Fin d, ((∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n * (A i.succ j.succ) ^ 2) -
              2 * A 0 0 * ((lam i) ^ (2 * M) * A i.succ i.succ) +
              (A 0 0) ^ 2 * (lam i) ^ (2 * M)) := Finset.sum_congr rfl (fun i _ => h_pt i)
        _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h0s : ∀ i : Fin d, (if (0 : Fin (d + 1)) = i.succ then A 0 i.succ - A 0 0 else A 0 i.succ) = A 0 i.succ := by
      intro i
      have hne : (0 : Fin (d + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simp [hne]
    simp only [↓reduceIte, sub_self, h0s, h_e, h_m]
    have hZ_ne : (1 + ∑ i : Fin d, (lam i) ^ (2 * M)) ≠ 0 := ne_of_gt hZ_pos
    field_simp [hZ_ne]
    ring
  have h_Ac_row : ∀ i : Fin d, (∑ j : Fin d, (A_c i.succ j.succ) ^ 2) ≤ 4 * B ^ 2 := by
    intro i
    have h_diff_row :
        (∑ j : Fin d, (A_c i.succ j.succ) ^ 2) - (∑ j : Fin d, (A i.succ j.succ) ^ 2) =
          (A i.succ i.succ - A 0 0) ^ 2 - (A i.succ i.succ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have h_pt : ∀ j : Fin d,
          (A_c i.succ j.succ) ^ 2 - (A i.succ j.succ) ^ 2 =
            if j = i then (A i.succ i.succ - A 0 0) ^ 2 - (A i.succ i.succ) ^ 2 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [A_c]
        · have hne : i.succ ≠ j.succ := fun h => hji (Fin.succ_injective _ h).symm
          simp [A_c, hji, hne]
      calc
        _ = ∑ j : Fin d, (if j = i then (A i.succ i.succ - A 0 0) ^ 2 - (A i.succ i.succ) ^ 2 else 0) :=
            Finset.sum_congr rfl (fun j _ => h_pt j)
        _ = _ := by simp
    have hi_abs := h_diag_le i.succ
    have h0_abs := h_diag_le 0
    have h_3B : (A i.succ i.succ - A 0 0) ^ 2 - (A i.succ i.succ) ^ 2 ≤ 3 * B ^ 2 := by
      have hi_le : -B ≤ A i.succ i.succ ∧ A i.succ i.succ ≤ B := abs_le.mp hi_abs
      have h0_le : -B ≤ A 0 0 ∧ A 0 0 ≤ B := abs_le.mp h0_abs
      nlinarith
    have h_base := h_exc_row i.succ
    linarith
  let vac := infiniteTimeVacuumCorr lam A n
  let wrapVac := ∑ i : Fin d, (lam i) ^ (2 * M - n) * (A 0 i.succ) ^ 2
  let excToExc_c := ∑ i : Fin d, ∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n * (A_c i.succ j.succ) ^ 2
  let δμ := periodicThermalMean lam A M - A 0 0
  have h_vac_nn : 0 ≤ vac :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg (hlam_nn i) n) (sq_nonneg _))
  have h_vac_le : vac ≤ B ^ 2 := by
    dsimp [vac, infiniteTimeVacuumCorr]
    calc
      (∑ i : Fin d, (lam i) ^ n * (A 0 i.succ) ^ 2)
          ≤ ∑ i : Fin d, 1 * (A 0 i.succ) ^ 2 := by
            refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            calc
              (lam i) ^ n ≤ Real.exp (-a * Δ * (n : ℝ)) := h_pow_gap i n
              _ ≤ 1 := Real.exp_le_one_iff.mpr (by
                have : 0 ≤ a * Δ * (n : ℝ) := by positivity
                linarith)
      _ = ∑ i : Fin d, (A 0 i.succ) ^ 2 := by simp
      _ ≤ B ^ 2 := h_exc_row 0
  have h_wrapVac_nn : 0 ≤ wrapVac :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg (hlam_nn i) _) (sq_nonneg _))
  have h_wrapVac_le : wrapVac ≤ B ^ 2 * Real.exp (-a * Δ * ((2 * M - n : ℕ) : ℝ)) := by
    dsimp [wrapVac]
    calc
      (∑ i : Fin d, (lam i) ^ (2 * M - n) * (A 0 i.succ) ^ 2)
          ≤ ∑ i : Fin d, Real.exp (-a * Δ * ((2 * M - n : ℕ) : ℝ)) * (A 0 i.succ) ^ 2 :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h_pow_gap i _) (sq_nonneg _))
      _ = Real.exp (-a * Δ * ((2 * M - n : ℕ) : ℝ)) * ∑ i : Fin d, (A 0 i.succ) ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ B ^ 2 * Real.exp (-a * Δ * ((2 * M - n : ℕ) : ℝ)) := by
            nlinarith [h_exc_row 0, Real.exp_pos (-a * Δ * ((2 * M - n : ℕ) : ℝ))]
  have h_exc_c_nn : 0 ≤ excToExc_c :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (pow_nonneg (hlam_nn i) _) (pow_nonneg (hlam_nn j) _)) (sq_nonneg _)))
  have h_exc_c_le : excToExc_c ≤ 4 * B ^ 2 * ε_M * Real.exp (-a * Δ * (M : ℝ)) := by
    dsimp [excToExc_c]
    have h_inner : ∀ i : Fin d,
        (∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n * (A_c i.succ j.succ) ^ 2) ≤
          (lam i) ^ M * (4 * B ^ 2 * Real.exp (-a * Δ * (M : ℝ))) := by
      intro i
      have h_split_M : 2 * M - n = M + (M - n) := by omega
      have h_li : (lam i) ^ (2 * M - n) ≤ (lam i) ^ M * Real.exp (-a * Δ * ((M - n : ℕ) : ℝ)) := by
        rw [h_split_M, pow_add]
        exact mul_le_mul_of_nonneg_left (h_pow_gap i (M - n)) (pow_nonneg (hlam_nn i) M)
      calc
        (∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n * (A_c i.succ j.succ) ^ 2)
            ≤ ∑ j : Fin d, (lam i) ^ (2 * M - n) * Real.exp (-a * Δ * (n : ℝ)) * (A_c i.succ j.succ) ^ 2 := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left (h_pow_gap j n) (pow_nonneg (hlam_nn i) _)
        _ = (lam i) ^ (2 * M - n) * Real.exp (-a * Δ * (n : ℝ)) * ∑ j : Fin d, (A_c i.succ j.succ) ^ 2 := by
              rw [← Finset.mul_sum]
        _ ≤ ((lam i) ^ M * Real.exp (-a * Δ * ((M - n : ℕ) : ℝ))) * Real.exp (-a * Δ * (n : ℝ)) * (4 * B ^ 2) := by
              have h1 := mul_le_mul_of_nonneg_right h_li (le_of_lt (Real.exp_pos (-a * Δ * (n : ℝ))))
              have h_lhs_nn : 0 ≤ ((lam i) ^ M * Real.exp (-a * Δ * ((M - n : ℕ) : ℝ))) * Real.exp (-a * Δ * (n : ℝ)) :=
                mul_nonneg (mul_nonneg (pow_nonneg (hlam_nn i) M) (le_of_lt (Real.exp_pos _))) (le_of_lt (Real.exp_pos _))
              exact mul_le_mul h1 (h_Ac_row i) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) h_lhs_nn
        _ = (lam i) ^ M * (4 * B ^ 2 * Real.exp (-a * Δ * (M : ℝ))) := by
              have h_exp_add : Real.exp (-a * Δ * ((M - n : ℕ) : ℝ)) * Real.exp (-a * Δ * (n : ℝ)) =
                  Real.exp (-a * Δ * (M : ℝ)) := by
                rw [← Real.exp_add]
                congr 1
                rw [Nat.cast_sub hn_hi]
                ring
              calc
                ((lam i) ^ M * Real.exp (-a * Δ * ((M - n : ℕ) : ℝ))) * Real.exp (-a * Δ * (n : ℝ)) * (4 * B ^ 2)
                    = (lam i) ^ M * (4 * B ^ 2) *
                        (Real.exp (-a * Δ * ((M - n : ℕ) : ℝ)) * Real.exp (-a * Δ * (n : ℝ))) := by ring
                _ = (lam i) ^ M * (4 * B ^ 2 * Real.exp (-a * Δ * (M : ℝ))) := by rw [h_exp_add]; ring
    calc
      (∑ i : Fin d, ∑ j : Fin d, (lam i) ^ (2 * M - n) * (lam j) ^ n * (A_c i.succ j.succ) ^ 2)
          ≤ ∑ i : Fin d, (lam i) ^ M * (4 * B ^ 2 * Real.exp (-a * Δ * (M : ℝ))) :=
            Finset.sum_le_sum (fun i _ => h_inner i)
      _ = 4 * B ^ 2 * ε_M * Real.exp (-a * Δ * (M : ℝ)) := by
            rw [← Finset.sum_mul]; dsimp [ε_M]; ring
  have h_mean_Ac : periodicThermalMean lam A_c M = δμ := by
    dsimp [δμ]
    rw [h_mean_diff]
    unfold periodicThermalMean
    have h00 : A_c 0 0 = 0 := by simp [A_c]
    have hss : ∀ i : Fin d, A_c i.succ i.succ = A i.succ i.succ - A 0 0 := fun i => by simp [A_c]
    simp only [h00, hss, zero_add]
    rfl
  have h_Ac_0s : ∀ i : Fin d, A_c 0 i.succ = A 0 i.succ := by
    intro i
    have hne : (0 : Fin (d + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp [A_c, hne]
  have h_cov_c_decomp :
      periodicThermalConnectedCov lam A_c M n - vac =
        (wrapVac + excToExc_c - ε_2M * vac) / Z - δμ ^ 2 := by
    unfold periodicThermalConnectedCov
    have h00 : A_c 0 0 = 0 := by simp [A_c]
    simp only [h00, h_Ac_0s, h_mean_Ac]
    change (0 ^ 2 + vac + wrapVac + excToExc_c) / Z - δμ ^ 2 - vac = _
    have hZ_def : Z = 1 + ε_2M := rfl
    field_simp [ne_of_gt hZ_pos]
    rw [hZ_def]
    ring
  have h_frac_c_abs :
      |(wrapVac + excToExc_c - ε_2M * vac) / Z| ≤
        wrapVac + excToExc_c + B ^ 2 * ε_2M := by
    rw [abs_div, abs_of_pos hZ_pos]
    have h_num : |wrapVac + excToExc_c - ε_2M * vac| ≤ wrapVac + excToExc_c + B ^ 2 * ε_2M := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · nlinarith [h_wrapVac_nn, h_exc_c_nn, hε2M_nn, h_vac_le]
      · nlinarith [h_wrapVac_nn, h_exc_c_nn, hε2M_nn, h_vac_nn]
    rw [div_le_iff₀ hZ_pos]
    have h_rhs_nn : 0 ≤ wrapVac + excToExc_c + B ^ 2 * ε_2M := by
      have hB2_nn : 0 ≤ B ^ 2 := sq_nonneg B
      nlinarith [h_wrapVac_nn, h_exc_c_nn, hε2M_nn, hB2_nn]
    have h_mul := mul_le_mul_of_nonneg_left hZ_ge1 h_rhs_nn
    linarith
  have h_δμ_sq : δμ ^ 2 ≤ 4 * B ^ 2 * ε_M ^ 2 * Real.exp (-2 * a * Δ * (M : ℝ)) := by
    have h1 : |δμ| ^ 2 ≤ (2 * B * ε_M * Real.exp (-a * Δ * (M : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg δμ) h_mean_abs 2
    rw [sq_abs] at h1
    have h_exp2 : (Real.exp (-a * Δ * (M : ℝ))) ^ 2 = Real.exp (-2 * a * Δ * (M : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc
      δμ ^ 2 ≤ 4 * B ^ 2 * ε_M ^ 2 * (Real.exp (-a * Δ * (M : ℝ))) ^ 2 := by linarith
      _ = 4 * B ^ 2 * ε_M ^ 2 * Real.exp (-2 * a * Δ * (M : ℝ)) := by rw [h_exp2]
  refine ⟨h_mean_abs, ?_⟩
  rw [h_cov_shift_inv, h_cov_c_decomp]
  have h_tri :
      |(wrapVac + excToExc_c - ε_2M * vac) / Z - δμ ^ 2| ≤
        |(wrapVac + excToExc_c - ε_2M * vac) / Z| + δμ ^ 2 := by
    calc
      |(wrapVac + excToExc_c - ε_2M * vac) / Z - δμ ^ 2|
          ≤ |(wrapVac + excToExc_c - ε_2M * vac) / Z| + |δμ ^ 2| := abs_sub _ _
      _ = |(wrapVac + excToExc_c - ε_2M * vac) / Z| + δμ ^ 2 := by rw [abs_of_nonneg (sq_nonneg δμ)]
  have h_B2_ε2M : B ^ 2 * ε_2M ≤ B ^ 2 * ε_M * Real.exp (-a * Δ * (M : ℝ)) := by
    nlinarith [h_ε2M_le, sq_nonneg B]
  calc
    |(wrapVac + excToExc_c - ε_2M * vac) / Z - δμ ^ 2|
        ≤ wrapVac + excToExc_c + B ^ 2 * ε_2M + δμ ^ 2 := by linarith
    _ ≤ B ^ 2 * Real.exp (-a * Δ * ((2 * M - n : ℕ) : ℝ)) +
          4 * B ^ 2 * ε_M * Real.exp (-a * Δ * (M : ℝ)) +
          B ^ 2 * ε_M * Real.exp (-a * Δ * (M : ℝ)) +
          4 * B ^ 2 * ε_M ^ 2 * Real.exp (-2 * a * Δ * (M : ℝ)) := by linarith
    _ = B ^ 2 * (Real.exp (-a * Δ * ((2 * M - n : ℕ) : ℝ)) +
          5 * ε_M * Real.exp (-a * Δ * (M : ℝ)) +
          4 * ε_M ^ 2 * Real.exp (-2 * a * Δ * (M : ℝ))) := by ring

/-- Diagonal periodic-torus thermal-trace to continuum Osterwalder–Schrader spectral-gap bridge:
along any diagonal scaling sequence `k → ∞` (`a_k > 0`, arbitrary Hilbert dimensions `d_k`, uniform
physical gap `Δ > 0`) for which wrap-around and half-torus thermal errors vanish against the
renormalized operator scale `B_k`, any continuum limit of periodic connected 2-point functions
inherits nonnegativity and exponential OS clustering `C_tu ≤ exp(-Δ u) C_t`. -/
public theorem diagonal_periodic_torus_continuum_gap_transfer
    (d : ℕ → ℕ)
    (lam : ∀ k, Fin (d k) → ℝ)
    (A : ∀ k, Fin (d k + 1) → Fin (d k + 1) → ℝ)
    (a B : ℕ → ℝ) (M n_t n_tu : ℕ → ℕ)
    (Δ u C_t C_tu : ℝ)
    (hΔ : 0 < Δ)
    (ha : ∀ k, 0 < a k) (hB : ∀ k, 0 ≤ B k)
    (hn_le : ∀ k, n_t k ≤ n_tu k)
    (hntu_M : ∀ k, n_tu k ≤ M k)
    (hlam_nn : ∀ k (i : Fin (d k)), 0 ≤ lam k i)
    (hlam_gap : ∀ k (i : Fin (d k)), lam k i ≤ Real.exp (-a k * Δ))
    (hrow : ∀ k (i : Fin (d k + 1)), (∑ j : Fin (d k + 1), (A k i j) ^ 2) ≤ (B k) ^ 2)
    (hu : Tendsto (fun k => ((n_tu k - n_t k : ℕ) : ℝ) * a k) atTop (𝓝 u))
    (h_wrap_t : Tendsto (fun k => (B k) ^ 2 * Real.exp (-a k * Δ * ((2 * M k - n_t k : ℕ) : ℝ))) atTop (𝓝 0))
    (h_wrap_tu : Tendsto (fun k => (B k) ^ 2 * Real.exp (-a k * Δ * ((2 * M k - n_tu k : ℕ) : ℝ))) atTop (𝓝 0))
    (h_exc2 : Tendsto (fun k => (B k) ^ 2 * (∑ i : Fin (d k), (lam k i) ^ (M k)) *
      Real.exp (-a k * Δ * (M k : ℝ))) atTop (𝓝 0))
    (h_exc1 : Tendsto (fun k => B k * (∑ i : Fin (d k), (lam k i) ^ (M k)) *
      Real.exp (-a k * Δ * (M k : ℝ))) atTop (𝓝 0))
    (hC_t : Tendsto (fun k => periodicThermalConnectedCov (lam k) (A k) (M k) (n_t k)) atTop (𝓝 C_t))
    (hC_tu : Tendsto (fun k => periodicThermalConnectedCov (lam k) (A k) (M k) (n_tu k)) atTop (𝓝 C_tu)) :
    0 ≤ C_t ∧ 0 ≤ C_tu ∧ C_tu ≤ Real.exp (-Δ * u) * C_t := by
  let ε_M : ℕ → ℝ := fun k => ∑ i : Fin (d k), (lam k i) ^ (M k)
  let err : (ℕ → ℕ) → ℕ → ℝ := fun n k =>
    (B k) ^ 2 * (Real.exp (-a k * Δ * ((2 * M k - n k : ℕ) : ℝ)) +
      5 * ε_M k * Real.exp (-a k * Δ * (M k : ℝ)) +
      4 * (ε_M k) ^ 2 * Real.exp (-2 * a k * Δ * (M k : ℝ)))
  have h_sq_zero :
      Tendsto (fun k => 4 * (B k * ε_M k * Real.exp (-a k * Δ * (M k : ℝ))) ^ 2) atTop (𝓝 0) := by
    have h1 := h_exc1.pow 2
    have h2 := h1.const_mul 4
    simpa using h2
  have h_sq_eq : ∀ k,
      (B k) ^ 2 * (4 * (ε_M k) ^ 2 * Real.exp (-2 * a k * Δ * (M k : ℝ))) =
        4 * (B k * ε_M k * Real.exp (-a k * Δ * (M k : ℝ))) ^ 2 := by
    intro k
    have hexp : (Real.exp (-a k * Δ * (M k : ℝ))) ^ 2 = Real.exp (-2 * a k * Δ * (M k : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc
      (B k) ^ 2 * (4 * (ε_M k) ^ 2 * Real.exp (-2 * a k * Δ * (M k : ℝ)))
          = 4 * (B k) ^ 2 * (ε_M k) ^ 2 * (Real.exp (-a k * Δ * (M k : ℝ))) ^ 2 := by
            rw [hexp]; ring
      _ = 4 * (B k * ε_M k * Real.exp (-a k * Δ * (M k : ℝ))) ^ 2 := by ring
  have h_err_zero : ∀ (n : ℕ → ℕ),
      Tendsto (fun k => (B k) ^ 2 * Real.exp (-a k * Δ * ((2 * M k - n k : ℕ) : ℝ))) atTop (𝓝 0) →
        Tendsto (err n) atTop (𝓝 0) := by
    intro n h_w
    have h_mid : Tendsto (fun k => 5 * ((B k) ^ 2 * ε_M k * Real.exp (-a k * Δ * (M k : ℝ)))) atTop (𝓝 0) := by
      simpa using h_exc2.const_mul 5
    have h_sum := (h_w.add h_mid).add h_sq_zero
    have h_eq : err n = fun k =>
        (B k) ^ 2 * Real.exp (-a k * Δ * ((2 * M k - n k : ℕ) : ℝ)) +
          5 * ((B k) ^ 2 * ε_M k * Real.exp (-a k * Δ * (M k : ℝ))) +
          4 * (B k * ε_M k * Real.exp (-a k * Δ * (M k : ℝ))) ^ 2 := by
      funext k
      dsimp [err]
      have hsq := h_sq_eq k
      linarith
    rw [h_eq]
    simpa using h_sum
  have h_vac_tendsto : ∀ (n : ℕ → ℕ) (C : ℝ),
      (∀ k, n k ≤ M k) →
      Tendsto (fun k => (B k) ^ 2 * Real.exp (-a k * Δ * ((2 * M k - n k : ℕ) : ℝ))) atTop (𝓝 0) →
      Tendsto (fun k => periodicThermalConnectedCov (lam k) (A k) (M k) (n k)) atTop (𝓝 C) →
      Tendsto (fun k => infiniteTimeVacuumCorr (lam k) (A k) (n k)) atTop (𝓝 C) := by
    intro n C hnM hw hC
    have h_diff_zero :
        Tendsto (fun k => infiniteTimeVacuumCorr (lam k) (A k) (n k) -
          periodicThermalConnectedCov (lam k) (A k) (M k) (n k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) (h_err_zero n hw)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (periodic_thermal_mean_and_wraparound_bound (lam k) (A k) (a k) Δ (B k) (M k) (n k)
        (ha k) hΔ (hB k) (hnM k) (hlam_nn k) (hlam_gap k) (hrow k)).2
    have h_add := hC.add h_diff_zero
    simpa using h_add
  have h_vac_t := h_vac_tendsto n_t C_t (fun k => le_trans (hn_le k) (hntu_M k)) h_wrap_t hC_t
  have h_vac_tu := h_vac_tendsto n_tu C_tu hntu_M h_wrap_tu hC_tu
  have h_vac_nn : ∀ (n : ℕ → ℕ) (k : ℕ), 0 ≤ infiniteTimeVacuumCorr (lam k) (A k) (n k) :=
    fun n k => Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg (hlam_nn k i) _) (sq_nonneg _))
  have hCt_nn : 0 ≤ C_t := ge_of_tendsto' h_vac_t (h_vac_nn n_t)
  have hCtu_nn : 0 ≤ C_tu := ge_of_tendsto' h_vac_tu (h_vac_nn n_tu)
  have h_step_decay : ∀ k,
      infiniteTimeVacuumCorr (lam k) (A k) (n_tu k) ≤
        Real.exp (-Δ * (((n_tu k - n_t k : ℕ) : ℝ) * a k)) *
          infiniteTimeVacuumCorr (lam k) (A k) (n_t k) := by
    intro k
    unfold infiniteTimeVacuumCorr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h_add_n : n_tu k = n_t k + (n_tu k - n_t k) := (Nat.add_sub_of_le (hn_le k)).symm
    have h_pow_le : (lam k i) ^ (n_tu k - n_t k) ≤
        Real.exp (-Δ * (((n_tu k - n_t k : ℕ) : ℝ) * a k)) := by
      calc
        (lam k i) ^ (n_tu k - n_t k)
            ≤ (Real.exp (-a k * Δ)) ^ (n_tu k - n_t k) :=
              pow_le_pow_left₀ (hlam_nn k i) (hlam_gap k i) _
        _ = Real.exp (-Δ * (((n_tu k - n_t k : ℕ) : ℝ) * a k)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
    have h_lam_split : (lam k i) ^ (n_tu k) ≤
        Real.exp (-Δ * (((n_tu k - n_t k : ℕ) : ℝ) * a k)) * (lam k i) ^ (n_t k) := by
      calc
        (lam k i) ^ (n_tu k)
            = (lam k i) ^ (n_tu k - n_t k) * (lam k i) ^ (n_t k) := by
              conv_lhs => rw [h_add_n]
              rw [pow_add, mul_comm]
        _ ≤ Real.exp (-Δ * (((n_tu k - n_t k : ℕ) : ℝ) * a k)) * (lam k i) ^ (n_t k) :=
              mul_le_mul_of_nonneg_right h_pow_le (pow_nonneg (hlam_nn k i) _)
    calc
      (lam k i) ^ (n_tu k) * (A k 0 i.succ) ^ 2
          ≤ (Real.exp (-Δ * (((n_tu k - n_t k : ℕ) : ℝ) * a k)) * (lam k i) ^ (n_t k)) *
              (A k 0 i.succ) ^ 2 :=
            mul_le_mul_of_nonneg_right h_lam_split (sq_nonneg _)
      _ = Real.exp (-Δ * (((n_tu k - n_t k : ℕ) : ℝ) * a k)) *
            ((lam k i) ^ (n_t k) * (A k 0 i.succ) ^ 2) := by ring
  have h_exp_tendsto :
      Tendsto (fun k => Real.exp (-Δ * (((n_tu k - n_t k : ℕ) : ℝ) * a k))) atTop
        (𝓝 (Real.exp (-Δ * u))) :=
    (Real.continuous_exp.tendsto (-Δ * u)).comp ((tendsto_const_nhds (x := -Δ)).mul hu)
  have h_rhs_tendsto := h_exp_tendsto.mul h_vac_t
  exact ⟨hCt_nn, hCtu_nn, le_of_tendsto_of_tendsto' h_vac_tu h_rhs_tendsto h_step_decay⟩

/-- Slow-logarithmic periodic-torus blow-up counterexample:
for a `2`-state transfer system (`d = 1`) with excited eigenvalue `λ_k = exp(-a_k Δ)` (`Δ > 0`) and
`a_k⁻ᵖ`-renormalized diagonal observable `A_k = diag(0, a_k⁻ᵖ)` (`p > 0`), the infinite-time vacuum
two-point correlator vanishes identically (`C_vac ≡ 0`), yet along any integer half-torus sequence
`M_k` in the slow-logarithmic window `(a_k)^c ≤ exp(-a_k Δ (2 M_k)) ≤ (a_k)^{c_lo}` with
`0 < c_lo` and `c < 2p`:
1. the physical torus length diverges (`a_k (2 M_k) → +∞`), satisfying the macroscopic physical-volume
   hypothesis, while
2. the periodic connected covariance diverges to `+∞` at rate `≥ (1 / 4) a_k^{c - 2p}`. -/
public theorem slow_logarithmic_torus_renormalized_thermal_blowup
    (a : ℕ → ℝ) (M n : ℕ → ℕ) (Δ p c c_lo : ℝ)
    (hΔ : 0 < Δ) (hp : 0 < p) (hc_lo : 0 < c_lo) (hc_lt : c < 2 * p)
    (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (𝓝 0))
    (hn_le : ∀ k, n k ≤ 2 * M k)
    (h_slow_lo : ∀ k, (a k) ^ c ≤ Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ)))
    (h_slow_hi : ∀ k, Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ)) ≤ (a k) ^ c_lo) :
    let lam : ℕ → Fin 1 → ℝ := fun k _ => Real.exp (-a k * Δ)
    let A : ℕ → Fin 2 → Fin 2 → ℝ := fun k i j =>
      if i = 1 ∧ j = 1 then (a k) ^ (-p) else 0
    Tendsto (fun k => a k * (2 * (M k : ℝ))) atTop atTop ∧
      (∀ k, infiniteTimeVacuumCorr (lam k) (A k) (n k) = 0) ∧
      Tendsto (fun k => periodicThermalConnectedCov (lam k) (A k) (M k) (n k)) atTop atTop := by
  intro lam A
  have _ := hp
  have h_rpow_zero : ∀ q : ℝ, 0 < q → Tendsto (fun k => (a k) ^ q) atTop (𝓝 0) := by
    intro q hq
    refine tendsto_order.mpr ⟨fun ε hε => Eventually.of_forall (fun k =>
      lt_of_lt_of_le hε (Real.rpow_nonneg (le_of_lt (ha_pos k)) q)), fun ε hε => ?_⟩
    let δ : ℝ := ε ^ (1 / q)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hε (1 / q)
    filter_upwards [(tendsto_order.mp ha_zero).2 δ hδ_pos] with k hk
    have hpow : (a k) ^ q < δ ^ q := Real.rpow_lt_rpow (le_of_lt (ha_pos k)) hk hq
    have hδq : δ ^ q = ε := by
      dsimp [δ]
      rw [← Real.rpow_mul (le_of_lt hε), one_div_mul_cancel (ne_of_gt hq), Real.rpow_one]
    rwa [hδq] at hpow
  -- Conclusion 1: physical torus length `a_k * (2 M_k) → +∞`.
  have h_phys_vol : Tendsto (fun k => a k * (2 * (M k : ℝ))) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    have h_ac_zero := h_rpow_zero c_lo hc_lo
    have h_ev : ∀ᶠ k in atTop, (a k) ^ c_lo < Real.exp (-Δ * R) :=
      (tendsto_order.mp h_ac_zero).2 (Real.exp (-Δ * R)) (Real.exp_pos _)
    rcases Filter.eventually_atTop.mp h_ev with ⟨K0, hK0⟩
    refine ⟨K0, fun k hk => ?_⟩
    have h_exp_le : Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ)) ≤ Real.exp (-Δ * R) :=
      le_trans (h_slow_hi k) (le_of_lt (hK0 k hk))
    have h_arg_le : -a k * Δ * ((2 * M k : ℕ) : ℝ) ≤ -Δ * R :=
      Real.exp_le_exp.mp h_exp_le
    have h_cast : ((2 * M k : ℕ) : ℝ) = 2 * (M k : ℝ) := by push_cast; ring
    rw [h_cast] at h_arg_le
    have h_mul_le : Δ * R ≤ Δ * (a k * (2 * (M k : ℝ))) := by linarith
    exact le_of_mul_le_mul_left h_mul_le hΔ
  -- Conclusion 2: infinite-time vacuum two-point correlator vanishes identically.
  have h_vac_zero : ∀ k, infiniteTimeVacuumCorr (lam k) (A k) (n k) = 0 := by
    intro k
    unfold infiniteTimeVacuumCorr
    simp [A]
  refine ⟨h_phys_vol, h_vac_zero, ?_⟩
  -- Conclusion 3: periodic connected covariance diverges to `+∞`.
  have h_cov_exact : ∀ k,
      periodicThermalConnectedCov (lam k) (A k) (M k) (n k) =
        (Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ)) * ((a k) ^ (-p)) ^ 2) /
          (1 + Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ))) ^ 2 := by
    intro k
    unfold periodicThermalConnectedCov periodicThermalMean
    simp only [Fin.sum_univ_one]
    have hA00 : A k 0 0 = 0 := by simp [A]
    have hA01 : A k 0 ((0 : Fin 1).succ) = 0 := by
      change A k 0 1 = 0; simp [A]
    have hA11 : A k ((0 : Fin 1).succ) ((0 : Fin 1).succ) = (a k) ^ (-p) := by
      change A k 1 1 = (a k) ^ (-p); simp [A]
    rw [hA00, hA01, hA11]
    have h_lam_pow : ∀ m : ℕ, (lam k 0) ^ m = Real.exp (-a k * Δ * (m : ℝ)) := by
      intro m
      dsimp [lam]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have h_comb : (lam k 0) ^ (2 * M k - n k) * (lam k 0) ^ (n k) =
        Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ)) := by
      rw [← pow_add, Nat.sub_add_cancel (hn_le k), h_lam_pow]
    rw [h_comb, h_lam_pow (2 * M k)]
    set x : ℝ := Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ))
    have hx_pos : 0 < 1 + x := by dsimp [x]; linarith [Real.exp_pos (-a k * Δ * ((2 * M k : ℕ) : ℝ))]
    field_simp [ne_of_gt hx_pos]
    ring
  have h_x_le1 : ∀ k, Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ)) ≤ 1 := by
    intro k
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ a k * Δ * ((2 * M k : ℕ) : ℝ) :=
      mul_nonneg (mul_nonneg (le_of_lt (ha_pos k)) (le_of_lt hΔ)) (Nat.cast_nonneg _)
    linarith
  have h_lower : ∀ k,
      (1 / 4 : ℝ) * (a k) ^ (c - 2 * p) ≤
        periodicThermalConnectedCov (lam k) (A k) (M k) (n k) := by
    intro k
    rw [h_cov_exact k]
    have ha_k := ha_pos k
    have h_rpow_comb : (a k) ^ c * ((a k) ^ (-p)) ^ 2 = (a k) ^ (c - 2 * p) := by
      have hsq : ((a k) ^ (-p)) ^ 2 = (a k) ^ (-2 * p) := by
        rw [sq, ← Real.rpow_add ha_k]; congr 1; ring
      rw [hsq, ← Real.rpow_add ha_k]; congr 1; ring
    have h_num_ge : (a k) ^ (c - 2 * p) ≤
        Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ)) * ((a k) ^ (-p)) ^ 2 := by
      rw [← h_rpow_comb]
      exact mul_le_mul_of_nonneg_right (h_slow_lo k) (sq_nonneg _)
    have h_den_le : (1 + Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ))) ^ 2 ≤ 4 := by
      have hx1 := h_x_le1 k
      have hx0 : 0 < Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ)) := Real.exp_pos _
      nlinarith
    have h_den_pos : 0 < (1 + Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ))) ^ 2 := by
      have hx0 : 0 < Real.exp (-a k * Δ * ((2 * M k : ℕ) : ℝ)) := Real.exp_pos _
      positivity
    rw [le_div_iff₀ h_den_pos]
    have h_ac_nn : 0 ≤ (a k) ^ (c - 2 * p) := Real.rpow_nonneg (le_of_lt ha_k) _
    nlinarith
  have h_blowup : Tendsto (fun k => (1 / 4 : ℝ) * (a k) ^ (c - 2 * p)) atTop atTop := by
    let q : ℝ := 2 * p - c
    have hq_pos : 0 < q := by dsimp [q]; linarith
    have h_q_zero : Tendsto (fun k => (a k) ^ q) atTop (𝓝 0) := h_rpow_zero q hq_pos
    have h_q_pos_all : ∀ k, 0 < (a k) ^ q := fun k => Real.rpow_pos_of_pos (ha_pos k) q
    have h_q_nhdsGT : Tendsto (fun k => (a k) ^ q) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_q_zero
        (Eventually.of_forall h_q_pos_all)
    have h_inv_inf : Tendsto (fun k => ((a k) ^ q)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp h_q_nhdsGT
    have h_eq : (fun k => (1 / 4 : ℝ) * (a k) ^ (c - 2 * p)) =
        (fun k => (1 / 4 : ℝ) * ((a k) ^ q)⁻¹) := by
      funext k
      have hneg : c - 2 * p = -q := by dsimp [q]; ring
      rw [hneg, Real.rpow_neg (le_of_lt (ha_pos k))]
    rw [h_eq]
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) h_inv_inf
  exact tendsto_atTop_mono h_lower h_blowup

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.ParityHeightPosteriorOSBridge
