import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.GaussCircleAndDirichletDivisor.CubicConeMultiscaleAndSaddleBarriers

/-!
# Lattice-Point Remainders, Symmetric Hyperbola Identities, and Dyadic Operator Inversion

Pure-kernel formalization of the canonical arithmetic and analytic foundations of **Gauss's Circle
Problem** (`N_C(X) = π X + Δ_C(X)`) and **Dirichlet's Divisor Problem**
(`N_H(X) = X log X + (2 γ - 1) X + Δ_H(X)`), together with the quotient-summation and dyadic
inversion machinery of B. Cloitre, *"Fibonacci, Dirichlet, and Gauss in a single sum"*
(`arXiv:2607.20960v1`, July 2026, §§1–2 & §§5–6):

1. **Canonical Lattice Counts and Remainder Terms**:
   - `gaussCircleLatticeFinset`, `gaussCircleCount`, and `gaussCircleError` (`N_C(X) - π X`),
     with exact membership characterization `(a, b) ∈ gaussCircleLatticeFinset X ↔ a² + b² ≤ X`
     (`mem_gaussCircleLatticeFinset_iff`) and floor invariance `N_C(X) = N_C(⌊X⌋)`
     (`gaussCircleCount_eq_intFloor`).
   - `dirichletDivisorSum` (`∑_{1 ≤ n ≤ X} τ(n)`), `dirichletHyperbolaFloorSum`
     (`∑_{1 ≤ k ≤ X} ⌊X / k⌋`), `divisorMainTerm`
     (`X log X + (2 γ - 1) X` via `Real.eulerMascheroniConstant`), and `dirichletDivisorError`.
2. **Exact Divisor-Hyperbola & Symmetric Inclusion–Exclusion Identities**:
   - `dirichletDivisorSum_eq_hyperbolaFloorSum`: `∑_{1 ≤ n ≤ X} τ(n) = ∑_{1 ≤ k ≤ X} ⌊X / k⌋`.
   - `dirichlet_symmetric_hyperbola_identity`: Dirichlet's exact `√N`-hyperbola decomposition
     `∑_{1 ≤ k ≤ N} (N / k) + ⌊√N⌋² = 2 * ∑_{1 ≤ k ≤ ⌊√N⌋} (N / k)`.
3. **Cloitre's Quotient-Summation Lemma and Main-Term Cancellations**
   (`arXiv:2607.20960v1`, Lemma 2.1, Eq. (5.1), Theorem 1.1 & Theorem 7.1):
   - `cloitre_quotient_summation_identity`: for every `ω : ℕ → ℝ` with `ω 0 = 0`,
     `∑_{1 ≤ k ≤ N} ω(N / k) = ∑_{1 ≤ q ≤ N} (ω(q) - ω(q - 1)) * (N / q)`.
   - `cloitre_odd_quotient_hyperbola_identity`:
     `#{1 ≤ k ≤ N | (N / k) % 2 = 1} + 2 * ∑_{1 ≤ k ≤ N / 2} ((N / 2) / k) = ∑_{1 ≤ k ≤ N} (N / k)`.
   - `cloitre_even_main_term_cancellation` and `cloitre_lucas_odd_main_term_cancellation`:
     exact cancellation of `X log X` and `(2 γ - 1) X` in both `2 M(X/2) - 5 M(X/4) + 2 M(X/8)`
     and `M(X) - 3 M(X/2) + 3 M(X/4) - 2 M(X/8)`, leaving `(3 log 2 / 4) * X`.
4. **Non-Weakening Dyadic Operator Inversion (`arXiv:2607.20960v1`, Proposition 6.1)**:
   - `circle_dyadic_difference_inversion_bound`: `|Δ(n) - Δ(n / 2)| ≤ C n^θ` (`θ > 0`) implies
     `|Δ(n)| ≤ (C / (1 - (1/2)^θ)) * n^θ` for all `n ≥ 1`.
   - `divisor_upward_dyadic_telescoping` and `divisor_upward_dyadic_inversion_bound`:
     for `0 ≤ θ < 1`, `|Δ(2 k) - 2 Δ(k)| ≤ C k^θ` implies uniform `O(m^θ)` control with explicit
     constant `C / (2 - 2^θ)` once `Δ(2^J m) / 2^J → 0`.
-/

set_option autoImplicit false

namespace TruthMines.GaussCircleAndDirichletDivisor

/-! ## Section 1: Gauss Circle Lattice Finset, Count, and Error Term -/

private theorem int_abs_le_sq (z : ℤ) : z ≤ z ^ 2 ∧ -z ≤ z ^ 2 := by
  by_cases hz : 0 ≤ z
  · by_cases hz0 : z = 0
    · subst hz0; simp
    · have h1 : 1 ≤ z := by omega
      have hmul : z * 1 ≤ z * z := Int.mul_le_mul_of_nonneg_left h1 hz
      exact ⟨by simpa [sq] using hmul, by linarith⟩
  · have hneg1 : 1 ≤ -z := by omega
    have hmul : (-z) * 1 ≤ (-z) * (-z) := Int.mul_le_mul_of_nonneg_left hneg1 (by omega)
    have hsq : (-z) * (-z) = z ^ 2 := by ring
    exact ⟨by nlinarith, by linarith⟩

/-- Explicit finite set of integer lattice points `(a, b) ∈ ℤ²` inside or on the circle
`a² + b² ≤ X`. -/
noncomputable def gaussCircleLatticeFinset (X : ℝ) : Finset (ℤ × ℤ) :=
  if X < 0 then ∅
  else
    (Finset.Icc (-⌊X⌋) ⌊X⌋ ×ˢ Finset.Icc (-⌊X⌋) ⌊X⌋).filter
      (fun p => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ X)

/-- Exact characterization of `gaussCircleLatticeFinset X` for all `X : ℝ` without auxiliary box
conditions. -/
theorem mem_gaussCircleLatticeFinset_iff (X : ℝ) (p : ℤ × ℤ) :
    p ∈ gaussCircleLatticeFinset X ↔ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ X := by
  dsimp [gaussCircleLatticeFinset]
  split_ifs with hneg
  · simp only [Finset.notMem_empty, false_iff]
    have hnonneg : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
    linarith
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · exact fun h => h.2
    · intro hle
      refine ⟨⟨?_, ?_⟩, hle⟩
      · have h1 := int_abs_le_sq p.1
        have hp1_le : (p.1 : ℝ) ≤ X := by
          have hz : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by exact_mod_cast h1.1
          have h2 : (0 : ℝ) ≤ (p.2 : ℝ) ^ 2 := sq_nonneg _
          linarith
        have hnp1_le : ((-p.1 : ℤ) : ℝ) ≤ X := by
          have hz : ((-p.1 : ℤ) : ℝ) ≤ (p.1 : ℝ) ^ 2 := by exact_mod_cast h1.2
          have h2 : (0 : ℝ) ≤ (p.2 : ℝ) ^ 2 := sq_nonneg _
          linarith
        have hhi : p.1 ≤ ⌊X⌋ := Int.le_floor.mpr hp1_le
        have hlo' : -p.1 ≤ ⌊X⌋ := Int.le_floor.mpr hnp1_le
        omega
      · have h2 := int_abs_le_sq p.2
        have hp2_le : (p.2 : ℝ) ≤ X := by
          have hz : (p.2 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by exact_mod_cast h2.1
          have h1 : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 := sq_nonneg _
          linarith
        have hnp2_le : ((-p.2 : ℤ) : ℝ) ≤ X := by
          have hz : ((-p.2 : ℤ) : ℝ) ≤ (p.2 : ℝ) ^ 2 := by exact_mod_cast h2.2
          have h1 : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 := sq_nonneg _
          linarith
        have hhi : p.2 ≤ ⌊X⌋ := Int.le_floor.mpr hp2_le
        have hlo' : -p.2 ≤ ⌊X⌋ := Int.le_floor.mpr hnp2_le
        omega

/-- Number `N_C(X) = #{(a, b) ∈ ℤ² : a² + b² ≤ X}` of integer lattice points in the closed disk of
radius `√X`. -/
noncomputable def gaussCircleCount (X : ℝ) : ℕ :=
  (gaussCircleLatticeFinset X).card

/-- Gauss circle remainder term `Δ_C(X) = N_C(X) - π X`. -/
noncomputable def gaussCircleError (X : ℝ) : ℝ :=
  (gaussCircleCount X : ℝ) - Real.pi * X

/-- Since `a² + b²` is an integer, `N_C(X) = N_C(⌊X⌋)` for every `X : ℝ` (`arXiv:2607.20960v1`,
§6, p. 8). -/
theorem gaussCircleCount_eq_intFloor (X : ℝ) :
    gaussCircleCount X = gaussCircleCount (⌊X⌋ : ℝ) := by
  dsimp [gaussCircleCount]
  congr 1
  ext p
  rw [mem_gaussCircleLatticeFinset_iff, mem_gaussCircleLatticeFinset_iff]
  have hcast : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) := by
    push_cast; ring
  rw [hcast, ← Int.le_floor]
  exact_mod_cast Iff.rfl

theorem gaussCircleCount_zero : gaussCircleCount 0 = 1 := by
  have heq : gaussCircleLatticeFinset 0 = {(0, 0)} := by
    ext p
    rw [mem_gaussCircleLatticeFinset_iff, Finset.mem_singleton]
    constructor
    · intro h
      have h1 : (p.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      have h2 : (p.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      have hp1 : p.1 = 0 := by exact_mod_cast sq_eq_zero_iff.mp h1
      have hp2 : p.2 = 0 := by exact_mod_cast sq_eq_zero_iff.mp h2
      exact Prod.ext hp1 hp2
    · rintro rfl
      simp
  dsimp [gaussCircleCount]
  rw [heq, Finset.card_singleton]

/-! ## Section 2: Dirichlet Divisor Sum, Hyperbola Floor Sum, and Symmetric Identity -/

/-- Summatory divisor function `N_H(X) = ∑_{1 ≤ n ≤ X} τ(n)`. -/
noncomputable def dirichletDivisorSum (X : ℝ) : ℕ :=
  if X < 1 then 0 else (Finset.Icc 1 ⌊X⌋₊).sum (fun n => n.divisors.card)

/-- Hyperbola floor sum `∑_{1 ≤ k ≤ X} ⌊X / k⌋`. -/
noncomputable def dirichletHyperbolaFloorSum (X : ℝ) : ℕ :=
  if X < 1 then 0 else (Finset.Icc 1 ⌊X⌋₊).sum (fun k => ⌊X⌋₊ / k)

/-- Smooth leading term `X log X + (2 γ - 1) X` of Dirichlet's divisor sum (`γ` = Euler–Mascheroni
constant `Real.eulerMascheroniConstant`). -/
noncomputable def divisorMainTerm (X : ℝ) : ℝ :=
  X * Real.log X + (2 * Real.eulerMascheroniConstant - 1) * X

/-- Dirichlet divisor remainder term `Δ_H(X) = ∑_{1 ≤ n ≤ X} τ(n) - (X log X + (2 γ - 1) X)`. -/
noncomputable def dirichletDivisorError (X : ℝ) : ℝ :=
  (dirichletDivisorSum X : ℝ) - divisorMainTerm X

/-- Hyperbola lattice finset `{(a, b) ∈ [1, N]² : a * b ≤ N}`. -/
def hyperbolaLatticeFinset (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)

private theorem card_hyperbolaLatticeFinset_eq_floorSum (N : ℕ) :
    (hyperbolaLatticeFinset N).card = (Finset.Icc 1 N).sum (fun k => N / k) := by
  have hbij :
      hyperbolaLatticeFinset N =
      (Finset.Icc 1 N).biUnion (fun k => (Finset.Icc 1 (N / k)).map
        ⟨fun b => (k, b), fun b₁ b₂ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨a, b⟩
    simp only [hyperbolaLatticeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨⟨ha1, haN⟩, ⟨hb1, _⟩⟩, hab⟩
      refine ⟨a, ⟨ha1, haN⟩, b, ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩, rfl⟩
      rwa [mul_comm]
    · rintro ⟨k, ⟨hk1, hkN⟩, b', ⟨hb1, hb_div⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hmul : k * b' ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega)).mp hb_div
      have hbN : b' ≤ N := by
        calc b' ≤ k * b' := Nat.le_mul_of_pos_left b' (by omega)
        _ ≤ N := hmul
      exact ⟨⟨⟨hk1, hkN⟩, ⟨hb1, hbN⟩⟩, hmul⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.card_map, Nat.card_Icc, Nat.add_sub_cancel]
  · intro k₁ _ k₂ _ hne s hs₁ hs₂ p hp
    have h1 := hs₁ hp
    have h2 := hs₂ hp
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨b₁, _, heq₁⟩
    rcases h2 with ⟨b₂, _, heq₂⟩
    have : k₁ = k₂ := by
      have hp1 : p.1 = k₁ := congrArg Prod.fst heq₁.symm
      have hp2 : p.1 = k₂ := congrArg Prod.fst heq₂.symm
      exact hp1.symm.trans hp2
    exact False.elim (hne this)

private theorem nat_div_succ_eq (N k : ℕ) (hk : 1 ≤ k) :
    (N + 1) / k = N / k + (if k ∣ (N + 1) then 1 else 0) := by
  have hmod := Nat.div_add_mod N k
  by_cases hdvd : k ∣ (N + 1)
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
      · simp at hq
      · omega
    have hN_eq : N = k * (q - 1) + (k - 1) := by
      have : k * q = k * (q - 1) + k := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega]
        ring
      omega
    have h1 : (N + 1) / k = q := by
      rw [hq, Nat.mul_div_right q (by omega)]
    have h2 : N / k = q - 1 := by
      have hlt : k - 1 < k := by omega
      have : (k - 1 + k * (q - 1)) / k = (k - 1) / k + (q - 1) :=
        Nat.add_mul_div_left (k - 1) (q - 1) (by omega)
      have h0 : (k - 1) / k = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hlt)
      have hcomm : N = k - 1 + k * (q - 1) := by linarith
      rw [hcomm, this, h0, zero_add]
    omega
  · simp only [hdvd, ↓reduceIte, add_zero]
    have hrem_lt : N % k + 1 < k := by
      by_contra hge
      have hmod_lt : N % k < k := Nat.mod_lt N (by omega)
      have hrem_eq : N % k + 1 = k := by omega
      apply hdvd
      refine ⟨N / k + 1, ?_⟩
      calc N + 1 = k * (N / k) + (N % k + 1) := by omega
      _ = k * (N / k) + k := by rw [hrem_eq]
      _ = k * (N / k + 1) := by ring
    have hN1 : N + 1 = (N % k + 1) + k * (N / k) := by omega
    rw [hN1, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), zero_add]

/-- Exact equality `∑_{1 ≤ n ≤ N} τ(n) = ∑_{1 ≤ k ≤ N} (N / k)` for all `N : ℕ`. -/
theorem divisorSumNat_eq_floorSumNat (N : ℕ) :
    (Finset.Icc 1 N).sum (fun n => n.divisors.card) =
      (Finset.Icc 1 N).sum (fun k => N / k) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsplit_l :
        (Finset.Icc 1 (m + 1)).sum (fun n => n.divisors.card) =
        (Finset.Icc 1 m).sum (fun n => n.divisors.card) + (m + 1).divisors.card := by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
    have hsplit_r :
        (Finset.Icc 1 (m + 1)).sum (fun k => (m + 1) / k) =
        (Finset.Icc 1 m).sum (fun k => m / k) +
          (Finset.Icc 1 (m + 1)).sum (fun k => if k ∣ (m + 1) then 1 else 0) := by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hself : (m + 1) / (m + 1) = 1 := Nat.div_self (by omega)
      have hdvd_self : (m + 1) ∣ (m + 1) := dvd_refl _
      simp only [hself, hdvd_self, ↓reduceIte]
      have hsum_step :
          (Finset.Icc 1 m).sum (fun k => (m + 1) / k) =
          (Finset.Icc 1 m).sum (fun k => m / k) +
            (Finset.Icc 1 m).sum (fun k => if k ∣ (m + 1) then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact nat_div_succ_eq m k hk.1
      omega
    have hdiv_eq :
        (m + 1).divisors.card =
        (Finset.Icc 1 (m + 1)).sum (fun k => if k ∣ (m + 1) then 1 else 0) := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
    rw [hsplit_l, ih, hdiv_eq, hsplit_r]

/-- Exact equality `dirichletDivisorSum X = dirichletHyperbolaFloorSum X` for all `X : ℝ`. -/
theorem dirichletDivisorSum_eq_hyperbolaFloorSum (X : ℝ) :
    dirichletDivisorSum X = dirichletHyperbolaFloorSum X := by
  dsimp [dirichletDivisorSum, dirichletHyperbolaFloorSum]
  split_ifs with h
  · rfl
  · exact divisorSumNat_eq_floorSumNat ⌊X⌋₊

/-- **Dirichlet's Symmetric Hyperbola Identity**:
For every `N : ℕ`, with `s = ⌊√N⌋` (`Nat.sqrt N`),
`∑_{1 ≤ k ≤ N} (N / k) + s² = 2 * ∑_{1 ≤ k ≤ s} (N / k)`. -/
theorem dirichlet_symmetric_hyperbola_identity (N : ℕ) :
    (Finset.Icc 1 N).sum (fun k => N / k) + Nat.sqrt N * Nat.sqrt N =
      2 * (Finset.Icc 1 (Nat.sqrt N)).sum (fun k => N / k) := by
  let s := Nat.sqrt N
  have hs_le : s ≤ N := Nat.sqrt_le_self N
  have hs_sq : s * s ≤ N := Nat.sqrt_le N
  let H := hyperbolaLatticeFinset N
  let HL := H.filter (fun p => p.1 ≤ s)
  let HR := H.filter (fun p => p.2 ≤ s)
  have hHL_card : HL.card = (Finset.Icc 1 s).sum (fun k => N / k) := by
    have hbij :
        HL = (Finset.Icc 1 s).biUnion (fun k => (Finset.Icc 1 (N / k)).map
          ⟨fun b => (k, b), fun b₁ b₂ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨a, b⟩
      simp only [HL, H, hyperbolaLatticeFinset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩, has⟩
        refine ⟨a, ⟨ha1, has⟩, b, ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩, rfl⟩
        rwa [mul_comm]
      · rintro ⟨k, ⟨hk1, hks⟩, b', ⟨hb1, hb_div⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have hmul : k * b' ≤ N := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega)).mp hb_div
        have hbN : b' ≤ N := (Nat.le_mul_of_pos_left b' (by omega)).trans hmul
        exact ⟨⟨⟨⟨hk1, hks.trans hs_le⟩, ⟨hb1, hbN⟩⟩, hmul⟩, hks⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl ?_
      intro k _
      rw [Finset.card_map, Nat.card_Icc, Nat.add_sub_cancel]
    · intro k₁ _ k₂ _ hne u hu₁ hu₂ p hp
      have h1 := hu₁ hp
      have h2 := hu₂ hp
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨b₁, _, heq₁⟩
      rcases h2 with ⟨b₂, _, heq₂⟩
      have hp1 : p.1 = k₁ := congrArg Prod.fst heq₁.symm
      have hp2 : p.1 = k₂ := congrArg Prod.fst heq₂.symm
      exact False.elim (hne (hp1.symm.trans hp2))
  have hHR_card : HR.card = HL.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [HR, HL, H, hyperbolaLatticeFinset, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rfl
    · intro ⟨a, b⟩ hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [HR, HL, H, hyperbolaLatticeFinset, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
  have hunion : HL ∪ HR = H := by
    ext ⟨a, b⟩
    simp only [HL, HR, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hH
      by_contra hboth
      have hnot : ¬ (a ≤ s ∨ b ≤ s) := fun hor =>
        hor.elim (fun ha => hboth (Or.inl ⟨hH, ha⟩)) (fun hb => hboth (Or.inr ⟨hH, hb⟩))
      have ha_gt : s + 1 ≤ a := by omega
      have hb_gt : s + 1 ≤ b := by omega
      have hprod_gt : (s + 1) * (s + 1) ≤ a * b := Nat.mul_le_mul ha_gt hb_gt
      have hlt_N : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
      simp only [H, hyperbolaLatticeFinset, Finset.mem_filter] at hH
      omega
  have hinter : HL ∩ HR = Finset.Icc 1 s ×ˢ Finset.Icc 1 s := by
    ext ⟨a, b⟩
    simp only [HL, HR, H, hyperbolaLatticeFinset, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, _⟩, has⟩, ⟨_, hbs⟩⟩
      exact ⟨⟨ha1, has⟩, ⟨hb1, hbs⟩⟩
    · rintro ⟨⟨ha1, has⟩, ⟨hb1, hbs⟩⟩
      have hab : a * b ≤ N := (Nat.mul_le_mul has hbs).trans hs_sq
      exact ⟨⟨⟨⟨⟨ha1, has.trans hs_le⟩, ⟨hb1, hbs.trans hs_le⟩⟩, hab⟩, has⟩,
             ⟨⟨⟨⟨ha1, has.trans hs_le⟩, ⟨hb1, hbs.trans hs_le⟩⟩, hab⟩, hbs⟩⟩
  have hcard_ie := Finset.card_union_add_card_inter HL HR
  rw [hunion, hinter, Finset.card_product, Nat.card_Icc, hHR_card, hHL_card,
    card_hyperbolaLatticeFinset_eq_floorSum] at hcard_ie
  have hs_sub : s + 1 - 1 = s := by omega
  rw [hs_sub] at hcard_ie
  dsimp [s] at hcard_ie
  linarith

/-! ## Section 3: Cloitre's Quotient-Summation Identity & Main-Term Cancellations -/

/-- **Cloitre's Quotient-Summation Lemma** (`arXiv:2607.20960v1`, Lemma 2.1, Eq. (2.1)):
For any sequence `ω : ℕ → ℝ` with `ω 0 = 0` and every `N : ℕ`,
`∑_{1 ≤ k ≤ N} ω(N / k) = ∑_{1 ≤ q ≤ N} (ω(q) - ω(q - 1)) * (N / q)`. -/
theorem cloitre_quotient_summation_identity {ω : ℕ → ℝ} (hω0 : ω 0 = 0) (N : ℕ) :
    (Finset.Icc 1 N).sum (fun k => ω (N / k)) =
      (Finset.Icc 1 N).sum (fun q => (ω q - ω (q - 1)) * ((N / q : ℕ) : ℝ)) := by
  have htele : ∀ t : ℕ, ω t = (Finset.Icc 1 t).sum (fun q => ω q - ω (q - 1)) := by
    intro t
    induction t with
    | zero => simp [hω0]
    | succ m ihm =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ihm]
      simp
  calc
    (Finset.Icc 1 N).sum (fun k => ω (N / k))
        = (Finset.Icc 1 N).sum (fun k =>
            (Finset.Icc 1 (N / k)).sum (fun q => ω q - ω (q - 1))) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          exact htele (N / k)
    _ = (Finset.Icc 1 N).sum (fun k =>
          (Finset.Icc 1 N).sum (fun q =>
            if k * q ≤ N then ω q - ω (q - 1) else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [← Finset.sum_filter]
          have hfilt :
              (Finset.Icc 1 N).filter (fun q => k * q ≤ N) = Finset.Icc 1 (N / k) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hq1, _⟩, hmul⟩
              exact ⟨hq1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])⟩
            · rintro ⟨hq1, hdiv⟩
              have hmul : k * q ≤ N := by
                rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hdiv
              exact ⟨⟨hq1, (Nat.le_mul_of_pos_left q (by omega)).trans hmul⟩, hmul⟩
          rw [hfilt]
    _ = (Finset.Icc 1 N).sum (fun q =>
          (Finset.Icc 1 N).sum (fun k =>
            if k * q ≤ N then ω q - ω (q - 1) else 0)) := Finset.sum_comm
    _ = (Finset.Icc 1 N).sum (fun q => (ω q - ω (q - 1)) * ((N / q : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          rw [Finset.mem_Icc] at hq
          rw [← Finset.sum_filter, Finset.sum_const]
          have hfilt :
              (Finset.Icc 1 N).filter (fun k => k * q ≤ N) = Finset.Icc 1 (N / q) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hk1, _⟩, hmul⟩
              exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr hmul⟩
            · rintro ⟨hk1, hdiv⟩
              have hmul : k * q ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hdiv
              exact ⟨⟨hk1, (Nat.le_mul_of_pos_right k (by omega)).trans hmul⟩, hmul⟩
          rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

/-- **Cloitre's Odd-Quotient Hyperbola Decomposition** (`arXiv:2607.20960v1`, §2 & Eq. (5.1)):
`#{1 ≤ k ≤ N : ⌊N / k⌋ is odd} + 2 * N_H(N / 2) = N_H(N)` for every `N : ℕ`. -/
theorem cloitre_odd_quotient_hyperbola_identity (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun k => (N / k) % 2 = 1)).card +
      2 * (Finset.Icc 1 (N / 2)).sum (fun k => (N / 2) / k) =
    (Finset.Icc 1 N).sum (fun k => N / k) := by
  have hcard :
      ((Finset.Icc 1 N).filter (fun k => (N / k) % 2 = 1)).card =
      (Finset.Icc 1 N).sum (fun k => (N / k) % 2) := by
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun k => (N / k) % 2 = 1)]
    have h0 :
        ((Finset.Icc 1 N).filter (fun k => ¬ (N / k) % 2 = 1)).sum (fun k => (N / k) % 2) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      rw [Finset.mem_filter] at hk
      have hlt : (N / k) % 2 < 2 := Nat.mod_lt (N / k) (by norm_num)
      have hne1 : (N / k) % 2 ≠ 1 := hk.2
      omega
    rw [h0, add_zero, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_filter] at hk
    exact hk.2
  have hhalf_extend :
      (Finset.Icc 1 (N / 2)).sum (fun k => (N / 2) / k) =
      (Finset.Icc 1 N).sum (fun k => (N / k) / 2) := by
    have hsub : Finset.Icc 1 (N / 2) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self N 2)
    have hzero : ∀ k ∈ Finset.Icc 1 N, k ∉ Finset.Icc 1 (N / 2) → (N / k) / 2 = 0 := by
      intro k hk hnot
      rw [Finset.mem_Icc] at hk hnot
      have hk_gt : N / 2 < k := by omega
      have hdiv_lt : N / k < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        omega
      exact Nat.div_eq_zero_iff.mpr (Or.inr hdiv_lt)
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm 2 k]
  rw [hcard, hhalf_extend, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  exact Nat.mod_add_div (N / k) 2

/-- **Exact Main-Term Cancellation for Even Fibonacci Indices**
(`arXiv:2607.20960v1`, §5, proof of Eq. (1.4)):
For every `X > 0`, `2 M(X/2) - 5 M(X/4) + 2 M(X/8) = (3 log 2 / 4) * X`, cancelling both
`X log X` and `(2 γ - 1) X` identically. -/
theorem cloitre_even_main_term_cancellation {X : ℝ} (hX : 0 < X) :
    2 * divisorMainTerm (X / 2) - 5 * divisorMainTerm (X / 4) +
      2 * divisorMainTerm (X / 8) = (3 * Real.log 2 / 4) * X := by
  have hX_ne : X ≠ 0 := ne_of_gt hX
  have hlog2 : Real.log (X / 2) = Real.log X - Real.log 2 :=
    Real.log_div hX_ne (by norm_num)
  have hlog4 : Real.log (X / 4) = Real.log X - 2 * Real.log 2 := by
    rw [Real.log_div hX_ne (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog8 : Real.log (X / 8) = Real.log X - 3 * Real.log 2 := by
    rw [Real.log_div hX_ne (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  dsimp [divisorMainTerm]
  rw [hlog2, hlog4, hlog8]
  ring

/-- **Exact Main-Term Cancellation for Odd Lucas Indices**
(`arXiv:2607.20960v1`, §7, proof of Eq. (7.2)):
For every `X > 0`, `M(X) - 3 M(X/2) + 3 M(X/4) - 2 M(X/8) = (3 log 2 / 4) * X`. -/
theorem cloitre_lucas_odd_main_term_cancellation {X : ℝ} (hX : 0 < X) :
    divisorMainTerm X - 3 * divisorMainTerm (X / 2) +
      3 * divisorMainTerm (X / 4) - 2 * divisorMainTerm (X / 8) =
    (3 * Real.log 2 / 4) * X := by
  have hX_ne : X ≠ 0 := ne_of_gt hX
  have hlog2 : Real.log (X / 2) = Real.log X - Real.log 2 :=
    Real.log_div hX_ne (by norm_num)
  have hlog4 : Real.log (X / 4) = Real.log X - 2 * Real.log 2 := by
    rw [Real.log_div hX_ne (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog8 : Real.log (X / 8) = Real.log X - 3 * Real.log 2 := by
    rw [Real.log_div hX_ne (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  dsimp [divisorMainTerm]
  rw [hlog2, hlog4, hlog8]
  ring

/-! ## Section 4: Non-Weakening Dyadic Operator Inversion (`arXiv:2607.20960v1`, §6) -/

/-- **Circle Problem Dyadic Difference Inversion** (`arXiv:2607.20960v1`, Proposition 6.1):
If `θ > 0`, `C ≥ 0`, `|Δ 1| ≤ C`, and `|Δ n - Δ (n / 2)| ≤ C * n^θ` for all `n ≥ 2`, then
`|Δ n| ≤ (C / (1 - (1 / 2)^θ)) * n^θ` for every `n ≥ 1`. -/
theorem circle_dyadic_difference_inversion_bound
    {Δ : ℕ → ℝ} {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C)
    (hbase : |Δ 1| ≤ C)
    (hstep : ∀ n : ℕ, 2 ≤ n → |Δ n - Δ (n / 2)| ≤ C * (n : ℝ) ^ θ) :
    0 < 1 - (1 / 2 : ℝ) ^ θ ∧
    ∀ n : ℕ, 1 ≤ n → |Δ n| ≤ (C / (1 - (1 / 2 : ℝ) ^ θ)) * (n : ℝ) ^ θ := by
  have hhalf_lt : (1 / 2 : ℝ) ^ θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hθ
  have hhalf_pos : 0 < (1 / 2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ θ := by linarith
  refine ⟨hden_pos, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · rw [Nat.cast_one, Real.one_rpow, mul_one]
      have hden_le1 : 1 - (1 / 2 : ℝ) ^ θ ≤ 1 := by linarith
      have hC_le : C ≤ C / (1 - (1 / 2 : ℝ) ^ θ) := by
        rw [le_div_iff₀ hden_pos]
        nlinarith
      exact hbase.trans hC_le
    · have hn_ge2 : 2 ≤ n := hn2
      have hdiv_ge1 : 1 ≤ n / 2 := Nat.div_pos hn_ge2 (by norm_num)
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hih := ih (n / 2) hdiv_lt hdiv_ge1
      have hdiff := hstep n hn_ge2
      have hdiv_le_real : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) := by
        have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      have hrpow_le : (((n / 2 : ℕ) : ℝ)) ^ θ ≤ (n : ℝ) ^ θ * (1 / 2 : ℝ) ^ θ := by
        have h1 := Real.rpow_le_rpow (by positivity) hdiv_le_real hθ.le
        rwa [Real.mul_rpow (by positivity) (by norm_num)] at h1
      have htri : |Δ n| ≤ |Δ n - Δ (n / 2)| + |Δ (n / 2)| := by
        have hid : Δ n = (Δ n - Δ (n / 2)) + Δ (n / 2) := by ring
        conv_lhs => rw [hid]
        exact abs_add_le _ _
      have hM_nonneg : 0 ≤ C / (1 - (1 / 2 : ℝ) ^ θ) := div_nonneg hC hden_pos.le
      have hhalf_bound :
          |Δ (n / 2)| ≤ (C / (1 - (1 / 2 : ℝ) ^ θ)) * ((n : ℝ) ^ θ * (1 / 2 : ℝ) ^ θ) :=
        hih.trans (mul_le_mul_of_nonneg_left hrpow_le hM_nonneg)
      have halg :
          C * (n : ℝ) ^ θ +
            (C / (1 - (1 / 2 : ℝ) ^ θ)) * ((n : ℝ) ^ θ * (1 / 2 : ℝ) ^ θ) =
          (C / (1 - (1 / 2 : ℝ) ^ θ)) * (n : ℝ) ^ θ := by
        have hne : 1 - (1 / 2 : ℝ) ^ θ ≠ 0 := ne_of_gt hden_pos
        field_simp [hne]
        ring
      linarith

/-- **Upward Dyadic Telescoping Identity for `B(m) = Δ(2 m) - 2 Δ(m)`**
(`arXiv:2607.20960v1`, §6, p. 8):
For any function `Δ : ℕ → ℝ`, any `m : ℕ`, and any `J : ℕ`,
`Δ m = Δ (2^J * m) / 2^J - ∑_{j < J} (Δ (2^(j+1) * m) - 2 * Δ (2^j * m)) / 2^(j+1)`. -/
theorem divisor_upward_dyadic_telescoping (Δ : ℕ → ℝ) (m J : ℕ) :
    Δ m = Δ (2 ^ J * m) / (2 : ℝ) ^ J -
      (Finset.range J).sum (fun j =>
        (Δ (2 ^ (j + 1) * m) - 2 * Δ (2 ^ j * m)) / (2 : ℝ) ^ (j + 1)) := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h2k1 : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by norm_num)
    field_simp [h2k, h2k1]
    rw [hpow]
    ring

/-- **Divisor Problem Finite Upward Dyadic Inversion Inequality** (`arXiv:2607.20960v1`,
Proposition 6.1):
For `0 ≤ θ < 1`, if `|Δ (2 * k) - 2 * Δ k| ≤ C * k^θ` for all `k ≥ 1`, then for every `m ≥ 1`
and every finite truncation depth `J : ℕ`,
`|Δ m| ≤ |Δ (2^J * m)| / 2^J + (C / (2 - 2^θ)) * m^θ`
(retaining the explicit finite terminal term `|Δ (2^J * m)| / 2^J`, which vanishes as `J → ∞`
whenever `Δ` has sublinear growth `Δ(2^J * m) / 2^J → 0`). -/
theorem divisor_upward_dyadic_inversion_bound
    {Δ : ℕ → ℝ} {θ C : ℝ} (_hθ_lo : 0 ≤ θ) (hθ_hi : θ < 1) (hC : 0 ≤ C)
    (hB : ∀ k : ℕ, 1 ≤ k → |Δ (2 * k) - 2 * Δ k| ≤ C * (k : ℝ) ^ θ) :
    0 < 2 - (2 : ℝ) ^ θ ∧
    ∀ (m : ℕ), 1 ≤ m → ∀ J : ℕ,
      |Δ m| ≤ |Δ (2 ^ J * m)| / (2 : ℝ) ^ J + (C / (2 - (2 : ℝ) ^ θ)) * (m : ℝ) ^ θ := by
  have h2pow_lt : (2 : ℝ) ^ θ < 2 := by
    have h1 : (2 : ℝ) ^ θ < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hθ_hi
    simpa using h1
  have hden_pos : 0 < 2 - (2 : ℝ) ^ θ := by linarith
  refine ⟨hden_pos, ?_⟩
  intro m hm J
  rw [divisor_upward_dyadic_telescoping Δ m J]
  have htri :
      |Δ (2 ^ J * m) / (2 : ℝ) ^ J -
        (Finset.range J).sum (fun j =>
          (Δ (2 ^ (j + 1) * m) - 2 * Δ (2 ^ j * m)) / (2 : ℝ) ^ (j + 1))| ≤
      |Δ (2 ^ J * m)| / (2 : ℝ) ^ J +
        (Finset.range J).sum (fun j =>
          |Δ (2 ^ (j + 1) * m) - 2 * Δ (2 ^ j * m)| / (2 : ℝ) ^ (j + 1)) := by
    have h1 := abs_sub (Δ (2 ^ J * m) / (2 : ℝ) ^ J)
      ((Finset.range J).sum (fun j =>
        (Δ (2 ^ (j + 1) * m) - 2 * Δ (2 ^ j * m)) / (2 : ℝ) ^ (j + 1)))
    have h2 : |Δ (2 ^ J * m) / (2 : ℝ) ^ J| = |Δ (2 ^ J * m)| / (2 : ℝ) ^ J := by
      rw [abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) J)]
    have h3 :
        |(Finset.range J).sum (fun j =>
          (Δ (2 ^ (j + 1) * m) - 2 * Δ (2 ^ j * m)) / (2 : ℝ) ^ (j + 1))| ≤
        (Finset.range J).sum (fun j =>
          |Δ (2 ^ (j + 1) * m) - 2 * Δ (2 ^ j * m)| / (2 : ℝ) ^ (j + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (j + 1))]
    linarith
  refine htri.trans ?_
  have hsum_bound :
      (Finset.range J).sum (fun j =>
        |Δ (2 ^ (j + 1) * m) - 2 * Δ (2 ^ j * m)| / (2 : ℝ) ^ (j + 1)) ≤
      (C / (2 - (2 : ℝ) ^ θ)) * (m : ℝ) ^ θ := by
    let r : ℝ := (2 : ℝ) ^ θ / 2
    have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
    have hr_lt1 : r < 1 := by
      dsimp [r]; rw [div_lt_one (by norm_num)]; exact h2pow_lt
    have hstep_le :
        (Finset.range J).sum (fun j =>
          |Δ (2 ^ (j + 1) * m) - 2 * Δ (2 ^ j * m)| / (2 : ℝ) ^ (j + 1)) ≤
        (C * (m : ℝ) ^ θ / 2) * (Finset.range J).sum (fun j => r ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j _
      have hk_pos : 1 ≤ 2 ^ j * m := Nat.mul_pos (Nat.two_pow_pos j) hm
      have hmul_eq : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
      rw [hmul_eq]
      have hb := hB (2 ^ j * m) hk_pos
      have hden_j : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := pow_pos (by norm_num) (j + 1)
      have hdiv_le :
          |Δ (2 * (2 ^ j * m)) - 2 * Δ (2 ^ j * m)| / (2 : ℝ) ^ (j + 1) ≤
          (C * ((2 ^ j * m : ℕ) : ℝ) ^ θ) / (2 : ℝ) ^ (j + 1) :=
        div_le_div_of_nonneg_right hb hden_j.le
      refine hdiv_le.trans_eq ?_
      have hcast : ((2 ^ j * m : ℕ) : ℝ) = (2 : ℝ) ^ j * (m : ℝ) := by push_cast; ring
      rw [hcast, Real.mul_rpow (by positivity) (by positivity)]
      have h2j_rpow : ((2 : ℝ) ^ j) ^ θ = ((2 : ℝ) ^ θ) ^ j := by
        rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [h2j_rpow]
      dsimp [r]
      rw [div_pow, pow_succ]
      field_simp
    have hgeom : (1 - r) * (Finset.range J).sum (fun j => r ^ j) ≤ 1 := by
      have hid : ∀ n : ℕ, (1 - r) * (Finset.range n).sum (fun j => r ^ j) = 1 - r ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ, mul_add, iht, pow_succ]
          ring
      have hrJ : 0 ≤ r ^ J := pow_nonneg hr_nonneg J
      linarith [hid J]
    have hsum_r_le : (Finset.range J).sum (fun j => r ^ j) ≤ 1 / (1 - r) :=
      (le_div_iff₀' (by linarith : 0 < 1 - r)).mpr hgeom
    have hc_nonneg : 0 ≤ C * (m : ℝ) ^ θ / 2 := by positivity
    refine hstep_le.trans ((mul_le_mul_of_nonneg_left hsum_r_le hc_nonneg).trans_eq ?_)
    dsimp [r]
    have hne1 : 2 - (2 : ℝ) ^ θ ≠ 0 := ne_of_gt hden_pos
    have hne2 : 1 - (2 : ℝ) ^ θ / 2 ≠ 0 := by linarith
    field_simp [hne1, hne2]
  linarith

end TruthMines.GaussCircleAndDirichletDivisor
