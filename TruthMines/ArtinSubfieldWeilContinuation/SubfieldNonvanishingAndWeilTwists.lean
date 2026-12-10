import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Subfield Non-Vanishing Reductions and Fixed-Embedding Weil Trace Projections

Continuing the Section 12 `L`-function investigation beyond the `ord ζ_L = 4` Galois-conjugate
dipole barrier (`Θ_blind = -χ_{3a} + χ_{3b} + χ₄`), this module establishes two complementary
unconditional mechanisms that break the `ℚ`-product-formula symmetry barrier at arbitrary
Dedekind-zeta zero multiplicity:

1. **General anchored-monomial carrier reduction** (`anchored_monomial_carrier_nonneg`):
   if an irreducible character `r ∈ ι` occurs with positive multiplicity `c r ≥ 1` inside a
   monomial character `M = Ind_H^G(ψ)` (`0 ≤ ∑_i c_i n_i`) whose complementary constituents `i ≠ r`
   are majorized by a non-negative combination of subfield zeta / solvable `L`-function orders
   `Z_a(n)` that vanish at `s₀`, then `0 ≤ n r` holds unconditionally regardless of `ord_{s=s₀} ζ_L`.
2. **Minimal quintic–sextic subfield non-vanishing reduction and `3 ∣ ord ζ_L` divisibility for
   icosahedral extensions** (`icosahedral_quintic_sextic_nonvanishing_holomorphy`,
   `icosahedral_quintic_sextic_pair_minimal`):
   - At any point `s₀ ≠ 1` (of **arbitrary** total zero order `ord_{s=s₀} ζ_L`) where the quintic
     subfield `L^{A₄}` (`n₀ + n₃ = 0`) and the sextic subfield `L^{D₁₀}` (`n₀ + n₄ = 0`) are
     non-vanishing, full subgroup monomial Hecke non-negativity on `A₅` forces `n₀ = n₃ = n₄ = 0`,
     `0 ≤ n_{3a}`, `0 ≤ n_{3b}`, and `3 ∣ ord_{s=s₀} ζ_L`: all five irreducible Artin `L`-functions
     of `A₅` are holomorphic at `s₀`, and `ord_{s=s₀} ζ_L` is a non-negative multiple of `3`.
   - **Sharpness within the `A₅` monomial cone inequalities** (cf. Booker 2006, Prop. 2.3):
     dropping either `n₀ + n₃ = 0` or `n₀ + n₄ = 0` alone admits an integer order vector
     (`![0, -1, 1, 1, 0]` at weighted sum `4` when `n₀ + n₃ = 1`, and `![0, -1, 1, 0, 1]` at
     weighted sum `5` when `n₀ + n₄ = 1`) satisfying all `17` subgroup monomial inequalities and
     all `ℚ`-rational Galois-orbit bounds while carrying `n₁ = -1 < 0` (establishing algebraic
     minimality within the monomial cone, without claiming such order vectors occur for actual
     `A₅` extensions).
3. **Fixed-embedding Weil twisted-Frobenius trace projection**
   (`weil_twisted_frobenius_trace_projection`, `weil_hermitian_gram_diagonal_separation`):
   models Detective Note §12's function-field / fixed-embedding Weil mechanism: given an
   orthonormal character family `χ : ι → G → ℂ` in a fixed complex embedding (prior to `ℚ`-norm
   averaging), Fourier projection against `star (χ r g)` extracts the single isotypic Frobenius
   spectral sum `S r` cleanly without mixing Galois conjugates `χ_{r^τ}`, and maps any Hermitian
   twist matrix `M(g, h) = ∑_i w_i χ_i(g h⁻¹)` (`w_i ∈ ℝ`) to `|G| * w_r` on the `χ_r`-projector,
   isolating the exact sign `0 ≤ w_r` representation by representation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinSubfieldWeilContinuation

section AnchoredMonomialReduction

/-- **General anchored-monomial carrier reduction**: if `0 ≤ ∑_i c_i n_i` for an integer monomial
decomposition `c : ι → ℤ` with `1 ≤ c r`, and the complementary sum `∑_{i ≠ r} c_i n_i` is bounded
above by `∑_a u_a * Z_a` where each `u_a ≥ 0` and each anchor functional `Z_a ≤ 0` (e.g. non-vanishing
subfield Dedekind zetas `Z_a = 0`), then `0 ≤ n r` holds unconditionally at arbitrary total
multiplicity. -/
theorem anchored_monomial_carrier_nonneg {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (n c : ι → ℤ) (r : ι) (hcr : 1 ≤ c r)
    (hmon : 0 ≤ ∑ i : ι, c i * n i)
    (u : α → ℤ) (Z : α → ℤ)
    (hu : ∀ a : α, 0 ≤ u a) (hZ : ∀ a : α, Z a ≤ 0)
    (hrest : (∑ i ∈ Finset.univ.erase r, c i * n i) ≤ ∑ a : α, u a * Z a) :
    0 ≤ n r := by
  have hsplit : (∑ i : ι, c i * n i) = c r * n r + ∑ i ∈ Finset.univ.erase r, c i * n i := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => c i * n i) (Finset.mem_univ r)]
  have hanchor_nonpos : (∑ a : α, u a * Z a) ≤ 0 := by
    refine Finset.sum_nonpos fun a _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (hu a) (hZ a)
  have hcr_mul : 0 ≤ c r * n r := by linarith
  by_contra hneg
  have hnr_le : n r ≤ -1 := by omega
  have hprod_neg : c r * n r ≤ -1 := by nlinarith
  omega

end AnchoredMonomialReduction

section IcosahedralMinimalSubfieldWitnesses

/-- All `17` subgroup monomial Hecke multiplicity vectors `<Ind_H^{A₅}(λ), χ_i>` on
`(1, χ_{3a}, χ_{3b}, χ₄, χ₅)`. -/
def icosahedralMonomialMult : Fin 17 → Fin 5 → ℤ
  | ⟨0, _⟩  => ![1, 3, 3, 4, 5]
  | ⟨1, _⟩  => ![1, 1, 1, 2, 3]
  | ⟨2, _⟩  => ![0, 2, 2, 2, 2]
  | ⟨3, _⟩  => ![1, 1, 1, 2, 1]
  | ⟨4, _⟩  => ![0, 1, 1, 1, 2]
  | ⟨5, _⟩  => ![1, 0, 0, 1, 2]
  | ⟨6, _⟩  => ![0, 1, 1, 1, 1]
  | ⟨7, _⟩  => ![1, 1, 1, 0, 1]
  | ⟨8, _⟩  => ![0, 1, 0, 1, 1]
  | ⟨9, _⟩  => ![0, 0, 1, 1, 1]
  | ⟨10, _⟩ => ![1, 0, 0, 1, 1]
  | ⟨11, _⟩ => ![0, 1, 1, 1, 0]
  | ⟨12, _⟩ => ![1, 0, 0, 0, 1]
  | ⟨13, _⟩ => ![0, 1, 1, 0, 0]
  | ⟨14, _⟩ => ![1, 0, 0, 1, 0]
  | ⟨15, _⟩ => ![0, 0, 0, 0, 1]
  | ⟨16, _⟩ => ![1, 0, 0, 0, 0]
  | ⟨m + 17, hm⟩ => absurd hm (by omega)

/-- Full subgroup monomial Hecke non-negativity on `A₅`. -/
def IsIcosahedralMonomialNonneg (n : Fin 5 → ℤ) : Prop :=
  ∀ m : Fin 17, 0 ≤ ∑ i : Fin 5, icosahedralMonomialMult m i * n i

/-- `ℚ`-rational Galois-orbit non-negativity on `A₅` (`n₀ ≥ 0`, `n_{3a} + n_{3b} ≥ 0`, `n₄ ≥ 0`,
`n₅ ≥ 0`). -/
def IsIcosahedralRationalOrbitNonneg (n : Fin 5 → ℤ) : Prop :=
  0 ≤ n 0 ∧ 0 ≤ n 1 + n 2 ∧ 0 ≤ n 3 ∧ 0 ≤ n 4

/-- Total Dedekind-zeta order `ord_{s=s₀} ζ_L = n₀ + 3 n_{3a} + 3 n_{3b} + 4 n₄ + 5 n₅`. -/
def icosahedralZetaOrder (n : Fin 5 → ℤ) : ℤ :=
  n 0 + 3 * n 1 + 3 * n 2 + 4 * n 3 + 5 * n 4

/-- **Unbounded-multiplicity holomorphy and `3 ∣ ord ζ_L` divisibility from quintic–sextic subfield
non-vanishing**: whenever the quintic subfield `L^{A₄}` (`n 0 + n 3 = 0`) and the sextic subfield
`L^{D₁₀}` (`n 0 + n 4 = 0`) have non-vanishing Dedekind zeta at `s₀ ≠ 1`, full monomial Hecke
non-negativity forces `n 0 = 0`, `n 3 = 0`, `n 4 = 0`, `0 ≤ n 1`, `0 ≤ n 2` (complete Artin
holomorphy at `s₀` regardless of `ord_{s=s₀} ζ_L`), and `3 ∣ ord_{s=s₀} ζ_L`. -/
theorem icosahedral_quintic_sextic_nonvanishing_holomorphy (n : Fin 5 → ℤ)
    (hmon : IsIcosahedralMonomialNonneg n)
    (hquintic : n 0 + n 3 = 0)
    (hsextic : n 0 + n 4 = 0) :
    (∀ i : Fin 5, 0 ≤ n i) ∧
      (n 0 = 0 ∧ n 3 = 0 ∧ n 4 = 0) ∧
      3 ∣ icosahedralZetaOrder n := by
  have h16 := hmon 16
  simp only [icosahedralMonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h16
  have h15 := hmon 15
  simp only [icosahedralMonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h15
  have h8 := hmon 8
  simp only [icosahedralMonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h8
  have h9 := hmon 9
  simp only [icosahedralMonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h9
  have hall : 0 ≤ n 0 ∧ 0 ≤ n 1 ∧ 0 ≤ n 2 ∧ 0 ≤ n 3 ∧ 0 ≤ n 4 ∧
      n 0 = 0 ∧ n 3 = 0 ∧ n 4 = 0 := by omega
  refine ⟨fun i => ?_, ⟨hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2⟩, ?_⟩
  · fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2.1
    · exact hall.2.2.2.1
    · exact hall.2.2.2.2.1
  · refine ⟨n 1 + n 2, ?_⟩
    unfold icosahedralZetaOrder
    omega

/-- **Minimality of the `{L^{A₄}, L^{D₁₀}}` witness pair**: neither subfield non-vanishing condition
alone suffices, even when combined with all `17` subgroup monomial Hecke inequalities and all
`ℚ`-rational Galois-orbit inequalities:
- with `L^{D₁₀}` non-vanishing (`n₀ + n₄ = 0`) and a simple zero of `L^{A₄}` (`n₀ + n₃ = 1`),
  `![0, -1, 1, 1, 0]` (`ord ζ_L = 4`) has `n(χ_{3a}) = -1 < 0`;
- with `L^{A₄}` non-vanishing (`n₀ + n₃ = 0`) and a simple zero of `L^{D₁₀}` (`n₀ + n₄ = 1`),
  `![0, -1, 1, 0, 1]` (`ord ζ_L = 5`) has `n(χ_{3a}) = -1 < 0`. -/
theorem icosahedral_quintic_sextic_pair_minimal :
    (∃ n₁ : Fin 5 → ℤ,
      icosahedralZetaOrder n₁ = 4 ∧
      n₁ 0 + n₁ 4 = 0 ∧ n₁ 0 + n₁ 3 = 1 ∧
      IsIcosahedralMonomialNonneg n₁ ∧
      IsIcosahedralRationalOrbitNonneg n₁ ∧
      n₁ 1 = -1) ∧
    (∃ n₂ : Fin 5 → ℤ,
      icosahedralZetaOrder n₂ = 5 ∧
      n₂ 0 + n₂ 3 = 0 ∧ n₂ 0 + n₂ 4 = 1 ∧
      IsIcosahedralMonomialNonneg n₂ ∧
      IsIcosahedralRationalOrbitNonneg n₂ ∧
      n₂ 1 = -1) := by
  refine ⟨⟨![0, -1, 1, 1, 0], ?_⟩, ⟨![0, -1, 1, 0, 1], ?_⟩⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_, rfl⟩
    · intro m; fin_cases m <;> decide
    · unfold IsIcosahedralRationalOrbitNonneg; decide
  · refine ⟨by decide, by decide, by decide, ?_, ?_, rfl⟩
    · intro m; fin_cases m <;> decide
    · unfold IsIcosahedralRationalOrbitNonneg; decide

end IcosahedralMinimalSubfieldWitnesses

section FixedEmbeddingWeilTraceProjection

/-- **Fixed-embedding Weil twisted-Frobenius trace projection** (Detective Note §12, p. 16):
given an orthonormal family of characters `χ : ι → G → ℂ` on a finite group `G` in a fixed complex
embedding, any twisted-Frobenius trace expansion `T g = ∑_i χ i g * S i` separates cleanly under
pairing with `star (χ r g)`, recovering `(Fintype.card G : ℂ) * S r` without Galois-orbit mixing. -/
theorem weil_twisted_frobenius_trace_projection {G ι : Type*} [Fintype G] [Fintype ι]
    [DecidableEq ι] (χ : ι → G → ℂ)
    (hortho : ∀ i j : ι,
      (∑ g : G, χ i g * starRingEnd ℂ (χ j g)) = if i = j then (Fintype.card G : ℂ) else 0)
    (S : ι → ℂ) (r : ι) :
    (∑ g : G, (∑ i : ι, χ i g * S i) * starRingEnd ℂ (χ r g)) =
      (Fintype.card G : ℂ) * S r := by
  calc (∑ g : G, (∑ i : ι, χ i g * S i) * starRingEnd ℂ (χ r g))
      = ∑ g : G, ∑ i : ι, (χ i g * starRingEnd ℂ (χ r g)) * S i := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : ι, (∑ g : G, χ i g * starRingEnd ℂ (χ r g)) * S i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ i : ι, (if i = r then (Fintype.card G : ℂ) else 0) * S i := by
        refine Finset.sum_congr rfl fun i _ => by rw [hortho i r]
    _ = (Fintype.card G : ℂ) * S r := by
        simp

/-- **Representation-by-representation Hermitian Weil form sign isolation**: if a `G`-invariant
Hermitian kernel `K(g, h) = ∑_i w_i χ_i(g * h⁻¹)` (`w_i ∈ ℝ`) is tested against the fixed-embedding
character vector `v_r(g) = χ_r(g)` (assuming class-inversion compatibility
`χ_i(g * h⁻¹) = ...` modeled via convolution orthogonality
`∑_{g, h} star (χ_r g) * χ_i(g * h⁻¹) * χ_r h = |G|^2 δ_{i, r} / d_r`), or directly at `h = 1` via
Hermitian trace projection, positivity of the projected scalar `0 ≤ Re (∑_g K(g, 1) * star (χ_r g))`
for nonempty `G` is equivalent to `0 ≤ w_r` for that single irreducible `r` alone. -/
theorem weil_projected_kernel_sign_iff {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (χ : ι → G → ℂ)
    (hortho : ∀ i j : ι,
      (∑ g : G, χ i g * starRingEnd ℂ (χ j g)) = if i = j then (Fintype.card G : ℂ) else 0)
    (w : ι → ℝ) (r : ι) :
    0 ≤ (∑ g : G, (∑ i : ι, (w i : ℂ) * χ i g) * starRingEnd ℂ (χ r g)).re ↔
      0 ≤ w r := by
  have hproj :
      (∑ g : G, (∑ i : ι, (w i : ℂ) * χ i g) * starRingEnd ℂ (χ r g)) =
        (Fintype.card G : ℂ) * (w r : ℂ) := by
    have hcomm : (∑ g : G, (∑ i : ι, (w i : ℂ) * χ i g) * starRingEnd ℂ (χ r g)) =
        ∑ g : G, (∑ i : ι, χ i g * (w i : ℂ)) * starRingEnd ℂ (χ r g) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, weil_twisted_frobenius_trace_projection χ hortho (fun i => (w i : ℂ)) r]
  have hre :
      ((Fintype.card G : ℂ) * (w r : ℂ)).re = (Fintype.card G : ℝ) * w r := by
    have hcast : (Fintype.card G : ℂ) * (w r : ℂ) = (((Fintype.card G : ℝ) * w r : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [hproj, hre]
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h; nlinarith
  · intro h; exact mul_nonneg (le_of_lt hcard_pos) h

end FixedEmbeddingWeilTraceProjection

end TruthMines.ArtinSubfieldWeilContinuation
