module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import TruthMines.QuarticCMHochschildRank.Basic

/-!
# Two-Place `36`-Dimensional Subalgebra and Weight-Space Rank Matrices

This module sets up the `36`-dimensional two-place cohomology table
`TwoPlaceCoh K = Fin 6 → Fin 6 → K` (representing basis coordinates `θ₁^i θ₂^j` for `0 ≤ i, j ≤ 4`
and Weil classes `w₁, w₂` at index `5`), its canonical `K`-linear map `twoPlaceEmbed u v` into
Mathlib's `DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)` (proved injective in
`TwoPlaceBridge.lean` over any characteristic-zero field `K` whenever `u ≠ 0` and `v ≠ 0`), and the
Theorem 41 weight-space matrices (`hankel`, `kernelBase`, `kernelMatrix`, `contractionNumber`)
together with Galois-conjugacy symmetry of full-rank strata (`map_hankel`, `map_block`, `both_full`,
`maximal_of_full`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open Matrix
open scoped BigOperators

/-- `5 × 5` matrix of polynomial Chern-character derivatives `e_{ij}` (`0 ≤ i, j ≤ 4`). -/
abbrev Entry (K : Type*) := Matrix (Fin 5) (Fin 5) K

/-- Single-place basis index `{0, 1, 2, 3, 4, 5}` representing `(1, θ, θ², θ³, θ⁴, w)`. -/
abbrev Place := Fin 6

/-- `36`-dimensional two-place character/cohomology table `Place → Place → K`. -/
abbrev TwoPlaceCoh (K : Type*) := Place → Place → K

/-- Index set for the `12` mixed Hankel columns (`Fin 3 × Fin 4`). -/
abbrev MixedCol := Fin 3 × Fin 4

/-- Column index set `Fin 6 ⊕ MixedCol ⊕ MixedCol` (`6 + 12 + 12 = 30` columns) of the `4 × 30`
coupled weight-space matrix `kernelMatrix`. -/
abbrev BlockCol := Fin 6 ⊕ MixedCol ⊕ MixedCol

section TwoPlaceAlgebraAndMatrices

variable {K : Type*} [Field K]

/-- Single-place basis element `placeBasisForm u off a ∈ DolbeaultCohomology K 8`:
`θ_p(u)^a` for `0 ≤ a ≤ 4`, and `w_p(u)` for `a = 5`. -/
def placeBasisForm (u : K) (off : Fin 2) (a : Place) : DolbeaultCohomology K 8 :=
  if a.val < 5 then placeThetaForm u off ^ a.val else placeWeilForm u off

/-- Canonical `K`-linear map from `TwoPlaceCoh K` into `DolbeaultCohomology K 8` (proved injective
in `twoPlaceEmbed_injective` over any characteristic-zero field `K` whenever `u ≠ 0` and `v ≠ 0`;
for `u = 0` or `v = 0` the corresponding Weil form `placeWeilForm 0 off` vanishes). -/
def twoPlaceEmbed (u v : K) : TwoPlaceCoh K →ₗ[K] DolbeaultCohomology K 8 where
  toFun f := ∑ a : Place, ∑ b : Place, f a b • (placeBasisForm u 0 a * placeBasisForm v 1 b)
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- Structure constants of the single-place `6`-dimensional subalgebra `K[θ, w]/(θ⁵, θ w, w² - u θ⁴)`. -/
def placeMulCoeff (u : K) (i j k : Place) : K :=
  if i = 0 then if j = k then 1 else 0
  else if j = 0 then if i = k then 1 else 0
  else if i = 5 ∧ j = 5 ∧ k = 4 then u
  else if k.val ≤ 4 ∧ i.val + j.val = k.val then 1 else 0

/-- Cup / exterior product on `TwoPlaceCoh K`. -/
def twoPlaceCup (u v : K) (f g : TwoPlaceCoh K) : TwoPlaceCoh K := fun i j =>
  ∑ a : Place, ∑ b : Place, ∑ c : Place, ∑ d : Place,
    f a b * g c d * placeMulCoeff u a c i * placeMulCoeff v b d j

/-- Multiplicative identity `1` in `TwoPlaceCoh K`. -/
def twoPlaceUnit : TwoPlaceCoh K := fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Degree-`(k, k)` component of the two-place character in `TwoPlaceCoh K`. -/
def twoPlaceCh (e : Entry K) (k : ℕ) : TwoPlaceCoh K := fun i j =>
  if hi : i.val < 5 then
    if hj : j.val < 5 then
      if i.val + j.val = k then
        e ⟨i.val, hi⟩ ⟨j.val, hj⟩ / ((i.val.factorial : K) * (j.val.factorial : K))
      else 0
    else if i = 0 ∧ k = 2 then 1 else 0
  else if j = 0 ∧ k = 2 then 1 else 0

/-- `2 × 15` place-1 Hankel catalecticant matrix `[e_{j₁ + i + 1, j₂}]` (`i ∈ Fin 2`,
`j = (j₁, j₂) ∈ Fin 3 × Fin 5`). -/
def hankel (e : Entry K) : Matrix (Fin 2) (Fin 3 × Fin 5) K :=
  Matrix.of fun i j => e ⟨j.1.val + i.val + 1, by omega⟩ j.2

/-- `4 × 6` pure weight-space block `kernelBase u e` over `K` obtained from Bhattacharjee–Bhattacharya
Theorem 41(ii),(iv) (`https://www.preprints.org/manuscript/202611.0672`) by diagonal row/column
rescaling without adjoining fourth roots to `K`: in Theorem 41, `θ_t^4 = 24 α_σ α_{σ̄}` and
`ω_t^2 = (u_σ u_{σ̄} / 12) θ_t^4`, so our normalization `w₁^2 = u θ₁^4`, `w₂^2 = v θ₂^4`
(`TwoPlaceBridge.lean`) corresponds to `u_σ u_{σ̄} = 12 u` at place `1` (`12 v` at place `2`) and
Theorem 41(iv)'s torus parameter `κ₁^4 = (u_σ u_{σ̄})⁻¹ = (12 u)⁻¹`, `κ₂^4 = (12 v)⁻¹`
(`κ₁⁻⁴ = 12 u`). Over an algebraic closure `K̄` with chosen `κ₁, κ₂ ∈ K̄ˣ` satisfying
`κ₁^4 = (12 u)⁻¹` and `κ₂^4 = (12 v)⁻¹`, left-multiplying the rows of Theorem 41's normalized pure
block `K⁰(κ₁^i κ₂^j e_{ij})` by `diag(κ₁⁻¹, κ₁⁻², κ₁, 1)` and right-multiplying its `6` columns by
`diag(1, κ₁⁻¹, κ₁⁻², κ₁⁻², κ₁⁻³, κ₁⁻⁴)` yields `kernelBase u e` with entries in `K` (and
right-multiplying the top and bottom `12` mixed Hankel columns `(j₁, j₂)` of `diag(H̃, H̃)` by
`κ₁^{-j₁} κ₂^{-(j₂+1)}` and `κ₁^{-(j₁+2)} κ₂^{-(j₂+1)}` yields `kernelMatrix u e`); since
invertible diagonal scaling over `K̄` and field extension `K ↪ K̄` preserve matrix rank,
`rk_K (kernelMatrix u e) = R₁ - 4` holds over any field `K` with `12 u ≠ 0` and `12 v ≠ 0`. -/
def kernelBase (u : K) (e : Entry K) : Matrix (Fin 4) (Fin 6) K :=
  !![ e 1 0, e 2 0, -e 3 0, 0, -6 * u, 0
    ; e 2 0, e 3 0, -e 4 0, -12 * u, 0, 0
    ; 0, 1 / 2, 0, e 1 0, -e 2 0, -e 3 0
    ; -1, 0, 0, e 2 0, -e 3 0, -e 4 0 ]

/-- Mixed column `(e_{j₁ + 1, j₂ + 1}, e_{j₁ + 2, j₂ + 1})` of `hankel e`. -/
def mixCol (e : Entry K) (j : MixedCol) (i : Fin 2) : K :=
  hankel e i (j.1, j.2.succ)

/-- Full `4 × 30` coupled weight-space block `kernelMatrix u e` combining the `6` pure rescaled
columns `kernelBase u e` with two diagonal copies `(mixCol e k, 0)` and `(0, mixCol e k)` of the
`12` mixed Hankel columns (`6 + 12 + 12 = 30` columns). -/
def kernelMatrix (u : K) (e : Entry K) : Matrix (Fin 4) BlockCol K :=
  Matrix.of fun i j => match j with
  | .inl k => kernelBase u e i k
  | .inr (.inl k) => ![mixCol e k 0, mixCol e k 1, 0, 0] i
  | .inr (.inr k) => ![0, 0, mixCol e k 0, mixCol e k 1] i

/-- Presence of at least one nonzero mixed polynomial entry `e_{i+1, j+1} ≠ 0` (`1 ≤ i+1, j+1 ≤ 4`). -/
def hasMix (e : Entry K) : Prop :=
  ∃ i j : Fin 4, e i.succ j.succ ≠ 0

open Classical in
/-- Weight-space block-rank formula `72 + 16 μ + 4(rk H₁ + rk H₂) + rk K₁ + rk K₂`, proved in
`hochschildContractionRank2_eq_contractionNumber` to equal the genuine exterior-algebra degree-2
Hochschild contraction rank `hochschildContractionRank2 (quarticCMCharacter u v e)` whenever
`u ≠ 0` and `v ≠ 0` in characteristic zero.

In `WeightBridge.lean` (`hochschildContractionRank2_eq_three_base_blocks`, `finrank_inter02`,
`finrank_diag0`, `finrank_cross01`), the `120`-dimensional space `⋀² HochschildGen K 8`
(`64 + 24 + 32 = 120`) decomposes into `10` disjointly supported blocks: four `16`-dimensional
inter-place blocks (`interCol`) of rank `12 + 4 μ` each (contributing `48 + 16 μ`), two
`6`-dimensional diagonal blocks per place (`diagCol`) of ranks `3 + rk H₁` (twice) and `3 + rk H₂`
(twice) (contributing `12 + 2(rk H₁ + rk H₂)`), and one `16`-dimensional coupled block per place
(`crossCol`) of ranks `6 + 2 rk H₁ + rk K₁` and `6 + 2 rk H₂ + rk K₂` (contributing
`12 + 2(rk H₁ + rk H₂) + rk K₁ + rk K₂`), summing to
`72 + 16 μ + 4(rk H₁ + rk H₂) + rk K₁ + rk K₂`. This matches Bhattacharjee–Bhattacharya Theorem 41's
`15` general contraction-rank values `8 + 16(3 + μ) + 4(1 + ρ₁) + 4(1 + ρ₂) + R₁ + R₂ =
64 + 16 μ + 4(ρ₁ + ρ₂) + R₁ + R₂` in `[80, 112]` via `ρ_i = rk H_i` and `R_i = 4 + rk K_i`
(`64 + 4 + 4 = 72`; for a constant polynomial `p`, `μ = ρ₁ = ρ₂ = 0` and `rk K₁ = rk K₂ = 4` give
the pure Weil rank `72 + 8 = 80`). Under Galois conjugacy `e_{ji} = ι(e_{ij})` (`ρ₁ = ρ₂`),
`Corollary 16(ii)` restricts `r(ch E)` to the `9` candidate ranks
`{80, 88, 94, 95, 96, 104, 110, 111, 112}` (with `R₁ = R₂` when `v = σ(u)` via `map_block` also
excluding `95` and `111`). -/
def contractionNumber (u v : K) (e : Entry K) : ℕ :=
  72 + (if hasMix e then 16 else 0) +
    4 * ((hankel e).rank + (hankel e.transpose).rank) +
    (kernelMatrix u e).rank + (kernelMatrix v e.transpose).rank

theorem map_hankel (σ : K ≃+* K) (e : Entry K)
    (he : ∀ i j, σ (e i j) = e j i) :
    (hankel e).map σ = hankel e.transpose := by
  ext i j
  exact he _ _

theorem map_block (σ : K ≃+* K) (u : K) (e : Entry K)
    (he : ∀ i j, σ (e i j) = e j i) :
    (kernelMatrix u e).map σ = kernelMatrix (σ u) e.transpose := by
  ext i j
  rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [kernelMatrix, kernelBase, he, map_ofNat]
  · rcases j with j | j <;> fin_cases i <;>
      simp [kernelMatrix, mixCol, hankel, he]

theorem onto_map {I J : Type*} [Fintype J] (σ : K ≃+* K) (M : Matrix I J K)
    (hM : Function.Surjective M.mulVec) :
    Function.Surjective (M.map σ).mulVec := by
  intro y
  obtain ⟨v, hv⟩ := hM (σ.symm ∘ y)
  refine ⟨σ ∘ v, ?_⟩
  funext i
  have h := σ.toRingHom.map_mulVec M v i
  rw [hv] at h
  change σ (σ.symm (y i)) = (M.map σ *ᵥ (σ ∘ v)) i at h
  rw [σ.apply_symm_apply] at h
  exact h.symm

theorem both_full {I J : Type*} [Fintype I] [Fintype J] (σ : K ≃+* K)
    {M N : Matrix I J K} (he : M.map σ = N) :
    M.rank = Fintype.card I ↔ N.rank = Fintype.card I := by
  rw [← Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.mulVec_surjective_iff_rank_eq_card]
  subst N
  refine ⟨onto_map σ M, fun h => ?_⟩
  have q := onto_map σ.symm (M.map σ) h
  have e : (M.map σ).map σ.symm = M := by ext; simp
  rwa [e] at q

theorem maximal_of_full (σ : K ≃+* K) (u : K) (e : Entry K)
    (he : ∀ i j, σ (e i j) = e j i) (hm : hasMix e)
    (hh : (hankel e).rank = 2) (hk : (kernelMatrix u e).rank = 4) :
    contractionNumber u (σ u) e = 112 := by
  have hh' := both_full σ (map_hankel σ e he)
  have hk' := both_full σ (map_block σ u e he)
  rw [Fintype.card_fin] at hh' hk'
  rw [contractionNumber, ite_eq_left hm, hh, hh'.mp hh, hk, hk'.mp hk]

end TwoPlaceAlgebraAndMatrices

end TruthMines.QuarticCMHochschildRank
