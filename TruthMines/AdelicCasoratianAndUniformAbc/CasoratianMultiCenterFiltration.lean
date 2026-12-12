import Mathlib.LinearAlgebra.Vandermonde
import TruthMines.NumberFieldSubexponentialAbc.AdelicDeterminantBound

/-!
# Multi-Layer Casoratian–Wronskian Non-Vanishing and Place-Dependent Adelic Multi-Center Filtration

In `TruthMines.MultiCenterPadeDeterminantBarriers`, keeping a single algebraic exponential
`z_tilde ^ n` and expanding at `k ≥ 2` distinct evaluation centers on Pasten's two-layer grid
`gridS = gridV ∪ (gridV + (1, 0))` suffered from two structural barriers:
1. Full Taylor-cone jet rows drop rank on the two-layer grid `gridS`, leaving determinant
   non-vanishing `Δ ≠ 0` and grid spanning as unproved external hypotheses in
   `multiCenter_adelic_determinant_balance`.
2. Spanning `k` distinct Taylor cones simultaneously at one place forced an additive base-row
   blowup `#ιA ≥ ∑ j, #(minimalTaylorCone (Bset j))`, cancelling the `k`-center valuation gain.

This module constructs and proves the **dual multi-exponential Casoratian mechanism** on the
`(k + 1)`-layer grid `casoratianGrid k m q v_vec = ⋃ ℓ ∈ range (k + 1), (gridV m q v_vec + (ℓ, 0))`:

1. **Commuting Twisted Forward-Difference Annihilation & Binomial Injectivity**:
   The `k`-fold iterated twisted difference operator `iterTwistedDiff k z` (`∏ j, (τ - z_j · id)`)
   annihilates every geometric exponential `x ↦ z_j ^ (x + c) * H_j(y)` across all `j : Fin k`
   simultaneously (even for `k` completely independent `y`-multiplier families `H_j`), while
   mapping `AIndex m q` binomial polynomials into `AIndex m q` via the invertible upper-triangular
   shift operators `coeffTwistedStep (z j)` whenever `z j ≠ 1`.
2. **Unconditional Shared-Base Full Row Rank & Non-Singular Minor (`Δ ≠ 0`)**:
   Combining `iterTwistedDiff k z` with weighted polynomial injectivity on `gridV`
   (`weighted_binomial_eval_eq_zero`) and `k × k` Vandermonde invertibility
   (`Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero`) proves **unconditionally** over any
   characteristic-zero field `K` that `casoratianMatrix`—using **only one shared base polynomial
   block `AIndex m q` of size `N₀`** alongside `k` center blocks—has full row rank
   `N₀ + ∑ j, #(Bset j)` and admits an injective square minor with nonzero determinant `Δ ≠ 0`
   (`exists_nonsingular_casoratian_multicenter_minor`).
3. **Three-Cusp `S₃`-Orbit Realization (`sThreeOrbitCenters`)**:
   For every `x ∈ K \ {0, 1, -1}` with `2 * x ≠ 1` and `x ^ 2 - x + 1 ≠ 0`, the three `S₃`-chart
   elements `(1 - x)⁻¹`, `x⁻¹`, and `x / (x - 1)` are pairwise distinct in `K \ {0, 1}` and map
   each of the `{0, 1, ∞}` cusps to the **common** Taylor expansion base point `1`.
4. **Place-Dependent Disjoint-Support Adelic Filtration & Shared-Base Amortization**:
   Because every active center block expands around `1` at its own active places, applying
   **place-dependent unipotent row reductions** against the single shared `AIndex m q` block across
   pairwise disjoint finite-place sets `T_j` and pairwise disjoint infinite-place sets `W_j`
   proves an **unconditional** multi-center adelic height-determinant inequality
   (`casoratian_placeDependent_adelic_determinant_bound`), extracting `∑ j, G_j` simultaneously
   while amortizing the exponential `2 ^ m` base-block archimedean cost across all `k` centers up
   to the `(k + 1)`-layer Casoratian depth term `(k / q) * 2 ^ m`.
-/

set_option autoImplicit false

namespace TruthMines.AdelicCasoratianAndUniformAbc

open scoped Classical Finset BigOperators Matrix NumberField
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: The `(k + 1)`-Layer Casoratian Grid and Shifted-Coordinate Bounds -/

/-- The `(k + 1)`-layer Casoratian evaluation grid
`⋃ ℓ ∈ Finset.range (k + 1), (gridV m q v_vec + (ℓ, 0))`.
At `k = 0` this is `gridV m q v_vec`, and at `k = 1` this coincides with Pasten's `gridS m q v_vec`. -/
def casoratianGrid (k m q : ℕ) (v_vec : Fin m → ℤ) : Finset (ℤ × (Fin m → ℕ)) :=
  (Finset.range (k + 1)).biUnion fun ℓ =>
    (gridV m q v_vec).image fun p => (p.1 + (ℓ : ℤ), p.2)

/-- Column index type for `casoratianMatrix` over `casoratianGrid k m q v_vec`. -/
abbrev CasoratianCol (k m q : ℕ) (v_vec : Fin m → ℤ) : Type :=
  {s // s ∈ casoratianGrid k m q v_vec}

lemma shift_mem_casoratianGrid {k m q : ℕ} {v_vec : Fin m → ℤ}
    {p : ℤ × (Fin m → ℕ)} (hp : p ∈ gridV m q v_vec) {ℓ : ℕ} (hℓ : ℓ ≤ k) :
    (p.1 + (ℓ : ℤ), p.2) ∈ casoratianGrid k m q v_vec := by
  rw [casoratianGrid, Finset.mem_biUnion]
  exact ⟨ℓ, Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ), Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩

lemma gridV_subset_casoratianGrid (k m q : ℕ) (v_vec : Fin m → ℤ) :
    gridV m q v_vec ⊆ casoratianGrid k m q v_vec := by
  intro p hp
  have hmem := shift_mem_casoratianGrid (k := k) hp (Nat.zero_le k)
  simpa using hmem

lemma zero_mem_casoratianGrid {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ)) :
    ((0 : ℤ), (0 : Fin m → ℕ)) ∈ casoratianGrid k m q v_vec :=
  gridV_subset_casoratianGrid k m q v_vec (zero_mem_gridV hm hq hv)

/-- At `k = 1`, `casoratianGrid` recovers Pasten's two-layer grid `gridS`. -/
lemma casoratianGrid_one_eq_gridS (m q : ℕ) (v_vec : Fin m → ℤ) :
    casoratianGrid 1 m q v_vec = gridS m q v_vec := by
  ext s
  simp only [casoratianGrid, gridS, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨ℓ, hℓ, p, hp, rfl⟩
    have hcases : ℓ = 0 ∨ ℓ = 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl (by simpa using hp)
    · exact Or.inr ⟨p, hp, by simp⟩
  · rintro (hs | ⟨p, hp, rfl⟩)
    · exact ⟨0, by omega, s, hs, by simp⟩
    · exact ⟨1, by omega, p, hp, by simp⟩

/-- Coordinate and shifted-exponent bounds on `casoratianGrid k m q v_vec`:
every `s ∈ casoratianGrid k m q v_vec` satisfies `∑ i, s.2 i ≤ paramK m q`,
`0 ≤ s.1 + shiftC m q`, `(shiftedX m q s : ℤ) = s.1 + shiftC m q`, and
`shiftedX m q s + ∑ i, s.2 i ≤ 2 * paramK m q + 3 + k`. -/
lemma casoratianGrid_bounds {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {s : ℤ × (Fin m → ℕ)} (hs : s ∈ casoratianGrid k m q v_vec) :
    ∑ i : Fin m, s.2 i ≤ paramK m q ∧
      0 ≤ s.1 + (shiftC m q : ℤ) ∧
      ((shiftedX m q s : ℤ) = s.1 + (shiftC m q : ℤ)) ∧
      shiftedX m q s + ∑ i : Fin m, s.2 i ≤ 2 * paramK m q + 4 + k := by
  rw [casoratianGrid, Finset.mem_biUnion] at hs
  rcases hs with ⟨ℓ, hℓ_range, hs_img⟩
  have hℓ_le : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_range)
  rcases Finset.mem_image.mp hs_img with ⟨p, hpV, rfl⟩
  have hpS : p ∈ gridS m q v_vec := Finset.mem_union_left _ hpV
  obtain ⟨hy, hp_nn, hp_toNat, hp_sum⟩ := gridS_bounds hm hq hv hpS
  dsimp only
  have hs_nn : 0 ≤ p.1 + (ℓ : ℤ) + (shiftC m q : ℤ) := by omega
  have hs_toNat : (shiftedX m q (p.1 + (ℓ : ℤ), p.2) : ℤ) =
      p.1 + (ℓ : ℤ) + (shiftC m q : ℤ) :=
    Int.toNat_of_nonneg hs_nn
  have hshift_add : shiftedX m q (p.1 + (ℓ : ℤ), p.2) = shiftedX m q p + ℓ := by
    suffices ((shiftedX m q (p.1 + (ℓ : ℤ), p.2) : ℕ) : ℤ) =
        ((shiftedX m q p + ℓ : ℕ) : ℤ) by
      exact_mod_cast this
    push_cast
    rw [hs_toNat, hp_toNat]
    ring
  refine ⟨hy, hs_nn, hs_toNat, ?_⟩
  rw [hshift_add]
  omega

lemma shiftedX_add_nat_on_gridV {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {p : ℤ × (Fin m → ℕ)} (hp : p ∈ gridV m q v_vec) (ℓ : ℕ) :
    shiftedX m q (p.1 + (ℓ : ℤ), p.2) = shiftedX m q p + ℓ := by
  have hpS : p ∈ gridS m q v_vec := Finset.mem_union_left _ hp
  obtain ⟨_, hp_nn, hp_toNat, _⟩ := gridS_bounds hm hq hv hpS
  have hs_nn : 0 ≤ p.1 + (ℓ : ℤ) + (shiftC m q : ℤ) := by omega
  have hs_toNat : (shiftedX m q (p.1 + (ℓ : ℤ), p.2) : ℤ) =
      p.1 + (ℓ : ℤ) + (shiftC m q : ℤ) :=
    Int.toNat_of_nonneg hs_nn
  suffices ((shiftedX m q (p.1 + (ℓ : ℤ), p.2) : ℕ) : ℤ) =
      ((shiftedX m q p + ℓ : ℕ) : ℤ) by
    exact_mod_cast this
  push_cast
  rw [hs_toNat, hp_toNat]
  ring

/-! ## Section 2: Iterated Twisted Forward-Difference Operator and Binomial Coefficient Action -/

/-- Single twisted forward-difference operator `(τ - c · id) Φ (x) = Φ (x + 1) - c * Φ x`. -/
def twistedDiffStep {K : Type*} [Ring K] (c : K) (Φ : ℤ → K) (x : ℤ) : K :=
  Φ (x + 1) - c * Φ x

/-- `r`-fold iterated twisted forward-difference operator `∏ j : Fin r, (τ - z j · id)`. -/
def iterTwistedDiff {K : Type*} [Ring K] : (r : ℕ) → (Fin r → K) → (ℤ → K) → (ℤ → K)
  | 0, _, Φ => Φ
  | r + 1, z, Φ => twistedDiffStep (z (Fin.last r)) (iterTwistedDiff r (z ∘ Fin.castSucc) Φ)

lemma twistedDiffStep_add {K : Type*} [CommRing K] (c : K) (Φ Ψ : ℤ → K) :
    twistedDiffStep c (fun x => Φ x + Ψ x) =
      fun x => twistedDiffStep c Φ x + twistedDiffStep c Ψ x := by
  ext x
  dsimp only [twistedDiffStep]
  ring

lemma iterTwistedDiff_add {K : Type*} [CommRing K] (r : ℕ) (z : Fin r → K) (Φ Ψ : ℤ → K) :
    iterTwistedDiff r z (fun x => Φ x + Ψ x) =
      fun x => iterTwistedDiff r z Φ x + iterTwistedDiff r z Ψ x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [iterTwistedDiff]
    rw [ih (z ∘ Fin.castSucc), twistedDiffStep_add]

lemma iterTwistedDiff_zero {K : Type*} [CommRing K] (r : ℕ) (z : Fin r → K) :
    iterTwistedDiff r z (fun _ => (0 : K)) = fun _ => (0 : K) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [iterTwistedDiff]
    rw [ih (z ∘ Fin.castSucc)]
    ext x
    simp [twistedDiffStep]

lemma iterTwistedDiff_finset_sum {K ι : Type*} [CommRing K]
    (r : ℕ) (z : Fin r → K) (S : Finset ι) (F : ι → ℤ → K) (x : ℤ) :
    iterTwistedDiff r z (fun t => ∑ j ∈ S, F j t) x =
      ∑ j ∈ S, iterTwistedDiff r z (F j) x := by
  induction S using Finset.induction_on with
  | empty =>
    have hzero : (fun t : ℤ => ∑ _j ∈ (∅ : Finset ι), F _j t) = fun _ => (0 : K) := by
      ext; simp
    rw [hzero, iterTwistedDiff_zero]
    simp
  | insert a S ha ih =>
    have hadd :
        (fun t : ℤ => ∑ j ∈ insert a S, F j t) =
          fun t => F a t + ∑ j ∈ S, F j t := by
      ext t; exact Finset.sum_insert ha
    rw [hadd, congr_fun (iterTwistedDiff_add r z (F a) (fun t => ∑ j ∈ S, F j t)) x,
      ih, Finset.sum_insert ha]

/-- Locality of `iterTwistedDiff r z`: if `Φ (x + ℓ) = 0` for all `ℓ ≤ r`, then
`iterTwistedDiff r z Φ x = 0`. -/
lemma iterTwistedDiff_eq_zero_of_shifts_eq_zero {K : Type*} [Ring K]
    {r : ℕ} (z : Fin r → K) {Φ : ℤ → K} {x : ℤ}
    (hzero : ∀ ℓ : ℕ, ℓ ≤ r → Φ (x + (ℓ : ℤ)) = 0) :
    iterTwistedDiff r z Φ x = 0 := by
  induction r generalizing x with
  | zero =>
    simpa [iterTwistedDiff] using hzero 0 le_rfl
  | succ r ih =>
    dsimp only [iterTwistedDiff, twistedDiffStep]
    have hleft : iterTwistedDiff r (z ∘ Fin.castSucc) Φ x = 0 :=
      ih (z ∘ Fin.castSucc) fun ℓ hℓ => hzero ℓ (Nat.le_succ_of_le hℓ)
    have hright : iterTwistedDiff r (z ∘ Fin.castSucc) Φ (x + 1) = 0 :=
      ih (z ∘ Fin.castSucc) fun ℓ hℓ => by
        have h1 : x + 1 + (ℓ : ℤ) = x + ((ℓ + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1]
        exact hzero (ℓ + 1) (Nat.succ_le_succ hℓ)
    rw [hleft, hright, mul_zero, sub_zero]

/-- `twistedDiffStep c` preserves the shift-eigenfunction equation `Ψ (x + 1) = lam * Ψ x`. -/
lemma twistedDiffStep_preserves_eigen {K : Type*} [CommRing K]
    (c lam : K) {Ψ : ℤ → K} (heig : ∀ x : ℤ, Ψ (x + 1) = lam * Ψ x) :
    ∀ x : ℤ, twistedDiffStep c Ψ (x + 1) = lam * twistedDiffStep c Ψ x := by
  intro x
  dsimp only [twistedDiffStep]
  rw [heig (x + 1), heig x]
  ring

/-- `iterTwistedDiff r z` preserves the shift-eigenfunction equation `Ψ (x + 1) = lam * Ψ x`. -/
lemma iterTwistedDiff_preserves_eigen {K : Type*} [CommRing K]
    (r : ℕ) (z : Fin r → K) (lam : K) {Ψ : ℤ → K}
    (heig : ∀ x : ℤ, Ψ (x + 1) = lam * Ψ x) :
    ∀ x : ℤ, iterTwistedDiff r z Ψ (x + 1) = lam * iterTwistedDiff r z Ψ x := by
  induction r with
  | zero => exact heig
  | succ r ih =>
    exact twistedDiffStep_preserves_eigen (z (Fin.last r)) lam (ih (z ∘ Fin.castSucc))

/-- **Multi-Center Exponential Annihilation**:
If `Ψ (x + 1) = z j * Ψ x` for all `x : ℤ` for some index `j : Fin r`, then
`iterTwistedDiff r z Ψ` vanishes identically on `ℤ`. -/
lemma iterTwistedDiff_eigenfunction_eq_zero {K : Type*} [CommRing K]
    {r : ℕ} (z : Fin r → K) (j : Fin r) {Ψ : ℤ → K}
    (heig : ∀ x : ℤ, Ψ (x + 1) = z j * Ψ x) :
    ∀ x : ℤ, iterTwistedDiff r z Ψ x = 0 := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    rcases Fin.lastCases (motive := fun idx : Fin (r + 1) =>
        idx = Fin.last r ∨ ∃ j' : Fin r, idx = Fin.castSucc j')
        (Or.inl rfl) (fun j' => Or.inr ⟨j', rfl⟩) j with hlast | ⟨j', hj'⟩
    · subst hlast
      intro x
      dsimp only [iterTwistedDiff, twistedDiffStep]
      have heig_r := iterTwistedDiff_preserves_eigen r (z ∘ Fin.castSucc) (z (Fin.last r)) heig
      rw [heig_r x, sub_self]
    · subst hj'
      intro x
      dsimp only [iterTwistedDiff, twistedDiffStep]
      have hzero_r : ∀ t : ℤ, iterTwistedDiff r (z ∘ Fin.castSucc) Ψ t = 0 :=
        ih (z ∘ Fin.castSucc) j' heig
      rw [hzero_r (x + 1), hzero_r x, mul_zero, sub_zero]

/-- Coefficient-space upper-triangular shift step `(T_c lam)(r, ν) = (1 - c) * lam (r, ν) + lam (r + 1, ν)`
corresponding to `twistedDiffStep c` in the `intBinomBasis` basis. -/
def coeffTwistedStep {K : Type*} [Ring K] {m : ℕ} (c : K)
    (lam : (ℕ × (Fin m → ℕ)) → K) : (ℕ × (Fin m → ℕ)) → K :=
  fun p => (1 - c) * lam p + lam (p.1 + 1, p.2)

/-- `r`-fold iterated coefficient-space twisted shift operator corresponding to `iterTwistedDiff r z`. -/
def iterCoeffTwisted {K : Type*} [Ring K] {m : ℕ} :
    (r : ℕ) → (Fin r → K) → ((ℕ × (Fin m → ℕ)) → K) → ((ℕ × (Fin m → ℕ)) → K)
  | 0, _, lam => lam
  | r + 1, z, lam =>
      coeffTwistedStep (z (Fin.last r)) (iterCoeffTwisted r (z ∘ Fin.castSucc) lam)

lemma coeffTwistedStep_support_AIndex {K : Type*} [Ring K] {m q : ℕ} (hq : 1 ≤ q) (c : K)
    {lam : (ℕ × (Fin m → ℕ)) → K} (hsupp : ∀ p, p ∉ AIndex m q → lam p = 0) :
    ∀ p, p ∉ AIndex m q → coeffTwistedStep c lam p = 0 := by
  intro p hp
  have hp_next : (p.1 + 1, p.2) ∉ AIndex m q := by
    intro hmem
    have hwt := (mem_AIndex_iff hq).mp hmem
    have hle : q * p.1 ≤ q * (p.1 + 1) := Nat.mul_le_mul_left q (Nat.le_succ _)
    exact hp ((mem_AIndex_iff hq).mpr (by omega))
  dsimp only [coeffTwistedStep]
  rw [hsupp p hp, hsupp (p.1 + 1, p.2) hp_next, mul_zero, add_zero]

lemma iterCoeffTwisted_support_AIndex {K : Type*} [Ring K] {m q : ℕ} (hq : 1 ≤ q)
    (r : ℕ) (z : Fin r → K)
    {lam : (ℕ × (Fin m → ℕ)) → K} (hsupp : ∀ p, p ∉ AIndex m q → lam p = 0) :
    ∀ p, p ∉ AIndex m q → iterCoeffTwisted r z lam p = 0 := by
  induction r with
  | zero => exact hsupp
  | succ r ih =>
    exact coeffTwistedStep_support_AIndex hq (z (Fin.last r)) (ih (z ∘ Fin.castSucc))

/-- Exact action of `twistedDiffStep c` on an `AIndex m q` binomial polynomial combination. -/
lemma twistedDiffStep_intBinomBasis_sum {K : Type*} [Field K] {m q : ℕ} (hq : 1 ≤ q)
    (cShift : ℤ) (c : K) {lam : (ℕ × (Fin m → ℕ)) → K}
    (hsupp : ∀ p, p ∉ AIndex m q → lam p = 0) (x : ℤ) (y : Fin m → ℕ) :
    twistedDiffStep c
        (fun t => ∑ p ∈ AIndex m q, lam p * (intBinomBasis cShift p t y : K)) x =
      ∑ p ∈ AIndex m q,
        coeffTwistedStep c lam p * (intBinomBasis cShift p x y : K) := by
  have hstep_sum :
      ∑ p ∈ AIndex m q,
          lam p * ((intBinomBasis cShift p (x + 1) y : K) - (intBinomBasis cShift p x y : K)) =
        ∑ p ∈ AIndex m q, lam (p.1 + 1, p.2) * (intBinomBasis cShift p x y : K) := by
    let A_pos := (AIndex m q).filter fun p => 0 < p.1
    have hsplit :
        ∑ p ∈ AIndex m q,
            lam p * ((intBinomBasis cShift p (x + 1) y : K) - (intBinomBasis cShift p x y : K)) =
          ∑ p ∈ A_pos,
            lam p * ((intBinomBasis cShift p (x + 1) y : K) - (intBinomBasis cShift p x y : K)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      have hp_zero : p.1 = 0 := by
        simp only [A_pos, Finset.mem_filter, hp, true_and, not_lt, Nat.le_zero] at hnot
        exact hnot
      rcases p with ⟨r, ν⟩
      dsimp only at hp_zero
      subst hp_zero
      simp [intBinomBasis]
    let A_low := (AIndex m q).filter fun p => (p.1 + 1, p.2) ∈ AIndex m q
    have hsplit_rhs :
        ∑ p ∈ AIndex m q, lam (p.1 + 1, p.2) * (intBinomBasis cShift p x y : K) =
          ∑ p ∈ A_low, lam (p.1 + 1, p.2) * (intBinomBasis cShift p x y : K) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      have hnotA : (p.1 + 1, p.2) ∉ AIndex m q := by
        simp only [A_low, Finset.mem_filter, hp, true_and] at hnot
        exact hnot
      rw [hsupp (p.1 + 1, p.2) hnotA, zero_mul]
    rw [hsplit, hsplit_rhs]
    refine Finset.sum_bij'
      (fun p _ => (p.1 - 1, p.2))
      (fun p' _ => (p'.1 + 1, p'.2))
      (fun p hp => ?_)
      (fun p' hp' => ?_)
      (fun p hp => ?_)
      (fun _ _ => Prod.ext rfl rfl)
      (fun p hp => ?_)
    · simp only [A_pos, Finset.mem_filter] at hp
      simp only [A_low, Finset.mem_filter]
      have hwt := (mem_AIndex_iff hq).mp hp.1
      have hle_mul : q * (p.1 - 1) ≤ q * p.1 := Nat.mul_le_mul_left q (Nat.sub_le p.1 1)
      have hmem_prev : (p.1 - 1, p.2) ∈ AIndex m q :=
        (mem_AIndex_iff hq).mpr (by omega)
      have hsub_add : (p.1 - 1 + 1, p.2) = p := Prod.ext (by omega) rfl
      rw [hsub_add]
      exact ⟨hmem_prev, hp.1⟩
    · simp only [A_low, Finset.mem_filter] at hp'
      simp only [A_pos, Finset.mem_filter]
      exact ⟨hp'.2, Nat.succ_pos _⟩
    · simp only [A_pos, Finset.mem_filter] at hp
      exact Prod.ext (by omega) rfl
    · simp only [A_pos, Finset.mem_filter] at hp
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hp.2.ne'
      rcases p with ⟨pr, ν⟩
      dsimp only at hr ⊢
      subst hr
      congr 1
      dsimp only [intBinomBasis]
      push_cast
      have harg : x + 1 + cShift = (x + cShift) + 1 := by omega
      rw [harg, ← sub_mul, ← Int.cast_sub, intChoose_add_one_sub]
  dsimp only [twistedDiffStep, coeffTwistedStep]
  calc
    (∑ p ∈ AIndex m q, lam p * (intBinomBasis cShift p (x + 1) y : K)) -
        c * ∑ p ∈ AIndex m q, lam p * (intBinomBasis cShift p x y : K)
      = (∑ p ∈ AIndex m q, (1 - c) * lam p * (intBinomBasis cShift p x y : K)) +
          ∑ p ∈ AIndex m q,
            lam p * ((intBinomBasis cShift p (x + 1) y : K) - (intBinomBasis cShift p x y : K)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ p ∈ AIndex m q,
          ((1 - c) * lam p + lam (p.1 + 1, p.2)) * (intBinomBasis cShift p x y : K) := by
        rw [hstep_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring

/-- Exact action of `iterTwistedDiff r z` on an `AIndex m q` binomial polynomial combination. -/
lemma iterTwistedDiff_intBinomBasis_sum {K : Type*} [Field K] {m q : ℕ} (hq : 1 ≤ q)
    (cShift : ℤ) (r : ℕ) (z : Fin r → K)
    {lam : (ℕ × (Fin m → ℕ)) → K} (hsupp : ∀ p, p ∉ AIndex m q → lam p = 0)
    (x : ℤ) (y : Fin m → ℕ) :
    iterTwistedDiff r z
        (fun t => ∑ p ∈ AIndex m q, lam p * (intBinomBasis cShift p t y : K)) x =
      ∑ p ∈ AIndex m q,
        iterCoeffTwisted r z lam p * (intBinomBasis cShift p x y : K) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    dsimp only [iterTwistedDiff, iterCoeffTwisted]
    have hfun :
        (iterTwistedDiff r (z ∘ Fin.castSucc)
          (fun t => ∑ p ∈ AIndex m q, lam p * (intBinomBasis cShift p t y : K))) =
        (fun t => ∑ p ∈ AIndex m q,
          iterCoeffTwisted r (z ∘ Fin.castSucc) lam p * (intBinomBasis cShift p t y : K)) := by
      ext t; exact ih (z ∘ Fin.castSucc) t
    rw [hfun]
    exact twistedDiffStep_intBinomBasis_sum hq cShift (z (Fin.last r))
      (iterCoeffTwisted_support_AIndex hq r (z ∘ Fin.castSucc) hsupp) x y

/-- Upper-triangular invertibility of `coeffTwistedStep c` on `AIndex m q` whenever `c ≠ 1`. -/
lemma coeffTwistedStep_eq_zero_imp {K : Type*} [Field K] {m q : ℕ} (hq : 1 ≤ q)
    {c : K} (hc : c ≠ 1) {lam : (ℕ × (Fin m → ℕ)) → K}
    (hsupp : ∀ p, p ∉ AIndex m q → lam p = 0)
    (hzero : ∀ p ∈ AIndex m q, coeffTwistedStep c lam p = 0) :
    ∀ p, lam p = 0 := by
  have hsub_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hdesc : ∀ (d : ℕ) (r : ℕ) (ν : Fin m → ℕ), m + 1 - r ≤ d → lam (r, ν) = 0 := by
    intro d
    induction d with
    | zero =>
      intro r ν hle
      have hr_ge : m + 1 ≤ r := by omega
      have hnotA : (r, ν) ∉ AIndex m q := by
        intro hmem
        have hwt := (mem_AIndex_iff hq).mp hmem
        have hmul : paramD m q ≤ q * r := by
          dsimp only [paramD]
          rw [mul_comm (m + 1) q]
          exact Nat.mul_le_mul_left q hr_ge
        omega
      exact hsupp (r, ν) hnotA
    | succ d ih =>
      intro r ν hle
      by_cases hmem : (r, ν) ∈ AIndex m q
      · have hnext : lam (r + 1, ν) = 0 := ih (r + 1) ν (by omega)
        have hrel := hzero (r, ν) hmem
        dsimp only [coeffTwistedStep] at hrel
        rw [hnext, add_zero] at hrel
        exact (mul_eq_zero.mp hrel).resolve_left hsub_ne
      · exact hsupp (r, ν) hmem
  intro p
  exact hdesc (m + 1 - p.1) p.1 p.2 le_rfl

/-- Iterated upper-triangular invertibility of `iterCoeffTwisted r z` on `AIndex m q` whenever
`∀ j : Fin r, z j ≠ 1`. -/
lemma iterCoeffTwisted_eq_zero_imp {K : Type*} [Field K] {m q : ℕ} (hq : 1 ≤ q)
    {r : ℕ} {z : Fin r → K} (hz_one : ∀ j : Fin r, z j ≠ 1)
    {lam : (ℕ × (Fin m → ℕ)) → K} (hsupp : ∀ p, p ∉ AIndex m q → lam p = 0)
    (hzero : ∀ p ∈ AIndex m q, iterCoeffTwisted r z lam p = 0) :
    ∀ p, lam p = 0 := by
  induction r with
  | zero =>
    intro p
    by_cases hmem : p ∈ AIndex m q
    · exact hzero p hmem
    · exact hsupp p hmem
  | succ r ih =>
    have hstep := coeffTwistedStep_eq_zero_imp hq (hz_one (Fin.last r))
      (iterCoeffTwisted_support_AIndex hq r (z ∘ Fin.castSucc) hsupp) hzero
    exact ih (fun j => hz_one (Fin.castSucc j)) (fun p _ => hstep p)

/-! ## Section 3: Shared-Base Multi-Exponential Casoratian Matrix & Unconditional Non-Singular Minor -/

/-- Row index type of `casoratianMatrix`: **one** shared polynomial base block `AIndex m q`
together with the disjoint union of `k` auxiliary shift blocks `Bset j`. -/
abbrev CasoratianRow (m q : ℕ) {k : ℕ} (Bset : Fin k → Finset (Fin m → ℕ)) : Type :=
  {p // p ∈ AIndex m q} ⊕ ((j : Fin k) × {β // β ∈ Bset j})

/-- The `(N₀ + ∑ j, #(Bset j)) × #(casoratianGrid k m q v_vec)` multi-exponential Casoratian
interpolation matrix over `K`, sharing a single `AIndex m q` binomial polynomial block across `k`
distinct exponential centers `z : Fin k → K` and `k` independent multiplier tuples
`ϖ, ρ : Fin k → Fin m → K`, `ρ_star : Fin k → K`. -/
def casoratianMatrix {K : Type*} [Field K] {k : ℕ} (m q : ℕ) (v_vec : Fin m → ℤ)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (z : Fin k → K) (ϖ : Fin k → Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K) :
    Matrix (CasoratianRow m q Bset) (CasoratianCol k m q v_vec) K :=
  Matrix.of fun row col =>
    match row with
    | Sum.inl p => pastenRowA m q p.1 col.1
    | Sum.inr jb => pastenRowC m q (z jb.1) (ϖ jb.1) (ρ_star jb.1) (ρ jb.1) jb.2.1 col.1

lemma pastenRowA_eq_intBinomBasis_on_casoratianGrid {K : Type*} [Field K]
    {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (p : ℕ × (Fin m → ℕ)) {s : ℤ × (Fin m → ℕ)} (hs : s ∈ casoratianGrid k m q v_vec) :
    (pastenRowA m q p s : K) = (intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : K) := by
  obtain ⟨_, hs_nn, hs_toNat, _⟩ := casoratianGrid_bounds hm hq hv hs
  dsimp only [pastenRowA, intBinomBasis]
  push_cast
  congr 1
  rw [← hs_toNat, intChoose_ofNat]
  push_cast
  rfl

lemma pastenRowC_eq_mul_f_on_casoratianGrid {K : Type*} [Field K]
    {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (z₀ : K) (ϖ₀ : Fin m → K) {ρ_star₀ : K} (hρ_star₀ : ρ_star₀ ≠ 0)
    {ρ₀ : Fin m → K} (hρ₀ : ∀ i : Fin m, ρ₀ i ≠ 0)
    (β : Fin m → ℕ) {s : ℤ × (Fin m → ℕ)} (hs : s ∈ casoratianGrid k m q v_vec) :
    pastenRowC m q z₀ ϖ₀ ρ_star₀ ρ₀ β s =
      z₀ ^ shiftedX m q s *
        (∏ i : Fin m, (ρ₀ i * ϖ₀ i / ρ_star₀) ^ s.2 i) *
        (ρ_star₀ ^ paramK m q * ∏ i : Fin m, (ρ₀ i ^ β i)⁻¹) *
        (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) := by
  by_cases hle : ∀ i : Fin m, β i ≤ s.2 i
  · have hy_le : ∑ i : Fin m, s.2 i ≤ paramK m q := (casoratianGrid_bounds hm hq hv hs).1
    have hK_split :
        ρ_star₀ ^ paramK m q =
          ρ_star₀ ^ (paramK m q - ∑ i : Fin m, s.2 i) * ∏ i : Fin m, ρ_star₀ ^ s.2 i := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hy_le]
    have hf_prod :
        (∏ i : Fin m, (ρ₀ i * ϖ₀ i / ρ_star₀) ^ s.2 i) * (∏ i : Fin m, ρ_star₀ ^ s.2 i) =
          (∏ i : Fin m, ρ₀ i ^ s.2 i) * (∏ i : Fin m, ϖ₀ i ^ s.2 i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow, div_mul_cancel₀ _ hρ_star₀, mul_pow]
    have hρ_sub :
        (∏ i : Fin m, ρ₀ i ^ s.2 i) * (∏ i : Fin m, (ρ₀ i ^ β i)⁻¹) =
          ∏ i : Fin m, ρ₀ i ^ (s.2 i - β i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hadd : s.2 i = (s.2 i - β i) + β i := (Nat.sub_add_cancel (hle i)).symm
      conv_lhs => rw [hadd, pow_add]
      exact mul_inv_cancel_right₀ (pow_ne_zero (β i) (hρ₀ i)) _
    dsimp only [pastenRowC]
    calc
      z₀ ^ shiftedX m q s * (∏ i, ϖ₀ i ^ s.2 i) * (∏ i, (Nat.choose (s.2 i) (β i) : K)) *
          ρ_star₀ ^ (paramK m q - ∑ i, s.2 i) * (∏ i, ρ₀ i ^ (s.2 i - β i))
        = z₀ ^ shiftedX m q s *
            (((∏ i, ρ₀ i ^ s.2 i) * (∏ i, (ρ₀ i ^ β i)⁻¹)) * (∏ i, ϖ₀ i ^ s.2 i)) *
            ρ_star₀ ^ (paramK m q - ∑ i, s.2 i) * (∏ i, (Nat.choose (s.2 i) (β i) : K)) := by
          rw [hρ_sub]; ring
      _ = z₀ ^ shiftedX m q s *
            (((∏ i, ρ₀ i ^ s.2 i) * (∏ i, ϖ₀ i ^ s.2 i)) * (∏ i, (ρ₀ i ^ β i)⁻¹)) *
            ρ_star₀ ^ (paramK m q - ∑ i, s.2 i) * (∏ i, (Nat.choose (s.2 i) (β i) : K)) := by
          ring
      _ = z₀ ^ shiftedX m q s *
            ((∏ i, (ρ₀ i * ϖ₀ i / ρ_star₀) ^ s.2 i) *
              (ρ_star₀ ^ (paramK m q - ∑ i, s.2 i) * ∏ i, ρ_star₀ ^ s.2 i) *
              (∏ i, (ρ₀ i ^ β i)⁻¹)) *
            (∏ i, (Nat.choose (s.2 i) (β i) : K)) := by
          rw [← hf_prod]; ring
      _ = z₀ ^ shiftedX m q s *
            (∏ i, (ρ₀ i * ϖ₀ i / ρ_star₀) ^ s.2 i) *
            (ρ_star₀ ^ paramK m q * ∏ i, (ρ₀ i ^ β i)⁻¹) *
            (∏ i, (Nat.choose (s.2 i) (β i) : K)) := by
          rw [← hK_split]; ring
  · push Not at hle
    obtain ⟨i_bad, hi_bad⟩ := hle
    have hch_zero : (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i_bad) (by simp [Nat.choose_eq_zero_of_lt hi_bad])
    dsimp only [pastenRowC]
    rw [hch_zero]
    ring

/-- **Unconditional Joint Row Linear Independence of `casoratianMatrix`**:
Over any characteristic-zero field `K`, for `2 ≤ m`, prime `q`, valid direction vector `v_vec`,
`k` pairwise distinct centers `z : Fin k → K` with `z j ∉ {0, 1}`, shift sets `Bset j` satisfying
`∀ β ∈ Bset j, ∑ i, β i < paramD m q`, and nonzero auxiliary multipliers `ϖ, ρ_star, ρ`, all
`N₀ + ∑ j, #(Bset j)` rows of `casoratianMatrix` are `K`-linearly independent on
`casoratianGrid k m q v_vec`. -/
theorem casoratianMatrix_vecMul_eq_zero {K : Type*} [Field K] [CharZero K]
    {k m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i)
    {Bset : Fin k → Finset (Fin m → ℕ)}
    (hB_sub : ∀ (j : Fin k), ∀ β ∈ Bset j, ∑ i : Fin m, β i < paramD m q)
    {z : Fin k → K} (hz_inj : Function.Injective z)
    (hz_zero : ∀ j : Fin k, z j ≠ 0) (hz_one : ∀ j : Fin k, z j ≠ 1)
    {ϖ : Fin k → Fin m → K} (hϖ : ∀ (j : Fin k) (i : Fin m), ϖ j i ≠ 0)
    {ρ_star : Fin k → K} (hρ_star : ∀ j : Fin k, ρ_star j ≠ 0)
    {ρ : Fin k → Fin m → K} (hρ : ∀ (j : Fin k) (i : Fin m), ρ j i ≠ 0)
    {u : CasoratianRow m q Bset → K}
    (hu : (casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).vecMul u = 0) :
    u = 0 := by
  classical
  let cShift : ℤ := (shiftC m q : ℤ)
  let lamA : (ℕ × (Fin m → ℕ)) → K := fun p =>
    if hp : p ∈ AIndex m q then u (Sum.inl ⟨p, hp⟩) else 0
  have hlamA_supp : ∀ p, p ∉ AIndex m q → lamA p = 0 := by
    intro p hp; simp [lamA, hp]
  let lamC : Fin k → (Fin m → ℕ) → K := fun j β =>
    if hβ : β ∈ Bset j then u (Sum.inr ⟨j, ⟨β, hβ⟩⟩) else 0
  let muC : Fin k → (Fin m → ℕ) → K := fun j β =>
    lamC j β * (ρ_star j ^ paramK m q * ∏ i : Fin m, (ρ j i ^ β i)⁻¹)
  let f : Fin k → Fin m → K := fun j i => ρ j i * ϖ j i / ρ_star j
  let P : ℤ → (Fin m → ℕ) → K := fun x y =>
    ∑ p ∈ AIndex m q, lamA p * (intBinomBasis cShift p x y : K)
  let G : Fin k → (Fin m → ℕ) → K := fun j y =>
    ∑ β ∈ Bset j, muC j β * (∏ i : Fin m, (Nat.choose (y i) (β i) : K))
  let H : Fin k → (Fin m → ℕ) → K := fun j y =>
    (∏ i : Fin m, f j i ^ y i) * G j y
  have hrelGrid : ∀ s ∈ casoratianGrid k m q v_vec,
      P s.1 s.2 + ∑ j : Fin k, (z j) ^ shiftedX m q s * H j s.2 = 0 := by
    intro s hs
    have hus :
        ((casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).vecMul u) ⟨s, hs⟩ = 0 :=
      congr_fun hu ⟨s, hs⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, casoratianMatrix,
      Matrix.of_apply] at hus
    have hA_eq :
        ∑ p : {p // p ∈ AIndex m q}, u (Sum.inl p) * pastenRowA m q p.1 s = P s.1 s.2 := by
      dsimp only [P]
      rw [← Finset.sum_attach (AIndex m q)]
      simp only [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pastenRowA_eq_intBinomBasis_on_casoratianGrid hm hq.two_le hv p.1 hs]
      simp [lamA, cShift, p.2]
    have hC_eq :
        ∑ jb : (j : Fin k) × {β // β ∈ Bset j},
            u (Sum.inr jb) * pastenRowC m q (z jb.1) (ϖ jb.1) (ρ_star jb.1) (ρ jb.1) jb.2.1 s =
          ∑ j : Fin k, (z j) ^ shiftedX m q s * H j s.2 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [H, G]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach (Bset j)]
      simp only [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [pastenRowC_eq_mul_f_on_casoratianGrid hm hq.two_le hv (z j) (ϖ j)
        (hρ_star j) (hρ j) β.1 hs]
      dsimp only [muC, lamC, f]
      simp only [β.2, ↓reduceDIte]
      ring
    rw [← hA_eq, ← hC_eq, hus]
  -- Extend the relation on gridV shifts to global zpow exponentials and apply iterTwistedDiff k z
  have hP_annih : ∀ p ∈ gridV m q v_vec,
      iterTwistedDiff k z (fun t => P t p.2) p.1 = 0 := by
    intro p hpV
    let Ψ : Fin k → ℤ → K := fun j t => (z j) ^ (t + cShift) * H j p.2
    let Φ_tot : ℤ → K := fun t => P t p.2 + ∑ j : Fin k, Ψ j t
    have hΦ_shifts : ∀ ℓ : ℕ, ℓ ≤ k → Φ_tot (p.1 + (ℓ : ℤ)) = 0 := by
      intro ℓ hℓ
      have hs_mem : (p.1 + (ℓ : ℤ), p.2) ∈ casoratianGrid k m q v_vec :=
        shift_mem_casoratianGrid hpV hℓ
      obtain ⟨_, _, hs_toNat, _⟩ := casoratianGrid_bounds hm hq.two_le hv hs_mem
      have hzpow_eq : ∀ j : Fin k,
          (z j) ^ (p.1 + (ℓ : ℤ) + cShift) =
            (z j) ^ shiftedX m q (p.1 + (ℓ : ℤ), p.2) := by
        intro j
        dsimp only [cShift]
        rw [← hs_toNat, zpow_natCast]
      dsimp only [Φ_tot, Ψ]
      simp_rw [hzpow_eq]
      exact hrelGrid (p.1 + (ℓ : ℤ), p.2) hs_mem
    have htot_zero : iterTwistedDiff k z Φ_tot p.1 = 0 :=
      iterTwistedDiff_eq_zero_of_shifts_eq_zero z hΦ_shifts
    have hsplit :
        iterTwistedDiff k z Φ_tot p.1 =
          iterTwistedDiff k z (fun t => P t p.2) p.1 +
            ∑ j : Fin k, iterTwistedDiff k z (Ψ j) p.1 := by
      dsimp only [Φ_tot]
      rw [congr_fun (iterTwistedDiff_add k z (fun t => P t p.2) (fun t => ∑ j : Fin k, Ψ j t)) p.1,
        iterTwistedDiff_finset_sum k z Finset.univ Ψ p.1]
    have hexp_zero : ∀ j : Fin k, iterTwistedDiff k z (Ψ j) p.1 = 0 := by
      intro j
      refine iterTwistedDiff_eigenfunction_eq_zero z j (fun t => ?_) p.1
      dsimp only [Ψ]
      have harg : t + 1 + cShift = (t + cShift) + 1 := by ring
      rw [harg, zpow_add_one₀ (hz_zero j)]
      ring
    rw [hsplit, Finset.sum_eq_zero (fun j _ => hexp_zero j), add_zero] at htot_zero
    exact htot_zero
  -- Deduce iterCoeffTwisted k z lamA = 0 via weighted_binomial_eval_eq_zero, hence lamA = 0
  have hiter_zero : ∀ p ∈ AIndex m q, iterCoeffTwisted k z lamA p = 0 := by
    refine weighted_binomial_eval_eq_zero hm hq hv hv_mod fun s hs => ?_
    rw [← iterTwistedDiff_intBinomBasis_sum hq.pos cShift k z hlamA_supp s.1 s.2]
    exact hP_annih s hs
  have hlamA_zero : ∀ p, lamA p = 0 :=
    iterCoeffTwisted_eq_zero_imp hq.pos hz_one hlamA_supp hiter_zero
  have hP_zero : ∀ x y, P x y = 0 := by
    intro x y
    dsimp only [P]
    exact Finset.sum_eq_zero fun p _ => by rw [hlamA_zero p, zero_mul]
  -- Vandermonde separation across the first k layers ℓ ∈ Fin k
  have hG_zero_V : ∀ (j : Fin k), ∀ p ∈ gridV m q v_vec, G j p.2 = 0 := by
    intro j p hpV
    let vec : Fin k → K := fun j' => (z j') ^ shiftedX m q p * H j' p.2
    have hvand : ∀ ℓ : Fin k, ∑ j' : Fin k, vec j' * (z j') ^ (ℓ : ℕ) = 0 := by
      intro ℓ
      have hℓ_le : (ℓ : ℕ) ≤ k := Nat.le_of_lt ℓ.isLt
      have hs_mem : (p.1 + ((ℓ : ℕ) : ℤ), p.2) ∈ casoratianGrid k m q v_vec :=
        shift_mem_casoratianGrid hpV hℓ_le
      have hrel := hrelGrid (p.1 + ((ℓ : ℕ) : ℤ), p.2) hs_mem
      rw [hP_zero, zero_add] at hrel
      rw [← hrel]
      refine Finset.sum_congr rfl fun j' _ => ?_
      dsimp only [vec]
      rw [shiftedX_add_nat_on_gridV hm hq.two_le hv hpV (ℓ : ℕ), pow_add]
      ring
    have hvec_zero : vec = 0 :=
      Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz_inj hvand
    have hj_zero : vec j = 0 := congr_fun hvec_zero j
    dsimp only [vec, H] at hj_zero
    have hznz : (z j) ^ shiftedX m q p ≠ 0 := pow_ne_zero _ (hz_zero j)
    have hfnz : (∏ i : Fin m, f j i ^ p.2 i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (div_ne_zero (mul_ne_zero (hρ j i) (hϖ j i)) (hρ_star j))
    have hprod_ne : (z j) ^ shiftedX m q p * (∏ i : Fin m, f j i ^ p.2 i) ≠ 0 :=
      mul_ne_zero hznz hfnz
    rw [← mul_assoc] at hj_zero
    exact (mul_eq_zero.mp hj_zero).resolve_left hprod_ne
  -- Apply weighted_binomial_eval_eq_zero on gridV to each center's G j
  have hlamC_zero : ∀ (j : Fin k), ∀ β ∈ Bset j, lamC j β = 0 := by
    intro j β hβ
    let coeffG : (ℕ × (Fin m → ℕ)) → K := fun p =>
      if p.1 = 0 then muC j p.2 else 0
    have hB_in_A : ∀ γ ∈ Bset j, ((0 : ℕ), γ) ∈ AIndex m q := by
      intro γ hγ
      have hlt := hB_sub j γ hγ
      exact (mem_AIndex_iff hq.pos).mpr (by omega)
    have hG_eval : ∀ s ∈ gridV m q v_vec,
        ∑ p ∈ AIndex m q, coeffG p * (intBinomBasis cShift p s.1 s.2 : K) = 0 := by
      intro s hsV
      have hrew :
          ∑ p ∈ AIndex m q, coeffG p * (intBinomBasis cShift p s.1 s.2 : K) = G j s.2 := by
        dsimp only [G]
        let imgB := (Bset j).image fun γ => ((0 : ℕ), γ)
        have hsub : imgB ⊆ AIndex m q := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨γ, hγ, rfl⟩
          exact hB_in_A γ hγ
        have htrim :
            ∑ p ∈ AIndex m q, coeffG p * (intBinomBasis cShift p s.1 s.2 : K) =
              ∑ p ∈ imgB, coeffG p * (intBinomBasis cShift p s.1 s.2 : K) := by
          symm
          refine Finset.sum_subset hsub fun p _ hnot => ?_
          by_cases hp_zero : p.1 = 0
          · have hnotB : p.2 ∉ Bset j := by
              intro hmemB
              exact hnot (Finset.mem_image.mpr ⟨p.2, hmemB, Prod.ext hp_zero.symm rfl⟩)
            simp [coeffG, muC, lamC, hnotB]
          · simp [coeffG, hp_zero]
        rw [htrim, Finset.sum_image (fun γ₁ _ γ₂ _ heq => (Prod.mk.inj heq).2)]
        refine Finset.sum_congr rfl fun γ _ => ?_
        dsimp only [coeffG, intBinomBasis]
        simp
      rw [hrew]
      exact hG_zero_V j s hsV
    have hcoeff_zero := weighted_binomial_eval_eq_zero hm hq hv hv_mod hG_eval
    have hval_zero := hcoeff_zero (0, β) (hB_in_A β hβ)
    dsimp only [coeffG, ↓reduceIte, muC] at hval_zero
    have hfac_ne : ρ_star j ^ paramK m q * (∏ i : Fin m, (ρ j i ^ β i)⁻¹) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hρ_star j))
        (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (pow_ne_zero _ (hρ j i)))
    exact (mul_eq_zero.mp hval_zero).resolve_right hfac_ne
  ext row
  rcases row with ⟨p, hp⟩ | ⟨j, ⟨β, hβ⟩⟩
  · have := hlamA_zero p
    simpa [lamA, hp] using this
  · have := hlamC_zero j β hβ
    simpa [lamC, hβ] using this

/-- **Unconditional Non-Singular Multi-Center Casoratian Minor Theorem (`Δ ≠ 0`)**:
Over any characteristic-zero field `K`, the `(N₀ + ∑ j, #(Bset j)) × #(casoratianGrid k m q v_vec)`
Casoratian interpolation matrix admits an injective column selection with nonzero square
determinant—using only **one** shared polynomial base block `AIndex m q`. -/
theorem exists_nonsingular_casoratian_multicenter_minor {K : Type*} [Field K] [CharZero K]
    {k m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i)
    {Bset : Fin k → Finset (Fin m → ℕ)}
    (hB_sub : ∀ (j : Fin k), ∀ β ∈ Bset j, ∑ i : Fin m, β i < paramD m q)
    {z : Fin k → K} (hz_inj : Function.Injective z)
    (hz_zero : ∀ j : Fin k, z j ≠ 0) (hz_one : ∀ j : Fin k, z j ≠ 1)
    {ϖ : Fin k → Fin m → K} (hϖ : ∀ (j : Fin k) (i : Fin m), ϖ j i ≠ 0)
    {ρ_star : Fin k → K} (hρ_star : ∀ j : Fin k, ρ_star j ≠ 0)
    {ρ : Fin k → Fin m → K} (hρ : ∀ (j : Fin k) (i : Fin m), ρ j i ≠ 0) :
    ∃ colSel : CasoratianRow m q Bset → CasoratianCol k m q v_vec,
      Function.Injective colSel ∧
      ((casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).submatrix id colSel).det ≠ 0 := by
  classical
  refine exists_submatrix_det_ne_zero_of_vecMul_injective
    (casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ) fun u hu =>
      casoratianMatrix_vecMul_eq_zero hm hq hv hv_mod hB_sub hz_inj hz_zero hz_one
        hϖ hρ_star hρ hu

/-! ## Section 4: Three-Cusp `S₃`-Orbit Realization and Place-Dependent Unipotent Row Reduction -/

/-- The three `S₃`-orbit chart centers `![ (1 - x)⁻¹, x⁻¹, x / (x - 1) ]` mapping the three
projective cusps `{0, 1, ∞}` of `ℙ¹(K) \ {0, 1, ∞}` to the common Taylor expansion point `1`. -/
noncomputable def sThreeOrbitCenters {K : Type*} [Field K] (x : K) : Fin 3 → K :=
  ![(1 - x)⁻¹, x⁻¹, x / (x - 1)]

/-- Exact proximity-to-`1` identities for the three `S₃`-orbit centers at `{0, 1, ∞}`:
- `z₀ - 1 = x / (1 - x)` (proximate to `1` whenever `|x| < 1`),
- `z₁ - 1 = (1 - x) / x` (proximate to `1` whenever `|1 - x| < 1`),
- `z₂ - 1 = (x - 1)⁻¹` (proximate to `1` whenever `|x| > 1`). -/
theorem sThreeOrbitCenters_sub_one {K : Type*} [Field K] {x : K}
    (hx_zero : x ≠ 0) (hx_one : x ≠ 1) :
    sThreeOrbitCenters x 0 - 1 = x / (1 - x) ∧
      sThreeOrbitCenters x 1 - 1 = (1 - x) / x ∧
      sThreeOrbitCenters x 2 - 1 = (x - 1)⁻¹ := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_one.symm
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx_one
  refine ⟨?_, ?_, ?_⟩
  · show (1 - x)⁻¹ - 1 = x / (1 - x)
    field_simp [h1x]
    ring
  · show x⁻¹ - 1 = (1 - x) / x
    field_simp [hx_zero]
  · show x / (x - 1) - 1 = (x - 1)⁻¹
    field_simp [hx1]
    ring

/-- **Validity and Pairwise Distinctness of the Three-Cusp `S₃`-Orbit Centers**:
For every `x ∈ K \ {0, 1, -1}` satisfying `2 * x ≠ 1` and `x ^ 2 - x + 1 ≠ 0` (the non-degenerate
`S₃`-orbits in `ℙ¹(K) \ {0, 1, ∞}`), the three centers `sThreeOrbitCenters x` lie in `K \ {0, 1}`
and are pairwise distinct, satisfying all hypotheses of
`exists_nonsingular_casoratian_multicenter_minor` at `k = 3`. -/
theorem sThreeOrbitCenters_valid_and_injective {K : Type*} [Field K] {x : K}
    (hx_zero : x ≠ 0) (hx_one : x ≠ 1) (hx_neg_one : x ≠ -1)
    (hx_half : 2 * x ≠ 1) (hx_sextic : x ^ 2 - x + 1 ≠ 0) :
    (∀ j : Fin 3, sThreeOrbitCenters x j ≠ 0) ∧
      (∀ j : Fin 3, sThreeOrbitCenters x j ≠ 1) ∧
      Function.Injective (sThreeOrbitCenters x) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_one.symm
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx_one
  obtain ⟨hsub_zero, hsub_one, hsub_inf⟩ := sThreeOrbitCenters_sub_one hx_zero hx_one
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · dsimp only [sThreeOrbitCenters, Fin.zero_eta, Matrix.cons_val_zero]
      exact inv_ne_zero h1x
    · dsimp only [sThreeOrbitCenters, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact inv_ne_zero hx_zero
    · dsimp only [sThreeOrbitCenters, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      exact div_ne_zero hx_zero hx1
  · intro j
    fin_cases j
    · intro h
      have h' : sThreeOrbitCenters x 0 = 1 := h
      have h0 : x / (1 - x) = 0 := by rw [← hsub_zero, h', sub_self]
      exact div_ne_zero hx_zero h1x h0
    · intro h
      have h' : sThreeOrbitCenters x 1 = 1 := h
      have h0 : (1 - x) / x = 0 := by rw [← hsub_one, h', sub_self]
      exact div_ne_zero h1x hx_zero h0
    · intro h
      have h' : sThreeOrbitCenters x 2 = 1 := h
      have h0 : (x - 1)⁻¹ = 0 := by rw [← hsub_inf, h', sub_self]
      exact inv_ne_zero hx1 h0
  · have h_zero_one : (1 - x)⁻¹ ≠ x⁻¹ := by
      intro hEq
      have hCross : x = 1 - x := inv_inj.mp hEq.symm
      apply hx_half
      linear_combination hCross
    have h_zero_two : (1 - x)⁻¹ ≠ x / (x - 1) := by
      intro hEq
      have hEq' : (1 : K) / (1 - x) = x / (x - 1) := by simpa [one_div] using hEq
      have hCross : 1 * (x - 1) = x * (1 - x) := (div_eq_div_iff h1x hx1).mp hEq'
      have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hCross
      have hxp1 : x + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hx1
      apply hx_neg_one
      linear_combination hxp1
    have h_one_two : x⁻¹ ≠ x / (x - 1) := by
      intro hEq
      have hEq' : (1 : K) / x = x / (x - 1) := by simpa [one_div] using hEq
      have hCross : 1 * (x - 1) = x * x := (div_eq_div_iff hx_zero hx1).mp hEq'
      apply hx_sextic
      linear_combination -hCross
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h_zero_one (by simpa [sThreeOrbitCenters] using hij))
    · exact False.elim (h_zero_two (by simpa [sThreeOrbitCenters] using hij))
    · exact False.elim (h_zero_one (by simpa [sThreeOrbitCenters] using hij.symm))
    · rfl
    · exact False.elim (h_one_two (by simpa [sThreeOrbitCenters] using hij))
    · exact False.elim (h_zero_two (by simpa [sThreeOrbitCenters] using hij.symm))
    · exact False.elim (h_one_two (by simpa [sThreeOrbitCenters] using hij.symm))
    · rfl

/-- Full binomial index box `[0, 2 K₀ + 4 + k] × {ν : |ν| ≤ K₀ ∧ β ≤ ν}` for expanding
`pastenRowC` around `z₀ = 1` on the `(k + 1)`-layer grid `casoratianGrid k m q v_vec`. -/
def casoratianFullBinomSet (k m q : ℕ) (β : Fin m → ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  Finset.range (2 * paramK m q + 5 + k) ×ˢ
    ((multiIndicesLe m (paramK m q)).filter fun ν => ∀ i : Fin m, β i ≤ ν i)

/-- High-weight tail `{p ∈ casoratianFullBinomSet k m q β : D ≤ q * p.1 + |p.2|}` remaining after
unipotent row reduction against the shared `AIndex m q` block. -/
def casoratianTailBinomSet (k m q : ℕ) (β : Fin m → ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  (casoratianFullBinomSet k m q β).filter fun p => paramD m q ≤ q * p.1 + ∑ i : Fin m, p.2 i

lemma mem_AIndex_and_le_iff_mem_casoratianFull_not_tail {k m q : ℕ} (hq : 1 ≤ q)
    (β : Fin m → ℕ) (p : ℕ × (Fin m → ℕ)) :
    (p ∈ AIndex m q ∧ ∀ i : Fin m, β i ≤ p.2 i) ↔
      (p ∈ casoratianFullBinomSet k m q β ∧ p ∉ casoratianTailBinomSet k m q β) := by
  have hD_le_K : paramD m q ≤ paramK m q := by
    dsimp only [paramD, paramK]
    nlinarith
  simp only [casoratianFullBinomSet, casoratianTailBinomSet, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, mem_multiIndicesLe, mem_AIndex_iff hq]
  constructor
  · rintro ⟨hwt, hle⟩
    have hp_mul : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq
    exact ⟨⟨by omega, by omega, hle⟩, fun h => by omega⟩
  · rintro ⟨hfull, hnot⟩
    have hlt : q * p.1 + ∑ i : Fin m, p.2 i < paramD m q := by
      by_contra hge
      exact hnot ⟨hfull, not_lt.mp hge⟩
    exact ⟨hlt, hfull.2.2⟩

lemma card_casoratianTailBinomSet_le (k m q : ℕ) (β : Fin m → ℕ) :
    (casoratianTailBinomSet k m q β).card ≤ 2 ^ (4 * paramK m q + 6 + k) := by
  set K0 := paramK m q
  have hsub : casoratianTailBinomSet k m q β ⊆
      Finset.range (2 * K0 + 5 + k) ×ˢ multiIndicesLe m K0 := by
    intro p hp
    simp only [casoratianTailBinomSet, casoratianFullBinomSet, Finset.mem_filter,
      Finset.mem_product] at hp ⊢
    exact ⟨hp.1.1, hp.1.2.1⟩
  have hrange_le : 2 * K0 + 5 + k ≤ 2 ^ (2 * K0 + 5 + k) := Nat.lt_two_pow_self.le
  by_cases hq0 : q = 0
  · have hK0 : K0 = 0 := by dsimp only [K0, paramK]; rw [hq0, mul_zero]
    have hcard_zero : (multiIndicesLe m K0).card = 1 := by
      rw [hK0]
      have heq : multiIndicesLe m 0 = {(0 : Fin m → ℕ)} := by
        ext y
        rw [mem_multiIndicesLe, Finset.mem_singleton]
        constructor
        · intro hsum
          ext i
          have hi : y i ≤ ∑ j : Fin m, y j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          exact Nat.eq_zero_of_le_zero (hi.trans hsum)
        · rintro rfl; simp
      rw [heq, Finset.card_singleton]
    calc
      (casoratianTailBinomSet k m q β).card
        ≤ (Finset.range (2 * K0 + 5 + k) ×ˢ multiIndicesLe m K0).card :=
          Finset.card_le_card hsub
      _ = (2 * K0 + 5 + k) * 1 := by rw [Finset.card_product, Finset.card_range, hcard_zero]
      _ ≤ 2 ^ (2 * K0 + 5 + k) := by rw [mul_one]; exact hrange_le
      _ ≤ 2 ^ (4 * K0 + 6 + k) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hm_le : m ≤ K0 := by dsimp only [K0, paramK]; nlinarith
    calc
      (casoratianTailBinomSet k m q β).card
        ≤ (Finset.range (2 * K0 + 5 + k) ×ˢ multiIndicesLe m K0).card :=
          Finset.card_le_card hsub
      _ = (2 * K0 + 5 + k) * (multiIndicesLe m K0).card := by
          rw [Finset.card_product, Finset.card_range]
      _ ≤ 2 ^ (2 * K0 + 5 + k) * 2 ^ (K0 + m + 1) :=
          Nat.mul_le_mul hrange_le card_multiIndicesLe_le
      _ = 2 ^ ((2 * K0 + 5 + k) + (K0 + m + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (4 * K0 + 6 + k) :=
          Nat.pow_le_pow_right (by decide) (by omega)

private lemma casoratian_one_coord_binom {R : Type*} [CommRing R] (f_val : R)
    {y_i β_i K0 : ℕ} (hy : y_i ≤ K0) (hβ : β_i ≤ y_i) :
    (Nat.choose y_i β_i : R) * f_val ^ (y_i - β_i) =
      ∑ k_idx ∈ (Finset.range (K0 + 1)).filter (fun k_idx => β_i ≤ k_idx),
        (Nat.choose y_i k_idx : R) * (Nat.choose k_idx β_i : R) *
          (f_val - 1) ^ (k_idx - β_i) := by
  have hf_add : f_val ^ (y_i - β_i) = ((f_val - 1) + 1) ^ (y_i - β_i) := by ring
  rw [hf_add, add_pow]
  simp only [one_pow, mul_one]
  rw [Finset.mul_sum]
  let S_y := (Finset.range (y_i + 1)).filter fun k_idx => β_i ≤ k_idx
  let S_K := (Finset.range (K0 + 1)).filter fun k_idx => β_i ≤ k_idx
  have hsub : S_y ⊆ S_K := fun k_idx hk => by
    simp only [S_y, S_K, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  have htrim :
      ∑ k_idx ∈ S_K, (Nat.choose y_i k_idx : R) * (Nat.choose k_idx β_i : R) *
          (f_val - 1) ^ (k_idx - β_i) =
        ∑ k_idx ∈ S_y, (Nat.choose y_i k_idx : R) * (Nat.choose k_idx β_i : R) *
          (f_val - 1) ^ (k_idx - β_i) := by
    symm
    refine Finset.sum_subset hsub fun k_idx hk hnot => ?_
    simp only [S_K, S_y, Finset.mem_filter, Finset.mem_range] at hk hnot
    have hgt : y_i < k_idx := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp
  rw [htrim]
  refine Finset.sum_bij'
    (fun d _ => β_i + d)
    (fun k_idx _ => k_idx - β_i)
    (fun d hd => by
      simp only [Finset.mem_range] at hd
      simp only [S_y, Finset.mem_filter, Finset.mem_range]; omega)
    (fun k_idx hk => by
      simp only [S_y, Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_range]; omega)
    (fun _ _ => by omega)
    (fun k_idx hk => by simp only [S_y, Finset.mem_filter] at hk; omega)
    (fun d _ => ?_)
  have hmul_nat : y_i.choose (β_i + d) * (β_i + d).choose β_i =
      y_i.choose β_i * (y_i - β_i).choose d := by
    have h := Nat.choose_mul (n := y_i) (k := β_i + d) (s := β_i) (by omega)
    simpa only [Nat.add_sub_cancel_left] using h
  have hmul_R : (Nat.choose y_i (β_i + d) : R) * (Nat.choose (β_i + d) β_i : R) =
      (Nat.choose y_i β_i : R) * (Nat.choose (y_i - β_i) d : R) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hmul_nat
  simp only [Nat.add_sub_cancel_left]
  rw [hmul_R]; ring

private lemma casoratian_prod_sum_piFinset {m : ℕ} {R : Type*} [CommSemiring R]
    (t : Fin m → Finset ℕ) (g : Fin m → ℕ → R) :
    (∏ i : Fin m, ∑ k_idx ∈ t i, g i k_idx) =
      ∑ ν ∈ Fintype.piFinset t, ∏ i : Fin m, g i (ν i) := by
  classical
  simp only [Fintype.piFinset, Finset.prod_sum]
  refine Finset.sum_bij'
    (fun f _ i => f i (Finset.mem_univ i))
    (fun ν _ i _ => ν i)
    (fun f hf => by
      simp only [Finset.mem_map, Finset.mem_pi] at hf ⊢
      exact ⟨f, fun i _ => hf i (Finset.mem_univ i), rfl⟩)
    (fun ν hν => by
      simp only [Finset.mem_map, Finset.mem_pi] at hν ⊢
      rcases hν with ⟨f, hf, rfl⟩
      exact fun i _ => hf i (Finset.mem_univ i))
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun f _ => by rw [Finset.prod_attach Finset.univ (fun i => g i (f i (Finset.mem_univ i)))])

/-- Exact binomial expansion of `pastenRowC` around `z₀ = 1` and `f₀ i = 1` across the
`(k + 1)`-layer evaluation grid `casoratianGrid k m q v_vec`. -/
theorem casoratianRowC_eq_binomial_sum {K : Type*} [Field K] {k m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (z₀ : K) (ϖ₀ : Fin m → K) {ρ_star₀ : K} (hρ_star₀ : ρ_star₀ ≠ 0)
    (ρ₀ : Fin m → K) (β : Fin m → ℕ)
    {s : ℤ × (Fin m → ℕ)} (hs : s ∈ casoratianGrid k m q v_vec) :
    pastenRowC m q z₀ ϖ₀ ρ_star₀ ρ₀ β s =
      ρ_star₀ ^ (paramK m q - ∑ i : Fin m, β i) * (∏ i : Fin m, ϖ₀ i ^ β i) *
        ∑ p ∈ casoratianFullBinomSet k m q β,
          pastenRowA m q p s *
            (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) *
            (z₀ - 1) ^ p.1 *
            (∏ i : Fin m, (ρ₀ i * ϖ₀ i / ρ_star₀ - 1) ^ (p.2 i - β i)) := by
  by_cases hle : ∀ i : Fin m, β i ≤ s.2 i
  · obtain ⟨hy_le, _, _, hn_le⟩ := casoratianGrid_bounds hm hq hv hs
    set K0 := paramK m q
    set ns := shiftedX m q s
    let f : Fin m → K := fun i => ρ₀ i * ϖ₀ i / ρ_star₀
    have hK_split :
        K0 - ∑ i : Fin m, β i = (K0 - ∑ i : Fin m, s.2 i) + ∑ i : Fin m, (s.2 i - β i) := by
      have hsum_sub : ∑ i : Fin m, (s.2 i - β i) + ∑ i : Fin m, β i = ∑ i : Fin m, s.2 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
      omega
    have hprefac :
        (∏ i : Fin m, ϖ₀ i ^ s.2 i) * ρ_star₀ ^ (K0 - ∑ i : Fin m, s.2 i) *
            (∏ i : Fin m, ρ₀ i ^ (s.2 i - β i)) =
          ρ_star₀ ^ (K0 - ∑ i : Fin m, β i) * (∏ i : Fin m, ϖ₀ i ^ β i) *
            (∏ i : Fin m, f i ^ (s.2 i - β i)) := by
      rw [hK_split, pow_add, ← Finset.prod_pow_eq_pow_sum]
      have hprod_f :
          (∏ i : Fin m, ρ_star₀ ^ (s.2 i - β i)) *
              ((∏ i : Fin m, ϖ₀ i ^ β i) * (∏ i : Fin m, f i ^ (s.2 i - β i))) =
            (∏ i : Fin m, ϖ₀ i ^ s.2 i) * (∏ i : Fin m, ρ₀ i ^ (s.2 i - β i)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [f]
        have hf_cancel : ρ_star₀ ^ (s.2 i - β i) * (ρ₀ i * ϖ₀ i / ρ_star₀) ^ (s.2 i - β i) =
            (ρ₀ i * ϖ₀ i) ^ (s.2 i - β i) := by
          rw [← mul_pow, mul_div_cancel₀ _ hρ_star₀]
        have hϖ_split : ϖ₀ i ^ β i * ϖ₀ i ^ (s.2 i - β i) = ϖ₀ i ^ s.2 i := by
          rw [← pow_add, Nat.add_sub_of_le (hle i)]
        calc
          ρ_star₀ ^ (s.2 i - β i) * (ϖ₀ i ^ β i * (ρ₀ i * ϖ₀ i / ρ_star₀) ^ (s.2 i - β i))
            = ϖ₀ i ^ β i * (ρ_star₀ ^ (s.2 i - β i) * (ρ₀ i * ϖ₀ i / ρ_star₀) ^ (s.2 i - β i)) := by
                ring
          _ = ϖ₀ i ^ β i * (ρ₀ i * ϖ₀ i) ^ (s.2 i - β i) := by rw [hf_cancel]
          _ = (ϖ₀ i ^ β i * ϖ₀ i ^ (s.2 i - β i)) * ρ₀ i ^ (s.2 i - β i) := by
                rw [mul_pow]; ring
          _ = ϖ₀ i ^ s.2 i * ρ₀ i ^ (s.2 i - β i) := by rw [hϖ_split]
      calc
        (∏ i, ϖ₀ i ^ s.2 i) * ρ_star₀ ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ₀ i ^ (s.2 i - β i))
          = ρ_star₀ ^ (K0 - ∑ i, s.2 i) * ((∏ i, ϖ₀ i ^ s.2 i) * (∏ i, ρ₀ i ^ (s.2 i - β i))) := by
              ring
        _ = ρ_star₀ ^ (K0 - ∑ i, s.2 i) *
              ((∏ i, ρ_star₀ ^ (s.2 i - β i)) *
                ((∏ i, ϖ₀ i ^ β i) * (∏ i, f i ^ (s.2 i - β i)))) := by rw [hprod_f]
        _ = ρ_star₀ ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ_star₀ ^ (s.2 i - β i)) *
              (∏ i, ϖ₀ i ^ β i) * (∏ i, f i ^ (s.2 i - β i)) := by ring
    have hz_exp :
        z₀ ^ ns =
          ∑ r ∈ Finset.range (2 * K0 + 5 + k),
            (Nat.choose ns r : K) * (z₀ - 1) ^ r := by
      have hz1 : z₀ ^ ns = ((z₀ - 1) + 1) ^ ns := by ring
      rw [hz1, add_pow]
      simp only [one_pow, mul_one]
      have hsub : Finset.range (ns + 1) ⊆ Finset.range (2 * K0 + 5 + k) :=
        Finset.range_mono (by omega)
      symm
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r _ => by ring
      · intro r _ hnot
        have hgt : ns < r := by simp only [Finset.mem_range, not_lt] at hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt]; simp
    let t_box : Fin m → Finset ℕ := fun i => (Finset.range (K0 + 1)).filter fun k_idx => β i ≤ k_idx
    have hy_exp :
        (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) * (∏ i : Fin m, f i ^ (s.2 i - β i)) =
          ∑ ν ∈ (multiIndicesLe m K0).filter (fun ν => ∀ i : Fin m, β i ≤ ν i),
            (∏ i : Fin m, (Nat.choose (s.2 i) (ν i) : K)) *
              (∏ i : Fin m, (Nat.choose (ν i) (β i) : K)) *
              (∏ i : Fin m, (f i - 1) ^ (ν i - β i)) := by
      rw [← Finset.prod_mul_distrib]
      have hcoord :
          (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K) * f i ^ (s.2 i - β i)) =
            ∏ i : Fin m, ∑ k_idx ∈ t_box i,
              (Nat.choose (s.2 i) k_idx : K) * (Nat.choose k_idx (β i) : K) *
                (f i - 1) ^ (k_idx - β i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hyi : s.2 i ≤ K0 :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hy_le
        exact casoratian_one_coord_binom (f i) hyi (hle i)
      rw [hcoord, casoratian_prod_sum_piFinset]
      let Nu_filt := (multiIndicesLe m K0).filter fun ν => ∀ i : Fin m, β i ≤ ν i
      have hsub_nu : Nu_filt ⊆ Fintype.piFinset t_box := fun ν hν => by
        simp only [Nu_filt, Finset.mem_filter, mem_multiIndicesLe] at hν
        simp only [Fintype.mem_piFinset, t_box, Finset.mem_filter, Finset.mem_range]
        intro i
        have hi : ν i ≤ K0 :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hν.1
        exact ⟨by omega, hν.2 i⟩
      have htrim_nu :
          ∑ ν ∈ Fintype.piFinset t_box,
              (∏ i : Fin m, (Nat.choose (s.2 i) (ν i) : K) *
                (Nat.choose (ν i) (β i) : K) * (f i - 1) ^ (ν i - β i)) =
            ∑ ν ∈ Nu_filt,
              (∏ i : Fin m, (Nat.choose (s.2 i) (ν i) : K) *
                (Nat.choose (ν i) (β i) : K) * (f i - 1) ^ (ν i - β i)) := by
        symm
        refine Finset.sum_subset hsub_nu fun ν hν hnot => ?_
        simp only [Fintype.mem_piFinset, t_box, Finset.mem_filter, Finset.mem_range] at hν
        have hnot_le : ¬ ∑ i : Fin m, ν i ≤ K0 := fun hsum =>
          hnot (Finset.mem_filter.mpr ⟨mem_multiIndicesLe.mpr hsum, fun i => (hν i).2⟩)
        have hex_gt : ∃ i : Fin m, s.2 i < ν i := by
          by_contra hall_le
          have hall_le' : ∀ i : Fin m, ν i ≤ s.2 i := fun i => by
            by_contra hgt; exact hall_le ⟨i, Nat.lt_of_not_le hgt⟩
          have : ∑ i : Fin m, ν i ≤ ∑ i : Fin m, s.2 i :=
            Finset.sum_le_sum fun i _ => hall_le' i
          omega
        obtain ⟨i_bad, hi_bad⟩ := hex_gt
        exact Finset.prod_eq_zero (Finset.mem_univ i_bad)
          (by simp [Nat.choose_eq_zero_of_lt hi_bad])
      rw [htrim_nu]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    dsimp only [pastenRowC, casoratianFullBinomSet]
    have hrear :
        z₀ ^ ns * (∏ i, ϖ₀ i ^ s.2 i) * (∏ i, (Nat.choose (s.2 i) (β i) : K)) *
            ρ_star₀ ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ₀ i ^ (s.2 i - β i)) =
          (ρ_star₀ ^ (K0 - ∑ i, β i) * (∏ i, ϖ₀ i ^ β i)) *
            (z₀ ^ ns * ((∏ i, (Nat.choose (s.2 i) (β i) : K)) *
              (∏ i, f i ^ (s.2 i - β i)))) := by
      calc
        z₀ ^ ns * (∏ i, ϖ₀ i ^ s.2 i) * (∏ i, (Nat.choose (s.2 i) (β i) : K)) *
            ρ_star₀ ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ₀ i ^ (s.2 i - β i))
          = ((∏ i, ϖ₀ i ^ s.2 i) * ρ_star₀ ^ (K0 - ∑ i, s.2 i) *
              (∏ i, ρ₀ i ^ (s.2 i - β i))) *
              (z₀ ^ ns * (∏ i, (Nat.choose (s.2 i) (β i) : K))) := by ring
        _ = (ρ_star₀ ^ (K0 - ∑ i, β i) * (∏ i, ϖ₀ i ^ β i) *
              (∏ i, f i ^ (s.2 i - β i))) *
              (z₀ ^ ns * (∏ i, (Nat.choose (s.2 i) (β i) : K))) := by rw [hprefac]
        _ = (ρ_star₀ ^ (K0 - ∑ i, β i) * (∏ i, ϖ₀ i ^ β i)) *
              (z₀ ^ ns * ((∏ i, (Nat.choose (s.2 i) (β i) : K)) *
                (∏ i, f i ^ (s.2 i - β i)))) := by ring
    change z₀ ^ ns * (∏ i, ϖ₀ i ^ s.2 i) * (∏ i, (Nat.choose (s.2 i) (β i) : K)) *
        ρ_star₀ ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ₀ i ^ (s.2 i - β i)) = _
    rw [hrear, hz_exp, hy_exp, Finset.sum_mul_sum, ← Finset.sum_product']
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [pastenRowA, f]
    change ((Nat.choose ns p.1 : K) * (z₀ - 1) ^ p.1) *
        ((∏ i, (Nat.choose (s.2 i) (p.2 i) : K)) * (∏ i, (Nat.choose (p.2 i) (β i) : K)) *
          (∏ i, (ρ₀ i * ϖ₀ i / ρ_star₀ - 1) ^ (p.2 i - β i))) =
      ((Nat.choose ns p.1 : K) * ∏ i, (Nat.choose (s.2 i) (p.2 i) : K)) *
        (∏ i, (Nat.choose (p.2 i) (β i) : K)) *
        (z₀ - 1) ^ p.1 *
        (∏ i, (ρ₀ i * ϖ₀ i / ρ_star₀ - 1) ^ (p.2 i - β i))
    ring
  · push Not at hle
    obtain ⟨i_bad, hi_bad⟩ := hle
    have hlhs : pastenRowC m q z₀ ϖ₀ ρ_star₀ ρ₀ β s = 0 := by
      dsimp only [pastenRowC]
      have hzero : (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i_bad) (by simp [Nat.choose_eq_zero_of_lt hi_bad])
      rw [hzero]; ring
    have hrhs :
        ∑ p ∈ casoratianFullBinomSet k m q β,
          pastenRowA m q p s *
            (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) *
            (z₀ - 1) ^ p.1 *
            (∏ i : Fin m, (ρ₀ i * ϖ₀ i / ρ_star₀ - 1) ^ (p.2 i - β i)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [casoratianFullBinomSet, Finset.mem_product, Finset.mem_filter] at hp
      have hgt : s.2 i_bad < p.2 i_bad := lt_of_lt_of_le hi_bad (hp.2.2 i_bad)
      have hA_zero : pastenRowA (K := K) m q p s = 0 := by
        dsimp only [pastenRowA]
        have hzero : (∏ i : Fin m, (Nat.choose (s.2 i) (p.2 i) : K)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i_bad) (by simp [Nat.choose_eq_zero_of_lt hgt])
        rw [hzero, mul_zero]
      rw [hA_zero]; simp
    rw [hlhs, hrhs, mul_zero]

/-- Place-dependent lower-triangular elimination block targeting **only** active center `j_act`
against the single shared `AIndex m q` base block, leaving all other center blocks untouched. -/
def casoratianCenterReductionBlock {K : Type*} [Field K] {k : ℕ} (m q : ℕ)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (z : Fin k → K) (ϖ : Fin k → Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K) (j_act : Fin k) :
    Matrix ((j : Fin k) × {β // β ∈ Bset j}) {p // p ∈ AIndex m q} K :=
  Matrix.of fun jb p =>
    if jb.1 = j_act ∧ ∀ i : Fin m, jb.2.1 i ≤ p.1.2 i then
      -(ρ_star jb.1 ^ (paramK m q - ∑ i : Fin m, jb.2.1 i) *
        (∏ i : Fin m, ϖ jb.1 i ^ jb.2.1 i) *
        (∏ i : Fin m, (Nat.choose (p.1.2 i) (jb.2.1 i) : K)) *
        (z jb.1 - 1) ^ p.1.1 *
        (∏ i : Fin m, (ρ jb.1 i * ϖ jb.1 i / ρ_star jb.1 - 1) ^ (p.1.2 i - jb.2.1 i)))
    else 0

/-- Place-dependent row-reduced Casoratian square submatrix at active center `j_act : Fin k`. -/
def reducedCasoratianCenterSubmatrix {K : Type*} [Field K] {k : ℕ} (m q : ℕ)
    (v_vec : Fin m → ℤ) (Bset : Fin k → Finset (Fin m → ℕ))
    (z : Fin k → K) (ϖ : Fin k → Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (colSel : CasoratianRow m q Bset → CasoratianCol k m q v_vec) (j_act : Fin k) :
    Matrix (CasoratianRow m q Bset) (CasoratianRow m q Bset) K :=
  Matrix.fromBlocks
    (1 : Matrix {p // p ∈ AIndex m q} {p // p ∈ AIndex m q} K)
    0
    (casoratianCenterReductionBlock m q Bset z ϖ ρ_star ρ j_act)
    (1 : Matrix ((j : Fin k) × {β // β ∈ Bset j}) ((j : Fin k) × {β // β ∈ Bset j}) K) *
  (casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).submatrix id colSel

lemma det_reducedCasoratianCenterSubmatrix_eq {K : Type*} [Field K] {k : ℕ} (m q : ℕ)
    (v_vec : Fin m → ℤ) (Bset : Fin k → Finset (Fin m → ℕ))
    (z : Fin k → K) (ϖ : Fin k → Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (colSel : CasoratianRow m q Bset → CasoratianCol k m q v_vec) (j_act : Fin k) :
    (reducedCasoratianCenterSubmatrix m q v_vec Bset z ϖ ρ_star ρ colSel j_act).det =
      ((casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).submatrix id colSel).det := by
  dsimp only [reducedCasoratianCenterSubmatrix]
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
    one_mul, one_mul]

lemma reducedCasoratianCenterSubmatrix_inl {K : Type*} [Field K] {k : ℕ} (m q : ℕ)
    (v_vec : Fin m → ℤ) (Bset : Fin k → Finset (Fin m → ℕ))
    (z : Fin k → K) (ϖ : Fin k → Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (colSel : CasoratianRow m q Bset → CasoratianCol k m q v_vec) (j_act : Fin k)
    (p : {p // p ∈ AIndex m q}) (c : CasoratianRow m q Bset) :
    reducedCasoratianCenterSubmatrix m q v_vec Bset z ϖ ρ_star ρ colSel j_act (Sum.inl p) c =
      pastenRowA m q p.1 (colSel c).1 := by
  dsimp only [reducedCasoratianCenterSubmatrix]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Matrix.one_apply, casoratianMatrix]

lemma reducedCasoratianCenterSubmatrix_inr_other {K : Type*} [Field K] {k : ℕ} (m q : ℕ)
    (v_vec : Fin m → ℤ) (Bset : Fin k → Finset (Fin m → ℕ))
    (z : Fin k → K) (ϖ : Fin k → Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (colSel : CasoratianRow m q Bset → CasoratianCol k m q v_vec) (j_act : Fin k)
    (jb : (j : Fin k) × {β // β ∈ Bset j}) (hne : jb.1 ≠ j_act) (c : CasoratianRow m q Bset) :
    reducedCasoratianCenterSubmatrix m q v_vec Bset z ϖ ρ_star ρ colSel j_act (Sum.inr jb) c =
      pastenRowC m q (z jb.1) (ϖ jb.1) (ρ_star jb.1) (ρ jb.1) jb.2.1 (colSel c).1 := by
  dsimp only [reducedCasoratianCenterSubmatrix]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hLeft :
      ∑ a : {p // p ∈ AIndex m q},
          Matrix.fromBlocks (1 : Matrix {p // p ∈ AIndex m q} {p // p ∈ AIndex m q} K) 0
            (casoratianCenterReductionBlock m q Bset z ϖ ρ_star ρ j_act)
            (1 : Matrix ((j : Fin k) × {β // β ∈ Bset j}) ((j : Fin k) × {β // β ∈ Bset j}) K)
            (Sum.inr jb) (Sum.inl a) *
          ((casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).submatrix id colSel (Sum.inl a) c) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [casoratianCenterReductionBlock, hne]
  rw [hLeft, zero_add]
  simp [Matrix.one_apply, casoratianMatrix]

lemma reducedCasoratianCenterSubmatrix_inr_active {K : Type*} [Field K] {k m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (Bset : Fin k → Finset (Fin m → ℕ))
    (z : Fin k → K) (ϖ : Fin k → Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (colSel : CasoratianRow m q Bset → CasoratianCol k m q v_vec) (j_act : Fin k)
    (hρ_act : ρ_star j_act ≠ 0)
    (β : {β // β ∈ Bset j_act}) (c : CasoratianRow m q Bset) :
    reducedCasoratianCenterSubmatrix m q v_vec Bset z ϖ ρ_star ρ colSel j_act
        (Sum.inr ⟨j_act, β⟩) c =
      ρ_star j_act ^ (paramK m q - ∑ i : Fin m, β.1 i) *
        (∏ i : Fin m, ϖ j_act i ^ β.1 i) *
        ∑ p ∈ casoratianTailBinomSet k m q β.1,
          pastenRowA m q p (colSel c).1 *
            (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
            (z j_act - 1) ^ p.1 *
            (∏ i : Fin m,
              (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i)) := by
  dsimp only [reducedCasoratianCenterSubmatrix]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  set s := (colSel c).1
  have hs : s ∈ casoratianGrid k m q v_vec := (colSel c).2
  have hRight :
      ∑ x : (j : Fin k) × {γ // γ ∈ Bset j},
          Matrix.fromBlocks (1 : Matrix {p // p ∈ AIndex m q} {p // p ∈ AIndex m q} K) 0
            (casoratianCenterReductionBlock m q Bset z ϖ ρ_star ρ j_act)
            (1 : Matrix ((j : Fin k) × {γ // γ ∈ Bset j}) ((j : Fin k) × {γ // γ ∈ Bset j}) K)
            (Sum.inr ⟨j_act, β⟩) (Sum.inr x) *
          ((casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).submatrix id colSel (Sum.inr x) c) =
        pastenRowC m q (z j_act) (ϖ j_act) (ρ_star j_act) (ρ j_act) β.1 s := by
    simp [Matrix.one_apply, casoratianMatrix, s]
  let term : (ℕ × (Fin m → ℕ)) → K := fun p =>
    pastenRowA m q p s *
      (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
      (z j_act - 1) ^ p.1 *
      (∏ i : Fin m, (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))
  let pre : K :=
    ρ_star j_act ^ (paramK m q - ∑ i : Fin m, β.1 i) * (∏ i : Fin m, ϖ j_act i ^ β.1 i)
  let Low := (AIndex m q).filter fun p => ∀ i : Fin m, β.1 i ≤ p.2 i
  have hLeft :
      ∑ a : {p // p ∈ AIndex m q},
          Matrix.fromBlocks (1 : Matrix {p // p ∈ AIndex m q} {p // p ∈ AIndex m q} K) 0
            (casoratianCenterReductionBlock m q Bset z ϖ ρ_star ρ j_act)
            (1 : Matrix ((j : Fin k) × {γ // γ ∈ Bset j}) ((j : Fin k) × {γ // γ ∈ Bset j}) K)
            (Sum.inr ⟨j_act, β⟩) (Sum.inl a) *
          ((casoratianMatrix m q v_vec Bset z ϖ ρ_star ρ).submatrix id colSel (Sum.inl a) c) =
        -(pre * ∑ p ∈ Low, term p) := by
    simp only [Matrix.fromBlocks_apply₂₁, casoratianCenterReductionBlock, Matrix.of_apply,
      true_and, Matrix.submatrix_apply, id_eq, casoratianMatrix]
    rw [Finset.univ_eq_attach]
    have hfilter_eq :
        ∑ a ∈ (AIndex m q).attach,
            (if ∀ i : Fin m, β.1 i ≤ a.1.2 i then
              -(pre * ((∏ i : Fin m, (Nat.choose (a.1.2 i) (β.1 i) : K)) *
                (z j_act - 1) ^ a.1.1 *
                (∏ i : Fin m,
                  (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (a.1.2 i - β.1 i))))
            else 0) * pastenRowA m q a.1 s =
          -(pre * ∑ p ∈ Low, term p) := by
      rw [Finset.sum_attach (AIndex m q) (fun p =>
        (if ∀ i : Fin m, β.1 i ≤ p.2 i then
          -(pre * ((∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
            (z j_act - 1) ^ p.1 *
            (∏ i : Fin m,
              (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))))
        else 0) * pastenRowA m q p s)]
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      dsimp only [Low, term]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [← hfilter_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hcond : ∀ i : Fin m, β.1 i ≤ a.1.2 i
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      dsimp only [pre, s]
      ring
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  rw [hLeft, hRight,
    casoratianRowC_eq_binomial_sum hm hq hv (z j_act) (ϖ j_act) hρ_act (ρ j_act) β.1 hs]
  change -(pre * ∑ p ∈ Low, term p) + pre * ∑ p ∈ casoratianFullBinomSet k m q β.1, term p =
    pre * ∑ p ∈ casoratianTailBinomSet k m q β.1, term p
  have hpart : Low = casoratianFullBinomSet k m q β.1 \ casoratianTailBinomSet k m q β.1 := by
    ext p
    dsimp only [Low]
    rw [Finset.mem_filter, Finset.mem_sdiff,
      mem_AIndex_and_le_iff_mem_casoratianFull_not_tail (by omega : 1 ≤ q) β.1 p]
  have hsub_tail : casoratianTailBinomSet k m q β.1 ⊆ casoratianFullBinomSet k m q β.1 :=
    Finset.filter_subset _ _
  have hsum_split :
      ∑ p ∈ casoratianFullBinomSet k m q β.1, term p =
        (∑ p ∈ casoratianFullBinomSet k m q β.1 \ casoratianTailBinomSet k m q β.1, term p) +
          ∑ p ∈ casoratianTailBinomSet k m q β.1, term p :=
    (Finset.sum_sdiff hsub_tail).symm
  rw [hpart, hsum_split]
  ring

/-! ## Section 5: Place-Dependent Adelic Multi-Center Contraction & Shared-Base Amortization -/

/-- Unshifted evaluation tuple `ψ_j(x, y) = z_j^x * ∏_i ϖ_{j, i}^{y_i}` on
`casoratianGrid k m q v_vec`. -/
noncomputable def casoratianPsi {K : Type*} [Field K] (k m q : ℕ) (v_vec : Fin m → ℤ)
    (z₀ : K) (ϖ₀ : Fin m → K) : CasoratianCol k m q v_vec → K :=
  fun s => z₀ ^ s.1.1 * ∏ i : Fin m, ϖ₀ i ^ s.1.2 i

/-- Shifted evaluation tuple `ψ̃_j(x, y) = z_j^{n(x)} * ∏_i ϖ_{j, i}^{y_i}` on
`casoratianGrid k m q v_vec`. -/
def casoratianPsiTilde {K : Type*} [Field K] (k m q : ℕ) (v_vec : Fin m → ℤ)
    (z₀ : K) (ϖ₀ : Fin m → K) : CasoratianCol k m q v_vec → K :=
  fun s => z₀ ^ shiftedX m q s.1 * ∏ i : Fin m, ϖ₀ i ^ s.1.2 i

lemma casoratianPsiTilde_eq_smul {K : Type*} [Field K] {k m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z₀ : K} (hz₀ : z₀ ≠ 0) (ϖ₀ : Fin m → K) :
    casoratianPsiTilde k m q v_vec z₀ ϖ₀ =
      (z₀ ^ shiftC m q) • casoratianPsi k m q v_vec z₀ ϖ₀ := by
  ext s
  dsimp only [casoratianPsiTilde, casoratianPsi, Pi.smul_apply, smul_eq_mul]
  have htoNat := (casoratianGrid_bounds hm hq hv s.2).2.2.1
  have hz_pow : z₀ ^ shiftedX m q s.1 = z₀ ^ shiftC m q * z₀ ^ s.1.1 := by
    rw [← zpow_natCast z₀ (shiftedX m q s.1), htoNat, zpow_add₀ hz₀, zpow_natCast, mul_comm]
  rw [hz_pow, mul_assoc]

lemma casoratianPsiTilde_ne_zero {K : Type*} [Field K] {k m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z₀ : K} (hz₀ : z₀ ≠ 0) (ϖ₀ : Fin m → K) :
    casoratianPsiTilde k m q v_vec z₀ ϖ₀ ≠ 0 := by
  let s_zero : CasoratianCol k m q v_vec := ⟨(0, 0), zero_mem_casoratianGrid hm hq hv⟩
  rw [casoratianPsiTilde_eq_smul hm hq hv hz₀ ϖ₀]
  intro h0
  have hs0 : ((z₀ ^ shiftC m q) • casoratianPsi k m q v_vec z₀ ϖ₀) s_zero = 0 :=
    congr_fun h0 s_zero
  dsimp only [Pi.smul_apply, smul_eq_mul, casoratianPsi, s_zero] at hs0
  simp only [zpow_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hs0
  exact pow_ne_zero (shiftC m q) hz₀ hs0

lemma mulHeight_casoratianPsiTilde_eq {K : Type*} [Field K] [NumberField K] {k m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z₀ : K} (hz₀ : z₀ ≠ 0) (ϖ₀ : Fin m → K) :
    Height.mulHeight (casoratianPsiTilde k m q v_vec z₀ ϖ₀) =
      Height.mulHeight (casoratianPsi k m q v_vec z₀ ϖ₀) := by
  rw [casoratianPsiTilde_eq_smul hm hq hv hz₀ ϖ₀]
  exact Height.mulHeight_smul_eq_mulHeight _ (pow_ne_zero _ hz₀)

lemma logHeight_casoratianPsiTilde_eq {K : Type*} [Field K] [NumberField K] {k m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z₀ : K} (hz₀ : z₀ ≠ 0) (ϖ₀ : Fin m → K) :
    Height.logHeight (casoratianPsiTilde k m q v_vec z₀ ϖ₀) =
      Height.logHeight (casoratianPsi k m q v_vec z₀ ϖ₀) := by
  rw [casoratianPsiTilde_eq_smul hm hq hv hz₀ ϖ₀]
  exact Height.logHeight_smul_eq_logHeight _ (pow_ne_zero _ hz₀)

lemma abv_pastenRowA_le_two_pow_casoratian {K : Type*} [CommRing K] [Nontrivial K]
    (w : AbsoluteValue K ℝ) {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (p : ℕ × (Fin m → ℕ)) {s : ℤ × (Fin m → ℕ)} (hs : s ∈ casoratianGrid k m q v_vec) :
    w (pastenRowA m q p s) ≤ (2 : ℝ) ^ (2 * paramK m q + 4 + k) := by
  have hn_le : shiftedX m q s + ∑ i : Fin m, s.2 i ≤ 2 * paramK m q + 4 + k :=
    (casoratianGrid_bounds hm hq hv hs).2.2.2
  let N_nat : ℕ := (shiftedX m q s).choose p.1 * ∏ i : Fin m, (s.2 i).choose (p.2 i)
  have hcast : pastenRowA (K := K) m q p s = (N_nat : K) := by
    dsimp only [pastenRowA, N_nat]; push_cast; rfl
  have hnat_le : N_nat ≤ 2 ^ (2 * paramK m q + 4 + k) := by
    have h1 : (shiftedX m q s).choose p.1 ≤ 2 ^ shiftedX m q s := nat_choose_le_two_pow _ _
    have h2 : (∏ i : Fin m, (s.2 i).choose (p.2 i)) ≤ 2 ^ (∑ i : Fin m, s.2 i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun i _ => nat_choose_le_two_pow _ _
    calc
      N_nat ≤ 2 ^ shiftedX m q s * 2 ^ (∑ i : Fin m, s.2 i) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (shiftedX m q s + ∑ i : Fin m, s.2 i) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * paramK m q + 4 + k) := Nat.pow_le_pow_right (by decide) hn_le
  rw [hcast]
  exact (abv_natCast_le w N_nat).trans (by exact_mod_cast hnat_le)

lemma iSup_abv_casoratianPsiTilde_pos {K : Type*} [Field K]
    (φ : AbsoluteValue K ℝ) {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z₀ : K} (hz₀ : z₀ ≠ 0) (ϖ₀ : Fin m → K) :
    0 < ⨆ s : CasoratianCol k m q v_vec, φ (casoratianPsiTilde k m q v_vec z₀ ϖ₀ s) := by
  let s_zero : CasoratianCol k m q v_vec := ⟨(0, 0), zero_mem_casoratianGrid hm hq hv⟩
  have : Nonempty (CasoratianCol k m q v_vec) := ⟨s_zero⟩
  have hs_pos : 0 < φ (casoratianPsiTilde k m q v_vec z₀ ϖ₀ s_zero) := by
    refine φ.pos ?_
    dsimp only [casoratianPsiTilde, s_zero]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    exact pow_ne_zero _ hz₀
  exact hs_pos.trans_le (Finite.le_ciSup_of_le s_zero le_rfl)

lemma finitePlace_iSup_casoratianPsiTilde_eq_one {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z₀ : K} (hv_z : v z₀ = 1) {ϖ₀ : Fin m → K} (hv_ϖ : ∀ i : Fin m, v (ϖ₀ i) = 1) :
    (⨆ s : CasoratianCol k m q v_vec, v (casoratianPsiTilde k m q v_vec z₀ ϖ₀ s)) = 1 := by
  let s_zero : CasoratianCol k m q v_vec := ⟨(0, 0), zero_mem_casoratianGrid hm hq hv⟩
  have : Nonempty (CasoratianCol k m q v_vec) := ⟨s_zero⟩
  have hconst : ∀ s : CasoratianCol k m q v_vec,
      v (casoratianPsiTilde k m q v_vec z₀ ϖ₀ s) = 1 := by
    intro s
    dsimp only [casoratianPsiTilde]
    rw [map_mul, map_pow, hv_z, one_pow, one_mul, map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [map_pow, hv_ϖ i, one_pow]
  simp_rw [hconst, ciSup_const]

/-- Inactive non-archimedean determinant bound for the canonical `CIndex`-block Casoratian minor. -/
lemma casoratian_finitePlace_det_le_outside {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z : Fin k → K} (hz_zero : ∀ j : Fin k, z j ≠ 0) (ϖ : Fin k → Fin m → K)
    {ρ_star : Fin k → K} (hv_ρs : ∀ j : Fin k, v (ρ_star j) ≤ 1)
    {ρ : Fin k → Fin m → K} (hv_ρ : ∀ (j : Fin k) (i : Fin m), v (ρ j i) ≤ 1)
    (colSel : CasoratianRow m q (fun _ : Fin k => CIndex m q) → CasoratianCol k m q v_vec) :
    v (((casoratianMatrix m q v_vec (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ).submatrix
        id colSel).det) ≤
      ∏ j : Fin k,
        (⨆ s : CasoratianCol k m q v_vec,
          v (casoratianPsiTilde k m q v_vec (z j) (ϖ j) s)) ^ (CIndex m q).card := by
  have hv_na : IsNonarchimedean v.val := fun x y => NumberField.FinitePlace.add_le v x y
  have hv_nat : ∀ n : ℕ, v (n : K) ≤ 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => push_cast; exact (hv_na _ _).trans (max_le ih (by simp))
  let Ψ_v : Fin k → ℝ := fun j =>
    ⨆ s : CasoratianCol k m q v_vec, v (casoratianPsiTilde k m q v_vec (z j) (ϖ j) s)
  have hΨ_nn : ∀ j : Fin k, 0 ≤ Ψ_v j :=
    fun j => (iSup_abv_casoratianPsiTilde_pos v.val hm hq hv (hz_zero j) (ϖ j)).le
  let B_row : CasoratianRow m q (fun _ : Fin k => CIndex m q) → ℝ := fun r =>
    match r with
    | Sum.inl _ => 1
    | Sum.inr jb => Ψ_v jb.1
  have hProd :
      (∏ r : CasoratianRow m q (fun _ : Fin k => CIndex m q), B_row r) =
        ∏ j : Fin k, (Ψ_v j) ^ (CIndex m q).card := by
    rw [Fintype.prod_sum_type]
    dsimp only [B_row]
    rw [Finset.prod_const_one, one_mul, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => by simp
  rw [← hProd]
  refine abv_det_le_prod_of_isNonarchimedean hv_na _
    (fun r => by cases r with | inl _ => norm_num | inr jb => exact hΨ_nn jb.1)
    fun r c => ?_
  cases r with
  | inl p =>
    dsimp only [B_row, Matrix.submatrix_apply, id_eq, casoratianMatrix, Matrix.of_apply,
      pastenRowA]
    have hcast :
        (Nat.choose (shiftedX m q (colSel c).1) p.1.1 : K) *
            (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.1.2 i) : K)) =
          (((Nat.choose (shiftedX m q (colSel c).1) p.1.1 *
            ∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (p.1.2 i) : ℕ)) : K) := by
      push_cast; rfl
    change v _ ≤ 1
    rw [hcast]
    exact hv_nat _
  | inr jb =>
    dsimp only [B_row, Matrix.submatrix_apply, id_eq, casoratianMatrix, Matrix.of_apply,
      pastenRowC]
    have h1 : v (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c)) ≤ Ψ_v jb.1 :=
      Finite.le_ciSup_of_le (colSel c) le_rfl
    have h2 : v (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) ≤ 1 := by
      have hcast :
          (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) =
            (((∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : ℕ)) : K) := by
        push_cast; rfl
      rw [hcast]; exact hv_nat _
    have h3 : v (ρ_star jb.1 ^ (paramK m q - ∑ i, (colSel c).1.2 i)) ≤ 1 := by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hv_ρs jb.1)
    have h4 : v (∏ i : Fin m, ρ jb.1 i ^ ((colSel c).1.2 i - jb.2.1 i)) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one₀ (fun i _ => apply_nonneg v _) fun i _ => by
        rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hv_ρ jb.1 i)
    change v (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c) *
      (∏ i, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) *
      ρ_star jb.1 ^ (paramK m q - ∑ i, (colSel c).1.2 i) *
      (∏ i, ρ jb.1 i ^ ((colSel c).1.2 i - jb.2.1 i))) ≤ Ψ_v jb.1
    rw [map_mul, map_mul, map_mul]
    calc
      v (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c)) *
          v (∏ i, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) *
          v (ρ_star jb.1 ^ (paramK m q - ∑ i, (colSel c).1.2 i)) *
          v (∏ i, ρ jb.1 i ^ ((colSel c).1.2 i - jb.2.1 i))
        ≤ Ψ_v jb.1 * 1 * 1 * 1 := by
          have hnn := hΨ_nn jb.1
          gcongr
      _ = Ψ_v jb.1 := by ring

/-- Active non-archimedean determinant contraction at `v ∈ T j_act` via place-dependent row
reduction `reducedCasoratianCenterSubmatrix` on block `j_act` alone, with zero coprimality
hypothesis on `ρ_star j_act` and zero unit restriction on inactive centers `j ≠ j_act`. -/
lemma casoratian_finitePlace_det_le_active_center {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z : Fin k → K} (hz_zero : ∀ j : Fin k, z j ≠ 0) (ϖ : Fin k → Fin m → K)
    {ρ_star : Fin k → K} (hv_ρs : ∀ j : Fin k, v (ρ_star j) ≤ 1)
    {ρ : Fin k → Fin m → K} (hv_ρ : ∀ (j : Fin k) (i : Fin m), v (ρ j i) ≤ 1)
    (j_act : Fin k)
    (hv_z_act : v (z j_act) = 1)
    (hv_ϖ_act : ∀ i : Fin m, v (ϖ j_act i) = 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hv_z1 : v (z j_act - 1) ≤ δ ^ q)
    (hv_f1 : ∀ i : Fin m, v (ρ j_act i * ϖ j_act i - ρ_star j_act) ≤ δ)
    (colSel : CasoratianRow m q (fun _ : Fin k => CIndex m q) → CasoratianCol k m q v_vec) :
    v (((casoratianMatrix m q v_vec (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ).submatrix
        id colSel).det) ≤
      δ ^ (∑ β ∈ CIndex m q, (paramD m q - ∑ i : Fin m, β i)) *
        ∏ j : Fin k,
          (⨆ s : CasoratianCol k m q v_vec,
            v (casoratianPsiTilde k m q v_vec (z j) (ϖ j) s)) ^ (CIndex m q).card := by
  have hv_na : IsNonarchimedean v.val := fun x y => NumberField.FinitePlace.add_le v x y
  have hv_nat : ∀ n : ℕ, v (n : K) ≤ 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => push_cast; exact (hv_na _ _).trans (max_le ih (by simp))
  let Ψ_v : Fin k → ℝ := fun j =>
    ⨆ s : CasoratianCol k m q v_vec, v (casoratianPsiTilde k m q v_vec (z j) (ϖ j) s)
  have hΨ_nn : ∀ j : Fin k, 0 ≤ Ψ_v j :=
    fun j => (iSup_abv_casoratianPsiTilde_pos v.val hm hq hv (hz_zero j) (ϖ j)).le
  have hΨ_act : Ψ_v j_act = 1 :=
    finitePlace_iSup_casoratianPsiTilde_eq_one v hm hq hv hv_z_act hv_ϖ_act
  let B_row : CasoratianRow m q (fun _ : Fin k => CIndex m q) → ℝ := fun r =>
    match r with
    | Sum.inl _ => 1
    | Sum.inr jb =>
        if jb.1 = j_act then
          δ ^ (paramD m q - ∑ i : Fin m, jb.2.1 i) * Ψ_v jb.1
        else Ψ_v jb.1
  have hB_nn : ∀ r : CasoratianRow m q (fun _ : Fin k => CIndex m q), 0 ≤ B_row r := by
    intro r
    cases r with
    | inl _ => norm_num
    | inr jb =>
      dsimp only [B_row]
      split_ifs
      · exact mul_nonneg (pow_nonneg hδ_pos.le _) (hΨ_nn jb.1)
      · exact hΨ_nn jb.1
  have hB_prod :
      (∏ r : CasoratianRow m q (fun _ : Fin k => CIndex m q), B_row r) =
        δ ^ (∑ β ∈ CIndex m q, (paramD m q - ∑ i : Fin m, β i)) *
          ∏ j : Fin k, (Ψ_v j) ^ (CIndex m q).card := by
    rw [Fintype.prod_sum_type]
    dsimp only [B_row]
    rw [Finset.prod_const_one, one_mul, Fintype.prod_sigma]
    have hsplit :
        (∏ j : Fin k, ∏ β : {β // β ∈ CIndex m q},
          if j = j_act then δ ^ (paramD m q - ∑ i : Fin m, β.1 i) * Ψ_v j else Ψ_v j) =
        (∏ j : Fin k,
          (if j = j_act then δ ^ (∑ β ∈ CIndex m q, (paramD m q - ∑ i : Fin m, β i)) else 1) *
            (Ψ_v j) ^ (CIndex m q).card) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = j_act
      · simp only [hj, ↓reduceIte, Finset.prod_mul_distrib]
        congr 1
        · change (∏ x ∈ (CIndex m q).attach, δ ^ (paramD m q - ∑ i : Fin m, x.1 i)) = _
          rw [Finset.prod_attach (CIndex m q) (fun β => δ ^ (paramD m q - ∑ i : Fin m, β i)),
            Finset.prod_pow_eq_pow_sum]
        · simp
      · simp [hj]
    rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    simp
  by_cases hcase : δ ≤ v (ρ_star j_act)
  · have hv_ρs_pos : 0 < v (ρ_star j_act) := hδ_pos.trans_le hcase
    have hρ_act_ne : ρ_star j_act ≠ 0 := v.pos_iff.mp hv_ρs_pos
    rw [← det_reducedCasoratianCenterSubmatrix_eq m q v_vec
      (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ colSel j_act, ← hB_prod]
    refine abv_det_le_prod_of_isNonarchimedean hv_na _ hB_nn fun r c => ?_
    cases r with
    | inl p =>
      rw [reducedCasoratianCenterSubmatrix_inl]
      dsimp only [B_row, pastenRowA]
      have hcast :
          (Nat.choose (shiftedX m q (colSel c).1) p.1.1 : K) *
              (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.1.2 i) : K)) =
            (((Nat.choose (shiftedX m q (colSel c).1) p.1.1 *
              ∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (p.1.2 i) : ℕ)) : K) := by
        push_cast; rfl
      change v _ ≤ 1
      rw [hcast]; exact hv_nat _
    | inr jb =>
      by_cases hj : jb.1 = j_act
      · rcases jb with ⟨j, β⟩
        dsimp only at hj
        subst j
        rw [reducedCasoratianCenterSubmatrix_inr_active hm hq hv
          (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ colSel j_act hρ_act_ne β c]
        dsimp only [B_row]
        simp only [↓reduceIte, hΨ_act, mul_one]
        change v _ ≤ δ ^ (paramD m q - ∑ i : Fin m, β.1 i)
        set θ : ℝ := δ / v (ρ_star j_act)
        have hθ_nn : 0 ≤ θ := div_nonneg hδ_pos.le hv_ρs_pos.le
        have hθ_le1 : θ ≤ 1 := (div_le_one hv_ρs_pos).mpr hcase
        have hz_θ : v (z j_act - 1) ≤ θ ^ q := by
          have hpow_le : v (ρ_star j_act) ^ q ≤ 1 := pow_le_one₀ hv_ρs_pos.le (hv_ρs j_act)
          have hdiv : δ ^ q ≤ θ ^ q := by
            dsimp only [θ]
            rw [div_pow, le_div_iff₀ (pow_pos hv_ρs_pos q)]
            exact mul_le_of_le_one_right (pow_nonneg hδ_pos.le q) hpow_le
          exact hv_z1.trans hdiv
        have hf_θ : ∀ i : Fin m, v (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ≤ θ := by
          intro i
          have hrew : ρ j_act i * ϖ j_act i / ρ_star j_act - 1 =
              (ρ j_act i * ϖ j_act i - ρ_star j_act) / ρ_star j_act := by
            rw [sub_div, div_self hρ_act_ne]
          rw [hrew, map_div₀]
          exact div_le_div_of_nonneg_right (hv_f1 i) hv_ρs_pos.le
        have hβ_le_D : ∑ i : Fin m, β.1 i ≤ paramD m q := by
          have := mem_CIndex_iff.mp β.2
          omega
        have htail_le :
            v (∑ p ∈ casoratianTailBinomSet k m q β.1,
                pastenRowA m q p (colSel c).1 *
                  (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
                  (z j_act - 1) ^ p.1 *
                  (∏ i : Fin m,
                    (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))) ≤
              θ ^ (paramD m q - ∑ i : Fin m, β.1 i) := by
          have h_ultra : ∀ (S : Finset (ℕ × (Fin m → ℕ))),
              (∀ p ∈ S,
                v (pastenRowA m q p (colSel c).1 *
                  (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
                  (z j_act - 1) ^ p.1 *
                  (∏ i : Fin m,
                    (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))) ≤
                θ ^ (paramD m q - ∑ i : Fin m, β.1 i)) →
              v (∑ p ∈ S,
                pastenRowA m q p (colSel c).1 *
                  (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
                  (z j_act - 1) ^ p.1 *
                  (∏ i : Fin m,
                    (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))) ≤
                θ ^ (paramD m q - ∑ i : Fin m, β.1 i) := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simpa using pow_nonneg hθ_nn _
            | @insert p S hnot ihS =>
              intro hS
              rw [Finset.sum_insert hnot]
              exact (hv_na _ _).trans
                (max_le (hS p (Finset.mem_insert_self p S))
                  (ihS fun p' hp' => hS p' (Finset.mem_insert_of_mem hp')))
          refine h_ultra (casoratianTailBinomSet k m q β.1) fun p hp => ?_
          simp only [casoratianTailBinomSet, casoratianFullBinomSet, Finset.mem_filter,
            Finset.mem_product] at hp
          have hA1 : v (pastenRowA m q p (colSel c).1) ≤ 1 := by
            dsimp only [pastenRowA]
            have hcast :
                (Nat.choose (shiftedX m q (colSel c).1) p.1 : K) *
                    (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.2 i) : K)) =
                  (((Nat.choose (shiftedX m q (colSel c).1) p.1 *
                    ∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (p.2 i) : ℕ)) : K) := by
              push_cast; rfl
            rw [hcast]; exact hv_nat _
          have hC1 : v (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) ≤ 1 := by
            have hcast :
                (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) =
                  (((∏ i : Fin m, Nat.choose (p.2 i) (β.1 i) : ℕ)) : K) := by
              push_cast; rfl
            rw [hcast]; exact hv_nat _
          have hz_p : v ((z j_act - 1) ^ p.1) ≤ θ ^ (q * p.1) := by
            rw [map_pow, pow_mul]
            exact pow_le_pow_left₀ (apply_nonneg v _) hz_θ p.1
          have hf_p :
              v (∏ i : Fin m,
                (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i)) ≤
                θ ^ (∑ i : Fin m, (p.2 i - β.1 i)) := by
            rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg v _) fun i _ => ?_
            rw [map_pow]
            exact pow_le_pow_left₀ (apply_nonneg v _) (hf_θ i) _
          have hexp_ge :
              paramD m q - ∑ i : Fin m, β.1 i ≤
                q * p.1 + ∑ i : Fin m, (p.2 i - β.1 i) := by
            have hsum_sub :
                ∑ i : Fin m, (p.2 i - β.1 i) + ∑ i : Fin m, β.1 i = ∑ i : Fin m, p.2 i := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hp.1.2.2 i)
            have := hp.2
            omega
          rw [map_mul, map_mul, map_mul]
          calc
            v (pastenRowA m q p (colSel c).1) *
                v (∏ i, (Nat.choose (p.2 i) (β.1 i) : K)) *
                v ((z j_act - 1) ^ p.1) *
                v (∏ i, (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))
              ≤ 1 * 1 * θ ^ (q * p.1) * θ ^ (∑ i, (p.2 i - β.1 i)) := by gcongr
            _ = θ ^ (q * p.1 + ∑ i, (p.2 i - β.1 i)) := by rw [one_mul, one_mul, ← pow_add]
            _ ≤ θ ^ (paramD m q - ∑ i : Fin m, β.1 i) :=
                pow_le_pow_of_le_one hθ_nn hθ_le1 hexp_ge
        have hϖ_one : v (∏ i : Fin m, ϖ j_act i ^ β.1 i) = 1 := by
          rw [map_prod]
          exact Finset.prod_eq_one fun i _ => by rw [map_pow, hv_ϖ_act i, one_pow]
        have hK_ge_D : paramD m q ≤ paramK m q := by
          dsimp only [paramD, paramK]; nlinarith
        have hρs_le_pow :
            v (ρ_star j_act ^ (paramK m q - ∑ i, β.1 i)) ≤
              v (ρ_star j_act) ^ (paramD m q - ∑ i, β.1 i) := by
          rw [map_pow]
          exact pow_le_pow_of_le_one (apply_nonneg v _) (hv_ρs j_act) (by omega)
        rw [map_mul, map_mul, hϖ_one, mul_one]
        calc
          v (ρ_star j_act ^ (paramK m q - ∑ i, β.1 i)) *
              v (∑ p ∈ casoratianTailBinomSet k m q β.1, _)
            ≤ v (ρ_star j_act) ^ (paramD m q - ∑ i, β.1 i) *
                θ ^ (paramD m q - ∑ i, β.1 i) :=
              mul_le_mul hρs_le_pow htail_le (apply_nonneg v _)
                (pow_nonneg hv_ρs_pos.le _)
          _ = (v (ρ_star j_act) * θ) ^ (paramD m q - ∑ i, β.1 i) := (mul_pow _ _ _).symm
          _ = δ ^ (paramD m q - ∑ i, β.1 i) := by
              dsimp only [θ]
              rw [mul_div_cancel₀ _ hv_ρs_pos.ne']
      · rw [reducedCasoratianCenterSubmatrix_inr_other m q v_vec
          (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ colSel j_act jb hj c]
        dsimp only [B_row]
        simp only [hj, ↓reduceIte]
        dsimp only [pastenRowC]
        have h1 : v (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c)) ≤ Ψ_v jb.1 :=
          Finite.le_ciSup_of_le (colSel c) le_rfl
        have h2 : v (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) ≤ 1 := by
          have hcast :
              (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) =
                (((∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : ℕ)) : K) := by
            push_cast; rfl
          rw [hcast]; exact hv_nat _
        have h3 : v (ρ_star jb.1 ^ (paramK m q - ∑ i, (colSel c).1.2 i)) ≤ 1 := by
          rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hv_ρs jb.1)
        have h4 : v (∏ i : Fin m, ρ jb.1 i ^ ((colSel c).1.2 i - jb.2.1 i)) ≤ 1 := by
          rw [map_prod]
          exact Finset.prod_le_one₀ (fun i _ => apply_nonneg v _) fun i _ => by
            rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hv_ρ jb.1 i)
        change v (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c) *
          (∏ i, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) *
          ρ_star jb.1 ^ (paramK m q - ∑ i, (colSel c).1.2 i) *
          (∏ i, ρ jb.1 i ^ ((colSel c).1.2 i - jb.2.1 i))) ≤ Ψ_v jb.1
        rw [map_mul, map_mul, map_mul]
        calc
          v (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c)) *
              v (∏ i, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) *
              v (ρ_star jb.1 ^ (paramK m q - ∑ i, (colSel c).1.2 i)) *
              v (∏ i, ρ jb.1 i ^ ((colSel c).1.2 i - jb.2.1 i))
            ≤ Ψ_v jb.1 * 1 * 1 * 1 := by
              have hnn := hΨ_nn jb.1
              gcongr
          _ = Ψ_v jb.1 := by ring
  · -- Case 2: v (ρ_star j_act) < δ => direct unreduced bound since every factor has v(ρ_j_act), v(ρ_star j_act) ≤ δ!
    push Not at hcase
    have hv_ρ_act_le : ∀ i : Fin m, v (ρ j_act i) ≤ δ := by
      intro i
      have h1 : v (ρ j_act i * ϖ j_act i) ≤
          max (v (ρ j_act i * ϖ j_act i - ρ_star j_act)) (v (ρ_star j_act)) := by
        calc
          v (ρ j_act i * ϖ j_act i) =
              v ((ρ j_act i * ϖ j_act i - ρ_star j_act) + ρ_star j_act) := by ring_nf
          _ ≤ max (v (ρ j_act i * ϖ j_act i - ρ_star j_act)) (v (ρ_star j_act)) := hv_na _ _
      rw [map_mul, hv_ϖ_act i, mul_one] at h1
      exact h1.trans (max_le (hv_f1 i) hcase.le)
    rw [← hB_prod]
    refine abv_det_le_prod_of_isNonarchimedean hv_na _ hB_nn fun r c => ?_
    cases r with
    | inl p =>
      dsimp only [B_row, Matrix.submatrix_apply, id_eq, casoratianMatrix, Matrix.of_apply,
        pastenRowA]
      have hcast :
          (Nat.choose (shiftedX m q (colSel c).1) p.1.1 : K) *
              (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.1.2 i) : K)) =
            (((Nat.choose (shiftedX m q (colSel c).1) p.1.1 *
              ∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (p.1.2 i) : ℕ)) : K) := by
        push_cast; rfl
      change v _ ≤ 1
      rw [hcast]; exact hv_nat _
    | inr jb =>
      dsimp only [B_row, Matrix.submatrix_apply, id_eq, casoratianMatrix, Matrix.of_apply,
        pastenRowC]
      set s := (colSel c).1
      have hs : s ∈ casoratianGrid k m q v_vec := (colSel c).2
      by_cases hj : jb.1 = j_act
      · simp only [hj, ↓reduceIte, hΨ_act, mul_one]
        by_cases hle : ∀ i : Fin m, jb.2.1 i ≤ s.2 i
        · have hy_le : ∑ i : Fin m, s.2 i ≤ paramK m q := (casoratianGrid_bounds hm hq hv hs).1
          have h1 : v (z j_act ^ shiftedX m q s) = 1 := by rw [map_pow, hv_z_act, one_pow]
          have h2 : v (∏ i : Fin m, ϖ j_act i ^ s.2 i) = 1 := by
            rw [map_prod]
            exact Finset.prod_eq_one fun i _ => by rw [map_pow, hv_ϖ_act i, one_pow]
          have h3 : v (∏ i : Fin m, (Nat.choose (s.2 i) (jb.2.1 i) : K)) ≤ 1 := by
            have hcast :
                (∏ i : Fin m, (Nat.choose (s.2 i) (jb.2.1 i) : K)) =
                  (((∏ i : Fin m, Nat.choose (s.2 i) (jb.2.1 i) : ℕ)) : K) := by
              push_cast; rfl
            rw [hcast]; exact hv_nat _
          have h4 : v (ρ_star j_act ^ (paramK m q - ∑ i, s.2 i)) ≤
              δ ^ (paramK m q - ∑ i, s.2 i) := by
            rw [map_pow]
            exact pow_le_pow_left₀ (apply_nonneg v _) hcase.le _
          have h5 : v (∏ i : Fin m, ρ j_act i ^ (s.2 i - jb.2.1 i)) ≤
              δ ^ (∑ i : Fin m, (s.2 i - jb.2.1 i)) := by
            rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg v _) fun i _ => ?_
            rw [map_pow]
            exact pow_le_pow_left₀ (apply_nonneg v _) (hv_ρ_act_le i) _
          have hexp_ge :
              paramD m q - ∑ i : Fin m, jb.2.1 i ≤
                (paramK m q - ∑ i : Fin m, s.2 i) + ∑ i : Fin m, (s.2 i - jb.2.1 i) := by
            have hsum_sub :
                ∑ i : Fin m, (s.2 i - jb.2.1 i) + ∑ i : Fin m, jb.2.1 i =
                  ∑ i : Fin m, s.2 i := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
            have hD_le_K : paramD m q ≤ paramK m q := by
              dsimp only [paramD, paramK]; nlinarith
            omega
          change v (z j_act ^ shiftedX m q s * (∏ i, ϖ j_act i ^ s.2 i) *
              (∏ i, (Nat.choose (s.2 i) (jb.2.1 i) : K)) *
              ρ_star j_act ^ (paramK m q - ∑ i, s.2 i) *
              (∏ i, ρ j_act i ^ (s.2 i - jb.2.1 i))) ≤
            δ ^ (paramD m q - ∑ i : Fin m, jb.2.1 i)
          rw [map_mul, map_mul, map_mul, map_mul, h1, h2, one_mul, one_mul]
          calc
            v (∏ i, (Nat.choose (s.2 i) (jb.2.1 i) : K)) *
                v (ρ_star j_act ^ (paramK m q - ∑ i, s.2 i)) *
                v (∏ i, ρ j_act i ^ (s.2 i - jb.2.1 i))
              ≤ 1 * δ ^ (paramK m q - ∑ i, s.2 i) *
                  δ ^ (∑ i, (s.2 i - jb.2.1 i)) := by gcongr
            _ = δ ^ ((paramK m q - ∑ i, s.2 i) + ∑ i, (s.2 i - jb.2.1 i)) := by
                rw [one_mul, ← pow_add]
            _ ≤ δ ^ (paramD m q - ∑ i : Fin m, jb.2.1 i) :=
                pow_le_pow_of_le_one hδ_pos.le hδ_le hexp_ge
        · push Not at hle
          obtain ⟨i_bad, hi_bad⟩ := hle
          have hzero : (∏ i : Fin m, (Nat.choose (s.2 i) (jb.2.1 i) : K)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i_bad)
              (by simp [Nat.choose_eq_zero_of_lt hi_bad])
          rw [hzero]
          simp only [mul_zero, zero_mul, map_zero]
          exact pow_nonneg hδ_pos.le _
      · simp only [hj, ↓reduceIte]
        have h1 : v (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c)) ≤ Ψ_v jb.1 :=
          Finite.le_ciSup_of_le (colSel c) le_rfl
        have h2 : v (∏ i : Fin m, (Nat.choose (s.2 i) (jb.2.1 i) : K)) ≤ 1 := by
          have hcast :
              (∏ i : Fin m, (Nat.choose (s.2 i) (jb.2.1 i) : K)) =
                (((∏ i : Fin m, Nat.choose (s.2 i) (jb.2.1 i) : ℕ)) : K) := by
            push_cast; rfl
          rw [hcast]; exact hv_nat _
        have h3 : v (ρ_star jb.1 ^ (paramK m q - ∑ i, s.2 i)) ≤ 1 := by
          rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hv_ρs jb.1)
        have h4 : v (∏ i : Fin m, ρ jb.1 i ^ (s.2 i - jb.2.1 i)) ≤ 1 := by
          rw [map_prod]
          exact Finset.prod_le_one₀ (fun i _ => apply_nonneg v _) fun i _ => by
            rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hv_ρ jb.1 i)
        change v (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c) *
          (∏ i, (Nat.choose (s.2 i) (jb.2.1 i) : K)) *
          ρ_star jb.1 ^ (paramK m q - ∑ i, s.2 i) *
          (∏ i, ρ jb.1 i ^ (s.2 i - jb.2.1 i))) ≤ Ψ_v jb.1
        rw [map_mul, map_mul, map_mul]
        calc
          v (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c)) *
              v (∏ i, (Nat.choose (s.2 i) (jb.2.1 i) : K)) *
              v (ρ_star jb.1 ^ (paramK m q - ∑ i, s.2 i)) *
              v (∏ i, ρ jb.1 i ^ (s.2 i - jb.2.1 i))
            ≤ Ψ_v jb.1 * 1 * 1 * 1 := by
              have hnn := hΨ_nn jb.1
              gcongr
          _ = Ψ_v jb.1 := by ring

/-- Archimedean determinant bound on `casoratianGrid k m q v_vec` under place-dependent disjoint
archimedean activity (`∀ j₁ j₂, 0 < g_w j₁ → 0 < g_w j₂ → j₁ = j₂`): applies
`reducedCasoratianCenterSubmatrix` at the unique active center `j_act` when one exists, or the
unreduced submatrix when `∀ j, g_w j = 0`. -/
lemma casoratian_infinitePlace_det_le {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z : Fin k → K} (hz_zero : ∀ j : Fin k, z j ≠ 0) (ϖ : Fin k → Fin m → K)
    {ρ_star : Fin k → K} (hρ_star : ∀ j : Fin k, ρ_star j ≠ 0)
    (ρ : Fin k → Fin m → K)
    {B_arch : Fin k → ℝ} (hB_one : ∀ j : Fin k, 1 ≤ B_arch j)
    (hw_ρs : ∀ j : Fin k, w (ρ_star j) ≤ B_arch j)
    (hw_ρ : ∀ (j : Fin k) (i : Fin m), w (ρ j i) ≤ B_arch j)
    (g_w : Fin k → ℝ) (hg_nn : ∀ j : Fin k, 0 ≤ g_w j)
    (hg_disj : ∀ j₁ j₂ : Fin k, 0 < g_w j₁ → 0 < g_w j₂ → j₁ = j₂)
    (hactive : ∀ j : Fin k, 0 < g_w j →
      1 / 2 ≤ w (z j) ∧
      w (z j - 1) ≤ Real.exp (-(q : ℝ) * g_w j) ∧
      ∀ i : Fin m, w (ρ j i * ϖ j i / ρ_star j - 1) ≤ Real.exp (-g_w j))
    (colSel : CasoratianRow m q (fun _ : Fin k => CIndex m q) → CasoratianCol k m q v_vec) :
    let N0 := (AIndex m q).card
    let N1 := (CIndex m q).card
    let N := Fintype.card (CasoratianRow m q (fun _ : Fin k => CIndex m q))
    let D := paramD m q
    let K0 := paramK m q
    let sumC := ∑ β ∈ CIndex m q, (D - ∑ i : Fin m, β i)
    let sumK := ∑ β ∈ CIndex m q, (K0 - ∑ i : Fin m, β i)
    let Ψ_w : Fin k → ℝ := fun j =>
      ⨆ s : CasoratianCol k m q v_vec, w (casoratianPsiTilde k m q v_vec (z j) (ϖ j) s)
    w (((casoratianMatrix m q v_vec (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ).submatrix
        id colSel).det) ≤
      (N : ℝ) ^ N *
        (2 : ℝ) ^ (N0 * (2 * K0 + 4 + k) + (k * N1) * (9 * K0 + 14 + 2 * k)) *
        (∏ j : Fin k, (B_arch j) ^ sumK) *
        (∏ j : Fin k, (Ψ_w j) ^ N1) *
        Real.exp (-(∑ j : Fin k, g_w j) * (sumC : ℝ)) := by
  intro N0 N1 N D K0 sumC sumK Ψ_w
  have hΨ_nn : ∀ j : Fin k, 0 ≤ Ψ_w j :=
    fun j => (iSup_abv_casoratianPsiTilde_pos w.val hm hq hv (hz_zero j) (ϖ j)).le
  have hB_pos : ∀ j : Fin k, 0 < B_arch j := fun j => zero_lt_one.trans_le (hB_one j)
  let B_row : CasoratianRow m q (fun _ : Fin k => CIndex m q) → ℝ := fun r =>
    match r with
    | Sum.inl _ => (2 : ℝ) ^ (2 * K0 + 4 + k)
    | Sum.inr jb =>
        (2 : ℝ) ^ (9 * K0 + 14 + 2 * k) * Ψ_w jb.1 *
          (B_arch jb.1) ^ (K0 - ∑ i : Fin m, jb.2.1 i) *
          Real.exp (-g_w jb.1 * ((D - ∑ i : Fin m, jb.2.1 i : ℕ) : ℝ))
  have hB_nn : ∀ r : CasoratianRow m q (fun _ : Fin k => CIndex m q), 0 ≤ B_row r := by
    intro r
    cases r with
    | inl _ => positivity
    | inr jb =>
      dsimp only [B_row]
      have h1 : 0 ≤ (2 : ℝ) ^ (9 * K0 + 14 + 2 * k) := by positivity
      have h2 : 0 ≤ Ψ_w jb.1 := hΨ_nn jb.1
      have h3 : 0 ≤ (B_arch jb.1) ^ (K0 - ∑ i : Fin m, jb.2.1 i) :=
        pow_nonneg (hB_pos jb.1).le _
      have h4 : 0 ≤ Real.exp (-g_w jb.1 * ((D - ∑ i : Fin m, jb.2.1 i : ℕ) : ℝ)) :=
        (Real.exp_pos _).le
      positivity
  have hprod_eq :
      (N : ℝ) ^ N * ∏ r : CasoratianRow m q (fun _ : Fin k => CIndex m q), B_row r =
        (N : ℝ) ^ N *
          (2 : ℝ) ^ (N0 * (2 * K0 + 4 + k) + (k * N1) * (9 * K0 + 14 + 2 * k)) *
          (∏ j : Fin k, (B_arch j) ^ sumK) *
          (∏ j : Fin k, (Ψ_w j) ^ N1) *
          Real.exp (-(∑ j : Fin k, g_w j) * (sumC : ℝ)) := by
    rw [Fintype.prod_sum_type]
    have hA_prod :
        (∏ _p : {p // p ∈ AIndex m q}, (2 : ℝ) ^ (2 * K0 + 4 + k)) =
          (2 : ℝ) ^ (N0 * (2 * K0 + 4 + k)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul, mul_comm]
    have hC_prod :
        (∏ jb : (j : Fin k) × {β // β ∈ CIndex m q}, B_row (Sum.inr jb)) =
          (2 : ℝ) ^ ((k * N1) * (9 * K0 + 14 + 2 * k)) *
            (∏ j : Fin k, (Ψ_w j) ^ N1) *
            (∏ j : Fin k, (B_arch j) ^ sumK) *
            Real.exp (-(∑ j : Fin k, g_w j) * (sumC : ℝ)) := by
      rw [Fintype.prod_sigma]
      have hinner : ∀ j : Fin k,
          (∏ β : {β // β ∈ CIndex m q}, B_row (Sum.inr ⟨j, β⟩)) =
            (2 : ℝ) ^ (N1 * (9 * K0 + 14 + 2 * k)) *
              (Ψ_w j) ^ N1 *
              (B_arch j) ^ sumK *
              Real.exp (-g_w j * (sumC : ℝ)) := by
        intro j
        dsimp only [B_row]
        simp_rw [Finset.prod_mul_distrib]
        have hc1 :
            (∏ _β : {β // β ∈ CIndex m q}, (2 : ℝ) ^ (9 * K0 + 14 + 2 * k)) =
              (2 : ℝ) ^ (N1 * (9 * K0 + 14 + 2 * k)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul, mul_comm]
        have hc2 : (∏ _β : {β // β ∈ CIndex m q}, Ψ_w j) = (Ψ_w j) ^ N1 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        have hc3 :
            (∏ β : {β // β ∈ CIndex m q}, (B_arch j) ^ (K0 - ∑ i : Fin m, β.1 i)) =
              (B_arch j) ^ sumK := by
          change (∏ x ∈ (CIndex m q).attach, (B_arch j) ^ (K0 - ∑ i : Fin m, x.1 i)) = _
          rw [Finset.prod_attach (CIndex m q) (fun β => (B_arch j) ^ (K0 - ∑ i : Fin m, β i)),
            Finset.prod_pow_eq_pow_sum]
        have hc4 :
            (∏ β : {β // β ∈ CIndex m q},
                Real.exp (-g_w j * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ))) =
              Real.exp (-g_w j * (sumC : ℝ)) := by
          change (∏ x ∈ (CIndex m q).attach,
            Real.exp (-g_w j * ((D - ∑ i : Fin m, x.1 i : ℕ) : ℝ))) = _
          rw [Finset.prod_attach (CIndex m q)
            (fun β => Real.exp (-g_w j * ((D - ∑ i : Fin m, β i : ℕ) : ℝ))),
            ← Real.exp_sum, ← Finset.mul_sum]
          dsimp only [sumC]
          push_cast; rfl
        rw [hc1, hc2, hc3, hc4]
      simp_rw [hinner]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hp1 :
          (∏ _j : Fin k, (2 : ℝ) ^ (N1 * (9 * K0 + 14 + 2 * k))) =
            (2 : ℝ) ^ ((k * N1) * (9 * K0 + 14 + 2 * k)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        congr 1; ring
      have hp4 :
          (∏ j : Fin k, Real.exp (-g_w j * (sumC : ℝ))) =
            Real.exp (-(∑ j : Fin k, g_w j) * (sumC : ℝ)) := by
        rw [← Real.exp_sum]
        congr 1
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hp1, hp4]
    dsimp only [B_row]
    rw [hA_prod, hC_prod, pow_add]
    ring
  rw [← hprod_eq]
  -- Helper bound for an unreduced center row (when g_w j = 0)
  have hunred_row : ∀ (jb : (j : Fin k) × {β // β ∈ CIndex m q})
      (c : CasoratianRow m q (fun _ : Fin k => CIndex m q)),
      g_w jb.1 = 0 →
      w (pastenRowC m q (z jb.1) (ϖ jb.1) (ρ_star jb.1) (ρ jb.1) jb.2.1 (colSel c).1) ≤
        B_row (Sum.inr jb) := by
    intro jb c hgw0
    dsimp only [B_row, pastenRowC]
    rw [hgw0]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    set s := (colSel c).1
    have hs : s ∈ casoratianGrid k m q v_vec := (colSel c).2
    change w (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c) *
      (∏ i, (Nat.choose (s.2 i) (jb.2.1 i) : K)) *
      ρ_star jb.1 ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ jb.1 i ^ (s.2 i - jb.2.1 i))) ≤
      (2 : ℝ) ^ (9 * K0 + 14 + 2 * k) * Ψ_w jb.1 * (B_arch jb.1) ^ (K0 - ∑ i, jb.2.1 i)
    by_cases hle : ∀ i : Fin m, jb.2.1 i ≤ s.2 i
    · have hy_le : ∑ i : Fin m, s.2 i ≤ K0 := (casoratianGrid_bounds hm hq hv hs).1
      have h1 : w (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c)) ≤ Ψ_w jb.1 :=
        Finite.le_ciSup_of_le (colSel c) le_rfl
      have h2 : w (∏ i : Fin m, (Nat.choose (s.2 i) (jb.2.1 i) : K)) ≤
          (2 : ℝ) ^ (9 * K0 + 14 + 2 * k) := by
        let M_nat : ℕ := ∏ i : Fin m, (s.2 i).choose (jb.2.1 i)
        have hcast : (∏ i : Fin m, (Nat.choose (s.2 i) (jb.2.1 i) : K)) = (M_nat : K) := by
          dsimp only [M_nat]; push_cast; rfl
        have hM_le : M_nat ≤ 2 ^ (9 * K0 + 14 + 2 * k) := by
          calc
            M_nat ≤ ∏ i : Fin m, 2 ^ (s.2 i) :=
              Finset.prod_le_prod fun i _ => nat_choose_le_two_pow _ _
            _ = 2 ^ (∑ i : Fin m, s.2 i) := by rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ 2 ^ (9 * K0 + 14 + 2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [hcast]
        exact (abv_natCast_le w.val M_nat).trans (by exact_mod_cast hM_le)
      have h3 : w (ρ_star jb.1 ^ (K0 - ∑ i, s.2 i)) ≤ (B_arch jb.1) ^ (K0 - ∑ i, s.2 i) := by
        rw [map_pow]
        exact pow_le_pow_left₀ (apply_nonneg w _) (hw_ρs jb.1) _
      have h4 : w (∏ i : Fin m, ρ jb.1 i ^ (s.2 i - jb.2.1 i)) ≤
          (B_arch jb.1) ^ (∑ i : Fin m, (s.2 i - jb.2.1 i)) := by
        rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
        rw [map_pow]
        exact pow_le_pow_left₀ (apply_nonneg w _) (hw_ρ jb.1 i) _
      have hK_eq : (K0 - ∑ i : Fin m, s.2 i) + ∑ i : Fin m, (s.2 i - jb.2.1 i) =
          K0 - ∑ i : Fin m, jb.2.1 i := by
        have hsum_sub :
            ∑ i : Fin m, (s.2 i - jb.2.1 i) + ∑ i : Fin m, jb.2.1 i = ∑ i : Fin m, s.2 i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
        omega
      rw [map_mul, map_mul, map_mul]
      calc
        w (casoratianPsiTilde k m q v_vec (z jb.1) (ϖ jb.1) (colSel c)) *
            w (∏ i, (Nat.choose (s.2 i) (jb.2.1 i) : K)) *
            w (ρ_star jb.1 ^ (K0 - ∑ i, s.2 i)) *
            w (∏ i, ρ jb.1 i ^ (s.2 i - jb.2.1 i))
          ≤ Ψ_w jb.1 * (2 : ℝ) ^ (9 * K0 + 14 + 2 * k) *
              (B_arch jb.1) ^ (K0 - ∑ i, s.2 i) *
              (B_arch jb.1) ^ (∑ i, (s.2 i - jb.2.1 i)) := by
            have hnn := hΨ_nn jb.1
            have hBnn := (hB_pos jb.1).le
            gcongr
        _ = (2 : ℝ) ^ (9 * K0 + 14 + 2 * k) * Ψ_w jb.1 *
              ((B_arch jb.1) ^ (K0 - ∑ i, s.2 i) *
                (B_arch jb.1) ^ (∑ i, (s.2 i - jb.2.1 i))) := by ring
        _ = (2 : ℝ) ^ (9 * K0 + 14 + 2 * k) * Ψ_w jb.1 *
              (B_arch jb.1) ^ (K0 - ∑ i, jb.2.1 i) := by rw [← pow_add, hK_eq]
    · push Not at hle
      obtain ⟨i_bad, hi_bad⟩ := hle
      have hzero : (∏ i : Fin m, (Nat.choose (s.2 i) (jb.2.1 i) : K)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i_bad) (by simp [Nat.choose_eq_zero_of_lt hi_bad])
      rw [hzero]
      simp only [mul_zero, zero_mul, map_zero]
      have h2 : 0 ≤ Ψ_w jb.1 := hΨ_nn jb.1
      have h3 : 0 ≤ (B_arch jb.1) ^ (K0 - ∑ i, jb.2.1 i) := pow_nonneg (hB_pos jb.1).le _
      positivity
  by_cases hex : ∃ j_act : Fin k, 0 < g_w j_act
  · obtain ⟨j_act, hj_act⟩ := hex
    obtain ⟨hw_z_half, hw_z1, hw_f1⟩ := hactive j_act hj_act
    rw [← det_reducedCasoratianCenterSubmatrix_eq m q v_vec
      (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ colSel j_act]
    refine abv_det_le_card_pow_mul_prod w.val _ hB_nn fun r c => ?_
    cases r with
    | inl p =>
      rw [reducedCasoratianCenterSubmatrix_inl]
      exact abv_pastenRowA_le_two_pow_casoratian w.val hm hq hv p.1 (colSel c).2
    | inr jb =>
      by_cases hj : jb.1 = j_act
      · rcases jb with ⟨j, β⟩
        dsimp only at hj
        subst j
        rw [reducedCasoratianCenterSubmatrix_inr_active hm hq hv
          (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ colSel j_act (hρ_star j_act) β c]
        dsimp only [B_row]
        change w _ ≤ _
        have hβ_le_D : ∑ i : Fin m, β.1 i ≤ D := by
          have := mem_CIndex_iff.mp β.2; omega
        have hβ_le_K0 : ∑ i : Fin m, β.1 i ≤ K0 := by
          have : D ≤ K0 := by dsimp only [D, K0, paramD, paramK]; nlinarith
          omega
        obtain ⟨x_β, hx_β⟩ := exists_mem_gridV_of_sum_le hm hq hv hβ_le_K0
        let s_β : CasoratianCol k m q v_vec :=
          ⟨(x_β, β.1), gridV_subset_casoratianGrid k m q v_vec hx_β⟩
        have hϖ_β_le : w (∏ i : Fin m, ϖ j_act i ^ β.1 i) ≤
            (2 : ℝ) ^ (2 * K0 + 4) * Ψ_w j_act := by
          have hs_β_S : (x_β, β.1) ∈ gridS m q v_vec := Finset.mem_union_left _ hx_β
          have hns_le : shiftedX m q (x_β, β.1) ≤ 2 * K0 + 4 := by
            have := (gridS_bounds hm hq hv hs_β_S).2.2.2; omega
          have hψ_eq : w (casoratianPsiTilde k m q v_vec (z j_act) (ϖ j_act) s_β) =
              w (z j_act) ^ shiftedX m q (x_β, β.1) * w (∏ i : Fin m, ϖ j_act i ^ β.1 i) := by
            dsimp only [casoratianPsiTilde, s_β]; rw [map_mul, map_pow]
          have hψ_le : w (casoratianPsiTilde k m q v_vec (z j_act) (ϖ j_act) s_β) ≤ Ψ_w j_act :=
            Finite.le_ciSup_of_le s_β le_rfl
          have hz_pow_ge : (1 / 2 : ℝ) ^ shiftedX m q (x_β, β.1) ≤
              w (z j_act) ^ shiftedX m q (x_β, β.1) :=
            pow_le_pow_left₀ (by norm_num) hw_z_half _
          have h1 : (1 / 2 : ℝ) ^ shiftedX m q (x_β, β.1) *
              w (∏ i : Fin m, ϖ j_act i ^ β.1 i) ≤ Ψ_w j_act :=
            (mul_le_mul_of_nonneg_right hz_pow_ge (apply_nonneg w _)).trans (hψ_eq ▸ hψ_le)
          have h2 : w (∏ i : Fin m, ϖ j_act i ^ β.1 i) ≤
              (2 : ℝ) ^ shiftedX m q (x_β, β.1) * Ψ_w j_act := by
            have h2_pos : (0 : ℝ) < (2 : ℝ) ^ shiftedX m q (x_β, β.1) := by positivity
            have hmul := mul_le_mul_of_nonneg_left h1 h2_pos.le
            have hcancel : (2 : ℝ) ^ shiftedX m q (x_β, β.1) *
                (1 / 2 : ℝ) ^ shiftedX m q (x_β, β.1) = 1 := by
              rw [← mul_pow]; norm_num
            rwa [← mul_assoc, hcancel, one_mul] at hmul
          exact h2.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hns_le) (hΨ_nn j_act))
        have hterm_le : ∀ p ∈ casoratianTailBinomSet k m q β.1,
            w (pastenRowA m q p (colSel c).1 *
                (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
                (z j_act - 1) ^ p.1 *
                (∏ i : Fin m,
                  (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))) ≤
              (2 : ℝ) ^ (3 * K0 + 4 + k) *
                Real.exp (-g_w j_act * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) := by
          intro p hp
          simp only [casoratianTailBinomSet, casoratianFullBinomSet, Finset.mem_filter,
            Finset.mem_product, mem_multiIndicesLe] at hp
          have hA_le : w (pastenRowA m q p (colSel c).1) ≤ (2 : ℝ) ^ (2 * K0 + 4 + k) :=
            abv_pastenRowA_le_two_pow_casoratian w.val hm hq hv p (colSel c).2
          have hC_le : w (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) ≤ (2 : ℝ) ^ K0 := by
            let M_nat : ℕ := ∏ i : Fin m, (p.2 i).choose (β.1 i)
            have hcast : (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) = (M_nat : K) := by
              dsimp only [M_nat]; push_cast; rfl
            have hM_le : M_nat ≤ 2 ^ K0 := by
              calc
                M_nat ≤ ∏ i : Fin m, 2 ^ (p.2 i) :=
                  Finset.prod_le_prod fun i _ => nat_choose_le_two_pow _ _
                _ = 2 ^ (∑ i : Fin m, p.2 i) := by rw [Finset.prod_pow_eq_pow_sum]
                _ ≤ 2 ^ K0 := Nat.pow_le_pow_right (by decide) hp.1.2.1
            rw [hcast]
            exact (abv_natCast_le w.val M_nat).trans (by exact_mod_cast hM_le)
          have hz_p : w ((z j_act - 1) ^ p.1) ≤
              Real.exp (-g_w j_act * ((q * p.1 : ℕ) : ℝ)) := by
            rw [map_pow]
            refine (pow_le_pow_left₀ (apply_nonneg w _) hw_z1 p.1).trans ?_
            rw [← Real.exp_nat_mul]
            apply Real.exp_le_exp.mpr
            push_cast; linarith
          have hf_p :
              w (∏ i : Fin m,
                (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i)) ≤
                Real.exp (-g_w j_act * ((∑ i : Fin m, (p.2 i - β.1 i) : ℕ) : ℝ)) := by
            rw [map_prod]
            calc
              ∏ i : Fin m,
                  w ((ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))
                ≤ ∏ i : Fin m, Real.exp (-g_w j_act) ^ (p.2 i - β.1 i) := by
                  refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
                  rw [map_pow]
                  exact pow_le_pow_left₀ (apply_nonneg w _) (hw_f1 i) _
              _ = Real.exp (-g_w j_act) ^ (∑ i : Fin m, (p.2 i - β.1 i)) := by
                  rw [Finset.prod_pow_eq_pow_sum]
              _ = Real.exp (-g_w j_act * ((∑ i : Fin m, (p.2 i - β.1 i) : ℕ) : ℝ)) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
          have hexp_ge :
              D - ∑ i : Fin m, β.1 i ≤ q * p.1 + ∑ i : Fin m, (p.2 i - β.1 i) := by
            have hsum_sub :
                ∑ i : Fin m, (p.2 i - β.1 i) + ∑ i : Fin m, β.1 i = ∑ i : Fin m, p.2 i := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hp.1.2.2 i)
            have := hp.2; omega
          have hexp_le :
              Real.exp (-g_w j_act * ((q * p.1 : ℕ) : ℝ)) *
                  Real.exp (-g_w j_act * ((∑ i : Fin m, (p.2 i - β.1 i) : ℕ) : ℝ)) ≤
                Real.exp (-g_w j_act * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hcast :
                ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ) ≤
                  ((q * p.1 : ℕ) : ℝ) + ((∑ i : Fin m, (p.2 i - β.1 i) : ℕ) : ℝ) := by
              exact_mod_cast hexp_ge
            nlinarith
          rw [map_mul, map_mul, map_mul]
          calc
            w (pastenRowA m q p (colSel c).1) *
                w (∏ i, (Nat.choose (p.2 i) (β.1 i) : K)) *
                w ((z j_act - 1) ^ p.1) *
                w (∏ i, (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))
              ≤ (2 : ℝ) ^ (2 * K0 + 4 + k) * (2 : ℝ) ^ K0 *
                  Real.exp (-g_w j_act * ((q * p.1 : ℕ) : ℝ)) *
                  Real.exp (-g_w j_act * ((∑ i, (p.2 i - β.1 i) : ℕ) : ℝ)) := by gcongr
            _ = (2 : ℝ) ^ (3 * K0 + 4 + k) *
                  (Real.exp (-g_w j_act * ((q * p.1 : ℕ) : ℝ)) *
                    Real.exp (-g_w j_act * ((∑ i, (p.2 i - β.1 i) : ℕ) : ℝ))) := by
                have h2p : (2 : ℝ) ^ (2 * K0 + 4 + k) * (2 : ℝ) ^ K0 =
                    (2 : ℝ) ^ (3 * K0 + 4 + k) := by rw [← pow_add]; congr 1; omega
                rw [← h2p]; ring
            _ ≤ (2 : ℝ) ^ (3 * K0 + 4 + k) *
                  Real.exp (-g_w j_act * ((D - ∑ i, β.1 i : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
        have hsum_tail_le :
            w (∑ p ∈ casoratianTailBinomSet k m q β.1,
                pastenRowA m q p (colSel c).1 *
                  (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
                  (z j_act - 1) ^ p.1 *
                  (∏ i : Fin m,
                    (ρ j_act i * ϖ j_act i / ρ_star j_act - 1) ^ (p.2 i - β.1 i))) ≤
              (2 : ℝ) ^ (7 * K0 + 10 + 2 * k) *
                Real.exp (-g_w j_act * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) := by
          have hcard : ((casoratianTailBinomSet k m q β.1).card : ℝ) ≤
              (2 : ℝ) ^ (4 * K0 + 6 + k) := by
            exact_mod_cast card_casoratianTailBinomSet_le k m q β.1
          calc
            w (∑ p ∈ casoratianTailBinomSet k m q β.1, _)
              ≤ ∑ p ∈ casoratianTailBinomSet k m q β.1, w _ := w.val.sum_le _ _
            _ ≤ ∑ _p ∈ casoratianTailBinomSet k m q β.1,
                  ((2 : ℝ) ^ (3 * K0 + 4 + k) *
                    Real.exp (-g_w j_act * ((D - ∑ i, β.1 i : ℕ) : ℝ))) :=
                Finset.sum_le_sum fun p hp => hterm_le p hp
            _ = ((casoratianTailBinomSet k m q β.1).card : ℝ) *
                  ((2 : ℝ) ^ (3 * K0 + 4 + k) *
                    Real.exp (-g_w j_act * ((D - ∑ i, β.1 i : ℕ) : ℝ))) := by simp
            _ ≤ (2 : ℝ) ^ (4 * K0 + 6 + k) *
                  ((2 : ℝ) ^ (3 * K0 + 4 + k) *
                    Real.exp (-g_w j_act * ((D - ∑ i, β.1 i : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = (2 : ℝ) ^ (7 * K0 + 10 + 2 * k) *
                  Real.exp (-g_w j_act * ((D - ∑ i, β.1 i : ℕ) : ℝ)) := by
                rw [← mul_assoc, ← pow_add]; congr 2; omega
        have hρs_pow : w (ρ_star j_act ^ (K0 - ∑ i : Fin m, β.1 i)) ≤
            (B_arch j_act) ^ (K0 - ∑ i : Fin m, β.1 i) := by
          rw [map_pow]
          exact pow_le_pow_left₀ (apply_nonneg w _) (hw_ρs j_act) _
        rw [map_mul, map_mul]
        calc
          w (ρ_star j_act ^ (K0 - ∑ i, β.1 i)) * w (∏ i, ϖ j_act i ^ β.1 i) *
              w (∑ p ∈ casoratianTailBinomSet k m q β.1, _)
            ≤ (B_arch j_act) ^ (K0 - ∑ i, β.1 i) *
                ((2 : ℝ) ^ (2 * K0 + 4) * Ψ_w j_act) *
                ((2 : ℝ) ^ (7 * K0 + 10 + 2 * k) *
                  Real.exp (-g_w j_act * ((D - ∑ i, β.1 i : ℕ) : ℝ))) :=
              mul_le_mul
                (mul_le_mul hρs_pow hϖ_β_le (apply_nonneg w _)
                  (pow_nonneg (le_of_lt (hB_pos j_act)) _))
                hsum_tail_le (apply_nonneg w _)
                (mul_nonneg (pow_nonneg (le_of_lt (hB_pos j_act)) _)
                  (mul_nonneg (by positivity) (hΨ_nn j_act)))
          _ = (2 : ℝ) ^ (9 * K0 + 14 + 2 * k) * Ψ_w j_act *
                (B_arch j_act) ^ (K0 - ∑ i, β.1 i) *
                Real.exp (-g_w j_act * ((D - ∑ i, β.1 i : ℕ) : ℝ)) := by
              have h2p : (2 : ℝ) ^ (2 * K0 + 4) * (2 : ℝ) ^ (7 * K0 + 10 + 2 * k) =
                  (2 : ℝ) ^ (9 * K0 + 14 + 2 * k) := by rw [← pow_add]; congr 1; omega
              rw [← h2p]; ring
      · rw [reducedCasoratianCenterSubmatrix_inr_other m q v_vec
          (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ colSel j_act jb hj c]
        have hgw0 : g_w jb.1 = 0 := by
          by_contra hne0
          have hpos : 0 < g_w jb.1 := lt_of_le_of_ne (hg_nn jb.1) (Ne.symm hne0)
          exact hj (hg_disj jb.1 j_act hpos hj_act)
        exact hunred_row jb c hgw0
  · push Not at hex
    refine abv_det_le_card_pow_mul_prod w.val _ hB_nn fun r c => ?_
    cases r with
    | inl p =>
      dsimp only [B_row, Matrix.submatrix_apply, id_eq, casoratianMatrix, Matrix.of_apply]
      exact abv_pastenRowA_le_two_pow_casoratian w.val hm hq hv p.1 (colSel c).2
    | inr jb =>
      dsimp only [Matrix.submatrix_apply, id_eq, casoratianMatrix, Matrix.of_apply]
      have hgw0 : g_w jb.1 = 0 := le_antisymm (hex jb.1) (hg_nn jb.1)
      exact hunred_row jb c hgw0

/-- **Unconditional Place-Dependent Multi-Center Casoratian Adelic Determinant Inequality**:
Over any algebraic number field `K`, for `1 ≤ k`, `2 ≤ m`, prime `q`, valid direction vector
`v_vec`, `k` pairwise distinct centers `z : Fin k → K` (`z j ∉ {0, 1}`), pairwise disjoint active
finite-place sets `T_fin j`, and pairwise disjoint active archimedean proximity weights
`g_arch j w`, proves **unconditionally** (constructing `Δ ≠ 0` internally via
`exists_nonsingular_casoratian_multicenter_minor`) that:
`((∑ j, G_center j) - [K : ℚ] * ∑ j, log (B_arch j)) / 2 ≤
  (∑ j, logHeight ψ_j) / D + [K : ℚ] * (∑ j, log (B_arch j)) / (m + 1) +
    [K : ℚ] * ((m + 1) * 2 ^ m * (9 + 2 * k / D) + k * (28 + 3 * k / D))`.

Crucially, the exponential `(m + 1) * 2 ^ m` base-block polynomial cost is **not** multiplied by
`k`: per center (dividing by `k`), the shared `AIndex m q` base block amortizes `2 ^ m` by `1 / k`
while paying only the `(k + 1)`-layer Casoratian depth term `(2 * k / D) * (m + 1) * 2 ^ m`. -/
theorem casoratian_placeDependent_adelic_determinant_bound
    {K : Type*} [Field K] [NumberField K]
    {k m q : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hq : q.Prime)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i)
    {z : Fin k → K} (hz_inj : Function.Injective z)
    (hz_zero : ∀ j : Fin k, z j ≠ 0) (hz_one : ∀ j : Fin k, z j ≠ 1)
    {ϖ : Fin k → Fin m → K} (hϖ : ∀ (j : Fin k) (i : Fin m), ϖ j i ≠ 0)
    {ρ_star : Fin k → K} (hρ_star : ∀ j : Fin k, ρ_star j ≠ 0)
    {ρ : Fin k → Fin m → K} (hρ : ∀ (j : Fin k) (i : Fin m), ρ j i ≠ 0)
    (hv_int_star : ∀ (v : NumberField.FinitePlace K) (j : Fin k), v (ρ_star j) ≤ 1)
    (hv_int_ρ : ∀ (v : NumberField.FinitePlace K) (j : Fin k) (i : Fin m), v (ρ j i) ≤ 1)
    (T_fin : Fin k → Finset (NumberField.FinitePlace K))
    (hT_disj : Pairwise fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂))
    (δ_fin : NumberField.FinitePlace K → ℝ)
    (hδ_pos : ∀ (j : Fin k), ∀ v ∈ T_fin j, 0 < δ_fin v)
    (hδ_le : ∀ (j : Fin k), ∀ v ∈ T_fin j, δ_fin v ≤ 1)
    (hv_unit_z : ∀ (j : Fin k), ∀ v ∈ T_fin j, v (z j) = 1)
    (hv_unit_ϖ : ∀ (j : Fin k), ∀ v ∈ T_fin j, ∀ i : Fin m, v (ϖ j i) = 1)
    (hv_prox_z : ∀ (j : Fin k), ∀ v ∈ T_fin j, v (z j - 1) ≤ (δ_fin v) ^ q)
    (hv_prox_f : ∀ (j : Fin k), ∀ v ∈ T_fin j, ∀ i : Fin m,
      v (ρ j i * ϖ j i - ρ_star j) ≤ δ_fin v)
    (B_arch : Fin k → ℝ) (hB_one : ∀ j : Fin k, 1 ≤ B_arch j)
    (hw_ρs : ∀ (w : NumberField.InfinitePlace K) (j : Fin k), w (ρ_star j) ≤ B_arch j)
    (hw_ρ : ∀ (w : NumberField.InfinitePlace K) (j : Fin k) (i : Fin m), w (ρ j i) ≤ B_arch j)
    (g_arch : Fin k → NumberField.InfinitePlace K → ℝ)
    (hg_nn : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), 0 ≤ g_arch j w)
    (hg_disj : ∀ (w : NumberField.InfinitePlace K) (j₁ j₂ : Fin k),
      0 < g_arch j₁ w → 0 < g_arch j₂ w → j₁ = j₂)
    (hw_active : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), 0 < g_arch j w →
      1 / 2 ≤ w (z j) ∧
      w (z j - 1) ≤ Real.exp (-(q : ℝ) * g_arch j w) ∧
      ∀ i : Fin m, w (ρ j i * ϖ j i / ρ_star j - 1) ≤ Real.exp (-g_arch j w)) :
    let n_K : ℝ := (Module.finrank ℚ K : ℝ)
    let G_center : Fin k → ℝ := fun j =>
      (∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w
    ((∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j)) / 2 ≤
      (∑ j : Fin k, Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) /
          (paramD m q : ℝ) +
        n_K * (∑ j : Fin k, Real.log (B_arch j)) / ((m : ℝ) + 1) +
        n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m *
            (9 + 2 * (k : ℝ) / (paramD m q : ℝ)) +
          (k : ℝ) * (28 + 3 * (k : ℝ) / (paramD m q : ℝ))) := by
  classical
  intro n_K G_center
  have hn_K_pos : 0 < n_K := by
    dsimp only [n_K]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hD_pos_nat : 0 < paramD m q := Nat.mul_pos (by omega) hq.pos
  have hD_pos : (0 : ℝ) < (paramD m q : ℝ) := by exact_mod_cast hD_pos_nat
  have hlogB_sum_nn : 0 ≤ ∑ j : Fin k, Real.log (B_arch j) :=
    Finset.sum_nonneg fun j _ => Real.log_nonneg (hB_one j)
  have hH_sum_nn :
      0 ≤ ∑ j : Fin k, Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j)) :=
    Finset.sum_nonneg fun j _ => Height.logHeight_nonneg _
  by_cases hG_pos :
      (∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j) ≤ 0
  · have hlhs_np :
        ((∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j)) / 2 ≤ 0 := by
      linarith
    have hrhs_nn :
        0 ≤ (∑ j : Fin k, Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) /
              (paramD m q : ℝ) +
            n_K * (∑ j : Fin k, Real.log (B_arch j)) / ((m : ℝ) + 1) +
            n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m *
                (9 + 2 * (k : ℝ) / (paramD m q : ℝ)) +
              (k : ℝ) * (28 + 3 * (k : ℝ) / (paramD m q : ℝ))) := by
      positivity
    exact hlhs_np.trans hrhs_nn
  push Not at hG_pos
  -- 1. Unconditional non-singular Casoratian minor Δ ≠ 0
  have hC_sub_D : ∀ (_ : Fin k), ∀ β ∈ CIndex m q, ∑ i : Fin m, β i < paramD m q := by
    intro _ β hβ
    have := mem_CIndex_iff.mp hβ
    omega
  obtain ⟨colSel, _, hΔ_ne⟩ := exists_nonsingular_casoratian_multicenter_minor
    hm hq hv hv_mod hC_sub_D hz_inj hz_zero hz_one hϖ hρ_star hρ
  set Δ : K :=
    ((casoratianMatrix m q v_vec (fun _ : Fin k => CIndex m q) z ϖ ρ_star ρ).submatrix
      id colSel).det
  set N0 : ℕ := (AIndex m q).card
  set N1 : ℕ := (CIndex m q).card
  set N : ℕ := Fintype.card (CasoratianRow m q (fun _ : Fin k => CIndex m q))
  set D : ℕ := paramD m q
  set K0 : ℕ := paramK m q
  set sumC : ℕ := ∑ β ∈ CIndex m q, (D - ∑ i : Fin m, β i)
  set sumK : ℕ := ∑ β ∈ CIndex m q, (K0 - ∑ i : Fin m, β i)
  have hN_eq : N = N0 + k * N1 := by
    dsimp only [N, N0, N1, CasoratianRow]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_coe]
  have hN1_pos : 0 < N1 :=
    Finset.card_pos.mpr ⟨0, zero_mem_CIndex (by omega) hq.pos⟩
  have hN_pos : 0 < N := by
    have hkN1 : 0 < k * N1 := Nat.mul_pos (by omega) hN1_pos
    omega
  have hpf := NumberField.prod_abs_eq_one hΔ_ne
  -- 2. Disjoint union S_all = ⋃ j, T_fin j and finite-place product bound
  let S_all : Finset (NumberField.FinitePlace K) := Finset.univ.biUnion T_fin
  let δ_ext : NumberField.FinitePlace K → ℝ := fun v =>
    if v ∈ S_all then (δ_fin v) ^ sumC else 1
  let Ψ_fin_j : Fin k → NumberField.FinitePlace K → ℝ := fun j v =>
    (⨆ s : CasoratianCol k m q v_vec,
      v (casoratianPsiTilde k m q v_vec (z j) (ϖ j) s)) ^ N1
  let Ψ_fin : NumberField.FinitePlace K → ℝ := fun v => ∏ j : Fin k, Ψ_fin_j j v
  have hδ_ext_supp : δ_ext.HasFiniteMulSupport := by
    refine S_all.finite_toSet.subset fun v hv_supp => ?_
    rw [Function.mem_mulSupport] at hv_supp
    by_cases hvS : v ∈ S_all
    · exact hvS
    · simp [δ_ext, hvS] at hv_supp
  have hΨ_j_supp : ∀ j : Fin k, (Ψ_fin_j j).HasFiniteMulSupport := by
    intro j
    have : Nonempty (CasoratianCol k m q v_vec) :=
      ⟨⟨(0, 0), zero_mem_casoratianGrid hm hq.two_le hv⟩⟩
    have hbase :
        (fun v : NumberField.FinitePlace K =>
          ⨆ s : CasoratianCol k m q v_vec,
            v (casoratianPsiTilde k m q v_vec (z j) (ϖ j) s)).HasFiniteMulSupport := by
      refine Function.HasFiniteMulSupport.iSup fun s =>
        NumberField.FinitePlace.hasFiniteMulSupport ?_
      dsimp only [casoratianPsiTilde]
      exact mul_ne_zero (pow_ne_zero _ (hz_zero j))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hϖ j i))
    exact hbase.pow N1
  have hΨ_fin_supp : Ψ_fin.HasFiniteMulSupport := by
    dsimp only [Ψ_fin]
    refine Set.Finite.subset
      (Set.finite_iUnion fun j : Fin k => hΨ_j_supp j) fun v hv_supp => ?_
    rw [Function.mem_mulSupport] at hv_supp
    rw [Set.mem_iUnion]
    by_contra hall_one
    push Not at hall_one
    apply hv_supp
    refine Finset.prod_eq_one fun j _ => ?_
    by_contra hj_ne
    exact hall_one j hj_ne
  have hfin_pt : ∀ v : NumberField.FinitePlace K, v Δ ≤ δ_ext v * Ψ_fin v := by
    intro v
    by_cases hvS : v ∈ S_all
    · simp only [δ_ext, hvS, ↓reduceIte, Ψ_fin, Ψ_fin_j]
      obtain ⟨j_act, _, hv_j⟩ := Finset.mem_biUnion.mp hvS
      exact casoratian_finitePlace_det_le_active_center v hm hq.two_le hv hz_zero ϖ
        (hv_int_star v) (hv_int_ρ v) j_act
        (hv_unit_z j_act v hv_j) (hv_unit_ϖ j_act v hv_j)
        (hδ_pos j_act v hv_j) (hδ_le j_act v hv_j)
        (hv_prox_z j_act v hv_j) (hv_prox_f j_act v hv_j) colSel
    · simp only [δ_ext, hvS, ↓reduceIte, one_mul, Ψ_fin, Ψ_fin_j]
      exact casoratian_finitePlace_det_le_outside v hm hq.two_le hv hz_zero ϖ
        (hv_int_star v) (hv_int_ρ v) colSel
  have hfin_prod_le :
      (∏ᶠ v : NumberField.FinitePlace K, v Δ) ≤
        (∏ v ∈ S_all, (δ_fin v) ^ sumC) *
          ∏ j : Fin k, ∏ᶠ v : NumberField.FinitePlace K, Ψ_fin_j j v := by
    have hmul_supp : (fun v => δ_ext v * Ψ_fin v).HasFiniteMulSupport :=
      hδ_ext_supp.mul hΨ_fin_supp
    calc
      (∏ᶠ v : NumberField.FinitePlace K, v Δ)
        ≤ ∏ᶠ v : NumberField.FinitePlace K, (δ_ext v * Ψ_fin v) :=
          finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport hΔ_ne)
            (fun v => apply_nonneg v Δ) hmul_supp hfin_pt
      _ = (∏ᶠ v : NumberField.FinitePlace K, δ_ext v) *
            (∏ᶠ v : NumberField.FinitePlace K, Ψ_fin v) :=
          finprod_mul_distrib hδ_ext_supp hΨ_fin_supp
      _ = (∏ v ∈ S_all, (δ_fin v) ^ sumC) *
            ∏ j : Fin k, ∏ᶠ v : NumberField.FinitePlace K, Ψ_fin_j j v := by
          congr 1
          · rw [finprod_eq_prod_of_mulSupport_subset _ (s := S_all)]
            · refine Finset.prod_congr rfl fun v hv => by simp [δ_ext, hv]
            · intro v hv
              rw [Function.mem_mulSupport] at hv
              by_cases hvS : v ∈ S_all
              · exact Finset.mem_coe.mpr hvS
              · exfalso
                exact hv (by simp [δ_ext, hvS])
          · dsimp only [Ψ_fin]
            have hcomm : ∀ (U : Finset (Fin k)),
                (∏ᶠ v : NumberField.FinitePlace K, ∏ j ∈ U, Ψ_fin_j j v) =
                  ∏ j ∈ U, ∏ᶠ v : NumberField.FinitePlace K, Ψ_fin_j j v := by
              intro U
              induction U using Finset.induction_on with
              | empty => simp
              | insert j₀ U hj₀ ih =>
                have hU_supp :
                    (fun v : NumberField.FinitePlace K => ∏ j ∈ U, Ψ_fin_j j v).HasFiniteMulSupport := by
                  refine Set.Finite.subset (U.finite_toSet.biUnion fun j _ => hΨ_j_supp j) fun v hv => ?_
                  rw [Function.mem_mulSupport] at hv
                  rw [Set.mem_iUnion₂]
                  by_contra hall1
                  push Not at hall1
                  apply hv
                  refine Finset.prod_eq_one fun j hj => ?_
                  by_contra hne
                  exact hall1 j hj hne
                simp_rw [Finset.prod_insert hj₀]
                rw [finprod_mul_distrib (hΨ_j_supp j₀) hU_supp, ih]
            exact hcomm Finset.univ
  -- 3. Archimedean product bound across all w : InfinitePlace K
  set C_comb : ℝ :=
    (N : ℝ) ^ N *
      (2 : ℝ) ^ (N0 * (2 * K0 + 4 + k) + (k * N1) * (9 * K0 + 14 + 2 * k)) *
      (∏ j : Fin k, (B_arch j) ^ sumK)
  have hC_comb_pos : 0 < C_comb := by
    dsimp only [C_comb]
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hB_prod_pos : 0 < ∏ j : Fin k, (B_arch j) ^ sumK :=
      Finset.prod_pos fun j _ => pow_pos (zero_lt_one.trans_le (hB_one j)) _
    positivity
  let Ψ_arch_j : Fin k → NumberField.InfinitePlace K → ℝ := fun j w =>
    (⨆ s : CasoratianCol k m q v_vec,
      w (casoratianPsiTilde k m q v_vec (z j) (ϖ j) s)) ^ N1
  have harch_pt : ∀ w : NumberField.InfinitePlace K,
      w Δ ≤ C_comb * (∏ j : Fin k, Ψ_arch_j j w) *
        Real.exp (-(∑ j : Fin k, g_arch j w) * (sumC : ℝ)) := by
    intro w
    exact casoratian_infinitePlace_det_le w hm hq.two_le hv hz_zero ϖ hρ_star ρ
      hB_one (hw_ρs w) (hw_ρ w) (fun j => g_arch j w) (fun j => hg_nn j w)
      (hg_disj w) (fun j hj => hw_active j w hj) colSel
  have harch_prod_le :
      (∏ w : NumberField.InfinitePlace K, w Δ ^ w.mult) ≤
        C_comb ^ (Module.finrank ℚ K) *
          (∏ j : Fin k, ∏ w : NumberField.InfinitePlace K, (Ψ_arch_j j w) ^ w.mult) *
          Real.exp (-(sumC : ℝ) *
            ∑ j : Fin k, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w) := by
    calc
      (∏ w : NumberField.InfinitePlace K, w Δ ^ w.mult)
        ≤ ∏ w : NumberField.InfinitePlace K,
            (C_comb * (∏ j : Fin k, Ψ_arch_j j w) *
              Real.exp (-(∑ j : Fin k, g_arch j w) * (sumC : ℝ))) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w Δ) _) fun w _ => ?_
          exact pow_le_pow_left₀ (apply_nonneg w Δ) (harch_pt w) w.mult
      _ = (∏ w : NumberField.InfinitePlace K, C_comb ^ w.mult) *
            (∏ w : NumberField.InfinitePlace K, (∏ j : Fin k, Ψ_arch_j j w) ^ w.mult) *
            (∏ w : NumberField.InfinitePlace K,
              Real.exp (-(∑ j : Fin k, g_arch j w) * (sumC : ℝ)) ^ w.mult) := by
          simp_rw [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = C_comb ^ (Module.finrank ℚ K) *
            (∏ j : Fin k, ∏ w : NumberField.InfinitePlace K, (Ψ_arch_j j w) ^ w.mult) *
            Real.exp (-(sumC : ℝ) *
              ∑ j : Fin k, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w) := by
          congr 2
          · rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
          · simp_rw [← Finset.prod_pow]
            rw [Finset.prod_comm]
          · simp_rw [← Real.exp_nat_mul]
            rw [← Real.exp_sum]
            congr 1
            have h1 :
                (∑ w : NumberField.InfinitePlace K,
                  (w.mult : ℝ) * (-(∑ j : Fin k, g_arch j w) * (sumC : ℝ))) =
                ∑ w : NumberField.InfinitePlace K,
                  ∑ j : Fin k, -(sumC : ℝ) * ((w.mult : ℝ) * g_arch j w) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              have hfactor :
                  (w.mult : ℝ) * (-(∑ j : Fin k, g_arch j w) * (sumC : ℝ)) =
                    (-(sumC : ℝ) * (w.mult : ℝ)) * ∑ j : Fin k, g_arch j w := by
                ring
              rw [hfactor, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [h1, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  -- 4. Combine finite + infinite products with Product Formula 1 = arch * fin
  have hmulHeight_prod :
      (∏ j : Fin k, ∏ w : NumberField.InfinitePlace K, (Ψ_arch_j j w) ^ w.mult) *
          (∏ j : Fin k, ∏ᶠ v : NumberField.FinitePlace K, Ψ_fin_j j v) =
        ∏ j : Fin k,
          (Height.mulHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) ^ N1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hψT_ne : casoratianPsiTilde k m q v_vec (z j) (ϖ j) ≠ 0 :=
      casoratianPsiTilde_ne_zero hm hq.two_le hv (hz_zero j) (ϖ j)
    rw [← mulHeight_casoratianPsiTilde_eq hm hq.two_le hv (hz_zero j) (ϖ j),
      NumberField.mulHeight_eq hψT_ne, mul_pow]
    congr 1
    · rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun w _ => by
        dsimp only [Ψ_arch_j]; rw [← pow_mul, mul_comm N1, pow_mul]
    · have hbase_supp :
          (fun v : NumberField.FinitePlace K =>
            ⨆ s : CasoratianCol k m q v_vec,
              v (casoratianPsiTilde k m q v_vec (z j) (ϖ j) s)).HasFiniteMulSupport := by
        have : Nonempty (CasoratianCol k m q v_vec) :=
          ⟨⟨(0, 0), zero_mem_casoratianGrid hm hq.two_le hv⟩⟩
        refine Function.HasFiniteMulSupport.iSup fun s =>
          NumberField.FinitePlace.hasFiniteMulSupport ?_
        dsimp only [casoratianPsiTilde]
        exact mul_ne_zero (pow_ne_zero _ (hz_zero j))
          (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hϖ j i))
      rw [← finprod_pow hbase_supp]
  have hδ_prod_eq :
      (∏ v ∈ S_all, (δ_fin v) ^ sumC) =
        Real.exp (-(sumC : ℝ) * ∑ j : Fin k, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) := by
    have hbi :
        (∏ v ∈ S_all, (δ_fin v) ^ sumC) =
          ∏ j ∈ (Finset.univ : Finset (Fin k)), ∏ v ∈ T_fin j, (δ_fin v) ^ sumC := by
      dsimp only [S_all]
      exact Finset.prod_biUnion (fun j₁ _ j₂ _ hne => hT_disj hne)
    rw [hbi]
    have hpt_j : ∀ j : Fin k,
        (∏ v ∈ T_fin j, (δ_fin v) ^ sumC) =
          Real.exp (-(sumC : ℝ) * ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) := by
      intro j
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun v hv => ?_
      have hpos := hδ_pos j v hv
      have hexp_eq : -(sumC : ℝ) * Real.log ((δ_fin v)⁻¹) =
          Real.log (δ_fin v) * (sumC : ℝ) := by
        rw [Real.log_inv]; ring
      rw [hexp_eq, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]
    simp_rw [hpt_j]
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have h1_le :
      (1 : ℝ) ≤
        C_comb ^ (Module.finrank ℚ K) *
          (∏ j : Fin k,
            (Height.mulHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) ^ N1) *
          Real.exp (-(sumC : ℝ) * ∑ j : Fin k, G_center j) := by
    have hfin_nn : 0 ≤ ∏ᶠ v : NumberField.FinitePlace K, v Δ :=
      finprod_nonneg fun v => apply_nonneg v Δ
    have harch_rhs_nn :
        0 ≤ C_comb ^ (Module.finrank ℚ K) *
          (∏ j : Fin k, ∏ w : NumberField.InfinitePlace K, (Ψ_arch_j j w) ^ w.mult) *
          Real.exp (-(sumC : ℝ) *
            ∑ j : Fin k, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w) := by
      refine mul_nonneg (mul_nonneg (pow_nonneg hC_comb_pos.le _) ?_) (Real.exp_pos _).le
      refine Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun w _ => pow_nonneg ?_ _
      exact pow_nonneg
        (iSup_abv_casoratianPsiTilde_pos w.val hm hq.two_le hv (hz_zero j) (ϖ j)).le _
    have hcomb := mul_le_mul harch_prod_le hfin_prod_le hfin_nn harch_rhs_nn
    rw [hpf] at hcomb
    refine hcomb.trans_eq ?_
    rw [hδ_prod_eq]
    have hrear :
        C_comb ^ (Module.finrank ℚ K) *
            (∏ j : Fin k, ∏ w : NumberField.InfinitePlace K, (Ψ_arch_j j w) ^ w.mult) *
            Real.exp (-(sumC : ℝ) *
              ∑ j : Fin k, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w) *
            (Real.exp (-(sumC : ℝ) *
              ∑ j : Fin k, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) *
              ∏ j : Fin k, ∏ᶠ v : NumberField.FinitePlace K, Ψ_fin_j j v) =
          C_comb ^ (Module.finrank ℚ K) *
            ((∏ j : Fin k, ∏ w : NumberField.InfinitePlace K, (Ψ_arch_j j w) ^ w.mult) *
              (∏ j : Fin k, ∏ᶠ v : NumberField.FinitePlace K, Ψ_fin_j j v)) *
            (Real.exp (-(sumC : ℝ) *
              ∑ j : Fin k, ∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) *
              Real.exp (-(sumC : ℝ) *
                ∑ j : Fin k, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w)) := by
      ring
    rw [hrear, hmulHeight_prod, ← Real.exp_add]
    congr 2
    dsimp only [G_center]
    rw [Finset.sum_add_distrib]
    ring
  -- 5. Take Real.log and rearrange combinatorially
  have hmulH_prod_pos :
      0 < ∏ j : Fin k,
        (Height.mulHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) ^ N1 :=
    Finset.prod_pos fun j _ => pow_pos (Height.mulHeight_pos _) _
  have hlog_ineq := Real.log_nonneg h1_le
  rw [Real.log_mul (mul_pos (pow_pos hC_comb_pos _) hmulH_prod_pos).ne' (Real.exp_pos _).ne',
    Real.log_mul (pow_pos hC_comb_pos _).ne' hmulH_prod_pos.ne',
    Real.log_pow, Real.log_exp] at hlog_ineq
  have hlog_mulH :
      Real.log (∏ j : Fin k,
        (Height.mulHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) ^ N1) =
        (N1 : ℝ) * ∑ j : Fin k,
          Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j)) := by
    rw [Real.log_prod fun j _ => (pow_pos (Height.mulHeight_pos _) _).ne']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_pow, ← Height.logHeight_eq_log_mulHeight]
  rw [hlog_mulH] at hlog_ineq
  have hmain_log :
      (sumC : ℝ) * ∑ j : Fin k, G_center j ≤
        n_K * Real.log C_comb +
          (N1 : ℝ) * ∑ j : Fin k,
            Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j)) := by
    dsimp only [n_K]
    linarith
  -- Bound Real.log C_comb explicitly
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hN_le_pow : N ≤ 2 ^ (3 * D + k) := by
    have hN01 : N0 + N1 ≤ 2 ^ (3 * D) := card_AIndex_add_CIndex_le hm hq.two_le
    have hk_pow : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    calc
      N = N0 + k * N1 := hN_eq
      _ ≤ k * (N0 + N1) := by nlinarith
      _ ≤ 2 ^ k * 2 ^ (3 * D) := Nat.mul_le_mul hk_pow hN01
      _ = 2 ^ (3 * D + k) := by rw [← pow_add, add_comm]
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hlogN_le : Real.log (N : ℝ) ≤ ((3 * D + k : ℕ) : ℝ) := by
    have hcast : (N : ℝ) ≤ (2 : ℝ) ^ (3 * D + k) := by exact_mod_cast hN_le_pow
    calc
      Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (3 * D + k)) := Real.log_le_log hN_rpos hcast
      _ = ((3 * D + k : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (3 * D + k)
      _ ≤ ((3 * D + k : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le_one (Nat.cast_nonneg _)
      _ = ((3 * D + k : ℕ) : ℝ) := mul_one _
  have hsumK_eq : sumK = sumC + N1 * q := by
    dsimp only [sumK, sumC, N1]
    have hKD : K0 = D + q := by dsimp only [K0, D, paramK, paramD]; ring
    have hpt : ∀ β ∈ CIndex m q,
        K0 - ∑ i : Fin m, β i = (D - ∑ i : Fin m, β i) + q := by
      intro β hβ
      have hlt : 2 * ∑ i : Fin m, β i < D := mem_CIndex_iff.mp hβ
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsumC_nat : N1 * D ≤ 2 * sumC := by
    have hconst : N1 * D = ∑ _β ∈ CIndex m q, D := by
      dsimp only [N1]; rw [Finset.sum_const, smul_eq_mul]
    rw [hconst]
    dsimp only [sumC]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β hβ => ?_
    have := mem_CIndex_iff.mp hβ
    omega
  have hsumC_lower : (N1 : ℝ) * (D : ℝ) / 2 ≤ (sumC : ℝ) := by
    have hr : (N1 : ℝ) * (D : ℝ) ≤ 2 * (sumC : ℝ) := by exact_mod_cast hsumC_nat
    linarith
  have hN0_le_mul : N0 ≤ (m + 1) * 2 ^ m * N1 := card_AIndex_le_mul_CIndex hq.pos
  have h_lin_nat :
      (3 * D + k) * N + N0 * (2 * K0 + 4 + k) + (k * N1) * (9 * K0 + 14 + 2 * k) ≤
        (m + 1) * 2 ^ m * (9 * D + 2 * k) * N1 + k * (28 * D + 3 * k) * N1 := by
    have h2K_le : 2 * K0 + 4 ≤ 6 * D := by
      dsimp only [K0, D, paramK, paramD]
      have : 2 ≤ q := hq.two_le
      nlinarith
    have h9K_le : 9 * K0 + 14 ≤ 25 * D := by
      dsimp only [K0, D, paramK, paramD]
      have : 2 ≤ q := hq.two_le
      nlinarith
    have hsplit_N :
        (3 * D + k) * N + N0 * (2 * K0 + 4 + k) + (k * N1) * (9 * K0 + 14 + 2 * k) =
          N0 * ((3 * D + k) + (2 * K0 + 4 + k)) +
            (k * N1) * ((3 * D + k) + (9 * K0 + 14 + 2 * k)) := by
      rw [hN_eq]; ring
    rw [hsplit_N]
    have htA : N0 * ((3 * D + k) + (2 * K0 + 4 + k)) ≤
        (m + 1) * 2 ^ m * (9 * D + 2 * k) * N1 := by
      calc
        N0 * ((3 * D + k) + (2 * K0 + 4 + k))
          ≤ ((m + 1) * 2 ^ m * N1) * (9 * D + 2 * k) :=
            Nat.mul_le_mul hN0_le_mul (by omega)
        _ = (m + 1) * 2 ^ m * (9 * D + 2 * k) * N1 := by ring
    have htC : (k * N1) * ((3 * D + k) + (9 * K0 + 14 + 2 * k)) ≤
        k * (28 * D + 3 * k) * N1 := by
      calc
        (k * N1) * ((3 * D + k) + (9 * K0 + 14 + 2 * k))
          ≤ (k * N1) * (28 * D + 3 * k) :=
            Nat.mul_le_mul_left (k * N1) (by omega)
        _ = k * (28 * D + 3 * k) * N1 := by ring
    exact Nat.add_le_add htA htC
  have hlogC_le :
      Real.log C_comb ≤
        ((sumC : ℝ) + (N1 : ℝ) * (q : ℝ)) * (∑ j : Fin k, Real.log (B_arch j)) +
          ((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 * (D : ℝ) + 2 * (k : ℝ)) * (N1 : ℝ) +
          (k : ℝ) * (28 * (D : ℝ) + 3 * (k : ℝ)) * (N1 : ℝ) := by
    dsimp only [C_comb]
    have hB_prod_pos : 0 < ∏ j : Fin k, (B_arch j) ^ sumK :=
      Finset.prod_pos fun j _ => pow_pos (zero_lt_one.trans_le (hB_one j)) _
    rw [Real.log_mul (by positivity) hB_prod_pos.ne',
      Real.log_mul (pow_pos hN_rpos N).ne' (by positivity),
      Real.log_pow, Real.log_pow]
    have hlogB_prod :
        Real.log (∏ j : Fin k, (B_arch j) ^ sumK) =
          ((sumC : ℝ) + (N1 : ℝ) * (q : ℝ)) * ∑ j : Fin k, Real.log (B_arch j) := by
      rw [Real.log_prod fun j _ => (pow_pos (zero_lt_one.trans_le (hB_one j)) _).ne']
      simp_rw [Real.log_pow, hsumK_eq]
      rw [← Finset.mul_sum]
      push_cast; rfl
    rw [hlogB_prod]
    have hN_term : (N : ℝ) * Real.log (N : ℝ) ≤ (((3 * D + k) * N : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogN_le hN_rpos.le
      push_cast at this ⊢
      linarith
    have h2_term :
        ((N0 * (2 * K0 + 4 + k) + (k * N1) * (9 * K0 + 14 + 2 * k) : ℕ) : ℝ) * Real.log 2 ≤
          ((N0 * (2 * K0 + 4 + k) + (k * N1) * (9 * K0 + 14 + 2 * k) : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hlog2_le_one
        (Nat.cast_nonneg (N0 * (2 * K0 + 4 + k) + (k * N1) * (9 * K0 + 14 + 2 * k)))
    have hlin_real :
        (((3 * D + k) * N : ℕ) : ℝ) +
            ((N0 * (2 * K0 + 4 + k) + (k * N1) * (9 * K0 + 14 + 2 * k) : ℕ) : ℝ) ≤
          ((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 * (D : ℝ) + 2 * (k : ℝ)) * (N1 : ℝ) +
            (k : ℝ) * (28 * (D : ℝ) + 3 * (k : ℝ)) * (N1 : ℝ) := by
      have hcast :
          (((3 * D + k) * N + N0 * (2 * K0 + 4 + k) +
              (k * N1) * (9 * K0 + 14 + 2 * k) : ℕ) : ℝ) ≤
            (((m + 1) * 2 ^ m * (9 * D + 2 * k) * N1 +
              k * (28 * D + 3 * k) * N1 : ℕ) : ℝ) := by
        exact_mod_cast h_lin_nat
      push_cast at hcast ⊢
      linarith
    linarith
  -- 6. Divide by N1 * D
  have hN1_rpos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast hN1_pos
  have hN1D_pos : (0 : ℝ) < (N1 : ℝ) * (D : ℝ) := mul_pos hN1_rpos hD_pos
  have hstep_low :
      ((N1 : ℝ) * (D : ℝ) / 2) *
          ((∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j)) ≤
        (sumC : ℝ) *
          ((∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j)) :=
    mul_le_mul_of_nonneg_right hsumC_lower hG_pos.le
  have hstep_high :
      (sumC : ℝ) * ((∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j)) ≤
        (N1 : ℝ) * (∑ j : Fin k,
            Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) +
          n_K * (N1 : ℝ) * (q : ℝ) * (∑ j : Fin k, Real.log (B_arch j)) +
          n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 * (D : ℝ) + 2 * (k : ℝ)) * (N1 : ℝ) +
            (k : ℝ) * (28 * (D : ℝ) + 3 * (k : ℝ)) * (N1 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlogC_le hn_K_pos.le
    linarith
  have hdiv := div_le_div_of_nonneg_right (hstep_low.trans hstep_high) hN1D_pos.le
  have hlhs_eq :
      (((N1 : ℝ) * (D : ℝ) / 2) *
          ((∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j))) /
        ((N1 : ℝ) * (D : ℝ)) =
      ((∑ j : Fin k, G_center j) - n_K * ∑ j : Fin k, Real.log (B_arch j)) / 2 := by
    field_simp [hN1D_pos.ne']
  have hq_div_D : (q : ℝ) / (D : ℝ) = 1 / ((m : ℝ) + 1) := by
    have hDr : (D : ℝ) = ((m : ℝ) + 1) * (q : ℝ) := by
      dsimp only [D, paramD]; push_cast; ring
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.pos.ne'
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hDr]; field_simp [hq_ne, hm1_ne]
  have hrhs_eq :
      ((N1 : ℝ) * (∑ j : Fin k,
            Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) +
          n_K * (N1 : ℝ) * (q : ℝ) * (∑ j : Fin k, Real.log (B_arch j)) +
          n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 * (D : ℝ) + 2 * (k : ℝ)) * (N1 : ℝ) +
            (k : ℝ) * (28 * (D : ℝ) + 3 * (k : ℝ)) * (N1 : ℝ))) /
        ((N1 : ℝ) * (D : ℝ)) =
      (∑ j : Fin k, Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) / (D : ℝ) +
        n_K * (∑ j : Fin k, Real.log (B_arch j)) / ((m : ℝ) + 1) +
        n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 + 2 * (k : ℝ) / (D : ℝ)) +
          (k : ℝ) * (28 + 3 * (k : ℝ) / (D : ℝ))) := by
    have hN1_ne : (N1 : ℝ) ≠ 0 := hN1_rpos.ne'
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
    have h1 :
        ((N1 : ℝ) * (∑ j : Fin k,
              Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) +
            n_K * (N1 : ℝ) * (q : ℝ) * (∑ j : Fin k, Real.log (B_arch j)) +
            n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 * (D : ℝ) + 2 * (k : ℝ)) * (N1 : ℝ) +
              (k : ℝ) * (28 * (D : ℝ) + 3 * (k : ℝ)) * (N1 : ℝ))) /
          ((N1 : ℝ) * (D : ℝ)) =
        (∑ j : Fin k, Height.logHeight (casoratianPsi k m q v_vec (z j) (ϖ j))) / (D : ℝ) +
          n_K * (∑ j : Fin k, Real.log (B_arch j)) * ((q : ℝ) / (D : ℝ)) +
          n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 + 2 * (k : ℝ) / (D : ℝ)) +
            (k : ℝ) * (28 + 3 * (k : ℝ) / (D : ℝ))) := by
      field_simp [hN1_ne, hD_ne]
    rw [h1, hq_div_D]
    ring
  rwa [hlhs_eq, hrhs_eq] at hdiv

end TruthMines.AdelicCasoratianAndUniformAbc
