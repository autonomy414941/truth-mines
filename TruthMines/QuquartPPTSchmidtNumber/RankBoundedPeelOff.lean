import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality
import TruthMines.QuquartPPTSchmidtNumber.ConeSeparation
import TruthMines.QuquartPPTSchmidtNumber.LocalProjection
import TruthMines.QuquartPPTSchmidtNumber.DirectAndMapReductions
import TruthMines.QuquartPPTSchmidtNumber.ChoiPeelOff

/-!
# Sharp Rank-`≤ k` Peel-Off Persistence for `k`-Positive Maps and Pure-Image Rank Obstructions

Strengthens the Choi–Yang–Leung–Tang peel-off decomposition (Yang, Leung & Tang,
`arXiv:1603.03534`, Theorem 2.7; formalized in `ChoiPeelOff.lean`) in the low-output-rank regime
and derives unconditional complete-positivity theorems and pure-image rank obstructions for
**Yang–Leung–Tang Question 3.9** (`M_3(ℂ) → M_4(ℂ)`) and **Open Quantum Problems E35**
(`https://openquantumproblems.com/p/E35`, `M_4(ℂ) → M_4(ℂ)`):

## Main results
1. **Loewner Monotonicity of `HasOperatorRankAtMost` and Positive-Eigenvalue Count**
   (`card_pos_eigenvalues_le_of_le_posSemidef_hasOperatorRankAtMost`,
   `card_pos_eigenvalues_le_of_hasOperatorRankAtMost`,
   `hasOperatorRankAtMost_of_le_posSemidef`):
   if `0 ≤ B ≤ A` (`B.PosSemidef` and `(A - B).PosSemidef`) and `HasOperatorRankAtMost k A`, then
   `B` has at most `k` nonzero eigenvalues and satisfies `HasOperatorRankAtMost k B`.
2. **Sharp Rank-`≤ k` Peel-Off Persistence Theorem**
   (`choi_peelOff_preserves_kPositive_of_hasOperatorRankAtMost`,
   `choi_peelOff_kPositive_exact_of_hasOperatorRankAtMost`):
   whereas general Choi–Yang–Leung–Tang peeling drops `k`-positivity to `(k - 1)`-positivity
   (sharp at output rank `k + 1`, e.g., the reduction map `R_2 : M_3(ℂ) → M_3(ℂ)` at `k = 2`),
   **whenever `2 ≤ k` and `HasOperatorRankAtMost k (Φ (E_{p, p}))` (`p ∉ Set.range ι`), the
   peeled remainder `κ = congruenceMap (embedMatrix ι) (Φ - choiPeelMap Φ p)` retains full
   `k`-positivity (`IsKPositive k κ`)**.
3. **Unitary-Equivariant Pure-State Peeling and `E35` / Question 3.9 Consequences**
   (`unitary_peelOff_fin_succ`, `isCompletelyPositive_of_isKPositive_succ_rankAtMost`,
   `isCompletelyPositive_of_isTwoPositive_fin3_rankAtMost_two`,
   `isCompletelyPositive_of_isTwoPositive_fin4_two_orthog_rankAtMost_two`):
   * Every `k`-positive map `Φ : M_{k+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` (`2 ≤ k`) mapping at least one nonzero
     rank-`1` projection `pureProj v` to operator rank `≤ k` is **completely positive**; in
     particular (`k = 2`), any `2`-positive map `M_3(ℂ) →ₗ[ℂ] M_n(ℂ)` with a single rank-`≤ 2`
     nonzero pure-state output is completely positive (hence decomposable).
   * Every `2`-positive map `Φ : M_4(ℂ) →ₗ[ℂ] M_n(ℂ)` mapping **two orthogonal** nonzero pure
     states `pureProj v₁`, `pureProj v₂` (`star v₁ ⬝ᵥ v₂ = 0`) to operator rank `≤ 2` is
     **completely positive** (hence decomposable).
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Positive-eigenvalue cardinality and Loewner monotonicity of operator rank -/

private theorem unitary_mul_conjTranspose' {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    ((hA.eigenvectorUnitary : Matrix α α ℂ) * (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ = 1) ∧
      ((hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix α α ℂ) = 1) :=
  ⟨Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2,
   Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2⟩

private theorem spectral_decomp_eq' {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun a => (hA.eigenvalues a : ℂ)) *
      (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  have hspec := hA.spectral_theorem
  have hU : ((Unitary.conjStarAlgAut ℂ (Matrix α α ℂ)) hA.eigenvectorUnitary)
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) =
      (hA.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun a => (hA.eigenvalues a : ℂ)) *
        (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := rfl
  exact hspec.trans hU

theorem hasOperatorRankAtMost_smul {m : Type*} {d : ℕ} (c : ℂ)
    {Q : Matrix m m ℂ} (hQ : HasOperatorRankAtMost d Q) :
    HasOperatorRankAtMost d (c • Q) := by
  rcases hQ with ⟨u, v, hEq⟩
  refine ⟨fun a i => c * u a i, v, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, hEq i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- If `0 ≤ B ≤ A` (`B.PosSemidef` and `(A - B).PosSemidef`) and `HasOperatorRankAtMost k A`, then
`B` has at most `k` nonzero eigenvalues. -/
theorem card_pos_eigenvalues_le_of_le_posSemidef_hasOperatorRankAtMost
    {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {B A : Matrix n n ℂ} (hB : B.PosSemidef) (hBA : (A - B).PosSemidef)
    (hrank : HasOperatorRankAtMost k A) :
    (Finset.univ.filter (fun b : n => hB.1.eigenvalues b ≠ 0)).card ≤ k := by
  classical
  let S : Finset n := Finset.univ.filter (fun b : n => hB.1.eigenvalues b ≠ 0)
  change S.card ≤ k
  by_contra hnot
  have hk1 : k + 1 ≤ S.card := by omega
  let eS : Fin S.card ≃ {b : n // b ∈ S} :=
    (Equiv.cast (congr_arg Fin (Fintype.card_coe S).symm)).trans
      (Fintype.equivFin {b : n // b ∈ S}).symm
  let bIdx : Fin (k + 1) → n := fun q => (eS (Fin.castLE hk1 q)).1
  have hb_inj : Function.Injective bIdx := by
    intro q₁ q₂ hq
    have hsub : eS (Fin.castLE hk1 q₁) = eS (Fin.castLE hk1 q₂) := Subtype.ext hq
    exact (Fin.castLEEmb hk1).injective (eS.injective hsub)
  have hev_pos : ∀ q : Fin (k + 1), 0 < hB.1.eigenvalues (bIdx q) := by
    intro q
    have hmem : bIdx q ∈ S := (eS (Fin.castLE hk1 q)).2
    have hne : hB.1.eigenvalues (bIdx q) ≠ 0 := (Finset.mem_filter.mp hmem).2
    exact lt_of_le_of_ne (hB.eigenvalues_nonneg (bIdx q)) hne.symm
  let U : Matrix n n ℂ := (hB.1.eigenvectorUnitary : Matrix n n ℂ)
  obtain ⟨_, hUtU⟩ := unitary_mul_conjTranspose' hB.1
  let sInv : Fin (k + 1) → ℂ := fun q => (((Real.sqrt (hB.1.eigenvalues (bIdx q)))⁻¹ : ℝ) : ℂ)
  let E : Matrix n (Fin (k + 1)) ℂ := fun i q => sInv q * U i (bIdx q)
  have hUtE : ∀ (b : n) (q : Fin (k + 1)),
      (Uᴴ * E) b q = if b = bIdx q then sInv q else 0 := by
    intro b q
    have h1 : (Uᴴ * E) b q = sInv q * (Uᴴ * U) b (bIdx q) := by
      simp only [Matrix.mul_apply, E]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hUtU, Matrix.one_apply]
    split_ifs <;> simp
  have hEBE : Eᴴ * B * E = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
    have hBeq := spectral_decomp_eq' hB.1
    have hrew : Eᴴ * B * E =
        (Uᴴ * E)ᴴ * Matrix.diagonal (fun b => (hB.1.eigenvalues b : ℂ)) * (Uᴴ * E) := by
      conv_lhs => rw [hBeq]
      dsimp [U]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hrew]
    ext q₁ q₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hUtE, Matrix.diagonal_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (bIdx q₂)]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single (bIdx q₂)]
      · simp only [↓reduceIte]
        by_cases hq : q₁ = q₂
        · subst hq
          simp only [↓reduceIte, sInv]
          have hsq : Real.sqrt (hB.1.eigenvalues (bIdx q₁)) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (hev_pos q₁))
          have hmul : (Real.sqrt (hB.1.eigenvalues (bIdx q₁)))⁻¹ *
              hB.1.eigenvalues (bIdx q₁) *
              (Real.sqrt (hB.1.eigenvalues (bIdx q₁)))⁻¹ = 1 := by
            have hself := Real.mul_self_sqrt (le_of_lt (hev_pos q₁))
            field_simp [hsq]
            nlinarith
          simpa [Complex.star_def] using congr_arg (fun r : ℝ => (r : ℂ)) hmul
        · have hne : bIdx q₂ ≠ bIdx q₁ := fun h => hq (hb_inj h.symm)
          simp [hq, hne]
      · intro b _ hb; simp [hb]
      · intro h'; exact absurd (Finset.mem_univ (bIdx q₂)) h'
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd (Finset.mem_univ (bIdx q₂)) h'
  rcases hrank with ⟨u, v, hAeq⟩
  let F : Matrix n (Fin k) ℂ := fun i r => u r i
  let G : Matrix n (Fin k) ℂ := fun j r => v r j
  have hFG : A = F * Gᴴ := by
    ext i j
    rw [hAeq i j, Matrix.mul_apply]
    rfl
  let P : Matrix (Fin (k + 1)) (Fin k) ℂ := Eᴴ * F
  let Q : Matrix (Fin k) (Fin (k + 1)) ℂ := Gᴴ * E
  have hEAE : Eᴴ * A * E = P * Q := by
    rw [hFG]
    simp only [P, Q, Matrix.mul_assoc]
  have hAdj : ∀ (M : Matrix n n ℂ) (z : Fin (k + 1) → ℂ),
      star (E.mulVec z) ⬝ᵥ M.mulVec (E.mulVec z) = star z ⬝ᵥ (Eᴴ * M * E).mulVec z := by
    intro M z
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul']
    calc
      (∑ i : n, (∑ q₁ : Fin (k + 1), star (E i q₁) * star (z q₁)) *
        ∑ j : n, M i j * ∑ q₂ : Fin (k + 1), E j q₂ * z q₂)
          = ∑ i : n, ∑ q₁ : Fin (k + 1), ∑ j : n, ∑ q₂ : Fin (k + 1),
              star (z q₁) * (star (E i q₁) * M i j * E j q₂ * z q₂) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₂ _ => by ring
      _ = ∑ q₁ : Fin (k + 1), ∑ i : n, ∑ q₂ : Fin (k + 1), ∑ j : n,
            star (z q₁) * (star (E i q₁) * M i j * E j q₂ * z q₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₁ _ =>
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ q₁ : Fin (k + 1), ∑ q₂ : Fin (k + 1), ∑ j : n, ∑ i : n,
            star (z q₁) * (star (E i q₁) * M i j * E j q₂ * z q₂) := by
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_comm
      _ = ∑ q₁ : Fin (k + 1), star (z q₁) *
            ∑ q₂ : Fin (k + 1), (∑ j : n, (∑ i : n, star (E i q₁) * M i j) * E j q₂) * z q₂ := by
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  have hQ_inj : Function.Injective Q.mulVecLin := by
    intro x y hxy
    let z : Fin (k + 1) → ℂ := x - y
    have hQz : Q.mulVec z = 0 := by
      change Q.mulVecLin (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hnn := hBA.dotProduct_mulVec_nonneg (E.mulVec z)
    rw [hAdj (A - B) z] at hnn
    have hsub : Eᴴ * (A - B) * E = P * Q - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hEAE, hEBE]
    rw [hsub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hQz, Matrix.mulVec_zero,
      Matrix.one_mulVec, zero_sub, dotProduct_neg] at hnn
    have hnorm : star z ⬝ᵥ z = ∑ q : Fin (k + 1), ((Complex.normSq (z q) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hnorm] at hnn
    have hre : 0 ≤ -(∑ q : Fin (k + 1), Complex.normSq (z q)) := by
      have h1 := (Complex.nonneg_iff.mp hnn).1
      simpa using h1
    have hsum0 : (∑ q : Fin (k + 1), Complex.normSq (z q)) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _)
    have hz0 : z = 0 := by
      ext q
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun q' _ => Complex.normSq_nonneg _).mp hsum0 q
          (Finset.mem_univ q))
    exact sub_eq_zero.mp hz0
  have hfin := LinearMap.finrank_le_finrank_of_injective hQ_inj
  simp only [Module.finrank_fin_fun] at hfin
  omega

/-- Every positive semidefinite matrix `A` satisfying `HasOperatorRankAtMost k A` has at most `k`
nonzero eigenvalues. -/
theorem card_pos_eigenvalues_le_of_hasOperatorRankAtMost
    {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (hrank : HasOperatorRankAtMost k A) :
    (Finset.univ.filter (fun a : n => hA.1.eigenvalues a ≠ 0)).card ≤ k :=
  card_pos_eigenvalues_le_of_le_posSemidef_hasOperatorRankAtMost hA
    (by rw [sub_self]; exact Matrix.PosSemidef.zero) hrank

/-- Conversely, any positive semidefinite matrix `B` with at most `k` nonzero eigenvalues satisfies
`HasOperatorRankAtMost k B`. -/
theorem hasOperatorRankAtMost_of_posSemidef_card_pos_eigenvalues_le
    {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {B : Matrix n n ℂ} (hB : B.PosSemidef)
    (hcard : (Finset.univ.filter (fun b : n => hB.1.eigenvalues b ≠ 0)).card ≤ k) :
    HasOperatorRankAtMost k B := by
  classical
  let S : Finset n := Finset.univ.filter (fun b : n => hB.1.eigenvalues b ≠ 0)
  have ht : S.card ≤ k := hcard
  let eS : Fin S.card ≃ {b : n // b ∈ S} :=
    (Equiv.cast (congr_arg Fin (Fintype.card_coe S).symm)).trans
      (Fintype.equivFin {b : n // b ∈ S}).symm
  let U : Matrix n n ℂ := (hB.1.eigenvectorUnitary : Matrix n n ℂ)
  let u : Fin k → n → ℂ := fun r i =>
    if hr : r.1 < S.card then
      (Real.sqrt (hB.1.eigenvalues (eS ⟨r.1, hr⟩).1) : ℂ) * U i (eS ⟨r.1, hr⟩).1
    else 0
  refine ⟨u, u, fun i j => ?_⟩
  have hBeq := spectral_decomp_eq' hB.1
  have hBentry : B i j = ∑ b : n, (hB.1.eigenvalues b : ℂ) * U i b * star (U j b) := by
    conv_lhs => rw [hBeq]
    change ((U * Matrix.diagonal (fun a => (hB.1.eigenvalues a : ℂ)) * Uᴴ) i j) =
      ∑ b : n, (hB.1.eigenvalues b : ℂ) * U i b * (Uᴴ b j)
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]; ring
    · intro c _ hcb; simp [hcb]
    · intro h'; exact absurd (Finset.mem_univ b) h'
  have hS_sum : (∑ b : n, (hB.1.eigenvalues b : ℂ) * U i b * star (U j b)) =
      ∑ b ∈ S, (hB.1.eigenvalues b : ℂ) * U i b * star (U j b) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : n => hB.1.eigenvalues b ≠ 0)]
    change (∑ b ∈ S, _) + (∑ b ∈ Finset.univ.filter (fun b : n => ¬ hB.1.eigenvalues b ≠ 0), _) = _
    have hzero : (∑ b ∈ Finset.univ.filter (fun b : n => ¬ hB.1.eigenvalues b ≠ 0),
        (hB.1.eigenvalues b : ℂ) * U i b * star (U j b)) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb0 : hB.1.eigenvalues b = 0 := not_not.mp (Finset.mem_filter.mp hb).2
      simp [hb0]
    rw [hzero, add_zero]
  rw [hBentry, hS_sum]
  let emb : Fin S.card ↪ Fin k := Fin.castLEEmb ht
  have hsplit : (∑ r : Fin k, u r i * star (u r j)) =
      ∑ r ∈ Finset.univ.image emb, u r i * star (u r j) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => ?_
    have hge : ¬ r.1 < S.card := by
      intro hlt
      exact hnot (Finset.mem_image.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [u, hge]
  rw [hsplit, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
  have hcoe : (∑ b ∈ S, (hB.1.eigenvalues b : ℂ) * U i b * star (U j b)) =
      ∑ q : Fin S.card, (hB.1.eigenvalues (eS q).1 : ℂ) * U i (eS q).1 * star (U j (eS q).1) := by
    rw [← Finset.sum_coe_sort S]
    exact (eS.sum_comp (fun x : {b : n // b ∈ S} =>
      (hB.1.eigenvalues x.1 : ℂ) * U i x.1 * star (U j x.1))).symm
  rw [hcoe]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hlt : (emb q).1 < S.card := q.2
  have hq : (⟨(emb q).1, hlt⟩ : Fin S.card) = q := Fin.ext rfl
  have hu_i : u (emb q) i =
      (Real.sqrt (hB.1.eigenvalues (eS q).1) : ℂ) * U i (eS q).1 := by
    simp [u, hlt, hq]
  have hu_j : u (emb q) j =
      (Real.sqrt (hB.1.eigenvalues (eS q).1) : ℂ) * U j (eS q).1 := by
    simp [u, hlt, hq]
  rw [hu_i, hu_j]
  have hsq : ((Real.sqrt (hB.1.eigenvalues (eS q).1) : ℂ) *
      star (Real.sqrt (hB.1.eigenvalues (eS q).1) : ℂ)) =
      (hB.1.eigenvalues (eS q).1 : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt (hB.eigenvalues_nonneg (eS q).1)
  symm
  calc
    (Real.sqrt (hB.1.eigenvalues (eS q).1) : ℂ) * U i (eS q).1 *
        star ((Real.sqrt (hB.1.eigenvalues (eS q).1) : ℂ) * U j (eS q).1)
        = ((Real.sqrt (hB.1.eigenvalues (eS q).1) : ℂ) *
            star (Real.sqrt (hB.1.eigenvalues (eS q).1) : ℂ)) *
          U i (eS q).1 * star (U j (eS q).1) := by
          rw [star_mul']; ring
    _ = (hB.1.eigenvalues (eS q).1 : ℂ) * U i (eS q).1 * star (U j (eS q).1) := by
          rw [hsq]

/-- **Loewner Monotonicity of `HasOperatorRankAtMost`**: if `0 ≤ B ≤ A` (`B.PosSemidef` and
`(A - B).PosSemidef`) and `HasOperatorRankAtMost k A`, then `HasOperatorRankAtMost k B`. -/
theorem hasOperatorRankAtMost_of_le_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {B A : Matrix n n ℂ} (hB : B.PosSemidef) (hBA : (A - B).PosSemidef)
    (hrank : HasOperatorRankAtMost k A) :
    HasOperatorRankAtMost k B :=
  hasOperatorRankAtMost_of_posSemidef_card_pos_eigenvalues_le hB
    (card_pos_eigenvalues_le_of_le_posSemidef_hasOperatorRankAtMost hB hBA hrank)

/-! ### Section 2: Sharp rank-`≤ k` peel-off persistence for `k`-positive maps -/

/-- By finite pigeonhole against the roots of `(-M).charpoly`, every open interval `(0, δ)`
(`0 < δ`) contains a real shift `ε ∈ (0, δ)` for which `M + (ε : ℂ) • 1` is nonsingular. -/
private theorem exists_pos_lt_isUnit_det_add_smul_one {t : ℕ}
    (M : Matrix (Fin t) (Fin t) ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      IsUnit (M + (ε : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)).det := by
  classical
  let P : Polynomial ℂ := (-M).charpoly
  have hP_ne : P ≠ 0 := (Matrix.charpoly_monic (-M)).ne_zero
  let R : Finset ℂ := P.roots.toFinset
  let f : Fin (R.card + 1) → ℝ := fun m => δ / ((m.1 : ℝ) + 2)
  let fc : Fin (R.card + 1) → ℂ := fun m => (f m : ℂ)
  have hfc_inj : Function.Injective fc := by
    intro m₁ m₂ hm
    have hre : δ / ((m₁.1 : ℝ) + 2) = δ / ((m₂.1 : ℝ) + 2) := Complex.ofReal_injective hm
    have hd₁ : (0 : ℝ) < (m₁.1 : ℝ) + 2 := by positivity
    have hd₂ : (0 : ℝ) < (m₂.1 : ℝ) + 2 := by positivity
    have hcross : δ * ((m₂.1 : ℝ) + 2) = δ * ((m₁.1 : ℝ) + 2) :=
      (div_eq_div_iff (ne_of_gt hd₁) (ne_of_gt hd₂)).mp hre
    have heqR : (m₁.1 : ℝ) = (m₂.1 : ℝ) := by
      have := mul_left_cancel₀ (ne_of_gt hδ) hcross
      linarith
    exact Fin.ext (Nat.cast_injective heqR)
  have hnot_sub : ¬ (Finset.univ.image fc ⊆ R) := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective Finset.univ hfc_inj, Finset.card_fin] at hcard
    omega
  obtain ⟨x, hx_im, hx_notR⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx_im
  refine ⟨f m, ?_, ?_, ?_⟩
  · dsimp [f]; positivity
  · dsimp [f]
    have hd : (1 : ℝ) < (m.1 : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
      linarith
    exact div_lt_self hδ hd
  · have hnot_root : ¬ P.IsRoot (fc m) := by
      intro hroot
      apply hx_notR
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact hroot
    have heval_ne : P.eval (fc m) ≠ 0 := by
      rwa [Polynomial.IsRoot.def] at hnot_root
    rw [isUnit_iff_ne_zero]
    have hchar : P.eval (fc m) = (M + ((f m : ℝ) : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)).det := by
      dsimp [P, fc]
      rw [Matrix.eval_charpoly]
      congr 1
      ext q₁ q₂
      by_cases hq : q₁ = q₂
      · subst hq; simp; ring
      · simp [Matrix.scalar, hq]
    rwa [← hchar]

private theorem mul_psdPseudoInv_mulVec_eq_sum_filter
    {n : Type*} [Fintype n] [DecidableEq n]
    {App : Matrix n n ℂ} (hApp : App.PosSemidef) (y : n → ℂ) :
    let U : Matrix n n ℂ := (hApp.1.eigenvectorUnitary : Matrix n n ℂ)
    (App * psdPseudoInv App).mulVec y = fun i =>
      ∑ a ∈ Finset.univ.filter (fun a : n => hApp.1.eigenvalues a ≠ 0),
        (∑ j : n, star (U j a) * y j) * U i a := by
  classical
  intro U
  obtain ⟨_, hUtU⟩ := unitary_mul_conjTranspose' hApp.1
  have hAeq := spectral_decomp_eq' hApp.1
  let d₁ : n → ℂ := fun a => (hApp.1.eigenvalues a : ℂ)
  let d₂ : n → ℂ := fun a =>
    ((if hApp.1.eigenvalues a = 0 then (0 : ℝ) else (hApp.1.eigenvalues a)⁻¹ : ℝ) : ℂ)
  have hPdef : psdPseudoInv App = U * Matrix.diagonal d₂ * Uᴴ := by
    unfold psdPseudoInv; simp [hApp.1, U, d₂]
  have hAP : App * psdPseudoInv App =
      U * Matrix.diagonal (fun a => if hApp.1.eigenvalues a = 0 then (0 : ℂ) else 1) * Uᴴ := by
    rw [hPdef]
    conv_lhs => rw [hAeq]
    change (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) = _
    calc
      (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
          = U * Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂ * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun a => if hApp.1.eigenvalues a = 0 then (0 : ℂ) else 1) * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            refine congr_arg Matrix.diagonal (funext fun a => ?_)
            dsimp [d₁, d₂]
            split_ifs with h0
            · simp [h0]
            · exact_mod_cast mul_inv_cancel₀ h0
  rw [hAP]
  ext i
  have hLHS : ((U * Matrix.diagonal (fun a => if hApp.1.eigenvalues a = 0 then (0 : ℂ) else 1) *
      Uᴴ).mulVec y) i =
      ∑ a : n, (if hApp.1.eigenvalues a = 0 then (0 : ℂ) else 1) *
        (∑ j : n, star (U j a) * y j) * U i a := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]
    calc
      (∑ j : n, (∑ a : n, (∑ c : n, U i c *
          (if c = a then if hApp.1.eigenvalues c = 0 then (0 : ℂ) else 1 else 0)) *
          star (U j a)) * y j)
          = ∑ j : n, ∑ a : n, U i a *
              (if hApp.1.eigenvalues a = 0 then (0 : ℂ) else 1) * star (U j a) * y j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 2
            rw [Finset.sum_eq_single a]
            · simp
            · intro c _ hca; simp [hca]
            · intro h'; exact absurd (Finset.mem_univ a) h'
      _ = ∑ a : n, (if hApp.1.eigenvalues a = 0 then (0 : ℂ) else 1) *
            (∑ j : n, star (U j a) * y j) * U i a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : n => hApp.1.eigenvalues a ≠ 0)]
  have h1 : (∑ a ∈ Finset.univ.filter (fun a : n => hApp.1.eigenvalues a ≠ 0),
      (if hApp.1.eigenvalues a = 0 then (0 : ℂ) else 1) *
        (∑ j : n, star (U j a) * y j) * U i a) =
      ∑ a ∈ Finset.univ.filter (fun a : n => hApp.1.eigenvalues a ≠ 0),
        (∑ j : n, star (U j a) * y j) * U i a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : hApp.1.eigenvalues a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp [hne]
  have h2 : (∑ a ∈ Finset.univ.filter (fun a : n => ¬ hApp.1.eigenvalues a ≠ 0),
      (if hApp.1.eigenvalues a = 0 then (0 : ℂ) else 1) *
        (∑ j : n, star (U j a) * y j) * U i a) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have h0 : hApp.1.eigenvalues a = 0 := not_not.mp (Finset.mem_filter.mp ha).2
    simp [h0]
  rw [h1, h2, add_zero]

/-- Spectral perturbation-and-inversion lemma for a positive semidefinite operator `App` of rank at
most `k`: given any `k`-tuple `v : Fin k → n → ℂ`, there is a fixed perturbation family
`s : Fin k → n → ℂ` such that every interval `(0, δ)` contains `ε ∈ (0, δ)` for which
`{App (v_r + ε s_r)}_{r : Fin k}` spans `Range(App)`. -/
private theorem posSemidef_range_basis_solve
    {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {App : Matrix n n ℂ} (hApp : App.PosSemidef) (hrank : HasOperatorRankAtMost k App)
    (v : Fin k → n → ℂ) :
    ∃ s : Fin k → n → ℂ, ∀ {δ : ℝ}, 0 < δ →
      ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
        ∀ w : n → ℂ, (App * psdPseudoInv App).mulVec w = w →
          ∃ z : Fin k → ℂ,
            App.mulVec (∑ r : Fin k, z r • (v r + (ε : ℂ) • s r)) = w := by
  classical
  let S : Finset n := Finset.univ.filter (fun a : n => hApp.1.eigenvalues a ≠ 0)
  obtain ⟨t, ht, ⟨eS⟩⟩ : ∃ (t : ℕ), t ≤ k ∧ Nonempty (Fin t ≃ {a : n // a ∈ S}) :=
    ⟨S.card, card_pos_eigenvalues_le_of_hasOperatorRankAtMost hApp hrank,
      ⟨(Equiv.cast (congr_arg Fin (Fintype.card_coe S).symm)).trans
        (Fintype.equivFin {a : n // a ∈ S}).symm⟩⟩
  obtain ⟨U, hU_eq⟩ : ∃ U : Matrix n n ℂ, U = (hApp.1.eigenvectorUnitary : Matrix n n ℂ) :=
    ⟨_, rfl⟩
  have hUtU : Uᴴ * U = 1 := by
    rw [hU_eq]; exact (unitary_mul_conjTranspose' hApp.1).2
  let b : Fin t → n → ℂ := fun q i => U i (eS q).1
  let evPos : Fin t → ℝ := fun q => hApp.1.eigenvalues (eS q).1
  have hev_ne : ∀ q : Fin t, evPos q ≠ 0 :=
    fun q => (Finset.mem_filter.mp (eS q).2).2
  have hb_orth : ∀ q₁ q₂ : Fin t,
      star (b q₁) ⬝ᵥ b q₂ = if q₁ = q₂ then (1 : ℂ) else 0 := by
    intro q₁ q₂
    have hentry : star (b q₁) ⬝ᵥ b q₂ = (Uᴴ * U) (eS q₁).1 (eS q₂).1 := by
      simp [dotProduct, Matrix.mul_apply, b]
    rw [hentry, hUtU, Matrix.one_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp
    · have hne : (eS q₁).1 ≠ (eS q₂).1 := fun h => hq (eS.injective (Subtype.ext h))
      simp [hq, hne]
  have hApp_b : ∀ q : Fin t, App.mulVec (b q) = (evPos q : ℂ) • b q := by
    intro q
    have hAeq : App = U * Matrix.diagonal (fun a => (hApp.1.eigenvalues a : ℂ)) * Uᴴ := by
      rw [hU_eq]; exact spectral_decomp_eq' hApp.1
    have hUb : Uᴴ.mulVec (b q) = Pi.single (eS q).1 (1 : ℂ) := by
      ext a
      have h1 : Uᴴ.mulVec (b q) a = (Uᴴ * U) a (eS q).1 := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, b]
      rw [h1, hUtU, Matrix.one_apply, Pi.single_apply]
    conv_lhs => rw [hAeq]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUb]
    have hdiag : (Matrix.diagonal (fun a => (hApp.1.eigenvalues a : ℂ))).mulVec
        (Pi.single (eS q).1 (1 : ℂ)) = (evPos q : ℂ) • Pi.single (eS q).1 (1 : ℂ) := by
      ext a
      by_cases ha : a = (eS q).1
      · simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, evPos, ha]
      · simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, evPos, ha]
    rw [hdiag, Matrix.mulVec_smul]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, b]
  have hProj_expand : ∀ y : n → ℂ,
      (App * psdPseudoInv App).mulVec y = ∑ q : Fin t, (star (b q) ⬝ᵥ y) • b q := by
    intro y
    rw [mul_psdPseudoInv_mulVec_eq_sum_filter hApp y]
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, ← hU_eq]
    change (∑ a ∈ S, (∑ j : n, star (U j a) * y j) * U i a) = _
    rw [← Finset.sum_coe_sort S]
    exact (eS.sum_comp (fun x : {a : n // a ∈ S} =>
      (∑ j : n, star (U j x.1) * y j) * U i x.1)).symm
  let emb : Fin t ↪ Fin k := Fin.castLEEmb ht
  let s : Fin k → n → ℂ := fun r =>
    if hr : r.1 < t then (((evPos ⟨r.1, hr⟩)⁻¹ : ℝ) : ℂ) • b ⟨r.1, hr⟩ else 0
  let M : Matrix (Fin t) (Fin t) ℂ := fun q q' =>
    star (b q) ⬝ᵥ App.mulVec (v (emb q'))
  refine ⟨s, fun {δ} hδ => ?_⟩
  obtain ⟨ε, hε_pos, hε_lt, hdet⟩ := exists_pos_lt_isUnit_det_add_smul_one M hδ
  let Mε : Matrix (Fin t) (Fin t) ℂ :=
    M + (ε : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)
  refine ⟨ε, hε_pos, hε_lt, fun w hw => ?_⟩
  let c : Fin t → ℂ := fun q => star (b q) ⬝ᵥ w
  let zSub : Fin t → ℂ := Mε⁻¹.mulVec c
  let z : Fin k → ℂ := fun r => if hr : r.1 < t then zSub ⟨r.1, hr⟩ else 0
  refine ⟨z, ?_⟩
  have hsum_emb : (∑ r : Fin k, z r • (v r + (ε : ℂ) • s r)) =
      ∑ q' : Fin t, zSub q' • (v (emb q') + (ε : ℂ) • s (emb q')) := by
    have hsub : (∑ r : Fin k, z r • (v r + (ε : ℂ) • s r)) =
        ∑ r ∈ Finset.univ.image emb, z r • (v r + (ε : ℂ) • s r) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => ?_
      have hge : ¬ r.1 < t := fun hlt =>
        hnot (Finset.mem_image.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [z, hge]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
    refine Finset.sum_congr rfl fun q' _ => ?_
    have hlt : (emb q').1 < t := q'.2
    have hq' : (⟨(emb q').1, hlt⟩ : Fin t) = q' := Fin.ext rfl
    simp [z, hlt, hq']
  rw [hsum_emb, Matrix.mulVec_sum]
  have hs_emb : ∀ q' : Fin t, App.mulVec (s (emb q')) = b q' := by
    intro q'
    have hlt : (emb q').1 < t := q'.2
    have hq' : (⟨(emb q').1, hlt⟩ : Fin t) = q' := Fin.ext rfl
    have hs_eq : s (emb q') = (((evPos q')⁻¹ : ℝ) : ℂ) • b q' := by
      simp [s, hlt, hq']
    rw [hs_eq, Matrix.mulVec_smul, hApp_b q', smul_smul]
    have hmul : (((evPos q')⁻¹ : ℝ) : ℂ) * (evPos q' : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (hev_ne q')
    rw [hmul, one_smul]
  have hv_expand : ∀ q' : Fin t,
      App.mulVec (v (emb q') + (ε : ℂ) • s (emb q')) =
        ∑ q : Fin t, Mε q q' • b q := by
    intro q'
    let y : n → ℂ := App.mulVec (v (emb q') + (ε : ℂ) • s (emb q'))
    have hy_fix : (App * psdPseudoInv App).mulVec y = y := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, self_mul_psdPseudoInv_mul_self hApp.1]
    conv_lhs => change y; rw [← hy_fix, hProj_expand y]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    dsimp [y]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hs_emb q', dotProduct_add, dotProduct_smul,
      hb_orth q q']
    change _ = M q q' + ((ε : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)) q q'
    dsimp [M]
    by_cases hq : q = q'
    · subst hq; simp
    · simp [hq]
  calc
    (∑ q' : Fin t, App.mulVec (zSub q' • (v (emb q') + (ε : ℂ) • s (emb q'))))
        = ∑ q' : Fin t, ∑ q : Fin t, (zSub q' * Mε q q') • b q := by
          refine Finset.sum_congr rfl fun q' _ => ?_
          rw [Matrix.mulVec_smul, hv_expand q', Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => by rw [smul_smul]
    _ = ∑ q : Fin t, (Mε.mulVec zSub q) • b q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          simp [Matrix.mulVec, dotProduct, mul_comm]
    _ = ∑ q : Fin t, c q • b q := by
          have hMz : Mε.mulVec zSub = c := by
            dsimp [zSub]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mε hdet, Matrix.one_mulVec]
          rw [hMz]
    _ = w := by
          have hw_exp := hProj_expand w
          rw [hw] at hw_exp
          exact hw_exp.symm

/-- **Sharp Rank-`≤ k` Peel-Off Persistence Theorem**:
for any `k`-positive linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` with `2 ≤ k`, any coordinate `p : m`,
and any injection `ι : m' ↪ m` avoiding `p` (`p ∉ Set.range ι`), if `Φ (E_{p, p})` has operator
rank at most `k` (`HasOperatorRankAtMost k (Φ (Matrix.single p p 1))`), then the Choi-peeled
restriction `κ := congruenceMap (embedMatrix ι) (Φ - choiPeelMap Φ p)` retains **full
`k`-positivity** (`IsKPositive k κ`). -/
theorem choi_peelOff_preserves_kPositive_of_hasOperatorRankAtMost
    {m' m n : Type*} [Fintype m'] [Fintype m] [Fintype n]
    [DecidableEq m'] [DecidableEq m] [DecidableEq n]
    {k : ℕ} (hk : 2 ≤ k) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (p : m) (ι : m' ↪ m)
    (hp_not : p ∉ Set.range ι)
    (hrank : HasOperatorRankAtMost k (Φ (Matrix.single p p 1))) :
    IsKPositive k (congruenceMap (embedMatrix ι) (Φ - choiPeelMap Φ p)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  let κ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n n ℂ :=
    congruenceMap (embedMatrix ι) (Φ - choiPeelMap Φ p)
  change IsKPositive k κ
  rw [isKPositive_iff_choiMatrix_dotProduct_nonneg]
  intro ψ' hSR'
  let App : Matrix n n ℂ := Φ (Matrix.single p p 1)
  let Pin : Matrix n n ℂ := psdPseudoInv App
  have hApp : App.PosSemidef := apply_single_self_posSemidef_of_isKPositive hk1 hΦ p
  let Cpeel : Matrix (m × n) (m × n) ℂ := choiMatrix (choiPeelMap Φ p)
  let ΔC : Matrix (m × n) (m × n) ℂ := choiMatrix Φ - Cpeel
  have hEmbedSingle : ∀ x₁ x₂ : m',
      embedMatrix ι * Matrix.single x₁ x₂ (1 : ℂ) * (embedMatrix ι)ᴴ =
        Matrix.single (ι x₁) (ι x₂) (1 : ℂ) := by
    intro x₁ x₂
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, embedMatrix,
      apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single x₂]
    · rw [Finset.sum_eq_single x₁]
      · by_cases h1 : i₁ = ι x₁ <;> by_cases h2 : i₂ = ι x₂ <;> simp [h1, h2, eq_comm]
      · intro y _ hy; simp [hy.symm]
      · intro h'; exact absurd (Finset.mem_univ x₁) h'
    · intro y _ hy
      have h0 : (∑ j : m', (if ι j = i₁ then (1 : ℂ) else 0) *
          (if x₁ = j ∧ x₂ = y then (1 : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hy.symm]
      rw [h0, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ x₂) h'
  have hChoiκ : ∀ (x₁ x₂ : m') (b₁ b₂ : n),
      choiMatrix κ (x₁, b₁) (x₂, b₂) = ΔC (ι x₁, b₁) (ι x₂, b₂) := by
    intro x₁ x₂ b₁ b₂
    change (Φ - choiPeelMap Φ p)
        (embedMatrix ι * Matrix.single x₁ x₂ 1 * (embedMatrix ι)ᴴ) b₁ b₂ = _
    rw [hEmbedSingle]
    rfl
  have hΔC_herm : ΔC.IsHermitian := by
    have h1 : (choiMatrix Φ).IsHermitian := isHermitian_choiMatrix_of_isKPositive hk1 hΦ
    have h2 : Cpeel.IsHermitian :=
      ((isCompletelyPositive_iff_choiMatrix_posSemidef _).mp
        (isCompletelyPositive_choiPeelMap hk1 hΦ p)).1
    exact h1.sub h2
  have hκ_herm : (choiMatrix κ).IsHermitian := by
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    change star (choiMatrix κ (x₂, b₂) (x₁, b₁)) = choiMatrix κ (x₁, b₁) (x₂, b₂)
    rw [hChoiκ, hChoiκ]
    exact congr_fun (congr_fun hΔC_herm.eq (ι x₁, b₁)) (ι x₂, b₂)
  have hκ_im : (star ψ' ⬝ᵥ (choiMatrix κ).mulVec ψ').im = 0 := by
    have hconj : star (star ψ' ⬝ᵥ (choiMatrix κ).mulVec ψ') =
        star ψ' ⬝ᵥ (choiMatrix κ).mulVec ψ' := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star]
      calc
        (∑ q₁ : m' × n, ψ' q₁ * ∑ q₂ : m' × n, star (choiMatrix κ q₁ q₂) * star (ψ' q₂))
            = ∑ q₁ : m' × n, ∑ q₂ : m' × n,
                star (ψ' q₂) * (choiMatrix κ q₂ q₁ * ψ' q₁) := by
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q₂ _ => by
                have h := congr_fun (congr_fun hκ_herm.eq q₂) q₁
                simp only [Matrix.conjTranspose_apply] at h
                rw [h]; ring
        _ = ∑ q₂ : m' × n, star (ψ' q₂) * ∑ q₁ : m' × n, choiMatrix κ q₂ q₁ * ψ' q₁ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₂ _ => (Finset.mul_sum _ _ _).symm
    have him := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  rw [Complex.nonneg_iff]
  refine ⟨?_, hκ_im.symm⟩
  by_contra hneg_re
  let η : ℝ := -(star ψ' ⬝ᵥ (choiMatrix κ).mulVec ψ').re
  have hη_pos : 0 < η := by dsimp [η]; linarith
  rcases hSR' with ⟨u', v, hψ'_eq⟩
  let u : Fin k → m → ℂ := fun r => (embedMatrix ι).mulVec (u' r)
  have hu_ι : ∀ (r : Fin k) (x : m'), u r (ι x) = u' r x := by
    intro r x
    simp only [u, Matrix.mulVec, dotProduct, embedMatrix]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have hne : ι y ≠ ι x := fun h => hy (ι.injective h)
      simp [hne]
    · intro h'; exact absurd (Finset.mem_univ x) h'
  have hu_not : ∀ (r : Fin k) (i : m), i ∉ Set.range ι → u r i = 0 := by
    intro r i hi
    simp only [u, Matrix.mulVec, dotProduct, embedMatrix]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : ι x ≠ i := fun h => hi ⟨x, h⟩
    simp [hne]
  have hu_p : ∀ r : Fin k, u r p = 0 := fun r => hu_not r p hp_not
  let ψ : m × n → ℂ := ∑ r : Fin k, vecTensor (u r) (v r)
  have hψ_ι : ∀ (x : m') (b : n), ψ (ι x, b) = ψ' (x, b) := by
    intro x b
    rw [hψ'_eq]
    simp [ψ, vecTensor_apply, hu_ι]
  have hψ_not : ∀ (i : m) (b : n), i ∉ Set.range ι → ψ (i, b) = 0 := by
    intro i b hi
    simp [ψ, vecTensor_apply, hu_not _ i hi]
  have hquad_lift : star ψ ⬝ᵥ ΔC.mulVec ψ = star ψ' ⬝ᵥ (choiMatrix κ).mulVec ψ' := by
    have hmul_ι : ∀ (x₁ : m') (b₁ : n),
        ΔC.mulVec ψ (ι x₁, b₁) = (choiMatrix κ).mulVec ψ' (x₁, b₁) := by
      intro x₁ b₁
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have hsub : (∑ i₂ : m, ∑ b₂ : n, ΔC (ι x₁, b₁) (i₂, b₂) * ψ (i₂, b₂)) =
          ∑ i₂ ∈ Finset.univ.image ι, ∑ b₂ : n, ΔC (ι x₁, b₁) (i₂, b₂) * ψ (i₂, b₂) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i₂ _ hnot => ?_
        have hnot' : i₂ ∉ Set.range ι := fun ⟨x, hx⟩ =>
          hnot (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
        exact Finset.sum_eq_zero fun b₂ _ => by rw [hψ_not i₂ b₂ hnot', mul_zero]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => ι.injective h)]
      refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [hChoiκ, hψ_ι]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    have hsub : (∑ i₁ : m, ∑ b₁ : n, star (ψ (i₁, b₁)) * ΔC.mulVec ψ (i₁, b₁)) =
        ∑ i₁ ∈ Finset.univ.image ι, ∑ b₁ : n, star (ψ (i₁, b₁)) * ΔC.mulVec ψ (i₁, b₁) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i₁ _ hnot => ?_
      have hnot' : i₁ ∉ Set.range ι := fun ⟨x, hx⟩ =>
        hnot (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
      exact Finset.sum_eq_zero fun b₁ _ => by rw [hψ_not i₁ b₁ hnot', star_zero, zero_mul]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => ι.injective h)]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
    rw [hψ_ι, hmul_ι]
  obtain ⟨s, hs_solve⟩ := posSemidef_range_basis_solve hApp hrank v
  let δψ : m × n → ℂ := ∑ r : Fin k, vecTensor (u r) (s r)
  let L₁ : ℝ := (star ψ ⬝ᵥ ΔC.mulVec δψ + star δψ ⬝ᵥ ΔC.mulVec ψ).re
  let L₂ : ℝ := (star δψ ⬝ᵥ ΔC.mulVec δψ).re
  let Bnd : ℝ := |L₁| + |L₂| + 1
  have hBnd_pos : 0 < Bnd := by
    have : 0 ≤ |L₁| + |L₂| := add_nonneg (abs_nonneg L₁) (abs_nonneg L₂)
    dsimp [Bnd]; linarith
  let δ : ℝ := min 1 (η / (2 * Bnd))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨ε, hε_pos, hε_lt, hε_solve⟩ := hs_solve hδ_pos
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_η : ε < η / (2 * Bnd) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  let vPert : Fin k → n → ℂ := fun r => v r + (ε : ℂ) • s r
  let ΨSub : m × n → ℂ := ∑ r : Fin k, vecTensor (u r) (vPert r)
  have hΨSub_eq : ΨSub = ψ + (ε : ℂ) • δψ := by
    ext ⟨i, b⟩
    simp only [ΨSub, ψ, δψ, vPert, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      vecTensor_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hΨSub_p : ∀ b : n, ΨSub (p, b) = 0 := by
    intro b
    simp [ΨSub, vecTensor_apply, hu_p]
  let wVec : (m × n → ℂ) → (n → ℂ) := fun Ξ =>
    ∑ j : m, (Φ (Matrix.single p j 1)).mulVec (fun b => Ξ (j, b))
  have hw_range : (App * Pin).mulVec (-(wVec ΨSub)) = -(wVec ΨSub) := by
    rw [Matrix.mulVec_neg, neg_inj]
    dsimp [wVec]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_mulVec]
    have hrow : App * Pin * Φ (Matrix.single p j 1) = Φ (Matrix.single p j 1) := by
      have := choiPeelMap_single_row hk hΦ p j
      rwa [choiPeelMap_single] at this
    rw [hrow]
  obtain ⟨z, hz_eq⟩ := hε_solve (-(wVec ΨSub)) hw_range
  let ξ : n → ℂ := ∑ r : Fin k, z r • vPert r
  let uPert : Fin k → m → ℂ := fun r => u r + z r • Pi.single p (1 : ℂ)
  let Ψ : m × n → ℂ := ∑ r : Fin k, vecTensor (uPert r) (vPert r)
  have hΨ_SR : HasSchmidtRankAtMost k Ψ := ⟨uPert, vPert, rfl⟩
  have hΨ_split : Ψ = ΨSub + vecTensor (Pi.single p (1 : ℂ)) ξ := by
    ext ⟨i, b⟩
    simp only [Ψ, ΨSub, ξ, uPert, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      vecTensor_apply, Pi.single_apply, smul_eq_mul]
    by_cases hip : i = p
    · subst hip
      simp [hu_p]
    · simp [hip]
  have hwΨ_zero : wVec Ψ = 0 := by
    have hw_split : wVec Ψ = wVec ΨSub + App.mulVec ξ := by
      dsimp [wVec]
      have h1 : ∀ j : m, j ≠ p →
          (fun b => Ψ (j, b)) = (fun b => ΨSub (j, b)) := by
        intro j hjp
        ext b
        rw [hΨ_split]
        simp [vecTensor_apply, hjp]
      have h2 : (fun b => Ψ (p, b)) = ξ := by
        ext b
        rw [hΨ_split]
        simp [hΨSub_p b, vecTensor_apply]
      have h3 : (fun b => ΨSub (p, b)) = 0 := funext hΨSub_p
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      rw [h2, h3, Matrix.mulVec_zero, zero_add]
      have hsum_eq :
          (∑ j ∈ Finset.univ.erase p, (Φ (Matrix.single p j 1)).mulVec (fun b => Ψ (j, b))) =
          ∑ j ∈ Finset.univ.erase p, (Φ (Matrix.single p j 1)).mulVec (fun b => ΨSub (j, b)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [h1 j (Finset.ne_of_mem_erase hj)]
      rw [hsum_eq, add_comm]
    rw [hw_split, hz_eq, add_neg_cancel]
  have hCpeel_zero : Cpeel.mulVec Ψ = 0 := by
    ext ⟨i, a⟩
    have hentry : Cpeel.mulVec Ψ (i, a) =
        ((Φ (Matrix.single i p 1) * Pin).mulVec (wVec Ψ)) a := by
      simp only [Cpeel, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, choiMatrix_apply,
        choiPeelMap_single, wVec, Finset.sum_apply, Matrix.mul_apply]
      calc
        (∑ j : m, ∑ b : n,
          (∑ d : n, (∑ c : n, Φ (Matrix.single i p 1) a c * Pin c d) *
            Φ (Matrix.single p j 1) d b) * Ψ (j, b))
            = ∑ j : m, ∑ d : n,
                (∑ c : n, Φ (Matrix.single i p 1) a c * Pin c d) *
                  (∑ b : n, Φ (Matrix.single p j 1) d b * Ψ (j, b)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              calc
                (∑ b : n, (∑ d : n, _) * Ψ (j, b))
                    = ∑ b : n, ∑ d : n,
                        (∑ c : n, Φ (Matrix.single i p 1) a c * Pin c d) *
                          (Φ (Matrix.single p j 1) d b * Ψ (j, b)) := by
                      refine Finset.sum_congr rfl fun b _ => ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun d _ => by ring
                _ = ∑ d : n, _ := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ d : n, (∑ c : n, Φ (Matrix.single i p 1) a c * Pin c d) *
              ∑ j : m, ∑ b : n, Φ (Matrix.single p j 1) d b * Ψ (j, b) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    rw [hentry, hwΨ_zero, Matrix.mulVec_zero]
    rfl
  have hΔC_row : ∀ (a b : n) (j : m), ΔC (p, a) (j, b) = 0 := by
    intro a b j
    change Φ (Matrix.single p j 1) a b - choiPeelMap Φ p (Matrix.single p j 1) a b = 0
    rw [choiPeelMap_single_row hk hΦ p j, sub_self]
  have hΔC_col : ∀ (i : m) (a b : n), ΔC (i, a) (p, b) = 0 := by
    intro i a b
    change Φ (Matrix.single i p 1) a b - choiPeelMap Φ p (Matrix.single i p 1) a b = 0
    rw [choiPeelMap_single_col hk hΦ p i, sub_self]
  have hΔC_ann : ΔC.mulVec (vecTensor (Pi.single p (1 : ℂ)) ξ) = 0 := by
    ext ⟨i, a⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecTensor_apply,
      Pi.single_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hjp : j = p
    · rw [hjp]; simp [hΔC_col i a b]
    · simp [hjp]
  have hΔC_left_ann : ∀ Ξ : m × n → ℂ,
      star (vecTensor (Pi.single p (1 : ℂ)) ξ) ⬝ᵥ ΔC.mulVec Ξ = 0 := by
    intro Ξ
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, vecTensor_apply,
      Pi.single_apply, star_mul']
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases hip : i = p
    · rw [hip]
      have h0 : ΔC.mulVec Ξ (p, a) = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => by
          rw [hΔC_row a b j, zero_mul]
      rw [h0, mul_zero]
    · simp [hip]
  have hChoi_Ψ : star Ψ ⬝ᵥ (choiMatrix Φ).mulVec Ψ = star ΨSub ⬝ᵥ ΔC.mulVec ΨSub := by
    have hsplitC : choiMatrix Φ = ΔC + Cpeel := by dsimp [ΔC]; abel
    rw [hsplitC, Matrix.add_mulVec, dotProduct_add, hCpeel_zero, dotProduct_zero, add_zero]
    rw [hΨ_split, Matrix.mulVec_add, hΔC_ann, add_zero, star_add, add_dotProduct,
      hΔC_left_ann ΨSub, add_zero]
  have hquad_pert_re :
      (star ΨSub ⬝ᵥ ΔC.mulVec ΨSub).re = -η + ε * L₁ + ε ^ 2 * L₂ := by
    rw [hΨSub_eq]
    have hexp : star (ψ + (ε : ℂ) • δψ) ⬝ᵥ ΔC.mulVec (ψ + (ε : ℂ) • δψ) =
        star ψ ⬝ᵥ ΔC.mulVec ψ +
          (ε : ℂ) * (star ψ ⬝ᵥ ΔC.mulVec δψ + star δψ ⬝ᵥ ΔC.mulVec ψ) +
          (ε : ℂ) * ((ε : ℂ) * (star δψ ⬝ᵥ ΔC.mulVec δψ)) := by
      simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hexp, hquad_lift]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, η, L₁, L₂]
    ring
  have hΨ_neg : (star Ψ ⬝ᵥ (choiMatrix Φ).mulVec Ψ).re < 0 := by
    rw [hChoi_Ψ, hquad_pert_re]
    have h1 : ε * L₁ ≤ ε * |L₁| := mul_le_mul_of_nonneg_left (le_abs_self L₁) (le_of_lt hε_pos)
    have hε2_le : ε ^ 2 ≤ ε := by nlinarith
    have h2 : ε ^ 2 * L₂ ≤ ε * |L₂| := by
      calc
        ε ^ 2 * L₂ ≤ ε ^ 2 * |L₂| := mul_le_mul_of_nonneg_left (le_abs_self L₂) (sq_nonneg ε)
        _ ≤ ε * |L₂| := mul_le_mul_of_nonneg_right hε2_le (abs_nonneg L₂)
    have h3 : ε * |L₁| + ε * |L₂| < ε * Bnd := by
      dsimp [Bnd]; nlinarith
    have h4 : ε * Bnd < η / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * Bnd)).mp hε_lt_η
      linarith
    linarith
  have hΨ_nonneg :=
    ((isKPositive_iff_choiMatrix_dotProduct_nonneg k Φ).mp hΦ Ψ hΨ_SR)
  have hre_nonneg : 0 ≤ (star Ψ ⬝ᵥ (choiMatrix Φ).mulVec Ψ).re :=
    (Complex.nonneg_iff.mp hΨ_nonneg).1
  linarith

/-- Combined exact Choi–Yang–Leung–Tang peel-off decomposition in the rank-`≤ k` regime (`2 ≤ k`):
`Φ = choiPeelMap Φ p + trivialLift ι κ` with `choiPeelMap Φ p` completely positive and `κ`
retaining **full `k`-positivity**. -/
theorem choi_peelOff_kPositive_exact_of_hasOperatorRankAtMost
    {m' m n : Type*} [Fintype m'] [Fintype m] [Fintype n]
    [DecidableEq m'] [DecidableEq m] [DecidableEq n]
    {k : ℕ} (hk : 2 ≤ k) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (p : m) (ι : m' ↪ m)
    (hp_not : p ∉ Set.range ι) (hcover : ∀ i : m, i ≠ p → i ∈ Set.range ι)
    (hrank : HasOperatorRankAtMost k (Φ (Matrix.single p p 1))) :
    let κ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n n ℂ :=
      congruenceMap (embedMatrix ι) (Φ - choiPeelMap Φ p)
    IsCompletelyPositive (choiPeelMap Φ p) ∧
      choiPeelMap Φ p (Matrix.single p p 1) = Φ (Matrix.single p p 1) ∧
      IsKPositive k κ ∧
      Φ = choiPeelMap Φ p + trivialLift ι κ := by
  intro κ
  have hkr : (k - 1) + 1 = k := by omega
  have hr1 : 1 ≤ k - 1 := by omega
  have hΦ' : IsKPositive ((k - 1) + 1) Φ := hkr ▸ hΦ
  obtain ⟨hCP, hSelf, _, hEq⟩ := choi_peelOff_kPositive hr1 hΦ' p ι hcover
  exact ⟨hCP, hSelf,
    choi_peelOff_preserves_kPositive_of_hasOperatorRankAtMost hk hΦ p ι hp_not hrank, hEq⟩

/-! ### Section 3: Unitary-equivariant pure-state peeling and `E35` / Question 3.9 consequences -/

theorem isCompletelyPositive_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := by
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef] at hΦ hΨ ⊢
  rw [choiMatrix_add]
  exact hΦ.add hΨ

theorem isCompletelyPositive_of_isKPositive_self {k : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    {κ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hκ : IsKPositive k κ) :
    IsCompletelyPositive κ := by
  have h := (isKPositive_iff_forall_compressMap_isCompletelyPositive k κ).mp hκ
    (1 : Matrix (Fin k) (Fin k) ℂ)
  have h1 : compressMap (1 : Matrix (Fin k) (Fin k) ℂ) κ = κ := by
    ext Y j₁ j₂; simp [compressMap]
  rwa [h1] at h

theorem apply_pureProj_posSemidef_of_isKPositive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    {k : ℕ} (hk : 1 ≤ k) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (u : m → ℂ) :
    (Φ (pureProj u)).PosSemidef := by
  have h1 : IsKPositive 1 Φ := isKPositive_anti hk hΦ
  let ψ : Fin 1 × m → ℂ := fun q => u q.2
  have hAmp : (amplifiedMap 1 Φ (pureProj ψ)).PosSemidef := h1 (pureProj ψ) (pureProj_posSemidef ψ)
  have hSub : ((amplifiedMap 1 Φ (pureProj ψ)).submatrix (fun j : n => ((0 : Fin 1), j))
      (fun j : n => ((0 : Fin 1), j))).PosSemidef := hAmp.submatrix _
  have hEq : (amplifiedMap 1 Φ (pureProj ψ)).submatrix (fun j : n => ((0 : Fin 1), j))
      (fun j : n => ((0 : Fin 1), j)) = Φ (pureProj u) := by
    ext j₁ j₂
    change Φ (blockSlice (pureProj ψ) 0 0) j₁ j₂ = Φ (pureProj u) j₁ j₂
    rfl
  rwa [hEq] at hSub

private theorem not_mem_range_castSuccEmb_last (d : ℕ) :
    Fin.last d ∉ Set.range (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) := by
  rintro ⟨i, hi⟩
  have hval : i.1 = d := congr_arg Fin.val hi
  exact Nat.ne_of_lt i.2 hval

private theorem mem_range_castSuccEmb_of_ne_last' {d : ℕ} {i : Fin (d + 1)}
    (hi : i ≠ Fin.last d) :
    i ∈ Set.range (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) := by
  refine ⟨⟨i.1, ?_⟩, Fin.ext rfl⟩
  exact lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h => hi (Fin.ext h)

/-- Complex pseudo-reflection aligning `Pi.single (Fin.last d) 1` to the unit normalization of any
nonzero vector `v : Fin (d + 1) → ℂ`. -/
private theorem exists_unitary_mulVec_single_last {d : ℕ}
    {v : Fin (d + 1) → ℂ} (hv : v ≠ 0) :
    ∃ (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (nv : ℝ),
      0 < nv ∧
      U * Uᴴ = 1 ∧
      Uᴴ * U = 1 ∧
      U.mulVec (Pi.single (Fin.last d) (1 : ℂ)) = ((nv⁻¹ : ℝ) : ℂ) • v ∧
      U * Matrix.single (Fin.last d) (Fin.last d) (1 : ℂ) * Uᴴ =
        (((nv ^ 2)⁻¹ : ℝ) : ℂ) • pureProj v := by
  let s : ℝ := ∑ i : Fin (d + 1), Complex.normSq (v i)
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) ?_
    intro h0
    apply hv
    ext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h0.symm i
        (Finset.mem_univ i))
  let nv : ℝ := Real.sqrt s
  have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hs_pos
  have hnv_ne : nv ≠ 0 := ne_of_gt hnv_pos
  have hnv_sq : nv ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
  let e₀ : Fin (d + 1) → ℂ := Pi.single (Fin.last d) (1 : ℂ)
  let cInv : ℂ := ((nv⁻¹ : ℝ) : ℂ)
  let u₀ : Fin (d + 1) → ℂ := cInv • v
  have he₀_norm : star e₀ ⬝ᵥ e₀ = 1 := by
    simp [dotProduct, e₀, Pi.single_apply]
  have hu₀_norm : star u₀ ⬝ᵥ u₀ = 1 := by
    have hv_dot : star v ⬝ᵥ v = (s : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, s]
      norm_cast
    change star (cInv • v) ⬝ᵥ (cInv • v) = 1
    rw [star_smul, smul_dotProduct, dotProduct_smul, hv_dot, smul_eq_mul, smul_eq_mul]
    have hc : star cInv = ((nv⁻¹ : ℝ) : ℂ) := by
      dsimp [cInv]; simp
    rw [hc]
    dsimp [cInv]
    have h1 : nv⁻¹ * (nv⁻¹ * s) = 1 := by
      rw [← hnv_sq]
      field_simp [hnv_ne]
    exact_mod_cast h1
  have hsingle_pure : Matrix.single (Fin.last d) (Fin.last d) (1 : ℂ) = pureProj e₀ := by
    ext i j
    simp only [Matrix.single_apply, pureProj_apply, e₀, Pi.single_apply, apply_ite star,
      star_one, star_zero]
    by_cases hi : i = Fin.last d <;> by_cases hj : j = Fin.last d <;> simp [hi, hj, eq_comm]
  have hpure_u₀ : pureProj u₀ = (((nv ^ 2)⁻¹ : ℝ) : ℂ) • pureProj v := by
    change pureProj (cInv • v) = (((nv ^ 2)⁻¹ : ℝ) : ℂ) • pureProj v
    rw [pureProj_smul]
    have hns : Complex.normSq cInv = (nv ^ 2)⁻¹ := by
      dsimp [cInv]
      rw [Complex.normSq_ofReal]
      field_simp [hnv_ne]
    rw [hns]
  by_cases heu : e₀ = u₀
  · refine ⟨1, nv, hnv_pos, by simp, by simp, ?_, ?_⟩
    · rw [Matrix.one_mulVec]
      exact heu
    · rw [hsingle_pure, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, heu, hpure_u₀]
  · let w : Fin (d + 1) → ℂ := e₀ - u₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr heu
    have hw_norm_ne : star w ⬝ᵥ w ≠ 0 := by
      intro h0
      have hsum : (∑ i : Fin (d + 1), Complex.normSq (w i)) = 0 := by
        have h1 : star w ⬝ᵥ w = ∑ i : Fin (d + 1), ((Complex.normSq (w i) : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
        rw [h0] at h1
        exact_mod_cast h1.symm
      apply hw_ne
      ext i
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hsum i
          (Finset.mem_univ i))
    let β : ℂ := star w ⬝ᵥ e₀
    have hβ_add : β + star β = star w ⬝ᵥ w := by
      have hconj : star β = star e₀ ⬝ᵥ w := by
        dsimp [β]; simp [dotProduct, mul_comm]
      rw [hconj]
      dsimp [β, w]
      simp only [star_sub, sub_dotProduct, dotProduct_sub, he₀_norm, hu₀_norm]
      ring
    have hβ_ne : β ≠ 0 := fun h0 => hw_norm_ne (by rw [← hβ_add, h0, star_zero, add_zero])
    let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := 1 - β⁻¹ • pureProj w
    have hp_herm : (pureProj w)ᴴ = pureProj w := (pureProj_isHermitian w).eq
    have hp_sq : pureProj w * pureProj w = (β + star β) • pureProj w := by
      rw [hβ_add]
      ext i j
      simp only [Matrix.mul_apply, pureProj_apply, Matrix.smul_apply, dotProduct, Pi.star_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hUUh : U * Uᴴ = 1 := by
      have hcoef : β⁻¹ + (star β)⁻¹ - β⁻¹ * ((star β)⁻¹ * (β + star β)) = 0 := by
        have hβs : star β ≠ 0 := star_ne_zero.mpr hβ_ne
        field_simp [hβ_ne, hβs]; ring
      have hexp : U * Uᴴ =
          1 - (β⁻¹ + (star β)⁻¹ - β⁻¹ * ((star β)⁻¹ * (β + star β))) • pureProj w := by
        dsimp [U]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hp_herm]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp_sq, star_inv₀, Complex.star_def]
        module
      rw [hexp, hcoef, zero_smul, sub_zero]
    have hUhU : Uᴴ * U = 1 := by
      have hcoef : (star β)⁻¹ + β⁻¹ - (star β)⁻¹ * (β⁻¹ * (β + star β)) = 0 := by
        have hβs : star β ≠ 0 := star_ne_zero.mpr hβ_ne
        field_simp [hβ_ne, hβs]; ring
      have hexp : Uᴴ * U =
          1 - ((star β)⁻¹ + β⁻¹ - (star β)⁻¹ * (β⁻¹ * (β + star β))) • pureProj w := by
        dsimp [U]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hp_herm]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp_sq, star_inv₀, Complex.star_def]
        module
      rw [hexp, hcoef, zero_smul, sub_zero]
    have hUe₀ : U.mulVec e₀ = u₀ := by
      dsimp [U]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pureProj_mulVec]
      change e₀ - β⁻¹ • (β • w) = u₀
      rw [smul_smul, inv_mul_cancel₀ hβ_ne, one_smul]
      dsimp [w]; abel
    refine ⟨U, nv, hnv_pos, hUUh, hUhU, hUe₀, ?_⟩
    rw [hsingle_pure, mul_pureProj_mul_conjTranspose, hUe₀, hpure_u₀]

/-- **Unitary-Equivariant Rank-`≤ k` Pure-State Peel-Off Theorem**:
if `2 ≤ k`, `Φ : M_{d+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` is `k`-positive, and `v₁ : Fin (d + 1) → ℂ` (`v₁ ≠ 0`)
satisfies `HasOperatorRankAtMost k (Φ (pureProj v₁))`, then `Φ` decomposes via a unitary
`U : M_{d+1}(ℂ)` into a completely positive map `Ψ_CP` plus a unitary-conjugated `trivialLift` of
a **`k`-positive** map `κ : M_d(ℂ) →ₗ[ℂ] M_n(ℂ)`; furthermore, every vector `v₂` orthogonal to
`v₁` (`star v₁ ⬝ᵥ v₂ = 0`) pulls back to `w₂ : Fin d → ℂ` satisfying `0 ≤ κ (pureProj w₂) ≤ Φ (pureProj v₂)`. -/
theorem unitary_peelOff_fin_succ {d k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (hk : 2 ≤ k) {Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) {v₁ : Fin (d + 1) → ℂ} (hv₁ : v₁ ≠ 0)
    (hrank₁ : HasOperatorRankAtMost k (Φ (pureProj v₁))) :
    ∃ (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
      (Ψ_CP : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ)
      (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      IsCompletelyPositive Ψ_CP ∧
      IsKPositive k κ ∧
      Φ = Ψ_CP + congruenceMap Uᴴ (trivialLift Fin.castSuccEmb κ) ∧
      ∀ v₂ : Fin (d + 1) → ℂ, star v₁ ⬝ᵥ v₂ = 0 →
        let w₂ : Fin d → ℂ := fun i => (Uᴴ.mulVec v₂) i.castSucc
        (v₂ ≠ 0 → w₂ ≠ 0) ∧
          (κ (pureProj w₂)).PosSemidef ∧
          (Φ (pureProj v₂) - κ (pureProj w₂)).PosSemidef := by
  obtain ⟨U, nv, hnv_pos, hUUh, hUhU, hUe₀, hUsingle⟩ :=
    exists_unitary_mulVec_single_last hv₁
  let ΦU : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ := congruenceMap U Φ
  have hΦU_k : IsKPositive k ΦU := isKPositive_congruenceMap U hΦ
  have hΦU_rank : HasOperatorRankAtMost k (ΦU (Matrix.single (Fin.last d) (Fin.last d) 1)) := by
    have hEq : ΦU (Matrix.single (Fin.last d) (Fin.last d) 1) =
        (((nv ^ 2)⁻¹ : ℝ) : ℂ) • Φ (pureProj v₁) := by
      change Φ (U * Matrix.single (Fin.last d) (Fin.last d) 1 * Uᴴ) = _
      rw [hUsingle, map_smul]
    rw [hEq]
    exact hasOperatorRankAtMost_smul _ hrank₁
  obtain ⟨hPeelCP, _, hκ_k, hΦU_eq⟩ :=
    choi_peelOff_kPositive_exact_of_hasOperatorRankAtMost hk hΦU_k (Fin.last d) Fin.castSuccEmb
      (not_mem_range_castSuccEmb_last d) (fun _ hi => mem_range_castSuccEmb_of_ne_last' hi)
      hΦU_rank
  let κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ :=
    congruenceMap (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))
      (ΦU - choiPeelMap ΦU (Fin.last d))
  let Ψ_CP : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ :=
    congruenceMap Uᴴ (choiPeelMap ΦU (Fin.last d))
  have hΨ_CP : IsCompletelyPositive Ψ_CP :=
    isCompletelyPositive_congruenceMap Uᴴ hPeelCP
  have hΦ_rec : congruenceMap Uᴴ ΦU = Φ := by
    ext X j₁ j₂
    change Φ (U * (Uᴴ * X * Uᴴᴴ) * Uᴴ) j₁ j₂ = Φ X j₁ j₂
    rw [Matrix.conjTranspose_conjTranspose]
    have h : U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [h, hUUh, Matrix.one_mul, Matrix.mul_one]
  have hΦ_decomp : Φ = Ψ_CP + congruenceMap Uᴴ (trivialLift Fin.castSuccEmb κ) := by
    rw [← hΦ_rec, hΦU_eq]
    ext X j₁ j₂
    dsimp [Ψ_CP, κ, congruenceMap, trivialLift]
  refine ⟨U, Ψ_CP, κ, hUUh, hUhU, hΨ_CP, hκ_k, hΦ_decomp, fun v₂ hv_orth => ?_⟩
  intro w₂
  let x₂ : Fin (d + 1) → ℂ := Uᴴ.mulVec v₂
  have hx₂_last : x₂ (Fin.last d) = 0 := by
    have h1 : x₂ (Fin.last d) = star (Pi.single (Fin.last d) (1 : ℂ)) ⬝ᵥ (Uᴴ.mulVec v₂) := by
      simp [dotProduct, Pi.single_apply, x₂]
    have hadj : star (Pi.single (Fin.last d) (1 : ℂ)) ⬝ᵥ (Uᴴ.mulVec v₂) =
        star (U.mulVec (Pi.single (Fin.last d) (1 : ℂ))) ⬝ᵥ v₂ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul']
      calc
        (∑ i : Fin (d + 1), star ((Pi.single (Fin.last d) (1 : ℂ) : Fin (d + 1) → ℂ) i) *
          ∑ j : Fin (d + 1), star (U j i) * v₂ j)
            = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
                (star (U j i) * star ((Pi.single (Fin.last d) (1 : ℂ) : Fin (d + 1) → ℂ) i)) *
                  v₂ j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin (d + 1), (∑ i : Fin (d + 1), star (U j i) *
              star ((Pi.single (Fin.last d) (1 : ℂ) : Fin (d + 1) → ℂ) i)) * v₂ j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    rw [h1, hadj, hUe₀, star_smul, smul_dotProduct, hv_orth, smul_zero]
  have hEmbed_w₂ : (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))).mulVec w₂ = x₂ := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hx₂_last]
      simp only [Matrix.mulVec, dotProduct, embedMatrix, Fin.castSuccEmb_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i.castSucc ≠ Fin.last d := fun h =>
        Nat.ne_of_lt i.2 (congr_arg Fin.val h)
      simp [hne]
    · simp only [Matrix.mulVec, dotProduct, embedMatrix, Fin.castSuccEmb_apply]
      rw [Finset.sum_eq_single i]
      · simp [w₂, x₂]
      · intro i' _ hi'
        have hne : i'.castSucc ≠ i.castSucc := fun h => hi' (Fin.castSucc_injective d h)
        simp [hne]
      · intro h'; exact absurd (Finset.mem_univ i) h'
  have hUx₂ : U.mulVec x₂ = v₂ := by
    dsimp [x₂]
    rw [Matrix.mulVec_mulVec, hUUh, Matrix.one_mulVec]
  have hκ_eval : κ (pureProj w₂) = Φ (pureProj v₂) - choiPeelMap ΦU (Fin.last d) (pureProj x₂) := by
    change (ΦU - choiPeelMap ΦU (Fin.last d))
        (embedMatrix Fin.castSuccEmb * pureProj w₂ * (embedMatrix Fin.castSuccEmb)ᴴ) = _
    rw [mul_pureProj_mul_conjTranspose, hEmbed_w₂, LinearMap.sub_apply]
    have hΦU_x₂ : ΦU (pureProj x₂) = Φ (pureProj v₂) := by
      change Φ (U * pureProj x₂ * Uᴴ) = Φ (pureProj v₂)
      rw [mul_pureProj_mul_conjTranspose, hUx₂]
    rw [hΦU_x₂]
  have hk1 : 1 ≤ k := by omega
  refine ⟨fun hv₂ hw₂0 => hv₂ ?_,
    apply_pureProj_posSemidef_of_isKPositive hk1 hκ_k w₂, ?_⟩
  · have hx₂0 : x₂ = 0 := by
      rw [← hEmbed_w₂, hw₂0, Matrix.mulVec_zero]
    rw [← hUx₂, hx₂0, Matrix.mulVec_zero]
  · have hdiff : Φ (pureProj v₂) - κ (pureProj w₂) =
        choiPeelMap ΦU (Fin.last d) (pureProj x₂) := by
      rw [hκ_eval]; abel
    rw [hdiff]
    exact apply_pureProj_posSemidef_of_isKPositive (le_refl 1) (hPeelCP 1) x₂

/-- **Complete Positivity of `k`-Positive Maps `M_{k+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` with One Rank-`≤ k`
Pure-State Output (`2 ≤ k`)**:
if `2 ≤ k`, `Φ : M_{k+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` is `k`-positive, and `∃ v ≠ 0, HasOperatorRankAtMost k (Φ (pureProj v))`,
then `Φ` is **completely positive**. -/
theorem isCompletelyPositive_of_isKPositive_succ_rankAtMost
    {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (hk : 2 ≤ k) {Φ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) {v : Fin (k + 1) → ℂ} (hv : v ≠ 0)
    (hrank : HasOperatorRankAtMost k (Φ (pureProj v))) :
    IsCompletelyPositive Φ := by
  obtain ⟨U, Ψ_CP, κ, _, _, hΨ_CP, hκ_k, hΦ_eq, _⟩ :=
    unitary_peelOff_fin_succ hk hΦ hv hrank
  have hκ_CP : IsCompletelyPositive κ := isCompletelyPositive_of_isKPositive_self hκ_k
  rw [hΦ_eq]
  exact isCompletelyPositive_add hΨ_CP
    (isCompletelyPositive_congruenceMap Uᴴ
      (isCompletelyPositive_congruenceMap (embedMatrix Fin.castSuccEmb)ᴴ hκ_CP))

/-- **Yang–Leung–Tang Question 3.9 Pure-Image Rank Theorem (`M_3(ℂ) →ₗ[ℂ] M_n(ℂ)`)**:
every `2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_n(ℂ)` that maps at least one nonzero pure state
`pureProj v` (`v : Fin 3 → ℂ`, `v ≠ 0`) to operator rank at most `2` is **completely positive**.
Equivalently, any non-completely-positive (and in particular any indecomposable) `2`-positive map
`M_3(ℂ) →ₗ[ℂ] M_n(ℂ)` satisfies `¬ HasOperatorRankAtMost 2 (Φ (pureProj v))` (i.e., output rank
`≥ 3`) for **every** nonzero vector `v ∈ ℂ³`. -/
theorem isCompletelyPositive_of_isTwoPositive_fin3_rankAtMost_two
    {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive 2 Φ) {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hrank : HasOperatorRankAtMost 2 (Φ (pureProj v))) :
    IsCompletelyPositive Φ :=
  isCompletelyPositive_of_isKPositive_succ_rankAtMost (le_refl 2) hΦ hv hrank

theorem isDecomposableMap_of_isTwoPositive_fin3_rankAtMost_two
    {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive 2 Φ) {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hrank : HasOperatorRankAtMost 2 (Φ (pureProj v))) :
    IsDecomposableMap Φ :=
  isDecomposableMap_of_isCompletelyPositive
    (isCompletelyPositive_of_isTwoPositive_fin3_rankAtMost_two hΦ hv hrank)

/-- **Open Quantum Problems `E35` Two-Orthogonal-Pure-States Theorem (`M_4(ℂ) →ₗ[ℂ] M_n(ℂ)`)**:
every `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_n(ℂ)` admitting two orthogonal nonzero vectors
`v₁, v₂ : Fin 4 → ℂ` (`star v₁ ⬝ᵥ v₂ = 0`) with `HasOperatorRankAtMost 2 (Φ (pureProj v₁))` and
`HasOperatorRankAtMost 2 (Φ (pureProj v₂))` is **completely positive** (and hence decomposable). -/
theorem isCompletelyPositive_of_isTwoPositive_fin4_two_orthog_rankAtMost_two
    {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive 2 Φ)
    {v₁ v₂ : Fin 4 → ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (horth : star v₁ ⬝ᵥ v₂ = 0)
    (hrank₁ : HasOperatorRankAtMost 2 (Φ (pureProj v₁)))
    (hrank₂ : HasOperatorRankAtMost 2 (Φ (pureProj v₂))) :
    IsCompletelyPositive Φ := by
  obtain ⟨U, Ψ_CP, κ, _, _, hΨ_CP, hκ_2, hΦ_eq, hPull⟩ :=
    unitary_peelOff_fin_succ (d := 3) (le_refl 2) hΦ hv₁ hrank₁
  obtain ⟨hw₂_ne, hκw₂_psd, hdiff_psd⟩ := hPull v₂ horth
  let w₂ : Fin 3 → ℂ := fun i => (Uᴴ.mulVec v₂) i.castSucc
  have hκw₂_rank : HasOperatorRankAtMost 2 (κ (pureProj w₂)) :=
    hasOperatorRankAtMost_of_le_posSemidef hκw₂_psd hdiff_psd hrank₂
  have hκ_CP : IsCompletelyPositive κ :=
    isCompletelyPositive_of_isTwoPositive_fin3_rankAtMost_two hκ_2 (hw₂_ne hv₂) hκw₂_rank
  rw [hΦ_eq]
  exact isCompletelyPositive_add hΨ_CP
    (isCompletelyPositive_congruenceMap Uᴴ
      (isCompletelyPositive_congruenceMap (embedMatrix Fin.castSuccEmb)ᴴ hκ_CP))

theorem isDecomposableMap_of_isTwoPositive_fin4_two_orthog_rankAtMost_two
    {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive 2 Φ)
    {v₁ v₂ : Fin 4 → ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (horth : star v₁ ⬝ᵥ v₂ = 0)
    (hrank₁ : HasOperatorRankAtMost 2 (Φ (pureProj v₁)))
    (hrank₂ : HasOperatorRankAtMost 2 (Φ (pureProj v₂))) :
    IsDecomposableMap Φ :=
  isDecomposableMap_of_isCompletelyPositive
    (isCompletelyPositive_of_isTwoPositive_fin4_two_orthog_rankAtMost_two
      hΦ hv₁ hv₂ horth hrank₁ hrank₂)

end TruthMines.QuquartPPTSchmidtNumber
