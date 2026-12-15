import Mathlib.Analysis.Matrix.Spectrum
import TruthMines.AbsolutePPTSeparability.SchmidtHadamard

/-!
# Hildebrand's `m × m` Linear Matrix Inequality Necessity Theorem

Proves the permutation-symmetric `m × m` Linear Matrix Inequality (LMI) necessity theorem of
Hildebrand (*Phys. Rev. A* 76, 052325, 2007) and Ahiable–Kothakonda–Winter (`arXiv:2608.03390`,
Theorem 4.1) for absolutely PPT states in arbitrary dimension `m ⊗ n` (`m ≤ n`), using the explicit
block-Hadamard Schmidt unitary from `SchmidtHadamard.lean`:

- `hildebrandLMI hmn π lam`: the `m × m` real symmetric Hildebrand matrix `L_π(λ)` indexed by
  `Fin m`, with diagonal `2 λ_{π(i, i)}` and off-diagonal `λ_{π(i, j)} - λ_{π(j, i)}` (`i < j`).
- `hildebrandLMI_posSemidef_of_unitary_diag`: if `ρ = U₀ diag(λ) U₀ᴴ` satisfies
  `∀ U ∈ unitaryGroup, IsPPT (U ρ Uᴴ)`, then `(hildebrandLMI hmn π lam).PosSemidef` for **every**
  permutation `π : Equiv.Perm (Fin m × Fin n)`.
- `hildebrandLMI_posSemidef_of_isAbsolutelyPPT`: applies the Hermitian spectral theorem to extract
  the eigenvalue spectrum `hρ.1.1.1.eigenvalues` of any `IsAbsolutelyPPT` state `ρ` (`m ≤ n`).
- `hildebrand_two_by_two_minor`: for every `2 ≤ m ≤ n` and any permutation `π`,
  `(λ_{π(0, 1)} - λ_{π(1, 0)})^2 ≤ 4 λ_{π(0, 0)} λ_{π(1, 1)}`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Hildebrand's `m × m` real symmetric matrix `L_π(λ)` associated to a permutation
`π : Equiv.Perm (Fin m × Fin n)` (`m ≤ n`) and spectrum `lam : Fin m × Fin n → ℝ`:
- `(hildebrandLMI hmn π lam) i i = 2 * lam (π (i, castLE i))`,
- `(hildebrandLMI hmn π lam) i j = lam (π (i, castLE j)) - lam (π (j, castLE i))` for `i < j`,
- `(hildebrandLMI hmn π lam) i j = lam (π (j, castLE i)) - lam (π (i, castLE j))` for `j < i`. -/
def hildebrandLMI {m n : ℕ} (hmn : m ≤ n) (π : Equiv.Perm (Fin m × Fin n))
    (lam : Fin m × Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      2 * lam (π (i, Fin.castLE hmn i))
    else if i < j then
      lam (π (i, Fin.castLE hmn j)) - lam (π (j, Fin.castLE hmn i))
    else
      lam (π (j, Fin.castLE hmn i)) - lam (π (i, Fin.castLE hmn j))

theorem hildebrandLMI_isHermitian {m n : ℕ} (hmn : m ≤ n)
    (π : Equiv.Perm (Fin m × Fin n)) (lam : Fin m × Fin n → ℝ) :
    (hildebrandLMI hmn π lam).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hildebrandLMI, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hne : i ≠ j := Ne.symm hij
    simp only [hij, hne, ↓reduceIte]
    by_cases hlt : j < i
    · have hnot : ¬ (i < j) := not_lt_of_gt hlt
      simp [hlt, hnot]
    · have hlt' : i < j := lt_of_le_of_ne (le_of_not_gt hlt) hne
      simp [hlt, hlt']

/-- **Hildebrand's `m × m` LMI necessity theorem** (for unitarily diagonalized states):
if `ρ = U₀ * diag(lam) * U₀ᴴ` with `U₀ ∈ unitaryGroup (Fin m × Fin n) ℂ` and every unitary
conjugate of `ρ` is PPT, then `(hildebrandLMI hmn π lam).PosSemidef` for every permutation `π`. -/
theorem hildebrandLMI_posSemidef_of_unitary_diag {m n : ℕ} (hmn : m ≤ n)
    {ρ U₀ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ)
    {lam : Fin m × Fin n → ℝ}
    (hρ : ρ = unitaryConj U₀ (Matrix.diagonal (fun p => (lam p : ℂ))))
    (hppt : ∀ U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ, IsPPT (unitaryConj U ρ))
    (π : Equiv.Perm (Fin m × Fin n)) :
    (hildebrandLMI hmn π lam).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hildebrandLMI_isHermitian hmn π lam, fun x => ?_⟩
  have hU₀_inv : U₀ᴴ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU₀)
  let U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    schmidtHadamard hmn * permMatrix π * U₀ᴴ
  have hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (schmidtHadamard_mem_unitaryGroup hmn) (permMatrix_mem_unitaryGroup π))
      hU₀_inv
  have hU₀_mul : U₀ᴴ * U₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU₀)
  have hconj : unitaryConj U ρ =
      unitaryConj (schmidtHadamard hmn) (Matrix.diagonal (fun q => (lam (π q) : ℂ))) := by
    dsimp only [U, unitaryConj]
    rw [hρ]
    dsimp only [unitaryConj]
    have h1 : schmidtHadamard hmn * permMatrix π * U₀ᴴ *
        (U₀ * Matrix.diagonal (fun p => (lam p : ℂ)) * U₀ᴴ) *
        (schmidtHadamard hmn * permMatrix π * U₀ᴴ)ᴴ =
      schmidtHadamard hmn *
        (permMatrix π * Matrix.diagonal (fun p => (lam p : ℂ)) * (permMatrix π)ᴴ) *
        (schmidtHadamard hmn)ᴴ := by
      calc schmidtHadamard hmn * permMatrix π * U₀ᴴ *
              (U₀ * Matrix.diagonal (fun p => (lam p : ℂ)) * U₀ᴴ) *
              (schmidtHadamard hmn * permMatrix π * U₀ᴴ)ᴴ
          = schmidtHadamard hmn * (permMatrix π * (U₀ᴴ *
              (U₀ * (Matrix.diagonal (fun p => (lam p : ℂ)) * (U₀ᴴ *
                (U₀ * ((permMatrix π)ᴴ * (schmidtHadamard hmn)ᴴ))))))) := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = schmidtHadamard hmn *
              (permMatrix π * Matrix.diagonal (fun p => (lam p : ℂ)) * (permMatrix π)ᴴ) *
              (schmidtHadamard hmn)ᴴ := by
            rw [← Matrix.mul_assoc U₀ᴴ U₀, hU₀_mul, Matrix.one_mul,
                ← Matrix.mul_assoc U₀ᴴ U₀, hU₀_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
    rw [h1]
    exact congrArg (unitaryConj (schmidtHadamard hmn)) (permMatrix_conj_diagonal π _)
  have hpsd : (partialTransposeB (unitaryConj U ρ)).PosSemidef := hppt U hU
  rw [hconj] at hpsd
  let ψ : Fin m × Fin n → ℂ := fun p =>
    if p.2 = Fin.castLE hmn p.1 then (x p.1 : ℂ) else 0
  have hnonneg := hpsd.dotProduct_mulVec_nonneg ψ
  let H := schmidtHadamard hmn
  have hS_eval : ∀ a c : Fin m,
      (∑ i : Fin m, ∑ j : Fin m,
        (x i : ℂ) * (x j : ℂ) *
          H (i, Fin.castLE hmn j) (a, Fin.castLE hmn c) *
          star (H (j, Fin.castLE hmn i) (a, Fin.castLE hmn c))) =
      if a = c then
        (x a : ℂ) * (x a : ℂ)
      else if a < c then
        (x a : ℂ) * (x c : ℂ)
      else
        -((x a : ℂ) * (x c : ℂ)) := by
    intro a c
    have hc_lt : (Fin.castLE hmn c).1 < m := c.isLt
    have hstar_s : star (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp
    have het : embeddedTranspose hmn (a, Fin.castLE hmn c) = (c, Fin.castLE hmn a) := by
      unfold embeddedTranspose
      simp
    by_cases hac : a = c
    · subst hac
      simp only [↓reduceIte]
      have hH_diag : ∀ i j : Fin m,
          H (i, Fin.castLE hmn j) (a, Fin.castLE hmn a) = if i = a ∧ j = a then 1 else 0 := by
        intro i j
        have h1 : (a : ℕ) = (Fin.castLE hmn a).1 := rfl
        simp only [H, schmidtHadamard, hc_lt, h1, ↓reduceIte, Matrix.of_apply,
          Prod.mk.injEq, (Fin.castLE_injective hmn).eq_iff]
      simp_rw [hH_diag]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [hja]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => by simp [hia]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hca : c ≠ a := Ne.symm hac
      have hne_val : a.1 ≠ (Fin.castLE hmn c).1 := Fin.val_ne_of_ne hac
      by_cases hlt : a < c
      · have hlt_val : a.1 < (Fin.castLE hmn c).1 := hlt
        simp only [hac, hlt, ↓reduceIte]
        have hH_plus : ∀ i j : Fin m,
            H (i, Fin.castLE hmn j) (a, Fin.castLE hmn c) =
              (if i = a ∧ j = c then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0) +
              (if i = c ∧ j = a then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0) := by
          intro i j
          simp only [H, schmidtHadamard, hc_lt, hne_val, hlt_val, het, ↓reduceIte,
            Matrix.of_apply, Prod.mk.injEq, (Fin.castLE_injective hmn).eq_iff]
        simp_rw [hH_plus]
        rw [← Finset.sum_subset (s₁ := {a, c}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hac]
          rw [Finset.sum_eq_single c, Finset.sum_eq_single a]
          · simp only [hac, hca, and_self, ↓reduceIte, add_zero, zero_add, hstar_s]
            calc (x a : ℂ) * (x c : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) +
                  (x c : ℂ) * (x a : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
                = ((x a : ℂ) * (x c : ℂ) + (x c : ℂ) * (x a : ℂ)) *
                    ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) := by ring
              _ = ((x a : ℂ) * (x c : ℂ) + (x c : ℂ) * (x a : ℂ)) * (2 : ℂ)⁻¹ := by
                    rw [inv_sqrt_two_sq]
              _ = (x a : ℂ) * (x c : ℂ) := by ring
          · intro j _ hja; simp [hja, hca]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j _ hjc; simp [hjc, hac]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          refine Finset.sum_eq_zero fun j _ => by simp [hi.1, hi.2]
      · have hnot_val : ¬ (a.1 < (Fin.castLE hmn c).1) := hlt
        simp only [hac, hlt, ↓reduceIte]
        have hH_minus : ∀ i j : Fin m,
            H (i, Fin.castLE hmn j) (a, Fin.castLE hmn c) =
              (if i = c ∧ j = a then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0) -
              (if i = a ∧ j = c then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0) := by
          intro i j
          simp only [H, schmidtHadamard, hc_lt, hne_val, hnot_val, het, ↓reduceIte,
            Matrix.of_apply, Prod.mk.injEq, (Fin.castLE_injective hmn).eq_iff]
        simp_rw [hH_minus]
        rw [← Finset.sum_subset (s₁ := {a, c}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hac]
          rw [Finset.sum_eq_single c, Finset.sum_eq_single a]
          · simp only [hac, hca, and_self, ↓reduceIte, sub_zero, zero_sub, star_neg, hstar_s]
            calc (x a : ℂ) * (x c : ℂ) * (-(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) *
                    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) +
                  (x c : ℂ) * (x a : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
                    (-(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))
                = -((x a : ℂ) * (x c : ℂ) + (x c : ℂ) * (x a : ℂ)) *
                    ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) := by ring
              _ = -((x a : ℂ) * (x c : ℂ) + (x c : ℂ) * (x a : ℂ)) * (2 : ℂ)⁻¹ := by
                    rw [inv_sqrt_two_sq]
              _ = -((x a : ℂ) * (x c : ℂ)) := by ring
          · intro j _ hja; simp [hja, hca]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j _ hjc; simp [hjc, hac]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          refine Finset.sum_eq_zero fun j _ => by simp [hi.1, hi.2]
  have heval : star ψ ⬝ᵥ
      (partialTransposeB
        (unitaryConj H (Matrix.diagonal (fun q => (lam (π q) : ℂ))))).mulVec ψ =
      (((2 : ℝ)⁻¹ * (star x ⬝ᵥ (hildebrandLMI hmn π lam).mulVec x) : ℝ) : ℂ) := by
    have hstep1 : star ψ ⬝ᵥ
        (partialTransposeB (unitaryConj H (Matrix.diagonal (fun q => (lam (π q) : ℂ))))).mulVec ψ =
        ∑ q : Fin m × Fin n, (lam (π q) : ℂ) *
          (∑ i : Fin m, ∑ j : Fin m,
            (x i : ℂ) * (x j : ℂ) *
              H (i, Fin.castLE hmn j) q * star (H (j, Fin.castLE hmn i) q)) := by
      simp only [dotProduct, Matrix.mulVec, partialTransposeB_apply, unitaryConj,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      trans ∑ q : Fin m × Fin n, (lam (π q) : ℂ) *
        ∑ p₁ : Fin m × Fin n, ∑ p₂ : Fin m × Fin n,
          star (ψ p₁) * ψ p₂ * H (p₁.1, p₂.2) q * star (H (p₂.1, p₁.2) q)
      · trans ∑ p₁ : Fin m × Fin n, ∑ p₂ : Fin m × Fin n, ∑ q : Fin m × Fin n,
          (lam (π q) : ℂ) * (star (ψ p₁) * ψ p₂ * H (p₁.1, p₂.2) q * star (H (p₂.1, p₁.2) q))
        · refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [Pi.star_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        · rw [Finset.sum_comm]
          trans ∑ p₂ : Fin m × Fin n, ∑ q : Fin m × Fin n, ∑ p₁ : Fin m × Fin n,
            (lam (π q) : ℂ) * (star (ψ p₁) * ψ p₂ * H (p₁.1, p₂.2) q * star (H (p₂.1, p₁.2) q))
          · refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun p₁ _ => by rw [Finset.mul_sum]
      · refine Finset.sum_congr rfl fun q _ => congrArg ((lam (π q) : ℂ) * ·) ?_
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (Fin.castLE hmn i)]
        · simp only [ψ, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (Fin.castLE hmn j)]
          · simp
          · intro b₂ _ hb₂; simp [hb₂]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b₁ _ hb₁
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b₂ _ => by simp [ψ, hb₁]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hstep1, Fintype.sum_prod_type]
    have hsub : ∀ a : Fin m,
        ∑ b : Fin n, (lam (π (a, b)) : ℂ) *
          (∑ i : Fin m, ∑ j : Fin m,
            (x i : ℂ) * (x j : ℂ) *
              H (i, Fin.castLE hmn j) (a, b) * star (H (j, Fin.castLE hmn i) (a, b))) =
        ∑ c : Fin m, (lam (π (a, Fin.castLE hmn c)) : ℂ) *
          (if a = c then (x a : ℂ) * (x a : ℂ)
           else if a < c then (x a : ℂ) * (x c : ℂ)
           else -((x a : ℂ) * (x c : ℂ))) := by
      intro a
      rw [← Finset.sum_subset (s₁ := Finset.image (Fin.castLE hmn) Finset.univ)
        (Finset.subset_univ _)]
      · rw [Finset.sum_image fun c₁ _ c₂ _ h => Fin.castLE_injective hmn h]
        refine Finset.sum_congr rfl fun c _ => by rw [hS_eval a c]
      · intro b _ hb
        have hbm : ¬ (b.1 < m) := by
          intro hlt
          exact hb (Finset.mem_image.mpr ⟨⟨b.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
        have hzero : ∀ i j : Fin m, H (i, Fin.castLE hmn j) (a, b) = 0 := by
          intro i j
          have hne : (i, Fin.castLE hmn j) ≠ (a, b) := by
            intro h
            have : j.1 = b.1 := congrArg (fun p : Fin m × Fin n => p.2.1) h
            exact hbm (this ▸ j.isLt)
          simp [H, schmidtHadamard, hbm, hne]
        simp [hzero]
    simp_rw [hsub]
    have hreal_sym :
        (∑ a : Fin m, ∑ c : Fin m, lam (π (a, Fin.castLE hmn c)) *
          (if a = c then x a * x a
           else if a < c then x a * x c
           else -(x a * x c))) =
        (2 : ℝ)⁻¹ * (star x ⬝ᵥ (hildebrandLMI hmn π lam).mulVec x) := by
      let f : Fin m → Fin m → ℝ := fun a c =>
        lam (π (a, Fin.castLE hmn c)) *
          (if a = c then x a * x a else if a < c then x a * x c else -(x a * x c))
      have hswap : (∑ a : Fin m, ∑ c : Fin m, f a c) = ∑ a : Fin m, ∑ c : Fin m, f c a :=
        Finset.sum_comm
      have hdouble :
          (∑ a : Fin m, ∑ c : Fin m, f a c) + (∑ a : Fin m, ∑ c : Fin m, f c a) =
            star x ⬝ᵥ (hildebrandLMI hmn π lam).mulVec x := by
        simp only [dotProduct, Matrix.mulVec, hildebrandLMI, Matrix.of_apply, Pi.star_apply,
          star_trivial, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        dsimp only [f]
        by_cases hac : a = c
        · subst hac; simp; ring
        · have hca : c ≠ a := Ne.symm hac
          by_cases hlt : a < c
          · have hnot : ¬ (c < a) := not_lt_of_gt hlt
            simp only [hac, hca, hlt, hnot, ↓reduceIte]
            ring
          · have hlt' : c < a := lt_of_le_of_ne (le_of_not_gt hlt) hca
            simp only [hac, hca, hlt, hlt', ↓reduceIte]
            ring
      change (∑ a : Fin m, ∑ c : Fin m, f a c) = _
      linarith
    rw [← hreal_sym]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> push_cast <;> rfl
  rw [heval] at hnonneg
  have hreal : (0 : ℝ) ≤ (2 : ℝ)⁻¹ * (star x ⬝ᵥ (hildebrandLMI hmn π lam).mulVec x) := by
    exact_mod_cast hnonneg
  linarith

/-- **Hildebrand's `m × m` LMI necessity for `IsAbsolutelyPPT` states**:
for any `m ≤ n` and any absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n`, its eigenvalue vector
`hρ.1.1.1.eigenvalues` satisfies `(hildebrandLMI hmn π hρ.1.1.1.eigenvalues).PosSemidef` for every
permutation `π : Equiv.Perm (Fin m × Fin n)`. -/
theorem hildebrandLMI_posSemidef_of_isAbsolutelyPPT {m n : ℕ} (hmn : m ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : IsAbsolutelyPPT ρ)
    (π : Equiv.Perm (Fin m × Fin n)) :
    (hildebrandLMI hmn π hρ.1.1.1.eigenvalues).PosSemidef := by
  let hH : ρ.IsHermitian := hρ.1.1.1
  let U₀ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  have hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := hH.eigenvectorUnitary.2
  have hspec : ρ = unitaryConj U₀ (Matrix.diagonal (fun p => (hH.eigenvalues p : ℂ))) := by
    simpa [U₀, unitaryConj, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  exact hildebrandLMI_posSemidef_of_unitary_diag hmn hU₀ hspec hρ.2 π

/-- **Universal `2 × 2` Hildebrand quadratic minor inequality**: for `2 ≤ m ≤ n`, any spectrum
`lam` satisfying `(hildebrandLMI hmn π lam).PosSemidef` satisfies
`(lam (π (0, 1)) - lam (π (1, 0)))^2 ≤ 4 * lam (π (0, 0)) * lam (π (1, 1))`. -/
theorem hildebrand_two_by_two_minor {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {lam : Fin m × Fin n → ℝ} {π : Equiv.Perm (Fin m × Fin n)}
    (hL : (hildebrandLMI hmn π lam).PosSemidef) :
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    (lam (π (i0, Fin.castLE hmn i1)) - lam (π (i1, Fin.castLE hmn i0))) ^ 2 ≤
      4 * lam (π (i0, Fin.castLE hmn i0)) * lam (π (i1, Fin.castLE hmn i1)) := by
  intro i0 i1
  have hquad : ∀ s t : ℝ,
      0 ≤ 2 * lam (π (i0, Fin.castLE hmn i0)) * s ^ 2 +
        2 * (lam (π (i0, Fin.castLE hmn i1)) - lam (π (i1, Fin.castLE hmn i0))) * s * t +
        2 * lam (π (i1, Fin.castLE hmn i1)) * t ^ 2 := by
    intro s t
    let x : Fin m → ℝ := fun i => if i = i0 then s else if i = i1 then t else 0
    have hnn := hL.dotProduct_mulVec_nonneg x
    have hi01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      dsimp [i0, i1] at this
      omega
    have hi10 : i1 ≠ i0 := Ne.symm hi01
    have hlt01 : i0 < i1 := by show (0 : ℕ) < 1; omega
    have hnot10 : ¬ (i1 < i0) := not_lt_of_gt hlt01
    have hsum : star x ⬝ᵥ (hildebrandLMI hmn π lam).mulVec x =
        2 * lam (π (i0, Fin.castLE hmn i0)) * s ^ 2 +
          2 * (lam (π (i0, Fin.castLE hmn i1)) - lam (π (i1, Fin.castLE hmn i0))) * s * t +
          2 * lam (π (i1, Fin.castLE hmn i1)) * t ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
      rw [← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hi01]
        rw [← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _),
            ← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hi01, Finset.sum_pair hi01]
          simp only [x, hildebrandLMI, Matrix.of_apply, hi01, hi10, hlt01, hnot10,
            ↓reduceIte]
          ring
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [x, hj.1, hj.2]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [x, hj.1, hj.2]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [x, hi.1, hi.2]
    linarith
  have hd0 : 0 ≤ lam (π (i0, Fin.castLE hmn i0)) := by
    have := hquad 1 0; linarith
  by_cases h0 : lam (π (i0, Fin.castLE hmn i0)) = 0
  · set Δ := lam (π (i0, Fin.castLE hmn i1)) - lam (π (i1, Fin.castLE hmn i0))
    have htest := hquad (-(lam (π (i1, Fin.castLE hmn i1)) + 1)) Δ
    have hexp :
        2 * lam (π (i0, Fin.castLE hmn i0)) * (-(lam (π (i1, Fin.castLE hmn i1)) + 1)) ^ 2 +
          2 * Δ * (-(lam (π (i1, Fin.castLE hmn i1)) + 1)) * Δ +
          2 * lam (π (i1, Fin.castLE hmn i1)) * Δ ^ 2 = -2 * Δ ^ 2 := by
      rw [h0]; ring
    rw [h0]
    nlinarith [sq_nonneg Δ]
  · have hd0_pos : 0 < lam (π (i0, Fin.castLE hmn i0)) := lt_of_le_of_ne hd0 (Ne.symm h0)
    have htest := hquad
      (-(lam (π (i0, Fin.castLE hmn i1)) - lam (π (i1, Fin.castLE hmn i0))))
      (2 * lam (π (i0, Fin.castLE hmn i0)))
    nlinarith

end TruthMines.AbsolutePPTSeparability
