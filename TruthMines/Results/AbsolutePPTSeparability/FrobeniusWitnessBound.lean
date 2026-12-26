module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
public import TruthMines.Results.AbsolutePPTSeparability.HildebrandLMI

/-!
# Subsystem Swap Symmetry, APPT Purity Upper Bound, and Frobenius Witness Non-Detection

Supporting spectral and Hilbert–Schmidt machinery for proving that nonlinear separability criteria
cannot detect entanglement in absolutely PPT states (`CovarianceMatrixAPPT.lean`):

- `swapBipartite` and `isAbsolutelyPPT_swapBipartite`: exchanging the two subsystems
  `α × β ↔ β × α` preserves `IsQuantumState`, `IsPPT`, and `IsAbsolutelyPPT`.
- `purity_mul_dim_le_three_halves_of_isAbsolutelyPPT`: every absolutely PPT state `ρ` on
  `ℂ^m ⊗ ℂ^n` (`2 ≤ m, 2 ≤ n`) satisfies `(m * n : ℝ) * (ρ * ρ).trace.re ≤ 3 / 2`, proved directly
  from Hildebrand's `2 × 2` necessary condition (`HildebrandLMI.lean`) and Bhatia–Davis convexity
  (compare the general APPT purity upper-bound literature, `arXiv:2608.09832`).
- `trace_mul_nonneg_of_isAbsolutelyPPT_of_frobenius_le`: every Hermitian operator `W` on
  `ℂ^m ⊗ ℂ^n` (`2 ≤ m, 2 ≤ n`) with `0 < W.trace.re` and
  `(m * n : ℝ) * (W * W).trace.re ≤ 3 * (W.trace.re) ^ 2` satisfies `0 ≤ (ρ * W).trace.re` for
  every absolutely PPT state `ρ`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.AbsolutePPTSeparability

/-- Subsystem-swap isomorphism on bipartite matrices `(swapBipartite ρ) (b₁, a₁) (b₂, a₂) =
ρ (a₁, b₁) (a₂, b₂)`. -/
def swapBipartite {α β : Type*} (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix (β × α) (β × α) ℂ :=
  Matrix.of fun p q => ρ p.swap q.swap

@[simp]
theorem swapBipartite_apply {α β : Type*} (ρ : Matrix (α × β) (α × β) ℂ) (p q : β × α) :
    swapBipartite ρ p q = ρ p.swap q.swap := rfl

@[simp]
theorem swapBipartite_swapBipartite {α β : Type*} (ρ : Matrix (α × β) (α × β) ℂ) :
    swapBipartite (swapBipartite ρ) = ρ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rfl

theorem swapBipartite_conjTranspose {α β : Type*} (ρ : Matrix (α × β) (α × β) ℂ) :
    (swapBipartite ρ)ᴴ = swapBipartite ρᴴ := by
  ext p q; rfl

theorem swapBipartite_mul {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix (α × β) (α × β) ℂ) :
    swapBipartite (A * B) = swapBipartite A * swapBipartite B := by
  ext p q
  simp only [swapBipartite_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (Equiv.prodComm β α) (fun r => A p.swap r * B r q.swap)).symm

theorem swapBipartite_trace {α β : Type*} [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) :
    (swapBipartite ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, swapBipartite_apply]
  exact Equiv.sum_comp (Equiv.prodComm β α) (fun p => ρ p p)

theorem swapBipartite_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    {ρ : Matrix (α × β) (α × β) ℂ} (h : ρ.PosSemidef) :
    (swapBipartite ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h ⊢
  refine ⟨by
    change (swapBipartite ρ)ᴴ = swapBipartite ρ
    rw [swapBipartite_conjTranspose, h.1.eq], fun v => ?_⟩
  let w : α × β → ℂ := fun r => v r.swap
  have heq : star v ⬝ᵥ (swapBipartite ρ).mulVec v = star w ⬝ᵥ ρ.mulVec w := by
    have hinner : ∀ p₁ : β × α,
        ((swapBipartite ρ).mulVec v) p₁ = (ρ.mulVec w) p₁.swap := fun p₁ => by
      simp only [Matrix.mulVec, dotProduct, swapBipartite_apply, w]
      simpa using (Equiv.sum_comp (Equiv.prodComm β α) (fun r₂ => ρ p₁.swap r₂ * v r₂.swap))
    have houter : star v ⬝ᵥ (swapBipartite ρ).mulVec v =
        ∑ p₁ : β × α, star (w p₁.swap) * (ρ.mulVec w) p₁.swap := by
      simp only [dotProduct, Pi.star_apply, w, Prod.swap_swap]
      refine Finset.sum_congr rfl fun p₁ _ => by rw [hinner p₁]
    rw [houter]
    exact Equiv.sum_comp (Equiv.prodComm β α) (fun r₁ => star (w r₁) * (ρ.mulVec w) r₁)
  rw [heq]
  exact h.2 w

private theorem posSemidef_transpose_of_posSemidef {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) : Hᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hH ⊢
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    have hij := congrFun (congrFun hH.1.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij
  · let w : ι → ℂ := fun i => star (v i)
    have heq : star v ⬝ᵥ Hᵀ.mulVec v = star w ⬝ᵥ H.mulVec w := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, w, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact hH.2 w

theorem isPPT_swapBipartite {α β : Type*} [Fintype α] [Fintype β]
    {ρ : Matrix (α × β) (α × β) ℂ} (h : IsPPT ρ) :
    IsPPT (swapBipartite ρ) := by
  unfold IsPPT at h ⊢
  have hrel : partialTransposeB (swapBipartite ρ) = (swapBipartite (partialTransposeB ρ))ᵀ := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩; rfl
  rw [hrel]
  exact posSemidef_transpose_of_posSemidef (swapBipartite_posSemidef h)

theorem isAbsolutelyPPT_swapBipartite {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsAbsolutelyPPT ρ) :
    IsAbsolutelyPPT (swapBipartite ρ) := by
  refine ⟨⟨swapBipartite_posSemidef hρ.1.1, by rw [swapBipartite_trace, hρ.1.2]⟩, fun U hU => ?_⟩
  let V : Matrix (α × β) (α × β) ℂ := swapBipartite U
  have hV : V ∈ Matrix.unitaryGroup (α × β) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    have h1 : swapBipartite (U * Uᴴ) = (1 : Matrix (α × β) (α × β) ℂ) := by
      rw [Matrix.star_eq_conjTranspose] at hU
      rw [hU]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [swapBipartite_apply, Matrix.one_apply, Prod.ext_iff, and_comm]
    rw [Matrix.star_eq_conjTranspose]
    change swapBipartite U * (swapBipartite U)ᴴ = 1
    rw [swapBipartite_conjTranspose, ← swapBipartite_mul]
    exact h1
  have hconj : unitaryConj U (swapBipartite ρ) = swapBipartite (unitaryConj V ρ) := by
    unfold unitaryConj
    dsimp [V]
    rw [swapBipartite_mul, swapBipartite_mul, swapBipartite_conjTranspose,
      swapBipartite_swapBipartite, swapBipartite_swapBipartite]
  rw [hconj]
  exact isPPT_swapBipartite (hρ.2 V hV)

private theorem exists_perm_map_four {ι : Type*} [DecidableEq ι]
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ι}
    (ha₀₁ : a₀ ≠ a₁) (ha₀₂ : a₀ ≠ a₂) (ha₀₃ : a₀ ≠ a₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (hb₀₁ : b₀ ≠ b₁) (hb₀₂ : b₀ ≠ b₂) (hb₀₃ : b₀ ≠ b₃)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃) :
    ∃ π : Equiv.Perm ι, π a₀ = b₀ ∧ π a₁ = b₁ ∧ π a₂ = b₂ ∧ π a₃ = b₃ := by
  let π₁ : Equiv.Perm ι := Equiv.swap a₀ b₀
  have h10 : π₁ a₀ = b₀ := Equiv.swap_apply_left a₀ b₀
  let π₂ : Equiv.Perm ι := Equiv.swap (π₁ a₁) b₁ * π₁
  have h20 : π₂ a₀ = b₀ := by
    have hne : π₁ a₁ ≠ b₀ := by rw [← h10]; exact π₁.injective.ne ha₀₁.symm
    simp [π₂, h10, Equiv.swap_apply_of_ne_of_ne hne.symm hb₀₁]
  have h21 : π₂ a₁ = b₁ := by simp [π₂]
  let π₃ : Equiv.Perm ι := Equiv.swap (π₂ a₂) b₂ * π₂
  have h30 : π₃ a₀ = b₀ := by
    have hne : π₂ a₂ ≠ b₀ := by rw [← h20]; exact π₂.injective.ne ha₀₂.symm
    simp [π₃, h20, Equiv.swap_apply_of_ne_of_ne hne.symm hb₀₂]
  have h31 : π₃ a₁ = b₁ := by
    have hne : π₂ a₂ ≠ b₁ := by rw [← h21]; exact π₂.injective.ne ha₁₂.symm
    simp [π₃, h21, Equiv.swap_apply_of_ne_of_ne hne.symm hb₁₂]
  have h32 : π₃ a₂ = b₂ := by simp [π₃]
  let π₄ : Equiv.Perm ι := Equiv.swap (π₃ a₃) b₃ * π₃
  refine ⟨π₄, ?_, ?_, ?_, by simp [π₄]⟩
  · have hne : π₃ a₃ ≠ b₀ := by rw [← h30]; exact π₃.injective.ne ha₀₃.symm
    simp [π₄, h30, Equiv.swap_apply_of_ne_of_ne hne.symm hb₀₃]
  · have hne : π₃ a₃ ≠ b₁ := by rw [← h31]; exact π₃.injective.ne ha₁₃.symm
    simp [π₄, h31, Equiv.swap_apply_of_ne_of_ne hne.symm hb₁₃]
  · have hne : π₃ a₃ ≠ b₂ := by rw [← h32]; exact π₃.injective.ne ha₂₃.symm
    simp [π₄, h32, Equiv.swap_apply_of_ne_of_ne hne.symm hb₂₃]

private theorem hildebrand_two_by_two_bound {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {ρ U₀ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ)
    {lam : Fin m × Fin n → ℝ} (hlam_nn : ∀ p, 0 ≤ lam p)
    (hρ : ρ = unitaryConj U₀ (Matrix.diagonal (fun p => (lam p : ℂ))))
    (hppt : ∀ U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ, IsPPT (unitaryConj U ρ))
    {q₁ q₂ p_max p_min : Fin m × Fin n}
    (h01 : q₁ ≠ q₂) (h02 : q₁ ≠ p_max) (h03 : q₁ ≠ p_min)
    (h12 : q₂ ≠ p_max) (h13 : q₂ ≠ p_min) (h23 : p_max ≠ p_min) :
    lam p_max - lam p_min ≤ 2 * Real.sqrt (lam q₁ * lam q₂) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hlt₀₁ : i₀ < i₁ := Fin.lt_def.mpr (by dsimp [i₀, i₁]; omega)
  have hc₀₁ : Fin.castLE hmn i₀ ≠ Fin.castLE hmn i₁ := (Fin.castLE_injective hmn).ne hi₀₁
  let a₀ : Fin m × Fin n := (i₀, Fin.castLE hmn i₀)
  let a₁ : Fin m × Fin n := (i₁, Fin.castLE hmn i₁)
  let a₂ : Fin m × Fin n := (i₀, Fin.castLE hmn i₁)
  let a₃ : Fin m × Fin n := (i₁, Fin.castLE hmn i₀)
  rcases exists_perm_map_four
      (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
      (b₀ := q₁) (b₁ := q₂) (b₂ := p_max) (b₃ := p_min)
      (fun h => hi₀₁ (congrArg Prod.fst h))
      (fun h => hc₀₁ (congrArg Prod.snd h))
      (fun h => hi₀₁ (congrArg Prod.fst h))
      (fun h => hi₀₁.symm (congrArg Prod.fst h))
      (fun h => hc₀₁.symm (congrArg Prod.snd h))
      (fun h => hi₀₁ (congrArg Prod.fst h))
      h01 h02 h03 h12 h13 h23 with ⟨π, hπ₀, hπ₁, hπ₂, hπ₃⟩
  have hLMI := hildebrandLMI_posSemidef_of_unitary_diag hmn hU₀ hρ hppt π
  have hquad : ∀ t₀ t₁ : ℝ,
      0 ≤ 2 * lam q₁ * t₀ ^ 2 + 2 * (lam p_max - lam p_min) * t₀ * t₁ + 2 * lam q₂ * t₁ ^ 2 := by
    intro t₀ t₁
    let v : Fin m → ℝ := fun i => if i = i₀ then t₀ else if i = i₁ then t₁ else 0
    have hnn := hLMI.dotProduct_mulVec_nonneg v
    have heval : star v ⬝ᵥ (hildebrandLMI hmn π lam).mulVec v =
        2 * lam q₁ * t₀ ^ 2 + 2 * (lam p_max - lam p_min) * t₀ * t₁ + 2 * lam q₂ * t₁ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
      rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hi₀₁]
        have hsub : ∀ i : Fin m,
            (∑ j : Fin m, hildebrandLMI hmn π lam i j * v j) =
              hildebrandLMI hmn π lam i i₀ * t₀ + hildebrandLMI hmn π lam i i₁ * t₁ := fun i => by
          rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hi₀₁]; simp [v, hi₀₁.symm]
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [v, hj.1, hj.2]
        rw [hsub i₀, hsub i₁]
        have hnot₁₀ : ¬ (i₁ < i₀) := not_lt_of_gt hlt₀₁
        simp only [v, hi₀₁, hi₀₁.symm, hildebrandLMI, Matrix.of_apply, hlt₀₁, hnot₁₀, ↓reduceIte]
        change t₀ * (2 * lam (π a₀) * t₀ + (lam (π a₂) - lam (π a₃)) * t₁) +
          t₁ * ((lam (π a₂) - lam (π a₃)) * t₀ + 2 * lam (π a₁) * t₁) = _
        rw [hπ₀, hπ₁, hπ₂, hπ₃]; ring
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, hi.1, hi.2]
    linarith
  by_cases hq₁ : lam q₁ = 0
  · rw [hq₁, zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hgt
    push Not at hgt
    let δ : ℝ := lam p_max - lam p_min
    have hδ : 0 < δ := hgt
    have hR := hquad (-(lam q₂ / δ + 1)) 1
    rw [hq₁] at hR
    have hsimp : 2 * 0 * (-(lam q₂ / δ + 1)) ^ 2 + 2 * δ * (-(lam q₂ / δ + 1)) * 1 +
        2 * lam q₂ * 1 ^ 2 = -2 * δ := by
      have hne : δ ≠ 0 := ne_of_gt hδ
      field_simp [hne]; ring
    change 0 ≤ 2 * 0 * (-(lam q₂ / δ + 1)) ^ 2 + 2 * δ * (-(lam q₂ / δ + 1)) * 1 +
        2 * lam q₂ * 1 ^ 2 at hR
    linarith
  · by_cases hq₂ : lam q₂ = 0
    · rw [hq₂, mul_zero, Real.sqrt_zero, mul_zero]
      by_contra hgt
      push Not at hgt
      let δ : ℝ := lam p_max - lam p_min
      have hδ : 0 < δ := hgt
      have hR := hquad 1 (-(lam q₁ / δ + 1))
      rw [hq₂] at hR
      have hsimp : 2 * lam q₁ * 1 ^ 2 + 2 * δ * 1 * (-(lam q₁ / δ + 1)) +
          2 * 0 * (-(lam q₁ / δ + 1)) ^ 2 = -2 * δ := by
        have hne : δ ≠ 0 := ne_of_gt hδ
        field_simp [hne]; ring
      change 0 ≤ 2 * lam q₁ * 1 ^ 2 + 2 * δ * 1 * (-(lam q₁ / δ + 1)) +
          2 * 0 * (-(lam q₁ / δ + 1)) ^ 2 at hR
      linarith
    · have hp₁ : 0 < lam q₁ := lt_of_le_of_ne (hlam_nn q₁) (Ne.symm hq₁)
      have hp₂ : 0 < lam q₂ := lt_of_le_of_ne (hlam_nn q₂) (Ne.symm hq₂)
      let s₁ := Real.sqrt (lam q₁)
      let s₂ := Real.sqrt (lam q₂)
      have hs₁_sq : s₁ ^ 2 = lam q₁ := Real.sq_sqrt (hlam_nn q₁)
      have hs₂_sq : s₂ ^ 2 = lam q₂ := Real.sq_sqrt (hlam_nn q₂)
      have hs_pos : 0 < s₁ * s₂ := mul_pos (Real.sqrt_pos.mpr hp₁) (Real.sqrt_pos.mpr hp₂)
      have h := hquad s₂ (-s₁)
      rw [Real.sqrt_mul (hlam_nn q₁)]
      change lam p_max - lam p_min ≤ 2 * (s₁ * s₂)
      nlinarith [hs₁_sq, hs₂_sq, hs_pos]

private theorem concave_quad_nonneg_on_Icc {A B C lo hi c : ℝ}
    (hA : A ≤ 0) (hlo : lo ≤ c) (hhi : c ≤ hi)
    (h_lo : 0 ≤ A * lo ^ 2 + B * lo + C)
    (h_hi : 0 ≤ A * hi ^ 2 + B * hi + C) :
    0 ≤ A * c ^ 2 + B * c + C := by
  by_cases h_eq : lo = hi
  · have hc : c = lo := le_antisymm (hhi.trans h_eq.symm.le) hlo
    subst hc; exact h_lo
  · have hlt : lo < hi := lt_of_le_of_ne (hlo.trans hhi) h_eq
    let t : ℝ := (c - lo) / (hi - lo)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = (hi - c) / (hi - lo) := by
        dsimp [t]; rw [one_sub_div (by linarith)]; ring
      rw [this]; exact div_nonneg (by linarith) (by linarith)
    have hc_eq : c = (1 - t) * lo + t * hi := by
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr hlt)]
      ring
    have hid : A * c ^ 2 + B * c + C =
        (1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C) -
          A * t * (1 - t) * (hi - lo) ^ 2 := by
      rw [hc_eq]; ring
    rw [hid]
    have h1 : 0 ≤ (1 - t) * (A * lo ^ 2 + B * lo + C) := mul_nonneg ht1 h_lo
    have h2 : 0 ≤ t * (A * hi ^ 2 + B * hi + C) := mul_nonneg ht0 h_hi
    have h3 : A * t * (1 - t) * (hi - lo) ^ 2 ≤ 0 := by
      have ht_nn : 0 ≤ t * (1 - t) * (hi - lo) ^ 2 :=
        mul_nonneg (mul_nonneg ht0 ht1) (sq_nonneg _)
      nlinarith
    linarith

private theorem complete_sq_three_halves (T A B : ℝ) :
    (3 / 2 : ℝ) * T ^ 2 - (A * T - B) =
      (3 / 2 : ℝ) * (T - A / 3) ^ 2 + (6 * B - A ^ 2) / 6 := by
  ring

private theorem disc_identity_six (Dr c x z : ℝ) :
    let d := x ^ 2
    let b := z ^ 2
    let M := c + 2 * x * z
    6 * (Dr * ((M + b) * (c + d) + (Dr - 2) * M * b - c ^ 2 - d ^ 2)) - (Dr * (M + b)) ^ 2 =
      Dr * ((Dr - 6) * ((M - b) * (3 * b - M) + 2 * b ^ 2) +
        6 * (-c ^ 2 + (x ^ 2 - 2 * x * z + 3 * z ^ 2) * c +
          (-x ^ 4 + 2 * x ^ 3 * z - 3 * x ^ 2 * z ^ 2 + 4 * x * z ^ 3 - z ^ 4))) := by
  dsimp only
  ring

private theorem disc_six_nonneg {Dr c x z : ℝ} (hD6 : 6 ≤ Dr) (hx : 0 ≤ x) (hxz : x ≤ z)
    (hc1 : x ^ 2 ≤ c) (hc2 : z ^ 2 - 2 * x * z ≤ c) (hc3 : c ≤ z ^ 2) :
    0 ≤ Dr * ((Dr - 6) * (((c + 2 * x * z) - z ^ 2) * (3 * z ^ 2 - (c + 2 * x * z)) + 2 * (z ^ 2) ^ 2) +
      6 * (-c ^ 2 + (x ^ 2 - 2 * x * z + 3 * z ^ 2) * c +
        (-x ^ 4 + 2 * x ^ 3 * z - 3 * x ^ 2 * z ^ 2 + 4 * x * z ^ 3 - z ^ 4))) := by
  have hz : 0 ≤ z := le_trans hx hxz
  have hM_ge : 0 ≤ (c + 2 * x * z) - z ^ 2 := by linarith
  have hM_le : 0 ≤ 3 * z ^ 2 - (c + 2 * x * z) := by
    have : x * z ≤ z ^ 2 := by nlinarith
    linarith
  have hterm1 : 0 ≤ (Dr - 6) *
      (((c + 2 * x * z) - z ^ 2) * (3 * z ^ 2 - (c + 2 * x * z)) + 2 * (z ^ 2) ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg hM_ge hM_le) (by positivity))
  let c_lo : ℝ := max (x ^ 2) (z ^ 2 - 2 * x * z)
  have hclo_le : c_lo ≤ c := max_le hc1 hc2
  have hterm2 : 0 ≤ (-1 : ℝ) * c ^ 2 + (x ^ 2 - 2 * x * z + 3 * z ^ 2) * c +
      (-x ^ 4 + 2 * x ^ 3 * z - 3 * x ^ 2 * z ^ 2 + 4 * x * z ^ 3 - z ^ 4) := by
    refine concave_quad_nonneg_on_Icc (A := -1) (lo := c_lo) (hi := z ^ 2) (c := c) (by norm_num)
      hclo_le hc3 ?_ ?_
    · by_cases hmax : z ^ 2 - 2 * x * z ≤ x ^ 2
      · rw [show c_lo = x ^ 2 from max_eq_left hmax]
        let u : ℝ := x ^ 2 + 2 * x * z - z ^ 2
        have hu0 : 0 ≤ u := by dsimp [u]; linarith
        have hu_le : 0 ≤ 2 * x ^ 2 - u := by
          have : 2 * x ^ 2 - u = (z - x) ^ 2 := by dsimp [u]; ring
          rw [this]; exact sq_nonneg _
        have hid : (-1 : ℝ) * (x ^ 2) ^ 2 + (x ^ 2 - 2 * x * z + 3 * z ^ 2) * (x ^ 2) +
            (-x ^ 4 + 2 * x ^ 3 * z - 3 * x ^ 2 * z ^ 2 + 4 * x * z ^ 3 - z ^ 4) =
            4 * x ^ 2 * (z - x) * (z + x) + 2 * x ^ 4 + u * (2 * x ^ 2 - u) := by
          dsimp [u]; ring
        rw [hid]
        have hzx : 0 ≤ z - x := by linarith
        have h1 : 0 ≤ 4 * x ^ 2 * (z - x) * (z + x) :=
          mul_nonneg (mul_nonneg (by positivity) hzx) (by positivity)
        have h2 : 0 ≤ u * (2 * x ^ 2 - u) := mul_nonneg hu0 hu_le
        have h3 : 0 ≤ 2 * x ^ 4 := by positivity
        linarith
      · push Not at hmax
        rw [show c_lo = z ^ 2 - 2 * x * z from max_eq_right (le_of_lt hmax)]
        have hid : (-1 : ℝ) * (z ^ 2 - 2 * x * z) ^ 2 +
            (x ^ 2 - 2 * x * z + 3 * z ^ 2) * (z ^ 2 - 2 * x * z) +
            (-x ^ 4 + 2 * x ^ 3 * z - 3 * x ^ 2 * z ^ 2 + 4 * x * z ^ 3 - z ^ 4) =
            (z ^ 2 - 2 * x * z) * (z ^ 2 + 2 * x * z) +
              x ^ 2 * ((z - x) * (z + x) + z ^ 2) := by
          ring
        rw [hid]
        have hzx : 0 ≤ z - x := by linarith
        have h1 : 0 ≤ (z ^ 2 - 2 * x * z) * (z ^ 2 + 2 * x * z) :=
          mul_nonneg (by linarith [sq_nonneg x]) (by positivity)
        have h2 : 0 ≤ x ^ 2 * ((z - x) * (z + x) + z ^ 2) :=
          mul_nonneg (by positivity) (add_nonneg (mul_nonneg hzx (by positivity)) (by positivity))
        linarith
    · have hid : (-1 : ℝ) * (z ^ 2) ^ 2 + (x ^ 2 - 2 * x * z + 3 * z ^ 2) * (z ^ 2) +
          (-x ^ 4 + 2 * x ^ 3 * z - 3 * x ^ 2 * z ^ 2 + 4 * x * z ^ 3 - z ^ 4) =
          (z - x) * (z ^ 3 + 3 * x * z ^ 2 + x ^ 2 * z + x ^ 3) + 2 * x ^ 3 * z := by ring
      rw [hid]
      have hzx : 0 ≤ z - x := by linarith
      have h1 : 0 ≤ (z - x) * (z ^ 3 + 3 * x * z ^ 2 + x ^ 2 * z + x ^ 3) :=
        mul_nonneg hzx (by positivity)
      have h2 : 0 ≤ 2 * x ^ 3 * z := by positivity
      linarith
  exact mul_nonneg (by linarith) (by linarith)

private theorem purity_bound_ordered_tuple {D : ℕ} (hD : D = 4 ∨ 6 ≤ D)
    (y : Fin D → ℝ) (hy_nn : ∀ k, 0 ≤ y k) (hy_mono : Monotone y)
    (h_hild : y ⟨D - 1, by omega⟩ - y ⟨1, by omega⟩ ≤
      2 * Real.sqrt (y ⟨0, by omega⟩ * y ⟨2, by omega⟩)) :
    (D : ℝ) * (∑ k : Fin D, (y k) ^ 2) ≤ (3 / 2 : ℝ) * (∑ k : Fin D, y k) ^ 2 := by
  let d : ℝ := y ⟨0, by omega⟩
  let c : ℝ := y ⟨1, by omega⟩
  let b : ℝ := y ⟨2, by omega⟩
  let x : ℝ := Real.sqrt d
  let z : ℝ := Real.sqrt b
  have hd_nn : 0 ≤ d := hy_nn _
  have hb_nn : 0 ≤ b := hy_nn _
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg d
  have hz_nn : 0 ≤ z := Real.sqrt_nonneg b
  have hx_sq : x ^ 2 = d := Real.sq_sqrt hd_nn
  have hz_sq : z ^ 2 = b := Real.sq_sqrt hb_nn
  have hdc : d ≤ c := hy_mono (Fin.le_iff_val_le_val.mpr (by norm_num))
  have hcb : c ≤ b := hy_mono (Fin.le_iff_val_le_val.mpr (by norm_num))
  have hxz : x ≤ z := Real.sqrt_le_sqrt (hdc.trans hcb)
  let M : ℝ := c + 2 * x * z
  have hM_eq : c + 2 * Real.sqrt (d * b) = M := by
    dsimp [M, x, z]; rw [Real.sqrt_mul hd_nn]; ring
  have hD4_pre : 4 ≤ D := by rcases hD with h | h <;> omega
  have hmax_le_M : y ⟨D - 1, by omega⟩ ≤ M := by
    have : y ⟨D - 1, by omega⟩ ≤ c + 2 * Real.sqrt (d * b) := by linarith
    linarith
  have hb_le_M : b ≤ M :=
    le_trans (hy_mono (Fin.le_iff_val_le_val.mpr (by dsimp; omega))) hmax_le_M
  let c_lo : ℝ := max (x ^ 2) (z ^ 2 - 2 * x * z)
  have hclo_le_c : c_lo ≤ c := max_le (by linarith) (by dsimp [M] at hb_le_M; linarith)
  have hc_le_z2 : c ≤ z ^ 2 := by linarith
  rcases hD with rfl | hD6
  · -- Case `D = 4`: `y = (d, c, b, y₃)` with `b ≤ y₃ ≤ M`
    let y₃ : ℝ := y ⟨3, by omega⟩
    have hb_le_y3 : b ≤ y₃ := hy_mono (Fin.le_iff_val_le_val.mpr (by norm_num))
    have hy3_le_M : y₃ ≤ M := hmax_le_M
    have hsum1 : (∑ k : Fin 4, y k) = d + c + b + y₃ := by
      rw [Fin.sum_univ_four]; rfl
    have hsum2 : (∑ k : Fin 4, (y k) ^ 2) = d ^ 2 + c ^ 2 + b ^ 2 + y₃ ^ 2 := by
      rw [Fin.sum_univ_four]; rfl
    rw [hsum1, hsum2]
    suffices h4 : 0 ≤ (-5 : ℝ) * y₃ ^ 2 + 6 * (d + c + b) * y₃ +
        (3 * (d + c + b) ^ 2 - 8 * (d ^ 2 + c ^ 2 + b ^ 2)) by
      push_cast; linarith
    refine concave_quad_nonneg_on_Icc (lo := b) (hi := M) (c := y₃) (by norm_num)
      hb_le_y3 hy3_le_M ?_ ?_
    · have hid1 : (-5 : ℝ) * b ^ 2 + 6 * (d + c + b) * b +
          (3 * (d + c + b) ^ 2 - 8 * (d ^ 2 + c ^ 2 + b ^ 2)) =
          (-5 : ℝ) * c ^ 2 + (6 * x ^ 2 + 12 * z ^ 2) * c +
            (-5 * x ^ 4 + 12 * x ^ 2 * z ^ 2 - 4 * z ^ 4) := by
        rw [← hx_sq, ← hz_sq]; ring
      rw [hid1]
      refine concave_quad_nonneg_on_Icc (lo := c_lo) (hi := z ^ 2) (c := c) (by norm_num)
        hclo_le_c hc_le_z2 ?_ ?_
      · by_cases hmax : z ^ 2 - 2 * x * z ≤ x ^ 2
        · have hclo : c_lo = x ^ 2 := max_eq_left hmax
          rw [hclo]
          have hfac : (-5 : ℝ) * (x ^ 2) ^ 2 + (6 * x ^ 2 + 12 * z ^ 2) * (x ^ 2) +
              (-5 * x ^ 4 + 12 * x ^ 2 * z ^ 2 - 4 * z ^ 4) =
              4 * (z ^ 2 + 2 * x * z - x ^ 2) * (x ^ 2 + 2 * x * z - z ^ 2) := by ring
          rw [hfac]
          have h1 : 0 ≤ z ^ 2 + 2 * x * z - x ^ 2 := by nlinarith
          have h2 : 0 ≤ x ^ 2 + 2 * x * z - z ^ 2 := by linarith
          exact mul_nonneg (mul_nonneg (by norm_num) h1) h2
        · push Not at hmax
          have hclo : c_lo = z ^ 2 - 2 * x * z := max_eq_right (le_of_lt hmax)
          rw [hclo]
          have hfac : (-5 : ℝ) * (z ^ 2 - 2 * x * z) ^ 2 +
              (6 * x ^ 2 + 12 * z ^ 2) * (z ^ 2 - 2 * x * z) +
              (-5 * x ^ 4 + 12 * x ^ 2 * z ^ 2 - 4 * z ^ 4) =
              (z ^ 2 - 2 * x * z - x ^ 2) * (5 * x ^ 2 + 2 * x * z + 3 * z ^ 2) := by ring
          rw [hfac]
          exact mul_nonneg (by linarith) (by positivity)
      · have hfac : (-5 : ℝ) * (z ^ 2) ^ 2 + (6 * x ^ 2 + 12 * z ^ 2) * (z ^ 2) +
            (-5 * x ^ 4 + 12 * x ^ 2 * z ^ 2 - 4 * z ^ 4) =
            3 * (z ^ 2 - x ^ 2) * (z ^ 2 + x ^ 2) + 18 * x ^ 2 * (z ^ 2 - x ^ 2) + 16 * x ^ 4 := by
          ring
        rw [hfac]
        have hz2_ge : x ^ 2 ≤ z ^ 2 := by nlinarith
        nlinarith [sq_nonneg x, sq_nonneg z]
    · have hid2 : (-5 : ℝ) * M ^ 2 + 6 * (d + c + b) * M +
          (3 * (d + c + b) ^ 2 - 8 * (d ^ 2 + c ^ 2 + b ^ 2)) =
          (-4 : ℝ) * c ^ 2 + (12 * x ^ 2 - 8 * x * z + 12 * z ^ 2) * c +
            (-5 * x ^ 4 + 12 * x ^ 3 * z - 14 * x ^ 2 * z ^ 2 + 12 * x * z ^ 3 - 5 * z ^ 4) := by
        dsimp [M]; rw [← hx_sq, ← hz_sq]; ring
      rw [hid2]
      refine concave_quad_nonneg_on_Icc (lo := c_lo) (hi := z ^ 2) (c := c) (by norm_num)
        hclo_le_c hc_le_z2 ?_ ?_
      · by_cases hmax : z ^ 2 - 2 * x * z ≤ x ^ 2
        · have hclo : c_lo = x ^ 2 := max_eq_left hmax
          rw [hclo]
          have hfac : (-4 : ℝ) * (x ^ 2) ^ 2 + (12 * x ^ 2 - 8 * x * z + 12 * z ^ 2) * (x ^ 2) +
              (-5 * x ^ 4 + 12 * x ^ 3 * z - 14 * x ^ 2 * z ^ 2 + 12 * x * z ^ 3 - 5 * z ^ 4) =
              (x ^ 2 + 2 * x * z - z ^ 2) * (2 * x ^ 2 + (x - z) ^ 2 + 4 * z ^ 2) := by ring
          rw [hfac]
          exact mul_nonneg (by linarith) (by positivity)
        · push Not at hmax
          have hclo : c_lo = z ^ 2 - 2 * x * z := max_eq_right (le_of_lt hmax)
          rw [hclo]
          have hfac : (-4 : ℝ) * (z ^ 2 - 2 * x * z) ^ 2 +
              (12 * x ^ 2 - 8 * x * z + 12 * z ^ 2) * (z ^ 2 - 2 * x * z) +
              (-5 * x ^ 4 + 12 * x ^ 3 * z - 14 * x ^ 2 * z ^ 2 + 12 * x * z ^ 3 - 5 * z ^ 4) =
              (z ^ 2 - 2 * x * z - x ^ 2) * (5 * x ^ 2 + 2 * x * z + 3 * z ^ 2) := by ring
          rw [hfac]
          exact mul_nonneg (by linarith) (by positivity)
      · have hfac : (-4 : ℝ) * (z ^ 2) ^ 2 + (12 * x ^ 2 - 8 * x * z + 12 * z ^ 2) * (z ^ 2) +
            (-5 * x ^ 4 + 12 * x ^ 3 * z - 14 * x ^ 2 * z ^ 2 + 12 * x * z ^ 3 - 5 * z ^ 4) =
            (z ^ 2 + 2 * x * z - x ^ 2) * (4 * x ^ 2 + (x - z) ^ 2 + 2 * z ^ 2) := by ring
        rw [hfac]
        have h1 : 0 ≤ z ^ 2 + 2 * x * z - x ^ 2 := by nlinarith
        exact mul_nonneg h1 (by positivity)
  · -- Case `6 ≤ D`: Bhatia–Davis on `y_2, ..., y_{D - 1} ∈ [b, M]` and completing the square in `T`
    have hD6R : (6 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD6
    let i₀ : Fin D := ⟨0, by omega⟩
    let i₁ : Fin D := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    let S_top : Finset (Fin D) := (Finset.univ.erase i₀).erase i₁
    have hcard_top : (S_top.card : ℝ) = (D : ℝ) - 2 := by
      have hm1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
      have h2 : 2 ≤ D := by omega
      have : D - 1 - 1 = D - 2 := by omega
      rw [this, Nat.cast_sub h2]; norm_num
    have hsplit : ∀ f : Fin D → ℝ,
        (∑ k : Fin D, f k) = f i₀ + f i₁ + ∑ k ∈ S_top, f k := fun f => by
      have hm1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
          ← Finset.add_sum_erase (Finset.univ.erase i₀) f hm1]
      dsimp [S_top]; ring
    have hbd_each : ∀ k ∈ S_top, (y k) ^ 2 ≤ (M + b) * y k - M * b := by
      intro k hk
      have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk2 : 2 ≤ k.1 := by
        have hne0 : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        have hne1 : k.1 ≠ 1 := fun h => hk1 (Fin.ext h)
        omega
      have hlo : b ≤ y k := hy_mono (Fin.le_iff_val_le_val.mpr hk2)
      have hhi : y k ≤ M :=
        le_trans (hy_mono (Fin.le_iff_val_le_val.mpr (by dsimp; have := k.isLt; omega))) hmax_le_M
      nlinarith
    have hbd_sum : (∑ k ∈ S_top, (y k) ^ 2) ≤
        (M + b) * (∑ k ∈ S_top, y k) - ((D : ℝ) - 2) * M * b := by
      calc (∑ k ∈ S_top, (y k) ^ 2)
          ≤ ∑ k ∈ S_top, ((M + b) * y k - M * b) := Finset.sum_le_sum hbd_each
        _ = (M + b) * (∑ k ∈ S_top, y k) - ((D : ℝ) - 2) * M * b := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
              hcard_top, mul_assoc]
    let S : ℝ := ∑ k ∈ S_top, y k
    let T : ℝ := d + c + S
    have hT_eq : (∑ k : Fin D, y k) = T := hsplit y
    have hsq_le : (∑ k : Fin D, (y k) ^ 2) ≤
        (M + b) * S - ((D : ℝ) - 2) * M * b + c ^ 2 + d ^ 2 := by
      rw [hsplit (fun k => (y k) ^ 2)]
      change d ^ 2 + c ^ 2 + ∑ k ∈ S_top, (y k) ^ 2 ≤ _
      linarith
    rw [hT_eq]
    let A : ℝ := (D : ℝ) * (M + b)
    let B : ℝ := (D : ℝ) * ((M + b) * (c + d) + ((D : ℝ) - 2) * M * b - c ^ 2 - d ^ 2)
    have hnum_le : (D : ℝ) * (∑ k : Fin D, (y k) ^ 2) ≤ A * T - B := by
      have h1 : (D : ℝ) * (∑ k : Fin D, (y k) ^ 2) ≤
          (D : ℝ) * ((M + b) * S - ((D : ℝ) - 2) * M * b + c ^ 2 + d ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have h2 : (D : ℝ) * ((M + b) * S - ((D : ℝ) - 2) * M * b + c ^ 2 + d ^ 2) = A * T - B := by
        have hlin : ∀ (Dr Mr br cr dr Sr : ℝ),
            Dr * ((Mr + br) * Sr - (Dr - 2) * Mr * br + cr ^ 2 + dr ^ 2) =
              (Dr * (Mr + br)) * (dr + cr + Sr) -
                (Dr * ((Mr + br) * (cr + dr) + (Dr - 2) * Mr * br - cr ^ 2 - dr ^ 2)) := by
          intros; ring
        exact hlin (D : ℝ) M b c d S
      linarith
    suffices hdisc : 0 ≤ 6 * B - A ^ 2 by
      have hcs := complete_sq_three_halves T A B
      have hsq_nn : 0 ≤ (3 / 2 : ℝ) * (T - A / 3) ^ 2 := by positivity
      linarith
    have hdecomp : 6 * B - A ^ 2 =
        (D : ℝ) * (((D : ℝ) - 6) * (((c + 2 * x * z) - z ^ 2) * (3 * z ^ 2 - (c + 2 * x * z)) +
          2 * (z ^ 2) ^ 2) +
          6 * (-c ^ 2 + (x ^ 2 - 2 * x * z + 3 * z ^ 2) * c +
            (-x ^ 4 + 2 * x ^ 3 * z - 3 * x ^ 2 * z ^ 2 + 4 * x * z ^ 3 - z ^ 4))) := by
      have hid := disc_identity_six (D : ℝ) c x z
      dsimp only [A, B, M]
      rw [← hx_sq, ← hz_sq]
      exact hid
    rw [hdecomp]
    exact disc_six_nonneg hD6R hx_nn hxz (by rw [hx_sq]; exact hdc)
      (by dsimp only [M] at hb_le_M; rw [hz_sq]; linarith) hc_le_z2

/-- Every absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n` (`2 ≤ m, 2 ≤ n`) satisfies
`(m * n : ℝ) * (ρ * ρ).trace.re ≤ 3 / 2`. -/
theorem purity_mul_dim_le_three_halves_of_isAbsolutelyPPT {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : IsAbsolutelyPPT ρ) :
    (m * n : ℝ) * (ρ * ρ).trace.re ≤ 3 / 2 := by
  suffices h_ord : ∀ {m' n' : ℕ}, 2 ≤ m' → m' ≤ n' →
      ∀ {σ : Matrix (Fin m' × Fin n') (Fin m' × Fin n') ℂ}, IsAbsolutelyPPT σ →
        (m' * n' : ℝ) * (σ * σ).trace.re ≤ 3 / 2 by
    by_cases hmn : m ≤ n
    · exact h_ord hm hmn hρ
    · have hnm : n ≤ m := le_of_not_ge hmn
      have hsw := h_ord hn hnm (isAbsolutelyPPT_swapBipartite hρ)
      rw [← swapBipartite_mul, swapBipartite_trace] at hsw
      linarith
  intro m' n' hm' hmn' σ hσ
  let hH := hσ.1.1.isHermitian
  let U₀ : Matrix (Fin m' × Fin n') (Fin m' × Fin n') ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  let lam : Fin m' × Fin n' → ℝ := hH.eigenvalues
  have hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin m' × Fin n') ℂ := hH.eigenvectorUnitary.2
  have hU₀_inv : U₀ᴴ * U₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU₀)
  have hσ_diag : σ = unitaryConj U₀ (Matrix.diagonal (fun p => (lam p : ℂ))) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U₀, lam, unitaryConj, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hlam_nn : ∀ p, 0 ≤ lam p := fun p => by
    let up : Fin m' × Fin n' → ℂ := fun x => U₀ x p
    have hnn := (Complex.le_def.mp (hσ.1.1.dotProduct_mulVec_nonneg up)).1
    have hdiag_eq : U₀ᴴ * σ * U₀ = Matrix.diagonal (fun r => (lam r : ℂ)) := by
      rw [hσ_diag]; unfold unitaryConj
      calc U₀ᴴ * (U₀ * Matrix.diagonal (fun r => (lam r : ℂ)) * U₀ᴴ) * U₀
          = (U₀ᴴ * U₀) * Matrix.diagonal (fun r => (lam r : ℂ)) * (U₀ᴴ * U₀) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r => (lam r : ℂ)) := by rw [hU₀_inv, Matrix.one_mul, Matrix.mul_one]
    have hpp : (U₀ᴴ * σ * U₀) p p = (lam p : ℂ) := by rw [hdiag_eq, Matrix.diagonal_apply_eq]
    have hquad : (U₀ᴴ * σ * U₀) p p = star up ⬝ᵥ σ.mulVec up := by
      simp only [up, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hquad] at hpp
    have hre := congrArg Complex.re hpp
    simp only [Complex.zero_re, Complex.ofReal_re] at hnn hre
    linarith
  have htr1 : (∑ p : Fin m' × Fin n', lam p) = 1 := by
    have htc : σ.trace = (((∑ p : Fin m' × Fin n', lam p) : ℝ) : ℂ) := by
      rw [hσ_diag]; unfold unitaryConj
      rw [Matrix.trace_mul_cycle, hU₀_inv, Matrix.one_mul, Matrix.trace_diagonal]
      push_cast; rfl
    have hre := congrArg Complex.re (htc.symm.trans hσ.1.2)
    rwa [Complex.ofReal_re, Complex.one_re] at hre
  have htr2 : (σ * σ).trace.re = ∑ p : Fin m' × Fin n', (lam p) ^ 2 := by
    let D_mat := Matrix.diagonal (fun p => (lam p : ℂ))
    have hsq : σ * σ = U₀ * (D_mat * D_mat) * U₀ᴴ := by
      rw [hσ_diag]; unfold unitaryConj
      calc (U₀ * D_mat * U₀ᴴ) * (U₀ * D_mat * U₀ᴴ)
          = U₀ * D_mat * (U₀ᴴ * U₀) * D_mat * U₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = U₀ * (D_mat * D_mat) * U₀ᴴ := by
            rw [hU₀_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htc : (σ * σ).trace = (((∑ p : Fin m' × Fin n', (lam p) ^ 2) : ℝ) : ℂ) := by
      rw [hsq, Matrix.trace_mul_cycle, hU₀_inv, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal]
      push_cast
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [htc, Complex.ofReal_re]
  let D : ℕ := m' * n'
  have hD_cases : D = 4 ∨ 6 ≤ D := by
    by_cases h2 : m' = 2 ∧ n' = 2
    · left; dsimp [D]; rw [h2.1, h2.2]
    · right
      dsimp [D]
      by_cases hm3 : 3 ≤ m'
      · have hn2 : 2 ≤ n' := le_trans hm' hmn'
        nlinarith
      · have hm2 : m' = 2 := by omega
        have hn3 : 3 ≤ n' := by omega
        nlinarith
  let e : Fin m' × Fin n' ≃ Fin D := finProdFinEquiv
  let s : Fin D → ℝ := lam ∘ e.symm
  let τ : Equiv.Perm (Fin D) := Tuple.sort s
  let y : Fin D → ℝ := s ∘ τ
  have hy_nn : ∀ k : Fin D, 0 ≤ y k := fun k => hlam_nn (e.symm (τ k))
  have hy_mono : Monotone y := Tuple.monotone_sort s
  have hD4 : 4 ≤ D := by rcases hD_cases with h | h <;> omega
  let k₀ : Fin D := ⟨0, by omega⟩
  let k₁ : Fin D := ⟨1, by omega⟩
  let k₂ : Fin D := ⟨2, by omega⟩
  let kM : Fin D := ⟨D - 1, by omega⟩
  let φ : Fin D ≃ Fin m' × Fin n' := τ.trans e.symm
  have h_hild : y kM - y k₁ ≤ 2 * Real.sqrt (y k₀ * y k₂) := by
    have hk02 : k₀ ≠ k₂ := by intro h; have := congrArg Fin.val h; dsimp [k₀, k₂] at this; omega
    have hk0M : k₀ ≠ kM := by intro h; have := congrArg Fin.val h; dsimp [k₀, kM] at this; omega
    have hk01 : k₀ ≠ k₁ := by intro h; have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
    have hk2M : k₂ ≠ kM := by intro h; have := congrArg Fin.val h; dsimp [k₂, kM] at this; omega
    have hk21 : k₂ ≠ k₁ := by intro h; have := congrArg Fin.val h; dsimp [k₂, k₁] at this; omega
    have hkM1 : kM ≠ k₁ := by intro h; have := congrArg Fin.val h; dsimp [kM, k₁] at this; omega
    exact hildebrand_two_by_two_bound hm' hmn' hU₀ hlam_nn hσ_diag hσ.2
      (φ.injective.ne hk02) (φ.injective.ne hk0M) (φ.injective.ne hk01)
      (φ.injective.ne hk2M) (φ.injective.ne hk21) (φ.injective.ne hkM1)
  have hsum_y : (∑ k : Fin D, y k) = 1 := by
    have h1 : (∑ k : Fin D, y k) = ∑ k : Fin D, s k := Equiv.sum_comp τ s
    have h2 : (∑ k : Fin D, s k) = ∑ p : Fin m' × Fin n', lam p := Equiv.sum_comp e.symm lam
    rw [h1, h2, htr1]
  have hsum_y2 : (∑ k : Fin D, (y k) ^ 2) = (σ * σ).trace.re := by
    have h1 : (∑ k : Fin D, (y k) ^ 2) = ∑ k : Fin D, (s k) ^ 2 :=
      Equiv.sum_comp τ (fun k => (s k) ^ 2)
    have h2 : (∑ k : Fin D, (s k) ^ 2) = ∑ p : Fin m' × Fin n', (lam p) ^ 2 :=
      Equiv.sum_comp e.symm (fun p => (lam p) ^ 2)
    rw [h1, h2, htr2]
  have hp := purity_bound_ordered_tuple hD_cases y hy_nn hy_mono h_hild
  rw [hsum_y, hsum_y2, one_pow, mul_one] at hp
  have hD_cast : (D : ℝ) = ((m' * n' : ℕ) : ℝ) := rfl
  rw [hD_cast, Nat.cast_mul] at hp
  exact hp

theorem trace_conjTranspose_mul_self_re_nonneg {ι : Type*} [Fintype ι]
    (Z : Matrix ι ι ℂ) : 0 ≤ (Zᴴ * Z).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have h : (star (Z j i) * Z j i).re = (Z j i).re ^ 2 + (Z j i).im ^ 2 := by
    simp [Complex.mul_re]; ring
  rw [h]
  positivity

/-- **Frobenius Witness Non-Detection Lemma**: if `W` is Hermitian on `ℂ^m ⊗ ℂ^n` (`2 ≤ m, 2 ≤ n`)
with `0 < W.trace.re` and `(m * n : ℝ) * (W * W).trace.re ≤ 3 * (W.trace.re) ^ 2`, then
`0 ≤ (ρ * W).trace.re` for every absolutely PPT state `ρ`. -/
theorem trace_mul_nonneg_of_isAbsolutelyPPT_of_frobenius_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ρ W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hρ : IsAbsolutelyPPT ρ) (hW_herm : W.IsHermitian) (hW_pos : 0 < W.trace.re)
    (hW_frob : (m * n : ℝ) * (W * W).trace.re ≤ 3 * (W.trace.re) ^ 2) :
    0 ≤ (ρ * W).trace.re := by
  have hρ_herm : ρ.IsHermitian := hρ.1.1.isHermitian
  have hD_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  let t : ℝ := W.trace.re
  let D_inv : ℝ := ((m : ℝ) * (n : ℝ))⁻¹
  let Z₀ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    ((2 * t : ℝ) : ℂ) • ρ + W - ((3 * t * D_inv : ℝ) : ℂ) • 1
  have hZ₀_herm : Z₀.IsHermitian := by
    change Z₀ᴴ = Z₀
    dsimp only [Z₀]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hρ_herm.eq, hW_herm.eq]
    simp
  have hnn : 0 ≤ (Z₀ * Z₀).trace.re := by
    have := trace_conjTranspose_mul_self_re_nonneg Z₀
    rwa [hZ₀_herm.eq] at this
  have htr_1 : (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ).trace.re = (m : ℝ) * (n : ℝ) := by
    simp [Matrix.trace, Fintype.card_prod]
  have htr_ρ : ρ.trace.re = 1 := by rw [hρ.1.2]; norm_num
  have hWρ_eq : (W * ρ).trace = (ρ * W).trace := Matrix.trace_mul_comm W ρ
  have hexp : (Z₀ * Z₀).trace.re =
      4 * t ^ 2 * (ρ * ρ).trace.re + 4 * t * (ρ * W).trace.re + (W * W).trace.re -
        9 * t ^ 2 * D_inv := by
    have halg : Z₀ * Z₀ =
        (((4 * t ^ 2 : ℝ) : ℂ) • (ρ * ρ) + ((2 * t : ℝ) : ℂ) • (ρ * W) +
          ((2 * t : ℝ) : ℂ) • (W * ρ) + W * W) -
          (((12 * t ^ 2 * D_inv : ℝ) : ℂ) • ρ + ((6 * t * D_inv : ℝ) : ℂ) • W) +
          ((9 * t ^ 2 * D_inv ^ 2 : ℝ) : ℂ) • 1 := by
      dsimp only [Z₀]
      ext p q
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [halg]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hWρ_eq,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, htr_ρ, htr_1]
    have hD_mul : D_inv * ((m : ℝ) * (n : ℝ)) = 1 := inv_mul_cancel₀ (ne_of_gt hD_pos)
    calc 4 * t ^ 2 * (ρ * ρ).trace.re + 2 * t * (ρ * W).trace.re + 2 * t * (ρ * W).trace.re +
            (W * W).trace.re - (12 * t ^ 2 * D_inv * 1 + 6 * t * D_inv * W.trace.re) +
            9 * t ^ 2 * D_inv ^ 2 * ((m : ℝ) * (n : ℝ))
        = 4 * t ^ 2 * (ρ * ρ).trace.re + 4 * t * (ρ * W).trace.re + (W * W).trace.re -
            18 * t ^ 2 * D_inv + 9 * t ^ 2 * D_inv * (D_inv * ((m : ℝ) * (n : ℝ))) := by
          dsimp [t]; ring
      _ = 4 * t ^ 2 * (ρ * ρ).trace.re + 4 * t * (ρ * W).trace.re + (W * W).trace.re -
            9 * t ^ 2 * D_inv := by rw [hD_mul]; ring
  have hpurity := purity_mul_dim_le_three_halves_of_isAbsolutelyPPT hm hn hρ
  have hρ2_le : (ρ * ρ).trace.re ≤ (3 / 2 : ℝ) * D_inv := by
    dsimp [D_inv]
    rw [← div_eq_mul_inv, le_div_iff₀ hD_pos]
    linarith
  have hW2_le : (W * W).trace.re ≤ 3 * t ^ 2 * D_inv := by
    dsimp [D_inv, t]
    rw [← div_eq_mul_inv, le_div_iff₀ hD_pos]
    linarith
  have hub : (Z₀ * Z₀).trace.re ≤ 4 * t * (ρ * W).trace.re := by
    rw [hexp]
    have h1 : 4 * t ^ 2 * (ρ * ρ).trace.re ≤ 6 * t ^ 2 * D_inv := by
      have ht2 : 0 ≤ 4 * t ^ 2 := by positivity
      nlinarith
    linarith
  have hprod : 0 ≤ 4 * t * (ρ * W).trace.re := le_trans hnn hub
  have ht_pos : 0 < 4 * t := by dsimp [t]; linarith
  exact nonneg_of_mul_nonneg_right hprod ht_pos

end TruthMines.Results.AbsolutePPTSeparability
