module

public import TruthMines.Results.LaurentLocalPerturbations.Statement

/-!
# Helper Lemmas for Locally Perturbed Laurent Operators
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open Filter Topology

namespace TruthMines.Results.LaurentLocalPerturbations

theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem memℓp_two_iff (f : ∀ _ : ℤ, ℂ) : Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

theorem translateFun_apply (k : ℤ) (v : Ell2) (i : ℤ) : translateFun k v i = v (i - k) := rfl

theorem norm_translateFun (k : ℤ) (v : Ell2) : ‖translateFun k v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
  congr 1
  exact (Equiv.subRight k).tsum_eq (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal)

@[simp] theorem translate_apply (k : ℤ) (v : Ell2) (i : ℤ) : translate k v i = v (i - k) := rfl

theorem laurentOp_apply (a : ℤ →₀ ℂ) (v : Ell2) (i : ℤ) :
    laurentOp a v i = a.sum fun k c => c * v (i - k) := by
  unfold laurentOp Finsupp.sum
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rfl

theorem defectOp_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (v : Ell2) (s : ℤ) :
    defectOp K v s =
      ∑ i : Fin m, ∑ j : Fin m, if s = ((i : ℕ) : ℤ) then K i j * v ((j : ℕ) : ℤ) else 0 := by
  unfold defectOp
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, lp.coeFn_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
  change K i j • (v ((j : ℕ) : ℤ) • Pi.single (M := fun _ : ℤ => ℂ) ((i : ℕ) : ℤ) 1 s) = _
  by_cases hs : s = ((i : ℕ) : ℤ)
  · subst hs; simp
  · simp [hs]

/-- Hausdorff limits are unique. -/
theorem HausdorffTendsto.unique {X : ℕ → Set ℂ} {L₁ L₂ : Set ℂ}
    (h₁ : HausdorffTendsto X L₁) (h₂ : HausdorffTendsto X L₂) : L₁ = L₂ := by
  obtain ⟨Y₁, M₁, hY₁, rfl, hT₁⟩ := h₁
  obtain ⟨Y₂, M₂, hY₂, rfl, hT₂⟩ := h₂
  have hEq : Y₁ =ᶠ[atTop] Y₂ := by
    filter_upwards [hY₁, hY₂] with n h1 h2
    exact TopologicalSpace.NonemptyCompacts.ext (h1.trans h2.symm)
  rw [tendsto_nhds_unique (hT₁.congr' hEq) hT₂]

/-- A sufficient criterion for Hausdorff convergence: eventually `X n` is a nonempty compact subset
of `L` that is `ε n`-dense in `L`, with `ε n → 0`. -/
theorem hausdorffTendsto_of_approx {X : ℕ → Set ℂ} {L : Set ℂ} (hL : IsCompact L)
    (hLne : L.Nonempty) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsCompact (X n) ∧ (X n).Nonempty ∧ X n ⊆ L ∧
      ∀ x ∈ L, ∃ y ∈ X n, dist x y ≤ ε n) :
    HausdorffTendsto X L := by
  classical
  let M : TopologicalSpace.NonemptyCompacts ℂ := ⟨⟨L, hL⟩, hLne⟩
  let Y : ℕ → TopologicalSpace.NonemptyCompacts ℂ := fun n =>
    if h : IsCompact (X n) ∧ (X n).Nonempty then ⟨⟨X n, h.1⟩, h.2⟩ else M
  have hYeq : ∀ n, IsCompact (X n) ∧ (X n).Nonempty → (Y n : Set ℂ) = X n := by
    intro n h
    simp only [Y, h.1, h.2, and_self, ↓reduceDIte]
    rfl
  refine ⟨Y, M, ?_, rfl, ?_⟩
  · filter_upwards [hX] with n hn
    exact hYeq n ⟨hn.1, hn.2.1⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε
    filter_upwards [hX] with n ⟨hc, hne, hsub, hdense⟩
    obtain ⟨x₀, hx₀⟩ := hLne
    obtain ⟨y₀, -, hy₀⟩ := hdense x₀ hx₀
    have hε0 : 0 ≤ ε n := le_trans dist_nonneg hy₀
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, hYeq n ⟨hc, hne⟩]
    refine Metric.hausdorffDist_le_of_mem_dist hε0 ?_ ?_
    · intro y hy
      exact ⟨y, hsub hy, by rw [dist_self]; exact hε0⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hdense x hx
      exact ⟨y, hy, hxy⟩

end TruthMines.Results.LaurentLocalPerturbations
