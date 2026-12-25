module

public import TruthMines.Core.Combinatorics.StrongProductCapacity
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TruthMines.Results.ShannonCapacityComputability.Statement.NPO

/-!
# Meiburg's Noncommutative Polynomial Optimization Formulation for Graph Capacity

Supporting lemmas and core equivalences for the `Statement/NPO.lean` operator constraints,
objective operator, and Appendix-C Hermitianization (`M P = P²`) of the noncommutative polynomial optimization (NPO) problem introduced by
Alexander Meiburg, *"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`, Sections 6.2–6.5 and Appendices B–C).

To ensure complete model fidelity across both the closure direction on `F` and the transition
positivity constraint in Section 6.2, we formalize:
1. `IsForwardFinalClosed`: Meiburg's literal Section 6.2 Equations (12)–(13)
   (`F U_{g,h} F U_{g,h}† F = U_{g,h} F U_{g,h}†`).
2. `IsBackwardFinalClosed`: the backwards-reachability closure matching Meiburg's Section 4.3
   Algorithm 1 (`F U_{g,h}† F U_{g,h} F = U_{g,h}† F U_{g,h}`).
3. Both the unmixed partial-isometry / contraction constraints (`IsMeiburgCoreValid` /
   `IsContractionCoreValid`, matching Section 6.4.1 and Appendix B) and the literal Section 6.2
   mixed positivity constraint `0 ≤ U_{g,0} U_{0,g}† ≤ 1` (`IsLiteralMixedCoreValid`).

We also prove Meiburg's Appendix-C Hermitianization equivalence (`M ψ = λ ψ ↔ M P = P²` with
self-adjoint `P` having eigenvalue `λ`) on arbitrary complex Hilbert spaces, and evaluate
`shannonCapacity (⊤ : SimpleGraph V) = 1` for every nonempty finite complete graph.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace TruthMines.Core.Combinatorics
open scoped ComplexConjugate

noncomputable section

/-! ## Shannon capacity of complete graphs -/

/-- Every strong power `(⊤ : SimpleGraph V)^{\boxtimes d}` of a complete graph is complete. -/
theorem strongPower_top_eq_top {V : Type*} (d : ℕ) :
    strongPower (⊤ : SimpleGraph V) d = ⊤ := by
  ext f g
  simp only [strongPower, top_adj]
  refine ⟨fun h => h.1, fun hne => ⟨hne, fun i => ?_⟩⟩
  by_cases hi : f i = g i
  · exact Or.inl hi
  · exact Or.inr hi

/-- For every nonempty finite type `V` and every `d : ℕ`, the independence number of
`strongPower (⊤ : SimpleGraph V) d` is `1`. -/
theorem indepNum_strongPower_top {V : Type*} [Fintype V] [Nonempty V] (d : ℕ) :
    (strongPower (⊤ : SimpleGraph V) d).indepNum = 1 := by
  classical
  rw [strongPower_top_eq_top]
  apply le_antisymm
  · rcases (⊤ : SimpleGraph (Fin d → V)).exists_isNIndepSet_indepNum with ⟨s, hs, hcard⟩
    rw [← hcard]
    by_contra hgt
    have hlt : 1 < s.card := Nat.lt_of_not_le hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
    exact hs hx hy hxy hxy
  · inhabit V
    let f₀ : Fin d → V := fun _ => default
    have hInd : (⊤ : SimpleGraph (Fin d → V)).IsIndepSet
        (({f₀} : Finset (Fin d → V)) : Set (Fin d → V)) := by
      rw [isIndepSet_iff]
      intro x hx y hy hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact False.elim (hne (hx.trans hy.symm))
    simpa using hInd.card_le_indepNum

/-- The Shannon capacity `Θ(K_V)` of any nonempty finite complete graph is `1`. -/
theorem shannonCapacity_top {V : Type*} [Fintype V] [Nonempty V] :
    shannonCapacity (⊤ : SimpleGraph V) = 1 := by
  unfold shannonCapacity
  have hfun : (fun n : {n : ℕ // 0 < n} =>
      ((strongPower (⊤ : SimpleGraph V) n.1).indepNum : ℝ) ^ ((1 : ℝ) / (n.1 : ℝ))) =
      fun _ => (1 : ℝ) := by
    funext n
    rw [indepNum_strongPower_top]
    simp
  have : Nonempty {n : ℕ // 0 < n} := ⟨⟨1, Nat.one_pos⟩⟩
  rw [hfun, ciSup_const]

/-! ## Operator tuple and Meiburg's NPO constraints -/

/-- Contraction-only core constraints (`‖U_{g,0}‖ ≤ 1`, `‖U_{0,g}‖ ≤ 1` without partial-isometry
idempotence), sufficient for all finite-dimensional tensor-product upper bounds
(`arXiv:2403.10985v1`, §6.2 Eqs. (11), (14)–(17)). -/
structure IsContractionCoreValid {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop where
  comm : ∀ g h : V, op.U_R h * op.U_L g = op.U_L g * op.U_R h
  prod_eq : ∀ g h : V, op.U g h = op.U_L g * op.U_R h
  norm_ul_le : ∀ g : V, ‖op.U_L g‖ ≤ 1
  norm_ur_le : ∀ g : V, ‖op.U_R g‖ ≤ 1
  swap_selfAdjoint : star op.S = op.S
  swap_sq : op.S * op.S = 1
  swap_intertwine : ∀ g : V, op.S * op.U_L g = op.U_R g * op.S
  diag_selfAdjoint : star op.D = op.D
  diag_idem : op.D * op.D = op.D
  final_selfAdjoint : star op.F = op.F
  final_idem : op.F * op.F = op.F
  swap_comm_diag : op.S * op.D = op.D * op.S
  swap_comm_final : op.S * op.F = op.F * op.S
  diag_comm_final : op.D * op.F = op.F * op.D
  diag_le_final : op.D ≤ op.F
  diag_closed : ∀ g : V,
    op.D * op.U g g * op.D * star (op.U g g) * op.D = op.U g g * op.D * star (op.U g g)
  confusable_orth : ∀ g h : V, G.Adj g h →
    op.F * op.U g h * op.D * star (op.U g h) * op.F = 0

/-- Contraction-only NPO feasibility with §6.2 forward closure of `F`. -/
def IsContractionForwardNPO {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop :=
  IsContractionCoreValid G op ∧ IsForwardFinalClosed G op

/-- Contraction-only NPO feasibility with Algorithm-1 backwards closure of `F`. -/
def IsContractionBackwardNPO {V : Type*} (G : SimpleGraph V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V H) : Prop :=
  IsContractionCoreValid G op ∧ IsBackwardFinalClosed G op

/-- **Meiburg Appendix-C Hermitianization Equivalence**:
For any operator `M : H →L[ℂ] H` and `lam ≥ 0`, `M` achieves `HasRightEigenvalue M lam` if and only
if there exists a self-adjoint `P` with `M * P = P * P` achieving eigenvalue `lam`. -/
theorem hasRightEigenvalue_iff_hasHermitianSqEigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : H →L[ℂ] H} {lam : ℝ} (hlam : 0 ≤ lam) :
    HasRightEigenvalue M lam ↔ HasHermitianSqEigenvalue M lam := by
  constructor
  · rintro (rfl | ⟨hpos, ψ, hψ, hMψ⟩)
    · exact ⟨le_refl 0, 0, by simp, by simp, Or.inl rfl⟩
    · have hnorm_ne : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
      let u : H := ((‖ψ‖ : ℂ)⁻¹) • ψ
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, hnorm_ne]
      have hu_ne : u ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hu_norm
        norm_num at hu_norm
      have hu_inner : ⟪u, u⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu_norm]
        norm_num
      have hMu : M u = (lam : ℂ) • u := by
        dsimp only [u]
        rw [map_smul, hMψ, smul_comm]
      let P : H →L[ℂ] H := (lam : ℂ) • rankOne ℂ u u
      have hP_pos : P.IsPositive :=
        (isPositive_rankOne_self u).smul_of_nonneg (by exact_mod_cast hlam)
      have hP_sa : star P = P := hP_pos.isSelfAdjoint
      have hMP : M * P = P * P := by
        ext x
        simp only [mul_apply_eq_comp, P, smul_apply, rankOne_apply, map_smul,
          hMu, hu_inner, one_smul]
      have hPu : P u = (lam : ℂ) • u := by
        simp [P, rankOne_apply, hu_norm]
      exact ⟨hlam, P, hP_sa, hMP, Or.inr ⟨u, hu_ne, hPu⟩⟩
  · rintro ⟨_, P, _, hMP, rfl | ⟨ψ, hψ, hPψ⟩⟩
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hlam with rfl | hpos
      · exact Or.inl rfl
      · right
        refine ⟨hpos, ψ, hψ, ?_⟩
        have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have h1 : M ((lam : ℂ) • ψ) = (lam : ℂ) • ((lam : ℂ) • ψ) := by
          calc
            M ((lam : ℂ) • ψ) = M (P ψ) := by rw [hPψ]
            _ = (M * P) ψ := rfl
            _ = (P * P) ψ := by rw [hMP]
            _ = P (P ψ) := rfl
            _ = P ((lam : ℂ) • ψ) := by rw [hPψ]
            _ = (lam : ℂ) • P ψ := map_smul P (lam : ℂ) ψ
            _ = (lam : ℂ) • ((lam : ℂ) • ψ) := by rw [hPψ]
        rw [map_smul] at h1
        exact smul_right_injective H hlamC h1

theorem HasMaxRightEigenvalue.nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : H →L[ℂ] H} {lam : ℝ} (h : HasMaxRightEigenvalue M lam) : 0 ≤ lam :=
  h.2 0 (Or.inl rfl)

theorem HasMaxHermitianSqEigenvalue.toHasHermitianSqEigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : H →L[ℂ] H} {lam : ℝ} (h : HasMaxHermitianSqEigenvalue M lam) :
    HasHermitianSqEigenvalue M lam := by
  rcases h with ⟨hlam, ⟨P, hPsa, hMP, hPmax⟩, _⟩
  refine ⟨hlam, P, hPsa, hMP, ?_⟩
  rcases hPmax.1 with rfl | ⟨_, ψ, hψ, hPψ⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ψ, hψ, hPψ⟩

/-- **Meiburg Appendix-C Maximum-Eigenvalue Equivalence**:
For any operator `M : H →L[ℂ] H` and `lam : ℝ`, `lam` is the attained maximum real right
eigenvalue of `M` (`HasMaxRightEigenvalue M lam`) if and only if `lam` is the attained maximum
eigenvalue across all self-adjoint solutions `P` to `M * P = P * P`
(`HasMaxHermitianSqEigenvalue M lam`), with the rank-one operator `P = lam • rankOne ℂ u u`
attaining `λ_max(P) = lam`. -/
theorem hasMaxRightEigenvalue_iff_hasMaxHermitianSqEigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : H →L[ℂ] H} {lam : ℝ} :
    HasMaxRightEigenvalue M lam ↔ HasMaxHermitianSqEigenvalue M lam := by
  constructor
  · intro hmax
    have hlam : 0 ≤ lam := hmax.nonneg
    have hallP' : ∀ (P' : H →L[ℂ] H), star P' = P' → M * P' = P' * P' →
        ∀ mu : ℝ, HasRightEigenvalue P' mu → mu ≤ lam := by
      intro P' hP'sa hMP' mu hmu
      rcases hmu with rfl | ⟨hmupos, v, hv, hP'v⟩
      · exact hlam
      · have hsq : HasHermitianSqEigenvalue M mu :=
          ⟨hmupos.le, P', hP'sa, hMP', Or.inr ⟨v, hv, hP'v⟩⟩
        exact hmax.2 mu ((hasRightEigenvalue_iff_hasHermitianSqEigenvalue hmupos.le).mpr hsq)
    rcases hmax.1 with rfl | ⟨hpos, ψ, hψ, hMψ⟩
    · refine ⟨le_refl 0, ⟨0, by simp, by simp, Or.inl rfl, ?_⟩, hallP'⟩
      rintro mu (rfl | ⟨hmupos, v, hv, h0v⟩)
      · exact le_refl 0
      · exfalso
        rw [zero_apply] at h0v
        exact hv (smul_eq_zero.mp h0v.symm |>.resolve_left (Complex.ofReal_ne_zero.mpr hmupos.ne'))
    · have hnorm_ne : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
      let u : H := ((‖ψ‖ : ℂ)⁻¹) • ψ
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hnorm_ne]
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
      have hu_inner : ⟪u, u⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
      have hMu : M u = (lam : ℂ) • u := by
        dsimp only [u]; rw [map_smul, hMψ, smul_comm]
      let P : H →L[ℂ] H := (lam : ℂ) • rankOne ℂ u u
      have hP_pos : P.IsPositive :=
        (isPositive_rankOne_self u).smul_of_nonneg (by exact_mod_cast hlam)
      have hP_sa : star P = P := hP_pos.isSelfAdjoint
      have hMP : M * P = P * P := by
        ext x
        simp only [mul_apply_eq_comp, P, smul_apply, rankOne_apply, map_smul,
          hMu, hu_inner, one_smul]
      have hPu : P u = (lam : ℂ) • u := by
        simp [P, rankOne_apply, hu_norm]
      have hP_max : HasMaxRightEigenvalue P lam := by
        refine ⟨Or.inr ⟨hpos, u, hu_ne, hPu⟩, ?_⟩
        rintro mu (rfl | ⟨hmupos, v, hv, hPv⟩)
        · exact hlam
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          have h1 : mu * ‖v‖ = ‖P v‖ := by
            rw [hPv, norm_smul, Complex.norm_real, Real.norm_of_nonneg hmupos.le]
          have h2 : ‖P v‖ ≤ lam * ‖v‖ := by
            dsimp only [P]
            rw [smul_apply, rankOne_apply, norm_smul, norm_smul, Complex.norm_real,
                Real.norm_of_nonneg hlam, hu_norm, mul_one]
            exact mul_le_mul_of_nonneg_left
              (le_trans (norm_inner_le_norm u v) (by rw [hu_norm, one_mul])) hlam
          exact le_of_mul_le_mul_right (h1.trans_le h2) hv_pos
      exact ⟨hlam, ⟨P, hP_sa, hMP, hP_max⟩, hallP'⟩
  · intro h
    have hlam : 0 ≤ lam := h.1
    have hright : HasRightEigenvalue M lam :=
      (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam).mpr h.toHasHermitianSqEigenvalue
    refine ⟨hright, ?_⟩
    rintro mu (rfl | ⟨hmupos, v, hv, hMv⟩)
    · exact hlam
    · rcases (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hmupos.le).mp
          (Or.inr ⟨hmupos, v, hv, hMv⟩) with ⟨_, P', hP'sa, hMP', hP'eig⟩
      rcases hP'eig with h0 | ⟨w, hw, hP'w⟩
      · linarith
      · exact h.2.2 P' hP'sa hMP' mu (Or.inr ⟨hmupos, w, hw, hP'w⟩)

end

end TruthMines.Results.ShannonCapacityComputability
