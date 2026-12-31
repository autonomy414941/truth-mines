module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TruthMines.Results.AbelianCyclePositivityCones.HermiteBlocks

/-!
# Rempel Question 4.7 (First Half): Rank-One Extremal-Ray Equivalence in Codimension `1 ≤ k ≤ g`

This module proves the first half of `Claim.rempelQuestion4_7_rankOneExtremalDichotomy`
([Rempel `arXiv:1109.2483v2`, Question 4.7, first sentence, p. 26](https://arxiv.org/abs/1109.2483)):
for every `g`-dimensional principally polarized complex torus `(V, L, R)`, every
Riemann-orthonormal basis `u` of `(V, R)`, every `1 ≤ k ≤ g`, and every
`α ∈ CanonicalCycleSpace L R 2 k`,
`IsExtremalConeElement (SymPsef1CanonicalCone L R 2 k) α ↔
  (α ∈ SemiCanonicalCone L R 2 k ∧ Matrix.rank (hermiteSymBlock L hkg u α) = 1)`.
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open Complex Set Polynomial
open scoped BigOperators Matrix
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### 1. Rank-`1` real symmetric PSD matrix algebra -/

section RankOnePSDAlgebra

/-- Every nonzero outer product `M i j = μ * w i * w j` (`μ ≠ 0`, `w ≠ 0`) has `Matrix.rank M = 1`. -/
theorem matrix_rank_outerProduct_eq_one {n : ℕ} {μ : ℝ} (hμ : μ ≠ 0)
    {w : Fin n → ℝ} (hw : w ≠ 0) :
    Matrix.rank (Matrix.of fun i j : Fin n => μ * w i * w j) = 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => μ * w i * w j
  have hex : ∃ j₀ : Fin n, w j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hrange : LinearMap.range M.mulVecLin = Submodule.span ℝ ({w} : Set (Fin n → ℝ)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨μ * ∑ j : Fin n, w j * x j, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single j₀ ((μ * w j₀)⁻¹), ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      rw [Finset.sum_eq_single j₀]
      · simp only [Pi.single_eq_same]
        have hne : μ * w j₀ ≠ 0 := mul_ne_zero hμ hj₀
        field_simp [hne]
      · intro j _ hne
        simp [Pi.single_eq_of_ne hne]
      · simp
  unfold Matrix.rank
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) = 1
  rw [hrange]
  exact finrank_span_singleton hw

/-- Every real symmetric positive-semidefinite matrix `M` of rank `1` decomposes as a positive
outer product `M i j = lam * w i * w j` with `0 < lam` and `w ≠ 0`. -/
theorem symm_psd_rank_one_eq_outerProduct {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ i j, M i j = M j i)
    (hPSD : ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j)
    (hrank : Matrix.rank M = 1) :
    ∃ (lam : ℝ) (w : Fin n → ℝ), 0 < lam ∧ w ≠ 0 ∧
      ∀ i j : Fin n, M i j = lam * w i * w j := by
  have hM_ne : M ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hrank
    omega
  have hex_entry : ∃ i₀ j₀ : Fin n, M i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hM_ne (Matrix.ext fun i j => hall i j)
  obtain ⟨i₀, j₀, hij₀⟩ := hex_entry
  have hex_diag : ∃ k₀ : Fin n, 0 < M k₀ k₀ := by
    have hdiag_nonneg (k : Fin n) : 0 ≤ M k k := by
      have h := hPSD (Pi.single k 1)
      have heval :
          (∑ i : Fin n, ∑ j : Fin n,
            (Pi.single k (1 : ℝ) : Fin n → ℝ) i * M i j *
              (Pi.single k (1 : ℝ) : Fin n → ℝ) j) = M k k := by
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hne; simp [Pi.single_eq_of_ne hne]
          · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · simp
      linarith
    by_cases hi : 0 < M i₀ i₀
    · exact ⟨i₀, hi⟩
    · by_cases hj : 0 < M j₀ j₀
      · exact ⟨j₀, hj⟩
      · exfalso
        have hi0 : M i₀ i₀ = 0 := le_antisymm (not_lt.mp hi) (hdiag_nonneg i₀)
        have hj0 : M j₀ j₀ = 0 := le_antisymm (not_lt.mp hj) (hdiag_nonneg j₀)
        have hne_ij : i₀ ≠ j₀ := fun h => hij₀ (h ▸ hi0)
        let x (t : ℝ) : Fin n → ℝ := fun k => if k = i₀ then 1 else if k = j₀ then t else 0
        have hquad (t : ℝ) :
            (∑ i : Fin n, ∑ j : Fin n, x t i * M i j * x t j) = 2 * t * M i₀ j₀ := by
          have hrow (i : Fin n) :
              (∑ j : Fin n, x t i * M i j * x t j) =
                x t i * (M i i₀ + t * M i j₀) := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
            have hj_mem : j₀ ∈ (Finset.univ.erase i₀ : Finset (Fin n)) :=
              Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j₀⟩
            rw [← Finset.sum_erase_add _ _ hj_mem]
            have hrest :
                (∑ j ∈ (Finset.univ.erase i₀).erase j₀, x t i * M i j * x t j) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hj_ne_j : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              have hj_ne_i : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [x, hj_ne_i, hj_ne_j]
            rw [hrest, zero_add]
            simp only [x, ↓reduceIte, ite_eq_right hne_ij.symm]
            ring
          simp_rw [hrow]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
          have hj_mem : j₀ ∈ (Finset.univ.erase i₀ : Finset (Fin n)) :=
            Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j₀⟩
          rw [← Finset.sum_erase_add _ _ hj_mem]
          have hrest :
              (∑ i ∈ (Finset.univ.erase i₀).erase j₀, x t i * (M i i₀ + t * M i j₀)) = 0 := by
            refine Finset.sum_eq_zero fun i hi_mem => ?_
            have hi_ne_j : i ≠ j₀ := (Finset.mem_erase.mp hi_mem).1
            have hi_ne_i : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi_mem).2).1
            simp [x, hi_ne_i, hi_ne_j]
          rw [hrest, zero_add]
          simp only [x, ↓reduceIte, ite_eq_right hne_ij.symm, hi0, hj0, hSymm j₀ i₀]
          ring
        have hp1 := hPSD (x 1)
        have hm1 := hPSD (x (-1))
        rw [hquad 1] at hp1
        rw [hquad (-1)] at hm1
        exact hij₀ (by linarith)
  obtain ⟨k₀, hk₀_pos⟩ := hex_diag
  let w : Fin n → ℝ := fun i => M i k₀
  have hw_k₀ : w k₀ = M k₀ k₀ := rfl
  have hw_ne : w ≠ 0 := fun h0 => hk₀_pos.ne' (congrFun h0 k₀)
  have hw_mem : w ∈ LinearMap.range M.mulVecLin := by
    refine ⟨Pi.single k₀ 1, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, w]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · simp
  have hle_span : Submodule.span ℝ ({w} : Set (Fin n → ℝ)) ≤ LinearMap.range M.mulVecLin :=
    (Submodule.span_singleton_le_iff_mem w _).mpr hw_mem
  have hfin_eq :
      Module.finrank ℝ (Submodule.span ℝ ({w} : Set (Fin n → ℝ))) =
        Module.finrank ℝ (LinearMap.range M.mulVecLin) := by
    rw [finrank_span_singleton hw_ne]
    exact hrank.symm
  have hrange_eq : Submodule.span ℝ ({w} : Set (Fin n → ℝ)) = LinearMap.range M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle_span hfin_eq
  refine ⟨(M k₀ k₀)⁻¹, w, inv_pos.mpr hk₀_pos, hw_ne, fun i j => ?_⟩
  have hcol_mem : (fun r => M r j) ∈ Submodule.span ℝ ({w} : Set (Fin n → ℝ)) := by
    rw [hrange_eq]
    refine ⟨Pi.single j 1, ?_⟩
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hne; simp [Pi.single_eq_of_ne hne]
    · simp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hcol_mem
  have hci : c * w i = M i j := congrFun hc i
  have hck₀ : c * M k₀ k₀ = w j := by
    have h1 : c * w k₀ = M k₀ j := congrFun hc k₀
    rw [hw_k₀, hSymm k₀ j] at h1
    exact h1
  have hc_val : c = (M k₀ k₀)⁻¹ * w j := by
    have hne : M k₀ k₀ ≠ 0 := hk₀_pos.ne'
    field_simp [hne]
    linarith
  rw [← hci, hc_val]
  ring

/-- If a symmetric PSD matrix `B` satisfies `A = B + C` with `B, C` PSD and
`A i j = lam * w i * w j` (`0 < lam`, `w ≠ 0`), then `B = c • A` for some `c ≥ 0`. -/
theorem symm_psd_le_rankOne_eq_smul {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {w : Fin n → ℝ} (hlam : 0 < lam) (hw : w ≠ 0)
    (hA : ∀ i j, A i j = lam * w i * w j)
    (hSymmB : ∀ i j, B i j = B j i)
    (hPSDB : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * B i j * x j)
    (hPSDC : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * C i j * x j)
    (hsum : A = B + C) :
    ∃ c : ℝ, 0 ≤ c ∧ B = c • A := by
  have hB_ker_quad (x : Fin n → ℝ) (hx : (∑ i : Fin n, x i * w i) = 0) :
      (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) = 0 := by
    have hA0 : (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) = 0 := by
      have hrew :
          (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) =
            lam * (∑ i : Fin n, x i * w i) ^ 2 := by
        simp_rw [hA, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, hx]
      ring
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) =
          (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) +
            (∑ i : Fin n, ∑ j : Fin n, x i * C i j * x j) := by
      rw [hsum]
      simp_rw [Matrix.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith [hPSDB x, hPSDC x]
  have hB_mulVec_zero (x : Fin n → ℝ) (hx0 : (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) = 0)
      (r : Fin n) : (∑ j : Fin n, B r j * x j) = 0 := by
    let v : ℝ := ∑ j : Fin n, B r j * x j
    by_contra hv
    let d : ℝ := B r r
    let y (t : ℝ) : Fin n → ℝ := fun i => x i + t * (if i = r then 1 else 0)
    have hexpand (t : ℝ) :
        (∑ i : Fin n, ∑ j : Fin n, y t i * B i j * y t j) = 2 * t * v + t ^ 2 * d := by
      have h1 :
          (∑ i : Fin n, ∑ j : Fin n, y t i * B i j * y t j) =
            (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) +
              t * (∑ j : Fin n, B r j * x j) +
              t * (∑ i : Fin n, x i * B i r) +
              t ^ 2 * B r r := by
        trans ∑ i : Fin n, ∑ j : Fin n,
            (x i * B i j * x j +
              t * ((if i = r then 1 else 0) * B i j * x j) +
              t * (x i * B i j * (if j = r then 1 else 0)) +
              t ^ 2 * ((if i = r then 1 else 0) * B i j * (if j = r then 1 else 0)))
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp [y]; ring
        · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · congr 1
            · congr 1
              rw [Finset.sum_eq_single r]
              · simp
              · intro i _ hne; simp [hne]
              · simp
            · congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single r]
              · simp
              · intro j _ hne; simp [hne]
              · simp
          · congr 1
            rw [Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single r]
              · simp
              · intro j _ hne; simp [hne]
              · simp
            · intro i _ hne; simp [hne]
            · simp
      have hsym_v : (∑ i : Fin n, x i * B i r) = v := by
        dsimp [v]
        refine Finset.sum_congr rfl fun i _ => by rw [hSymmB i r]; ring
      rw [h1, hx0, hsym_v]
      dsimp [v, d]
      ring
    have hd_nonneg : 0 ≤ d := by
      have h := hPSDB (Pi.single r 1)
      have heval :
          (∑ i : Fin n, ∑ j : Fin n,
            (Pi.single r (1 : ℝ) : Fin n → ℝ) i * B i j *
              (Pi.single r (1 : ℝ) : Fin n → ℝ) j) = d := by
        dsimp [d]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro j _ hne; simp [Pi.single_eq_of_ne hne]
          · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · simp
      linarith
    let t₀ : ℝ := -v / (d + 1)
    have hdenom_pos : 0 < d + 1 := by linarith
    have hpsd_t₀ := hPSDB (y t₀)
    rw [hexpand t₀] at hpsd_t₀
    have hneg : 2 * t₀ * v + t₀ ^ 2 * d < 0 := by
      have hrew : 2 * t₀ * v + t₀ ^ 2 * d = -(v ^ 2 * (d + 2) / (d + 1) ^ 2) := by
        dsimp [t₀]
        field_simp [hdenom_pos.ne']
        ring
      rw [hrew]
      have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      have hd2 : 0 < d + 2 := by linarith
      have hnum : 0 < v ^ 2 * (d + 2) := mul_pos hv2 hd2
      have hden : 0 < (d + 1) ^ 2 := sq_pos_of_pos hdenom_pos
      have hdiv : 0 < v ^ 2 * (d + 2) / (d + 1) ^ 2 := div_pos hnum hden
      linarith
    linarith
  have hex_k₀ : ∃ k₀ : Fin n, w k₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨k₀, hk₀⟩ := hex_k₀
  have hrel (r i j : Fin n) : w j * B r i = w i * B r j := by
    let x : Fin n → ℝ := fun p => (if p = i then w j else 0) - (if p = j then w i else 0)
    have hx_orth : (∑ p : Fin n, x p * w p) = 0 := by
      simp only [x, sub_mul, Finset.sum_sub_distrib]
      have hs1 : (∑ p : Fin n, (if p = i then w j else 0) * w p) = w j * w i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro p _ hne; simp [hne]
        · simp
      have hs2 : (∑ p : Fin n, (if p = j then w i else 0) * w p) = w i * w j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro p _ hne; simp [hne]
        · simp
      rw [hs1, hs2]; ring
    have hmul0 := hB_mulVec_zero x (hB_ker_quad x hx_orth) r
    have hmul_eval : (∑ p : Fin n, B r p * x p) = B r i * w j - B r j * w i := by
      simp only [x, mul_sub, Finset.sum_sub_distrib]
      have hs1 : (∑ p : Fin n, B r p * (if p = i then w j else 0)) = B r i * w j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro p _ hne; simp [hne]
        · simp
      have hs2 : (∑ p : Fin n, B r p * (if p = j then w i else 0)) = B r j * w i := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro p _ hne; simp [hne]
        · simp
      rw [hs1, hs2]
    linarith
  have hBk₀_nonneg : 0 ≤ B k₀ k₀ := by
    have h := hPSDB (Pi.single k₀ 1)
    have heval :
        (∑ i : Fin n, ∑ j : Fin n,
          (Pi.single k₀ (1 : ℝ) : Fin n → ℝ) i * B i j *
            (Pi.single k₀ (1 : ℝ) : Fin n → ℝ) j) = B k₀ k₀ := by
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single k₀]
        · simp
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · simp
    linarith
  let c : ℝ := B k₀ k₀ / (lam * (w k₀) ^ 2)
  have hden_pos : 0 < lam * (w k₀) ^ 2 := mul_pos hlam (sq_pos_of_ne_zero hk₀)
  refine ⟨c, div_nonneg hBk₀_nonneg (le_of_lt hden_pos), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, hA i j]
  have h1 : w k₀ * B i j = w j * B i k₀ := hrel i j k₀
  have h2 : w k₀ * B k₀ i = w i * B k₀ k₀ := hrel k₀ i k₀
  have h3 : (w k₀) ^ 2 * B i j = B k₀ k₀ * w i * w j := by
    calc
      (w k₀) ^ 2 * B i j = w k₀ * (w k₀ * B i j) := by ring
      _ = w k₀ * (w j * B i k₀) := by rw [h1]
      _ = w j * (w k₀ * B k₀ i) := by rw [hSymmB i k₀]; ring
      _ = w j * (w i * B k₀ k₀) := by rw [h2]
      _ = B k₀ k₀ * w i * w j := by ring
  dsimp [c]
  field_simp [hden_pos.ne', hk₀]
  linarith

end RankOnePSDAlgebra

/-! ### 2. Symmetry of `hermiteSymBlock` on `N^k_can` and the auxiliary Bezoutian block `B₁` -/

section BezoutianBlockAndIdentity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- `hermiteSymBlock L hkg u α` is symmetric for every `α ∈ CanonicalCycleSpace L R 2 k`. -/
theorem hermiteSymBlock_symm_on_canonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)}
    (hα : α ∈ CanonicalCycleSpace L R 2 k) (i j : Fin (k + 1)) :
    hermiteSymBlock L hkg u α i j = hermiteSymBlock L hkg u α j i := by
  obtain ⟨μ, rfl⟩ := canonicalCycle_eq_sum_canMonomial L R hB k hα
  rw [hermiteSymBlock_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hermiteSymBlock_real_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  have hab : p.1.1 + p.2.1 ≤ k := (Finset.mem_filter.mp hp).2
  rw [hermiteSymBlock_canMonomial L R hkg hB u hu hab i j,
    hermiteSymBlock_canMonomial L R hkg hB u hu hab j i]
  let a := p.1.1
  let b := p.2.1
  let c := k - (a + b)
  change (if a ≤ i.1 ∧ i.1 ≤ a + c ∧ i.1 + j.1 = 2 * a + c then
      (Nat.factorial k : ℝ) * (Nat.choose c (i.1 - a) : ℝ) else 0) =
    if a ≤ j.1 ∧ j.1 ≤ a + c ∧ j.1 + i.1 = 2 * a + c then
      (Nat.factorial k : ℝ) * (Nat.choose c (j.1 - a) : ℝ) else 0
  by_cases hc1 : a ≤ i.1 ∧ i.1 ≤ a + c ∧ i.1 + j.1 = 2 * a + c
  · have hc2 : a ≤ j.1 ∧ j.1 ≤ a + c ∧ j.1 + i.1 = 2 * a + c := by omega
    rw [ite_eq_left hc1, ite_eq_left hc2]
    have hsub : j.1 - a = c - (i.1 - a) := by omega
    rw [hsub, Nat.choose_symm (by omega : i.1 - a ≤ c)]
  · have hc2 : ¬(a ≤ j.1 ∧ j.1 ≤ a + c ∧ j.1 + i.1 = 2 * a + c) := by omega
    rw [ite_eq_right hc1, ite_eq_right hc2]

/-- `(m + 2)`-tuple in `Fin 2 → V` placing `symTupleForSubset` of `S ⊆ Fin m` on sites
`0, ..., m - 1` and both `(u m, 0)` and `(0, u m)` on site `m` at slots `m` and `m + 1`. -/
def b1TupleForSubset {g m : ℕ} (hkg : m + 2 ≤ g)
    (u : Module.Basis (Fin g) ℂ V) (S : Finset (Fin m)) : Fin (m + 2) → (Fin 2 → V) :=
  fun idx =>
    if h : idx.1 < m then
      symTupleForSubset (by omega : m ≤ g) u S ⟨idx.1, h⟩
    else if idx.1 = m then
      Pi.single (0 : Fin 2) (u ⟨m, by omega⟩)
    else
      Pi.single (1 : Fin 2) (u ⟨m, by omega⟩)

/-- Auxiliary `(m + 1) × (m + 1)` real Bezoutian Hermite block `hermiteB1Block` on
`H^{2(m + 2)}_{dR}(A × A)` (`m + 2 ≤ g`), corresponding to the representation summand
`det(ℝ²) ⊗ Sym^m ℝ² ⊂ Λ^{m + 2}(V ⊕ V)` ([Rempel `arXiv:1109.2483v2`, Proposition 3.13,
`p_1 ∘ B`](https://arxiv.org/abs/1109.2483)). -/
def hermiteB1Block (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g m : ℕ} (hkg : m + 2 ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * (m + 2))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let ω := (torusDeRhamEquiv (powerLattice L 2) (2 * (m + 2))).symm α
  fun i j =>
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = i.1),
     ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card = j.1),
       iterPairContraction (m + 2) (b1TupleForSubset hkg u S) (b1TupleForSubset hkg u T) ω).re

theorem hermiteB1Block_zero (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g m : ℕ} (hkg : m + 2 ≤ g) (u : Module.Basis (Fin g) ℂ V) :
    hermiteB1Block L hkg u 0 = 0 := by
  ext i j
  simp [hermiteB1Block, iterPairContraction_zero]

theorem hermiteB1Block_add (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g m : ℕ} (hkg : m + 2 ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α β : TorusDeRhamCohomology (powerLattice L 2) (2 * (m + 2))) :
    hermiteB1Block L hkg u (α + β) = hermiteB1Block L hkg u α + hermiteB1Block L hkg u β := by
  ext i j
  rw [Matrix.add_apply]
  unfold hermiteB1Block
  simp only [map_add, iterPairContraction_add, Finset.sum_add_distrib, Complex.add_re]

theorem hermiteB1Block_real_smul (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g m : ℕ} (hkg : m + 2 ≤ g) (u : Module.Basis (Fin g) ℂ V) (c : ℝ)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * (m + 2))) :
    hermiteB1Block L hkg u ((c : ℂ) • α) = c • hermiteB1Block L hkg u α := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold hermiteB1Block
  simp only [LinearEquiv.map_smul, iterPairContraction_csmul, ← Finset.mul_sum]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem hermiteB1Block_sum {ι : Type*} (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g m : ℕ} (hkg : m + 2 ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology (powerLattice L 2) (2 * (m + 2))) :
    hermiteB1Block L hkg u (∑ r ∈ s, f r) = ∑ r ∈ s, hermiteB1Block L hkg u (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermiteB1Block_zero]
  | @insert r s hr ih =>
      rw [Finset.sum_insert hr, hermiteB1Block_add, ih, Finset.sum_insert hr]

/-- Real positive-semidefiniteness of `hermiteB1Block L hkg u α` for every
`α ∈ SemiPositiveCone (powerLattice L 2) (m + 2)`. -/
theorem hermiteB1Block_psd_of_semiPositive
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g m : ℕ} (hkg : m + 2 ≤ g) (u : Module.Basis (Fin g) ℂ V)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (m + 2))}
    (hα : α ∈ SemiPositiveCone (powerLattice L 2) (m + 2))
    (z : Fin (m + 1) → ℝ) :
    0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), z i * hermiteB1Block L hkg u α i j * z j := by
  let cardIdx (S : Finset (Fin m)) : Fin (m + 1) :=
    ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
  let eqv : Finset (Fin m) ≃ Fin (Fintype.card (Finset (Fin m))) :=
    Fintype.equivFin (Finset (Fin m))
  let c : Fin (Fintype.card (Finset (Fin m))) → ℂ :=
    fun r => (z (cardIdx (eqv.symm r)) : ℂ)
  let x : Fin (Fintype.card (Finset (Fin m))) → Fin (m + 2) → (Fin 2 → V) :=
    fun r => b1TupleForSubset hkg u (eqv.symm r)
  have hpos := hα.2 (Fintype.card (Finset (Fin m))) c x
  let ω := (torusDeRhamEquiv (powerLattice L 2) (2 * (m + 2))).symm α
  have hrew :
      (∑ r₁ : Fin (Fintype.card (Finset (Fin m))),
       ∑ r₂ : Fin (Fintype.card (Finset (Fin m))),
        starRingEnd ℂ (c r₁) * c r₂ * iterPairContraction (m + 2) (x r₁) (x r₂) ω) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (z i : ℂ) * (z j : ℂ) *
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = i.1),
           ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card = j.1),
             iterPairContraction (m + 2)
               (b1TupleForSubset hkg u S) (b1TupleForSubset hkg u T) ω) := by
    dsimp only [c, x]
    rw [Equiv.sum_comp eqv.symm (fun S =>
      ∑ r₂ : Fin (Fintype.card (Finset (Fin m))),
        starRingEnd ℂ (z (cardIdx S) : ℂ) * (z (cardIdx (eqv.symm r₂)) : ℂ) *
          iterPairContraction (m + 2) (b1TupleForSubset hkg u S)
            (b1TupleForSubset hkg u (eqv.symm r₂)) ω)]
    conv_lhs =>
      arg 2; ext S
      rw [Equiv.sum_comp eqv.symm (fun T =>
        starRingEnd ℂ (z (cardIdx S) : ℂ) * (z (cardIdx T) : ℂ) *
          iterPairContraction (m + 2) (b1TupleForSubset hkg u S)
            (b1TupleForSubset hkg u T) ω)]
    have hfib1 :
        ∀ f : Finset (Fin m) → ℂ,
          (∑ S : Finset (Fin m), f S) =
            ∑ i : Fin (m + 1),
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => cardIdx S = i), f S := fun f =>
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f).symm
    have hfilt (i : Fin (m + 1)) :
        Finset.univ.filter (fun S : Finset (Fin m) => cardIdx S = i) =
          Finset.univ.filter (fun S : Finset (Fin m) => S.card = i.1) := by
      ext S; simp [cardIdx, Fin.ext_iff]
    rw [hfib1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfilt i]
    trans ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = i.1),
        ∑ j : Fin (m + 1),
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card = j.1),
            starRingEnd ℂ (z (cardIdx S) : ℂ) * (z (cardIdx T) : ℂ) *
              iterPairContraction (m + 2) (b1TupleForSubset hkg u S)
                (b1TupleForSubset hkg u T) ω
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [hfib1]
      refine Finset.sum_congr rfl fun j _ => by rw [hfilt j]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hi : cardIdx S = i := Fin.ext (Finset.mem_filter.mp hS).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hj : cardIdx T = j := Fin.ext (Finset.mem_filter.mp hT).2
      rw [hi, hj, Complex.conj_ofReal]
  change 0 ≤ (∑ r₁, ∑ r₂, starRingEnd ℂ (c r₁) * c r₂ *
    iterPairContraction (m + 2) (x r₁) (x r₂) ω).re at hpos
  rw [hrew, Complex.re_sum] at hpos
  refine le_trans hpos (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  unfold hermiteB1Block
  dsimp only [ω]
  ring

/-! #### Exact evaluation of `hermiteB1Block` on `canMonomial L R (m + 2) a b` -/

private def skipTwoVal (nmin nmax r : ℕ) : ℕ :=
  if r < nmin then r
  else if r + 1 < nmax then r + 1
  else r + 2

private def skipTwo {m : ℕ} (nmin nmax : Fin (m + 2)) (_hlt : nmin.1 < nmax.1) (r : Fin m) :
    Fin (m + 2) :=
  ⟨skipTwoVal nmin.1 nmax.1 r.1, by dsimp [skipTwoVal]; split_ifs <;> omega⟩

private theorem skipTwo_injective {m : ℕ} {nmin nmax : Fin (m + 2)} (hlt : nmin.1 < nmax.1) :
    Function.Injective (skipTwo nmin nmax hlt) := by
  intro r₁ r₂ hEq
  have hv : skipTwoVal nmin.1 nmax.1 r₁.1 = skipTwoVal nmin.1 nmax.1 r₂.1 :=
    congrArg Fin.val hEq
  dsimp only [skipTwoVal] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private theorem skipTwo_ne {m : ℕ} {nmin nmax : Fin (m + 2)} (hlt : nmin.1 < nmax.1) (r : Fin m) :
    skipTwo nmin nmax hlt r ≠ nmin ∧ skipTwo nmin nmax hlt r ≠ nmax := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv : skipTwoVal nmin.1 nmax.1 r.1 = nmin.1 := congrArg Fin.val h
    dsimp only [skipTwoVal] at hv
    split_ifs at hv <;> omega
  · have hv : skipTwoVal nmin.1 nmax.1 r.1 = nmax.1 := congrArg Fin.val h
    dsimp only [skipTwoVal] at hv
    split_ifs at hv <;> omega

private theorem exists_skipTwo_of_ne {m : ℕ} {nmin nmax : Fin (m + 2)} (hlt : nmin.1 < nmax.1)
    {x : Fin (m + 2)} (hx1 : x ≠ nmin) (hx2 : x ≠ nmax) :
    ∃ r : Fin m, skipTwo nmin nmax hlt r = x := by
  have h1 : x.1 ≠ nmin.1 := fun h => hx1 (Fin.ext h)
  have h2 : x.1 ≠ nmax.1 := fun h => hx2 (Fin.ext h)
  by_cases hc1 : x.1 < nmin.1
  · refine ⟨⟨x.1, by omega⟩, Fin.ext ?_⟩
    change skipTwoVal nmin.1 nmax.1 x.1 = x.1
    dsimp [skipTwoVal]; rw [ite_eq_left hc1]
  · by_cases hc2 : x.1 < nmax.1
    · refine ⟨⟨x.1 - 1, by omega⟩, Fin.ext ?_⟩
      change skipTwoVal nmin.1 nmax.1 (x.1 - 1) = x.1
      dsimp [skipTwoVal]; split_ifs <;> omega
    · refine ⟨⟨x.1 - 2, by omega⟩, Fin.ext ?_⟩
      change skipTwoVal nmin.1 nmax.1 (x.1 - 2) = x.1
      dsimp [skipTwoVal]; split_ifs <;> omega

private def b1Site (m : ℕ) (idx : Fin (m + 2)) : Fin (m + 1) :=
  if h : idx.1 < m then ⟨idx.1, by omega⟩ else ⟨m, by omega⟩

private theorem b1Site_lt_g {g m : ℕ} (hkg : m + 2 ≤ g) (idx : Fin (m + 2)) :
    (b1Site m idx).1 < g := by
  dsimp [b1Site]; split_ifs <;> omega

private def b1Factor {m : ℕ} (S : Finset (Fin m)) (idx : Fin (m + 2)) : Fin 2 :=
  if h : idx.1 < m then
    if (⟨idx.1, h⟩ : Fin m) ∈ S then 0 else 1
  else if idx.1 = m then 0 else 1

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem b1TupleForSubset_eq_single {g m : ℕ} (hkg : m + 2 ≤ g)
    (u : Module.Basis (Fin g) ℂ V) (S : Finset (Fin m)) (idx : Fin (m + 2)) :
    b1TupleForSubset hkg u S idx =
      Pi.single (b1Factor S idx) (u ⟨(b1Site m idx).1, b1Site_lt_g hkg idx⟩) := by
  unfold b1TupleForSubset b1Factor b1Site
  by_cases h : idx.1 < m
  · simp only [h, ↓reduceDIte, symTupleForSubset]
    by_cases hS : (⟨idx.1, h⟩ : Fin m) ∈ S <;> simp [hS]
  · simp only [h, ↓reduceDIte]
    by_cases hm : idx.1 = m <;> simp [hm]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem factorHerm_b1TupleForSubset {g m : ℕ} (hkg : m + 2 ≤ g)
    (u : Module.Basis (Fin g) ℂ V) (S T : Finset (Fin m))
    (r₁ r₂ : Fin (m + 2)) (p q : Fin 2) :
    factorHerm u (b1TupleForSubset hkg u S r₁ p) (b1TupleForSubset hkg u T r₂ q) =
      if b1Site m r₁ = b1Site m r₂ ∧ p = b1Factor S r₁ ∧ q = b1Factor T r₂ then 1 else 0 := by
  rw [b1TupleForSubset_eq_single hkg u S r₁, b1TupleForSubset_eq_single hkg u T r₂]
  change factorHerm u
      ((Pi.single (b1Factor S r₁) (u ⟨(b1Site m r₁).1, b1Site_lt_g hkg r₁⟩) : Fin 2 → V) p)
      ((Pi.single (b1Factor T r₂) (u ⟨(b1Site m r₂).1, b1Site_lt_g hkg r₂⟩) : Fin 2 → V) q) = _
  by_cases hp : p = b1Factor S r₁
  · subst hp
    by_cases hq : q = b1Factor T r₂
    · subst hq
      simp only [Pi.single_eq_same, factorHerm_basis, and_self, and_true]
      have hiff :
          (⟨(b1Site m r₁).1, b1Site_lt_g hkg r₁⟩ : Fin g) =
            ⟨(b1Site m r₂).1, b1Site_lt_g hkg r₂⟩ ↔
          b1Site m r₁ = b1Site m r₂ := by
        simp [Fin.ext_iff]
      by_cases hs : b1Site m r₁ = b1Site m r₂
      · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
      · rw [ite_eq_right (fun h => hs (hiff.mp h)), ite_eq_right hs]
    · simp [factorHerm_zero_right, hq]
  · simp [factorHerm_zero_left, hp]

private def monFactorPair (a b : ℕ) (n : ℕ) (p q : Fin 2) : ℝ :=
  if n < a then
    if p = 0 ∧ q = 0 then 1 else 0
  else if n < a + b then
    if p = 1 ∧ q = 1 then 1 else 0
  else
    if p ≠ q then 1 else 0

private theorem h11Form_canMonTuple_b1Tuple
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hkg : m + 2 ≤ g) (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (a b : ℕ) (n : Fin (m + 2)) (S T : Finset (Fin m)) (r₁ r₂ : Fin (m + 2)) :
    h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b n)
      (b1TupleForSubset hkg u S r₁) (b1TupleForSubset hkg u T r₂) =
      if b1Site m r₁ = b1Site m r₂ then
        (monFactorPair a b n.1 (b1Factor S r₁) (b1Factor T r₂) : ℂ)
      else 0 := by
  unfold canMonTuple
  by_cases hn1 : n.1 < a
  · rw [ite_eq_left hn1, h11Form_factorTheta L R u hu 2 0,
      factorHerm_b1TupleForSubset hkg u S T r₁ r₂]
    by_cases hs : b1Site m r₁ = b1Site m r₂
    · generalize b1Factor S r₁ = p
      generalize b1Factor T r₂ = q
      fin_cases p <;> fin_cases q <;> simp [monFactorPair, hn1, hs]
    · simp [hs]
  · rw [ite_eq_right hn1]
    by_cases hn2 : n.1 < a + b
    · rw [ite_eq_left hn2, h11Form_factorTheta L R u hu 2 1,
        factorHerm_b1TupleForSubset hkg u S T r₁ r₂]
      by_cases hs : b1Site m r₁ = b1Site m r₂
      · generalize b1Factor S r₁ = p
        generalize b1Factor T r₂ = q
        fin_cases p <;> fin_cases q <;> simp [monFactorPair, hn1, hn2, hs]
      · simp [hs]
    · rw [ite_eq_right hn2, h11Form_poincareCross L R u hu 2 0 1,
        factorHerm_b1TupleForSubset hkg u S T r₁ r₂,
        factorHerm_b1TupleForSubset hkg u S T r₁ r₂]
      by_cases hs : b1Site m r₁ = b1Site m r₂
      · generalize b1Factor S r₁ = p
        generalize b1Factor T r₂ = q
        fin_cases p <;> fin_cases q <;> simp [monFactorPair, hn1, hn2, hs]
      · simp [hs]

private theorem h11Form_canMonTuple_symTuple
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hmg : m ≤ g) (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (a b : ℕ) (n : Fin m) (S T : Finset (Fin m)) (r₁ r₂ : Fin m) :
    h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
      (symTupleForSubset hmg u S r₁) (symTupleForSubset hmg u T r₂) =
      if r₁ = r₂ then
        (monFactorPair a b n.1 (if r₁ ∈ S then 0 else 1) (if r₂ ∈ T then 0 else 1) : ℂ)
      else 0 := by
  have hsym_single (X : Finset (Fin m)) (r : Fin m) :
      symTupleForSubset hmg u X r =
        Pi.single (if r ∈ X then (0 : Fin 2) else 1)
          (u ⟨r.1, Nat.lt_of_lt_of_le r.2 hmg⟩) := by
    unfold symTupleForSubset
    by_cases h : r ∈ X <;> simp [h]
  have hfh (p q : Fin 2) :
      factorHerm u (symTupleForSubset hmg u S r₁ p) (symTupleForSubset hmg u T r₂ q) =
        if r₁ = r₂ ∧ p = (if r₁ ∈ S then 0 else 1) ∧ q = (if r₂ ∈ T then 0 else 1) then 1 else 0 := by
    rw [hsym_single S r₁, hsym_single T r₂]
    let pS : Fin 2 := if r₁ ∈ S then 0 else 1
    let pT : Fin 2 := if r₂ ∈ T then 0 else 1
    change factorHerm u ((Pi.single pS (u ⟨r₁.1, _⟩) : Fin 2 → V) p)
      ((Pi.single pT (u ⟨r₂.1, _⟩) : Fin 2 → V) q) =
      if r₁ = r₂ ∧ p = pS ∧ q = pT then 1 else 0
    by_cases hp : p = pS
    · subst hp
      by_cases hq : q = pT
      · subst hq
        simp only [Pi.single_eq_same, factorHerm_basis, and_self, and_true]
        have hiff : (⟨r₁.1, Nat.lt_of_lt_of_le r₁.2 hmg⟩ : Fin g) =
            ⟨r₂.1, Nat.lt_of_lt_of_le r₂.2 hmg⟩ ↔ r₁ = r₂ := by simp [Fin.ext_iff]
        by_cases hr : r₁ = r₂
        · rw [ite_eq_left (hiff.mpr hr), ite_eq_left hr]
        · rw [ite_eq_right (fun h => hr (hiff.mp h)), ite_eq_right hr]
      · simp [factorHerm_zero_right, hq]
    · simp [factorHerm_zero_left, hp]
  unfold canMonTuple
  by_cases hn1 : n.1 < a
  · rw [ite_eq_left hn1, h11Form_factorTheta L R u hu 2 0, hfh]
    by_cases hr : r₁ = r₂
    · subst hr
      by_cases hS : r₁ ∈ S <;> by_cases hT : r₁ ∈ T <;> simp [monFactorPair, hn1, hS, hT]
    · simp [hr]
  · rw [ite_eq_right hn1]
    by_cases hn2 : n.1 < a + b
    · rw [ite_eq_left hn2, h11Form_factorTheta L R u hu 2 1, hfh]
      by_cases hr : r₁ = r₂
      · subst hr
        by_cases hS : r₁ ∈ S <;> by_cases hT : r₁ ∈ T <;> simp [monFactorPair, hn1, hn2, hS, hT]
      · simp [hr]
    · rw [ite_eq_right hn2, h11Form_poincareCross L R u hu 2 0 1, hfh, hfh]
      by_cases hr : r₁ = r₂
      · subst hr
        by_cases hS : r₁ ∈ S <;> by_cases hT : r₁ ∈ T <;> simp [monFactorPair, hn1, hn2, hS, hT]
      · simp [hr]

private theorem hermiteSymBlock_canMonomial_eq_monFactorSum
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hmg : m ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    (a b : ℕ) (S T : Finset (Fin m)) :
    iterPairContraction m (symTupleForSubset hmg u S) (symTupleForSubset hmg u T)
      ((torusDeRhamEquiv (powerLattice L 2) (2 * m)).symm (canMonomial L R m a b)) =
      ((∑ σ : Equiv.Perm (Fin m),
        ∏ r : Fin m,
          monFactorPair a b r.1 (if σ r ∈ S then 0 else 1) (if σ r ∈ T then 0 else 1) : ℝ) : ℂ) := by
  have hspan (n : Fin m) : canMonTuple L R (k := m) a b n ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
  unfold canMonomial
  rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) m _ hspan, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [h11Form_canMonTuple_symTuple L R hmg u hu a b, ↓reduceIte, smul_smul, hsq,
      one_zsmul, Complex.ofReal_prod]
  · intro τ _ hτσ
    have hex : ∃ r : Fin m, σ r ≠ τ r := by
      by_contra hall; push Not at hall; exact hτσ (Equiv.ext hall).symm
    obtain ⟨r, hr⟩ := hex
    have hz :
        (∏ n : Fin m, h11Form (powerLattice L 2) (canMonTuple L R (k := m) a b n)
          (symTupleForSubset hmg u S (σ n)) (symTupleForSubset hmg u T (τ n))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r)
        (by rw [h11Form_canMonTuple_symTuple L R hmg u hu a b, ite_eq_right hr])
    rw [hz, smul_zero, smul_zero]
  · simp

private def doubleSiteDet (a b n₀ n₁ : ℕ) : ℝ :=
  monFactorPair a b n₀ 0 0 * monFactorPair a b n₁ 1 1 -
    monFactorPair a b n₀ 0 1 * monFactorPair a b n₁ 1 0

private theorem doubleSiteDet_eval (a b n₀ n₁ : ℕ) :
    doubleSiteDet a b n₀ n₁ =
      if n₀ < a ∧ a ≤ n₁ ∧ n₁ < a + b then 1
      else if a + b ≤ n₀ ∧ a + b ≤ n₁ then -1
      else 0 := by
  by_cases h1 : n₀ < a ∧ a ≤ n₁ ∧ n₁ < a + b
  · rw [ite_eq_left h1]
    obtain ⟨ha0, ha1, hb1⟩ := h1
    have hnot1 : ¬(n₁ < a) := by omega
    unfold doubleSiteDet monFactorPair
    simp [ha0, hnot1, hb1]
  · rw [ite_eq_right h1]
    by_cases h2 : a + b ≤ n₀ ∧ a + b ≤ n₁
    · rw [ite_eq_left h2]
      obtain ⟨hc0, hc1⟩ := h2
      have hn0a : ¬(n₀ < a) := by omega
      have hn0b : ¬(n₀ < a + b) := by omega
      have hn1a : ¬(n₁ < a) := by omega
      have hn1b : ¬(n₁ < a + b) := by omega
      unfold doubleSiteDet monFactorPair
      simp [hn0a, hn0b, hn1a, hn1b]
    · rw [ite_eq_right h2]
      unfold doubleSiteDet monFactorPair
      by_cases h0a : n₀ < a <;> by_cases h0b : n₀ < a + b <;>
        by_cases h1a : n₁ < a <;> by_cases h1b : n₁ < a + b <;>
        first | (exfalso; omega) | simp [h0a, h0b, h1a, h1b]

private theorem monFactorPair_skipTwo_ab {m a b : ℕ} {n₀ n₁ : Fin (m + 2)}
    (hn₀ : n₀.1 < a) (hn₁a : a ≤ n₁.1) (hn₁b : n₁.1 < a + b)
    (r : Fin m) (p q : Fin 2) :
    monFactorPair a b (skipTwo n₀ n₁ (Nat.lt_of_lt_of_le hn₀ hn₁a) r).1 p q =
      monFactorPair (a - 1) (b - 1) r.1 p q := by
  change monFactorPair a b (skipTwoVal n₀.1 n₁.1 r.1) p q = _
  unfold monFactorPair skipTwoVal
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem monFactorPair_skipTwo_cc {m a b : ℕ} {nmin nmax : Fin (m + 2)}
    (hlt : nmin.1 < nmax.1) (hmin : a + b ≤ nmin.1)
    (r : Fin m) (p q : Fin 2) :
    monFactorPair a b (skipTwo nmin nmax hlt r).1 p q =
      monFactorPair a b r.1 p q := by
  change monFactorPair a b (skipTwoVal nmin.1 nmax.1 r.1) p q = _
  unfold monFactorPair skipTwoVal
  split_ifs <;> first | rfl | (exfalso; omega)

private def invSkipTwoVal (nmin nmax x : ℕ) : ℕ :=
  if x < nmin then x else if x < nmax then x - 1 else x - 2

private theorem invSkipTwoVal_lt {m : ℕ} {n₀ n₁ x : Fin (m + 2)}
    (hne : n₀ ≠ n₁) (hx0 : x ≠ n₀) (hx1 : x ≠ n₁) :
    invSkipTwoVal (if n₀.1 < n₁.1 then n₀.1 else n₁.1)
      (if n₀.1 < n₁.1 then n₁.1 else n₀.1) x.1 < m := by
  have h01 : n₀.1 ≠ n₁.1 := fun h => hne (Fin.ext h)
  have hv0 : x.1 ≠ n₀.1 := fun h => hx0 (Fin.ext h)
  have hv1 : x.1 ≠ n₁.1 := fun h => hx1 (Fin.ext h)
  dsimp [invSkipTwoVal]
  split_ifs <;> omega

private def permFromPairAndSub {m : ℕ} (p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2})
    (σ' : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 2)) := by
  let n₀ := p.1.1
  let n₁ := p.1.2
  let nmin : Fin (m + 2) := if n₀.1 < n₁.1 then n₀ else n₁
  let nmax : Fin (m + 2) := if n₀.1 < n₁.1 then n₁ else n₀
  have hlt : nmin.1 < nmax.1 := by
    have hne : n₀.1 ≠ n₁.1 := fun h => p.2 (Fin.ext h)
    dsimp [nmin, nmax]
    split_ifs <;> omega
  let f : Fin (m + 2) → Fin (m + 2) := fun x =>
    if hx0 : x = n₀ then ⟨m, by omega⟩
    else if hx1 : x = n₁ then ⟨m + 1, by omega⟩
    else
      let r : Fin m :=
        ⟨invSkipTwoVal (if n₀.1 < n₁.1 then n₀.1 else n₁.1)
          (if n₀.1 < n₁.1 then n₁.1 else n₀.1) x.1, invSkipTwoVal_lt p.2 hx0 hx1⟩
      ⟨(σ' r).1, by omega⟩
  have hinv_idx (x : Fin (m + 2)) (hx0 : x ≠ n₀) (hx1 : x ≠ n₁) :
      skipTwo nmin nmax hlt
        ⟨invSkipTwoVal (if n₀.1 < n₁.1 then n₀.1 else n₁.1)
          (if n₀.1 < n₁.1 then n₁.1 else n₀.1) x.1, invSkipTwoVal_lt p.2 hx0 hx1⟩ = x := by
    have hv0 : x.1 ≠ n₀.1 := fun h => hx0 (Fin.ext h)
    have hv1 : x.1 ≠ n₁.1 := fun h => hx1 (Fin.ext h)
    have h01 : n₀.1 ≠ n₁.1 := fun h => p.2 (Fin.ext h)
    apply Fin.ext
    change skipTwoVal nmin.1 nmax.1 (invSkipTwoVal _ _ x.1) = x.1
    dsimp [skipTwoVal, invSkipTwoVal, nmin, nmax]
    split_ifs <;> omega
  have hinj : Function.Injective f := by
    intro x y hEq
    dsimp only [f] at hEq
    by_cases hx0 : x = n₀
    · subst hx0
      rw [dite_eq_left rfl] at hEq
      by_cases hy0 : y = n₀
      · exact hy0.symm
      · rw [dite_eq_right hy0] at hEq
        split_ifs at hEq <;>
          (have hv := congrArg Fin.val hEq; dsimp only at hv; omega)
    · rw [dite_eq_right hx0] at hEq
      by_cases hx1 : x = n₁
      · subst hx1
        rw [dite_eq_left rfl] at hEq
        by_cases hy0 : y = n₀
        · subst hy0; rw [dite_eq_left rfl] at hEq
          have hv := congrArg Fin.val hEq; dsimp only at hv; omega
        · rw [dite_eq_right hy0] at hEq
          by_cases hy1 : y = n₁
          · exact hy1.symm
          · rw [dite_eq_right hy1] at hEq
            have hv := congrArg Fin.val hEq; dsimp only at hv; omega
      · rw [dite_eq_right hx1] at hEq
        by_cases hy0 : y = n₀
        · subst hy0; rw [dite_eq_left rfl] at hEq
          have hv := congrArg Fin.val hEq; dsimp only at hv; omega
        · rw [dite_eq_right hy0] at hEq
          by_cases hy1 : y = n₁
          · subst hy1; rw [dite_eq_left rfl] at hEq
            have hv := congrArg Fin.val hEq; dsimp only at hv; omega
          · rw [dite_eq_right hy1] at hEq
            have hrEq : σ' _ = σ' _ := Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) hEq)
            have hidxEq := σ'.injective hrEq
            have hskip := congrArg (skipTwo nmin nmax hlt) hidxEq
            rw [hinv_idx x hx0 hx1, hinv_idx y hy0 hy1] at hskip
            exact hskip
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

private theorem permFromPairAndSub_apply_n0 {m : ℕ}
    (p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2}) (σ' : Equiv.Perm (Fin m)) :
    permFromPairAndSub p σ' p.1.1 = ⟨m, by omega⟩ := by
  unfold permFromPairAndSub
  change (if _ : p.1.1 = p.1.1 then _ else _) = _
  exact dite_eq_left rfl

private theorem permFromPairAndSub_apply_n1 {m : ℕ}
    (p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2}) (σ' : Equiv.Perm (Fin m)) :
    permFromPairAndSub p σ' p.1.2 = ⟨m + 1, by omega⟩ := by
  unfold permFromPairAndSub
  have hne : p.1.2 ≠ p.1.1 := p.2.symm
  change (if _ : p.1.2 = p.1.1 then _ else if _ : p.1.2 = p.1.2 then _ else _) = _
  rw [dite_eq_right hne, dite_eq_left rfl]

private theorem permFromPairAndSub_apply_skipTwo {m : ℕ}
    (p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2}) (σ' : Equiv.Perm (Fin m))
    (r : Fin m) :
    let nmin : Fin (m + 2) := if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2
    let nmax : Fin (m + 2) := if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1
    have hlt : nmin.1 < nmax.1 := by
      have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
      dsimp [nmin, nmax]; split_ifs <;> omega
    permFromPairAndSub p σ' (skipTwo nmin nmax hlt r) = ⟨(σ' r).1, by omega⟩ := by
  intro nmin nmax hlt
  let x := skipTwo nmin nmax hlt r
  obtain ⟨hne_min, hne_max⟩ := skipTwo_ne hlt r
  have hx0 : x ≠ p.1.1 := by
    intro h
    dsimp only [x] at h
    rw [h] at hne_min hne_max
    dsimp [nmin, nmax] at hne_min hne_max
    split_ifs at hne_min hne_max
    · exact hne_min rfl
    · exact hne_max rfl
  have hx1 : x ≠ p.1.2 := by
    intro h
    dsimp only [x] at h
    rw [h] at hne_min hne_max
    dsimp [nmin, nmax] at hne_min hne_max
    split_ifs at hne_min hne_max
    · exact hne_max rfl
    · exact hne_min rfl
  unfold permFromPairAndSub
  change (if hx0' : x = p.1.1 then (⟨m, by omega⟩ : Fin (m + 2))
    else if hx1' : x = p.1.2 then (⟨m + 1, by omega⟩ : Fin (m + 2))
    else ⟨(σ' ⟨invSkipTwoVal _ _ x.1, invSkipTwoVal_lt p.2 hx0' hx1'⟩).1, by omega⟩) = _
  rw [dite_eq_right hx0, dite_eq_right hx1]
  have harg :
      (⟨invSkipTwoVal (if p.1.1.1 < p.1.2.1 then p.1.1.1 else p.1.2.1)
          (if p.1.1.1 < p.1.2.1 then p.1.2.1 else p.1.1.1) x.1,
        invSkipTwoVal_lt p.2 hx0 hx1⟩ : Fin m) = r := by
    apply Fin.ext
    change invSkipTwoVal _ _ (skipTwoVal nmin.1 nmax.1 r.1) = r.1
    have hne01 : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
    dsimp [invSkipTwoVal, skipTwoVal, nmin, nmax]
    split_ifs <;> omega
  exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (congrArg σ' harg))

private theorem permFromPairAndSub_bijective (m : ℕ) :
    Function.Bijective
      (fun w : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2} × Equiv.Perm (Fin m) =>
        permFromPairAndSub w.1 w.2) := by
  let s₀ : Fin (m + 2) := ⟨m, by omega⟩
  let s₁ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hs01 : s₀ ≠ s₁ := Fin.ne_of_val_ne (by dsimp [s₀, s₁]; omega)
  refine ⟨?_, ?_⟩
  · rintro ⟨p₁, σ₁⟩ ⟨p₂, σ₂⟩ hEq
    dsimp only at hEq
    have hn0 : p₁.1.1 = p₂.1.1 := by
      have h1 := permFromPairAndSub_apply_n0 p₁ σ₁
      have h2 := permFromPairAndSub_apply_n0 p₂ σ₂
      rw [hEq] at h1
      exact (permFromPairAndSub p₂ σ₂).injective (h1.trans h2.symm)
    have hn1 : p₁.1.2 = p₂.1.2 := by
      have h1 := permFromPairAndSub_apply_n1 p₁ σ₁
      have h2 := permFromPairAndSub_apply_n1 p₂ σ₂
      rw [hEq] at h1
      exact (permFromPairAndSub p₂ σ₂).injective (h1.trans h2.symm)
    have hp : p₁ = p₂ := Subtype.ext (Prod.ext hn0 hn1)
    subst hp
    have hσ : σ₁ = σ₂ := by
      refine Equiv.ext fun r => Fin.ext ?_
      have h1 := permFromPairAndSub_apply_skipTwo p₁ σ₁ r
      have h2 := permFromPairAndSub_apply_skipTwo p₁ σ₂ r
      dsimp only at h1 h2
      rw [hEq] at h1
      exact congrArg (Fin.val : Fin (m + 2) → ℕ) (h1.symm.trans h2)
    exact Prod.ext rfl hσ
  · intro σ
    let n₀ := σ.symm s₀
    let n₁ := σ.symm s₁
    have hne01 : n₀ ≠ n₁ := fun h => hs01 (by simpa [n₀, n₁] using congrArg σ h)
    let p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2} := ⟨(n₀, n₁), hne01⟩
    let nmin : Fin (m + 2) := if n₀.1 < n₁.1 then n₀ else n₁
    let nmax : Fin (m + 2) := if n₀.1 < n₁.1 then n₁ else n₀
    have hlt : nmin.1 < nmax.1 := by
      have hne : n₀.1 ≠ n₁.1 := fun h => hne01 (Fin.ext h)
      dsimp [nmin, nmax]; split_ifs <;> omega
    have hlt_m (r : Fin m) : (σ (skipTwo nmin nmax hlt r)).1 < m := by
      obtain ⟨hmin, hmax⟩ := skipTwo_ne hlt r
      have hne_n0 : skipTwo nmin nmax hlt r ≠ n₀ := by
        intro h
        rw [h] at hmin hmax
        dsimp [nmin, nmax] at hmin hmax
        split_ifs at hmin hmax
        · exact hmin rfl
        · exact hmax rfl
      have hne_n1 : skipTwo nmin nmax hlt r ≠ n₁ := by
        intro h
        rw [h] at hmin hmax
        dsimp [nmin, nmax] at hmin hmax
        split_ifs at hmin hmax
        · exact hmax rfl
        · exact hmin rfl
      have hne_s0 : (σ (skipTwo nmin nmax hlt r)).1 ≠ m := fun h =>
        hne_n0 (σ.injective (by
          change σ (skipTwo nmin nmax hlt r) = σ (σ.symm s₀)
          rw [Equiv.apply_symm_apply]; exact Fin.ext h))
      have hne_s1 : (σ (skipTwo nmin nmax hlt r)).1 ≠ m + 1 := fun h =>
        hne_n1 (σ.injective (by
          change σ (skipTwo nmin nmax hlt r) = σ (σ.symm s₁)
          rw [Equiv.apply_symm_apply]; exact Fin.ext h))
      have hlt2 := (σ (skipTwo nmin nmax hlt r)).2
      omega
    let gFun : Fin m → Fin m := fun r => ⟨(σ (skipTwo nmin nmax hlt r)).1, hlt_m r⟩
    have hg_inj : Function.Injective gFun := fun r₁ r₂ h =>
      skipTwo_injective hlt (σ.injective (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
    let σ' : Equiv.Perm (Fin m) :=
      Equiv.ofBijective gFun ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hg_inj, rfl⟩)
    refine ⟨(p, σ'), Equiv.ext fun x => ?_⟩
    by_cases hx0 : x = n₀
    · subst hx0
      rw [permFromPairAndSub_apply_n0 p σ']
      dsimp [n₀, s₀]; rw [Equiv.apply_symm_apply]
    · by_cases hx1 : x = n₁
      · subst hx1
        rw [permFromPairAndSub_apply_n1 p σ']
        dsimp [n₁, s₁]; rw [Equiv.apply_symm_apply]
      · have hx_min : x ≠ nmin := by
          dsimp [nmin]; split_ifs <;> assumption
        have hx_max : x ≠ nmax := by
          dsimp [nmax]; split_ifs <;> assumption
        obtain ⟨r, rfl⟩ := exists_skipTwo_of_ne hlt hx_min hx_max
        have happ := permFromPairAndSub_apply_skipTwo p σ' r
        dsimp only [p] at happ
        rw [happ]
        exact Fin.ext rfl

/-- **Exact Recurrence Formula for `hermiteB1Block` on `canMonomial L R (m + 2) a b`**:
For `a + b ≤ m + 2 ≤ g` and `c = m + 2 - (a + b)`,
`hermiteB1Block L hkg u (canMonomial L R (m + 2) a b) i j` equals
`a * b * hermiteSymBlock L _ u (canMonomial L R m (a - 1) (b - 1)) i j -
 c * (c - 1) * hermiteSymBlock L _ u (canMonomial L R m a b) i j`. -/
theorem hermiteB1Block_canMonomial
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hkg : m + 2 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {a b : ℕ} (hab : a + b ≤ m + 2) (i j : Fin (m + 1)) :
    let hmg : m ≤ g := by omega
    let c : ℕ := m + 2 - (a + b)
    hermiteB1Block L hkg u (canMonomial L R (m + 2) a b) i j =
      (if 1 ≤ a ∧ 1 ≤ b then
        (a : ℝ) * (b : ℝ) * hermiteSymBlock L hmg u (canMonomial L R m (a - 1) (b - 1)) i j
      else 0) -
      (if 2 ≤ c then
        (c : ℝ) * ((c - 1 : ℕ) : ℝ) * hermiteSymBlock L hmg u (canMonomial L R m a b) i j
      else 0) := by
  intro hmg c
  let s₀ : Fin (m + 2) := ⟨m, by omega⟩
  let s₁ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hs01 : s₀ ≠ s₁ := Fin.ne_of_val_ne (by dsimp [s₀, s₁]; omega)
  let sw : Equiv.Perm (Fin (m + 2)) := Equiv.swap s₀ s₁
  have hsw_sign : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap hs01
  have hspan (n : Fin (m + 2)) :
      canMonTuple L R (k := m + 2) a b n ∈ elem11Span (powerLattice L 2) :=
    canonicalDivisor_mem_elem11Span L R hB (canMonTuple_mem_canonicalDivisorSpace L R a b n)
  have hpair (S T : Finset (Fin m)) :
      iterPairContraction (m + 2) (b1TupleForSubset hkg u S) (b1TupleForSubset hkg u T)
        ((torusDeRhamEquiv (powerLattice L 2) (2 * (m + 2))).symm
          (canMonomial L R (m + 2) a b)) =
      ((∑ p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2},
        doubleSiteDet a b p.1.1.1 p.1.2.1 *
          ∑ σ' : Equiv.Perm (Fin m),
            let nmin : Fin (m + 2) := if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2
            let nmax : Fin (m + 2) := if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1
            have hlt : nmin.1 < nmax.1 := by
              have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
              dsimp [nmin, nmax]; split_ifs <;> omega
            ∏ r : Fin m,
              monFactorPair a b (skipTwo nmin nmax hlt r).1
                (if σ' r ∈ S then 0 else 1) (if σ' r ∈ T then 0 else 1) : ℝ) : ℂ) := by
    unfold canMonomial
    rw [iterPairContraction_iterCup_of_elem11Span (powerLattice L 2) (m + 2) _ hspan]
    have hinner_sigma (σ : Equiv.Perm (Fin (m + 2))) :
        (∑ τ : Equiv.Perm (Fin (m + 2)),
          (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
            ∏ n : Fin (m + 2),
              h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b n)
                (b1TupleForSubset hkg u S (σ n)) (b1TupleForSubset hkg u T (τ n))) =
        ((doubleSiteDet a b (σ.symm s₀).1 (σ.symm s₁).1 *
          ∏ n ∈ (Finset.univ.erase (σ.symm s₀)).erase (σ.symm s₁),
            monFactorPair a b n.1 (b1Factor S (σ n)) (b1Factor T (σ n)) : ℝ) : ℂ) := by
      have htau_ne : σ ≠ sw * σ := by
        intro h
        have h1 := congrArg (fun π : Equiv.Perm (Fin (m + 2)) => π (σ.symm s₀)) h
        simp [sw, Equiv.swap_apply_left, hs01] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
      have hmem2 : sw * σ ∈ (Finset.univ.erase σ : Finset (Equiv.Perm (Fin (m + 2)))) :=
        Finset.mem_erase.mpr ⟨htau_ne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem2]
      have hrest0 :
          (∑ τ ∈ (Finset.univ.erase σ).erase (sw * σ),
            (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
              ∏ n : Fin (m + 2),
                h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b n)
                  (b1TupleForSubset hkg u S (σ n)) (b1TupleForSubset hkg u T (τ n))) = 0 := by
        refine Finset.sum_eq_zero fun τ hτ => ?_
        have hne_sw : τ ≠ sw * σ := (Finset.mem_erase.mp hτ).1
        have hne_id : τ ≠ σ := (Finset.mem_erase.mp (Finset.mem_erase.mp hτ).2).1
        have hex_site : ∃ n : Fin (m + 2), b1Site m (σ n) ≠ b1Site m (τ n) := by
          by_contra hall
          push Not at hall
          let π : Equiv.Perm (Fin (m + 2)) := τ * σ.symm
          have hπ_fix (x : Fin (m + 2)) (hx : x.1 < m) : π x = x := by
            have hs := hall (σ.symm x)
            simp only [π, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply] at hs ⊢
            dsimp [b1Site] at hs
            rw [dite_eq_left hx] at hs
            by_cases hy : (τ (σ.symm x)).1 < m
            · rw [dite_eq_left hy] at hs
              have hv : x.1 = (τ (σ.symm x)).1 := congrArg (Fin.val : Fin (m + 1) → ℕ) hs
              exact Fin.ext hv.symm
            · rw [dite_eq_right hy] at hs
              have hv := congrArg Fin.val hs; dsimp only at hv; omega
          have hs0_val : s₀.1 = m := rfl
          have hs1_val : s₁.1 = m + 1 := rfl
          by_cases hπ0 : π s₀ = s₀
          · have hπ1 : π s₁ = s₁ := by
              by_contra hne1
              have hlt_or : (π s₁).1 < m ∨ π s₁ = s₀ := by
                have _h2 := (π s₁).2
                by_cases hltm : (π s₁).1 < m
                · exact Or.inl hltm
                · right
                  have _hvne : (π s₁).1 ≠ m + 1 := fun h => hne1 (Fin.ext h)
                  exact Fin.ext (by rw [hs0_val]; omega)
              rcases hlt_or with hltm | heq0
              · have hfix := hπ_fix (π s₁) hltm
                have hinj := π.injective hfix
                have hv := congrArg Fin.val hinj
                rw [hs1_val] at hv; omega
              · exact hs01 (π.injective (hπ0.trans heq0.symm))
            have hπ_id : π = 1 := by
              refine Equiv.ext fun x => ?_
              by_cases hx : x.1 < m
              · exact hπ_fix x hx
              · by_cases hxm : x.1 = m
                · have hxs0 : x = s₀ := Fin.ext hxm
                  rw [hxs0, hπ0]; rfl
                · have hxs1 : x = s₁ := Fin.ext (by have := x.2; rw [hs1_val]; omega)
                  rw [hxs1, hπ1]; rfl
            apply hne_id
            refine Equiv.ext fun y => ?_
            have hy := congrArg (fun e : Equiv.Perm (Fin (m + 2)) => e (σ y)) hπ_id
            simpa [π] using hy
          · have hπ0_eq1 : π s₀ = s₁ := by
              have _h2 := (π s₀).2
              by_cases hltm : (π s₀).1 < m
              · exfalso
                have hinj := π.injective (hπ_fix (π s₀) hltm)
                have hv := congrArg Fin.val hinj
                rw [hs0_val] at hv; omega
              · have _hvne : (π s₀).1 ≠ m := fun h => hπ0 (Fin.ext h)
                exact Fin.ext (by rw [hs1_val]; omega)
            have hπ1_eq0 : π s₁ = s₀ := by
              have _h2 := (π s₁).2
              by_cases hltm : (π s₁).1 < m
              · exfalso
                have hinj := π.injective (hπ_fix (π s₁) hltm)
                have hv := congrArg Fin.val hinj
                rw [hs1_val] at hv; omega
              · by_cases hv1 : (π s₁).1 = m + 1
                · exfalso
                  exact hs01 (π.injective (hπ0_eq1.trans (Fin.ext hv1).symm))
                · exact Fin.ext (by rw [hs0_val]; omega)
            have hπ_sw : π = sw := by
              refine Equiv.ext fun x => ?_
              by_cases hx : x.1 < m
              · have hne0 : x ≠ s₀ := Fin.ne_of_val_ne (by rw [hs0_val]; omega)
                have hne1 : x ≠ s₁ := Fin.ne_of_val_ne (by rw [hs1_val]; omega)
                rw [hπ_fix x hx]
                dsimp [sw]
                rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
              · by_cases hxm : x.1 = m
                · have hxs0 : x = s₀ := Fin.ext hxm
                  rw [hxs0, hπ0_eq1]; simp [sw]
                · have hxs1 : x = s₁ := Fin.ext (by have := x.2; rw [hs1_val]; omega)
                  rw [hxs1, hπ1_eq0]; simp [sw]
            apply hne_sw
            refine Equiv.ext fun y => ?_
            have hy := congrArg (fun e : Equiv.Perm (Fin (m + 2)) => e (σ y)) hπ_sw
            simpa [π] using hy
        obtain ⟨n, hn⟩ := hex_site
        have hz :
            (∏ r : Fin (m + 2),
              h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b r)
                (b1TupleForSubset hkg u S (σ r)) (b1TupleForSubset hkg u T (τ r))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ n)
            (by rw [h11Form_canMonTuple_b1Tuple L R hkg u hu a b, ite_eq_right hn])
        rw [hz, smul_zero, smul_zero]
      rw [hrest0, add_zero]
      have hsign_id : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hsign_sw : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign (sw * σ) : ℤ) = -1 := by
        rw [map_mul, hsw_sign]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      let n₀ := σ.symm s₀
      let n₁ := σ.symm s₁
      have hn01 : n₀ ≠ n₁ := fun h => hs01 (by simpa [n₀, n₁] using congrArg σ h)
      have hn1_mem : n₁ ∈ (Finset.univ.erase n₀ : Finset (Fin (m + 2))) :=
        Finset.mem_erase.mpr ⟨hn01.symm, Finset.mem_univ n₁⟩
      have hprod_split (τ : Equiv.Perm (Fin (m + 2))) :
          (∏ n : Fin (m + 2),
            h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b n)
              (b1TupleForSubset hkg u S (σ n)) (b1TupleForSubset hkg u T (τ n))) =
          h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b n₀)
              (b1TupleForSubset hkg u S (σ n₀)) (b1TupleForSubset hkg u T (τ n₀)) *
            (h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b n₁)
                (b1TupleForSubset hkg u S (σ n₁)) (b1TupleForSubset hkg u T (τ n₁)) *
              ∏ n ∈ (Finset.univ.erase n₀).erase n₁,
                h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b n)
                  (b1TupleForSubset hkg u S (σ n)) (b1TupleForSubset hkg u T (τ n))) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n₀),
          ← Finset.mul_prod_erase _ _ hn1_mem]
      rw [hprod_split σ, hprod_split (sw * σ)]
      have hsw_rest :
          (∏ n ∈ (Finset.univ.erase n₀).erase n₁,
            h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b n)
              (b1TupleForSubset hkg u S (σ n)) (b1TupleForSubset hkg u T ((sw * σ) n))) =
          ((∏ n ∈ (Finset.univ.erase n₀).erase n₁,
            monFactorPair a b n.1 (b1Factor S (σ n)) (b1Factor T (σ n)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun n hn => ?_
        have hne1 : n ≠ n₁ := (Finset.mem_erase.mp hn).1
        have hne0 : n ≠ n₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        have hσ0 : σ n ≠ s₀ := fun h => hne0 (by dsimp [n₀]; rw [← h, Equiv.symm_apply_apply])
        have hσ1 : σ n ≠ s₁ := fun h => hne1 (by dsimp [n₁]; rw [← h, Equiv.symm_apply_apply])
        have hsw_eq : (sw * σ) n = σ n := by
          change sw (σ n) = σ n
          exact Equiv.swap_apply_of_ne_of_ne hσ0 hσ1
        rw [hsw_eq, h11Form_canMonTuple_b1Tuple L R hkg u hu a b, ite_eq_left rfl]
      have hid_rest :
          (∏ n ∈ (Finset.univ.erase n₀).erase n₁,
            h11Form (powerLattice L 2) (canMonTuple L R (k := m + 2) a b n)
              (b1TupleForSubset hkg u S (σ n)) (b1TupleForSubset hkg u T (σ n))) =
          ((∏ n ∈ (Finset.univ.erase n₀).erase n₁,
            monFactorPair a b n.1 (b1Factor S (σ n)) (b1Factor T (σ n)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun n _ => ?_
        rw [h11Form_canMonTuple_b1Tuple L R hkg u hu a b, ite_eq_left rfl]
      have hs0_site : b1Site m s₀ = ⟨m, by omega⟩ := by
        dsimp [b1Site, s₀]; rw [dite_eq_right (by omega)]
      have hs1_site : b1Site m s₁ = ⟨m, by omega⟩ := by
        dsimp [b1Site, s₁]; rw [dite_eq_right (by omega)]
      have hs0_fac (X : Finset (Fin m)) : b1Factor X s₀ = 0 := by
        dsimp [b1Factor, s₀]; rw [dite_eq_right (by omega), ite_eq_left rfl]
      have hs1_fac (X : Finset (Fin m)) : b1Factor X s₁ = 1 := by
        dsimp [b1Factor, s₁]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]
      have hσn0 : σ n₀ = s₀ := Equiv.apply_symm_apply σ s₀
      have hσn1 : σ n₁ = s₁ := Equiv.apply_symm_apply σ s₁
      have hsw_n0 : (sw * σ) n₀ = s₁ := by change sw (σ n₀) = s₁; rw [hσn0]; simp [sw]
      have hsw_n1 : (sw * σ) n₁ = s₀ := by change sw (σ n₁) = s₀; rw [hσn1]; simp [sw]
      rw [hid_rest, hsw_rest, hσn0, hσn1, hsw_n0, hsw_n1]
      simp only [h11Form_canMonTuple_b1Tuple L R hkg u hu a b, hs0_site, hs1_site, ↓reduceIte,
        hs0_fac, hs1_fac, smul_smul, hsign_id, hsign_sw, one_zsmul, neg_one_zsmul]
      unfold doubleSiteDet
      push_cast
      ring
    simp_rw [hinner_sigma]
    rw [← Complex.ofReal_sum]
    congr 1
    let eqv := Equiv.ofBijective _ (permFromPairAndSub_bijective m)
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    have heqv : eqv (p, σ') = permFromPairAndSub p σ' := rfl
    rw [heqv]
    let σ := permFromPairAndSub p σ'
    have hsym0 : σ.symm s₀ = p.1.1 :=
      σ.injective (by rw [Equiv.apply_symm_apply]; exact (permFromPairAndSub_apply_n0 p σ').symm)
    have hsym1 : σ.symm s₁ = p.1.2 :=
      σ.injective (by rw [Equiv.apply_symm_apply]; exact (permFromPairAndSub_apply_n1 p σ').symm)
    rw [hsym0, hsym1]
    congr 1
    let nmin : Fin (m + 2) := if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2
    let nmax : Fin (m + 2) := if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1
    have hlt : nmin.1 < nmax.1 := by
      have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
      dsimp [nmin, nmax]; split_ifs <;> omega
    have hset_eq :
        ((Finset.univ.erase p.1.1).erase p.1.2 : Finset (Fin (m + 2))) =
          Finset.univ.image (skipTwo nmin nmax hlt) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      refine ⟨fun ⟨hx2, hx1⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
      · have hxmin : x ≠ nmin := by dsimp [nmin]; split_ifs <;> assumption
        have hxmax : x ≠ nmax := by dsimp [nmax]; split_ifs <;> assumption
        exact exists_skipTwo_of_ne hlt hxmin hxmax
      · rw [← hr]
        obtain ⟨hmin, hmax⟩ := skipTwo_ne hlt r
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h] at hmin hmax; dsimp [nmin, nmax] at hmin hmax
          split_ifs at hmin hmax
          · exact hmax rfl
          · exact hmin rfl
        · rw [h] at hmin hmax; dsimp [nmin, nmax] at hmin hmax
          split_ifs at hmin hmax
          · exact hmin rfl
          · exact hmax rfl
    rw [hset_eq, Finset.prod_image (fun r₁ _ r₂ _ h => skipTwo_injective hlt h)]
    refine Finset.prod_congr rfl fun r _ => ?_
    have happ := permFromPairAndSub_apply_skipTwo p σ' r
    dsimp only at happ
    change monFactorPair a b (skipTwo nmin nmax hlt r).1
        (b1Factor S (permFromPairAndSub p σ' (skipTwo nmin nmax hlt r)))
        (b1Factor T (permFromPairAndSub p σ' (skipTwo nmin nmax hlt r))) = _
    rw [happ]
    have hfac (X : Finset (Fin m)) :
        b1Factor X ⟨(σ' r).1, by omega⟩ = if σ' r ∈ X then 0 else 1 := by
      unfold b1Factor
      have hlt_r : (σ' r).1 < m := (σ' r).2
      simp [hlt_r]
    rw [hfac S, hfac T]
  unfold hermiteB1Block
  simp_rw [hpair, ← Complex.ofReal_sum, Complex.ofReal_re]
  conv_lhs =>
    arg 2; ext S
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  let pairSetAB : Finset {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2} :=
    Finset.univ.filter fun p => p.1.1.1 < a ∧ a ≤ p.1.2.1 ∧ p.1.2.1 < a + b
  let pairSetCC : Finset {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2} :=
    Finset.univ.filter fun p => a + b ≤ p.1.1.1 ∧ a + b ≤ p.1.2.1
  have hdisj : Disjoint pairSetAB pairSetCC :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      omega
  have hper_p (p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2}) :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = i.1),
       ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card = j.1),
        doubleSiteDet a b p.1.1.1 p.1.2.1 *
          ∑ σ' : Equiv.Perm (Fin m),
            let nmin : Fin (m + 2) := if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2
            let nmax : Fin (m + 2) := if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1
            have hlt : nmin.1 < nmax.1 := by
              have hne : p.1.1.1 ≠ p.1.2.1 := fun h => p.2 (Fin.ext h)
              dsimp [nmin, nmax]; split_ifs <;> omega
            ∏ r : Fin m,
              monFactorPair a b (skipTwo nmin nmax hlt r).1
                (if σ' r ∈ S then 0 else 1) (if σ' r ∈ T then 0 else 1)) =
      if p ∈ pairSetAB then
        hermiteSymBlock L hmg u (canMonomial L R m (a - 1) (b - 1)) i j
      else if p ∈ pairSetCC then
        -hermiteSymBlock L hmg u (canMonomial L R m a b) i j
      else 0 := by
    by_cases hpAB : p ∈ pairSetAB
    · rw [ite_eq_left hpAB]
      obtain ⟨hn0, hn1a, hn1b⟩ := (Finset.mem_filter.mp hpAB).2
      have hdet : doubleSiteDet a b p.1.1.1 p.1.2.1 = 1 := by
        rw [doubleSiteDet_eval]; simp [hn0, hn1a, hn1b]
      have hlt01 : p.1.1.1 < p.1.2.1 := Nat.lt_of_lt_of_le hn0 hn1a
      unfold hermiteSymBlock
      simp_rw [hermiteSymBlock_canMonomial_eq_monFactorSum L R hmg hB u hu (a - 1) (b - 1),
        ← Complex.ofReal_sum, Complex.ofReal_re]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
      rw [hdet, one_mul]
      refine Finset.sum_congr rfl fun σ' _ => Finset.prod_congr rfl fun r _ => ?_
      have hskip_eq (hlt_p : (if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2).1 <
            (if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1).1) :
          (skipTwo (if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2)
            (if p.1.1.1 < p.1.2.1 then p.1.2 else p.1.1) hlt_p r).1 =
            (skipTwo p.1.1 p.1.2 hlt01 r).1 := by
        change skipTwoVal _ _ r.1 = skipTwoVal _ _ r.1
        simp [hlt01]
      rw [hskip_eq]
      exact monFactorPair_skipTwo_ab hn0 hn1a hn1b r _ _
    · rw [ite_eq_right hpAB]
      by_cases hpCC : p ∈ pairSetCC
      · rw [ite_eq_left hpCC]
        obtain ⟨hc0, hc1⟩ := (Finset.mem_filter.mp hpCC).2
        have hnotAB : ¬(p.1.1.1 < a ∧ a ≤ p.1.2.1 ∧ p.1.2.1 < a + b) := by omega
        have hdet : doubleSiteDet a b p.1.1.1 p.1.2.1 = -1 := by
          rw [doubleSiteDet_eval, ite_eq_right hnotAB, ite_eq_left ⟨hc0, hc1⟩]
        unfold hermiteSymBlock
        simp_rw [hermiteSymBlock_canMonomial_eq_monFactorSum L R hmg hB u hu a b,
          ← Complex.ofReal_sum, Complex.ofReal_re]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [hdet, neg_one_mul, neg_inj]
        refine Finset.sum_congr rfl fun σ' _ => Finset.prod_congr rfl fun r _ => ?_
        have hmin_ge : a + b ≤ (if p.1.1.1 < p.1.2.1 then p.1.1 else p.1.2).1 := by
          split_ifs <;> assumption
        exact monFactorPair_skipTwo_cc _ hmin_ge r _ _
      · rw [ite_eq_right hpCC]
        have hnotAB : ¬(p.1.1.1 < a ∧ a ≤ p.1.2.1 ∧ p.1.2.1 < a + b) := fun h =>
          hpAB (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        have hnotCC : ¬(a + b ≤ p.1.1.1 ∧ a + b ≤ p.1.2.1) := fun h =>
          hpCC (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        have hdet : doubleSiteDet a b p.1.1.1 p.1.2.1 = 0 := by
          rw [doubleSiteDet_eval, ite_eq_right hnotAB, ite_eq_right hnotCC]
        refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T _ => ?_
        rw [hdet, zero_mul]
  simp_rw [hper_p]
  have hsum_split :
      (∑ p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2},
        if p ∈ pairSetAB then
          hermiteSymBlock L hmg u (canMonomial L R m (a - 1) (b - 1)) i j
        else if p ∈ pairSetCC then
          -hermiteSymBlock L hmg u (canMonomial L R m a b) i j
        else 0) =
      (pairSetAB.card : ℝ) * hermiteSymBlock L hmg u (canMonomial L R m (a - 1) (b - 1)) i j -
        (pairSetCC.card : ℝ) * hermiteSymBlock L hmg u (canMonomial L R m a b) i j := by
    have hrew_ite (p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2}) :
        (if p ∈ pairSetAB then
          hermiteSymBlock L hmg u (canMonomial L R m (a - 1) (b - 1)) i j
        else if p ∈ pairSetCC then
          -hermiteSymBlock L hmg u (canMonomial L R m a b) i j
        else 0) =
        (if p ∈ pairSetAB then
          hermiteSymBlock L hmg u (canMonomial L R m (a - 1) (b - 1)) i j else 0) -
        (if p ∈ pairSetCC then
          hermiteSymBlock L hmg u (canMonomial L R m a b) i j else 0) := by
      by_cases h1 : p ∈ pairSetAB
      · have h2 : p ∉ pairSetCC := Finset.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · by_cases h2 : p ∈ pairSetCC <;> simp [h1, h2]
    simp_rw [hrew_ite, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum_split]
  have hcardAB : pairSetAB.card = a * b := by
    let embAB : Fin a × Fin b → {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2} :=
      fun q => ⟨(⟨q.1.1, by omega⟩, ⟨a + q.2.1, by omega⟩),
        Fin.ne_of_val_ne (by dsimp; omega)⟩
    have hinjAB : Function.Injective embAB := by
      rintro ⟨q1a, q1b⟩ ⟨q2a, q2b⟩ h
      have hv1 : q1a.1 = q2a.1 := congrArg (fun z => z.1.1.1) h
      have hv2 : a + q1b.1 = a + q2b.1 := congrArg (fun z => z.1.2.1) h
      exact Prod.ext (Fin.ext hv1) (Fin.ext (Nat.add_left_cancel hv2))
    have himgAB : pairSetAB = Finset.univ.image embAB := by
      ext p
      simp only [pairSetAB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨h0, _h1a, _h1b⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
      · refine ⟨(⟨p.1.1.1, h0⟩, ⟨p.1.2.1 - a, by omega⟩), ?_⟩
        exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [embAB]; omega)))
      · rw [← hq]; dsimp [embAB]; refine ⟨q.1.2, by omega, by omega⟩
    rw [himgAB, Finset.card_image_of_injective _ hinjAB, Finset.card_univ, Fintype.card_prod]
    simp only [Fintype.card_fin]
  have hcardCC : pairSetCC.card = c * (c - 1) := by
    let S_c : Finset (Fin c × Fin c) := Finset.univ.filter fun q : Fin c × Fin c => q.1 ≠ q.2
    let embCC : {q : Fin c × Fin c // q ∈ S_c} → {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2} :=
      fun q =>
        have hne : q.1.1 ≠ q.1.2 := (Finset.mem_filter.mp q.2).2
        ⟨(⟨a + b + q.1.1.1, by omega⟩, ⟨a + b + q.1.2.1, by omega⟩),
          Fin.ne_of_val_ne (by
            have _hv : q.1.1.1 ≠ q.1.2.1 := fun h => hne (Fin.ext h)
            dsimp; omega)⟩
    have hinjCC : Function.Injective embCC := by
      rintro ⟨⟨q1a, q1b⟩, _h1⟩ ⟨⟨q2a, q2b⟩, _h2⟩ h
      have hv1 : a + b + q1a.1 = a + b + q2a.1 := congrArg (fun z => z.1.1.1) h
      have hv2 : a + b + q1b.1 = a + b + q2b.1 := congrArg (fun z => z.1.2.1) h
      exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel hv1)) (Fin.ext (Nat.add_left_cancel hv2)))
    have himgCC : pairSetCC = Finset.univ.image embCC := by
      ext p
      simp only [pairSetCC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨_hc0, _hc1⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
      · have hlt0 : p.1.1.1 - (a + b) < c := by have := p.1.1.2; omega
        have hlt1 : p.1.2.1 - (a + b) < c := by have := p.1.2.2; omega
        have hne_c : (⟨p.1.1.1 - (a + b), hlt0⟩ : Fin c) ≠ ⟨p.1.2.1 - (a + b), hlt1⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact p.2 (Fin.ext (by omega))
        refine ⟨⟨(⟨p.1.1.1 - (a + b), hlt0⟩, ⟨p.1.2.1 - (a + b), hlt1⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_c⟩⟩, ?_⟩
        ext <;> dsimp [embCC] <;> omega
      · rw [← hq]; dsimp [embCC]; omega
    have hSc_card : S_c.card = c * (c - 1) := by
      have hdiag : (Finset.univ.filter fun q : Fin c × Fin c => q.1 = q.2).card = c := by
        let diagEmb : Fin c → Fin c × Fin c := fun x => (x, x)
        have hEq : (Finset.univ.filter fun q : Fin c × Fin c => q.1 = q.2) =
            Finset.univ.image diagEmb := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, diagEmb,
            Prod.mk.injEq]
          exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨z, hz1, hz2⟩ => hz1.symm.trans hz2⟩
        rw [hEq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin c × Fin c))) (fun q : Fin c × Fin c => q.1 = q.2)
      rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      have hSc_eq : S_c.card = c * c - c := by dsimp [S_c]; omega
      rw [hSc_eq]
      cases c with
      | zero => rfl
      | succ c' =>
          have hmul : (c' + 1) * (c' + 1) = (c' + 1) * c' + (c' + 1) := by ring
          change (c' + 1) * (c' + 1) - (c' + 1) = (c' + 1) * c'
          omega
    rw [himgCC, Finset.card_image_of_injective _ hinjCC, Finset.card_univ,
      Fintype.card_coe, hSc_card]
  rw [hcardAB, hcardCC]
  push_cast
  congr 1
  · by_cases hab1 : 1 ≤ a ∧ 1 ≤ b
    · rw [ite_eq_left hab1]
    · rw [ite_eq_right hab1]
      have hzero : a = 0 ∨ b = 0 := by omega
      rcases hzero with rfl | rfl <;> simp
  · by_cases hc2 : 2 ≤ c
    · rw [ite_eq_left hc2]
    · rw [ite_eq_right hc2]
      have hprod0 : c * (c - 1) = 0 := by
        have hle1 : c = 0 ∨ c = 1 := by omega
        rcases hle1 with h0 | h1
        · rw [h0]
        · rw [h1]
      have hcast0 : (c : ℝ) * ((c - 1 : ℕ) : ℝ) = 0 := by exact_mod_cast hprod0
      rw [hcast0, zero_mul]

/-! #### Generating polynomials of `B₀` and `B₁` and the Bezoutian differential identity -/

def symBlockGenVal {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (x y : ℂ) : ℂ :=
  ((Nat.factorial k : ℝ)⁻¹ : ℂ) *
    ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (B i j : ℂ) * x ^ i.1 * y ^ j.1

def symBlockGenDx {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (x y : ℂ) : ℂ :=
  ((Nat.factorial k : ℝ)⁻¹ : ℂ) *
    ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      (B i j : ℂ) * ((i.1 : ℂ) * x ^ (i.1 - 1)) * y ^ j.1

def symBlockGenDy {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (x y : ℂ) : ℂ :=
  ((Nat.factorial k : ℝ)⁻¹ : ℂ) *
    ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      (B i j : ℂ) * x ^ i.1 * ((j.1 : ℂ) * y ^ (j.1 - 1))

def symBlockGenDxy {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (x y : ℂ) : ℂ :=
  ((Nat.factorial k : ℝ)⁻¹ : ℂ) *
    ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      (B i j : ℂ) * ((i.1 : ℂ) * x ^ (i.1 - 1)) * ((j.1 : ℂ) * y ^ (j.1 - 1))

def b1BlockGenVal {m : ℕ} (B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : ℂ) : ℂ :=
  ((Nat.factorial m : ℝ)⁻¹ : ℂ) *
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (B₁ i j : ℂ) * x ^ i.1 * y ^ j.1

private theorem symBlockGenVal_canMonomial
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {a b : ℕ} (hab : a + b ≤ k) (x y : ℂ) :
    let c := k - (a + b)
    symBlockGenVal (hermiteSymBlock L hkg u (canMonomial L R k a b)) x y =
      x ^ a * y ^ a * (x + y) ^ c := by
  intro c
  unfold symBlockGenVal
  have hfac_ne : ((Nat.factorial k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hinner :
      (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (hermiteSymBlock L hkg u (canMonomial L R k a b) i j : ℂ) * x ^ i.1 * y ^ j.1) =
      ((Nat.factorial k : ℝ) : ℂ) * (x ^ a * y ^ a * (x + y) ^ c) := by
    have hrow (i : Fin (k + 1)) :
        (∑ j : Fin (k + 1),
          (hermiteSymBlock L hkg u (canMonomial L R k a b) i j : ℂ) * x ^ i.1 * y ^ j.1) =
        if a ≤ i.1 ∧ i.1 ≤ a + c then
          ((Nat.factorial k : ℝ) : ℂ) * (Nat.choose c (i.1 - a) : ℂ) *
            x ^ i.1 * y ^ (2 * a + c - i.1)
        else 0 := by
      by_cases hi : a ≤ i.1 ∧ i.1 ≤ a + c
      · rw [ite_eq_left hi]
        let j₀ : Fin (k + 1) := ⟨2 * a + c - i.1, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · rw [hermiteSymBlock_canMonomial L R hkg hB u hu hab i j₀]
          have hc_ok : a ≤ i.1 ∧ i.1 ≤ a + c ∧ i.1 + j₀.1 = 2 * a + c := by
            dsimp [j₀]; omega
          rw [ite_eq_left hc_ok]
          push_cast
          rfl
        · intro j _ hne
          rw [hermiteSymBlock_canMonomial L R hkg hB u hu hab i j]
          have hnot : ¬(a ≤ i.1 ∧ i.1 ≤ a + c ∧ i.1 + j.1 = 2 * a + c) := by
            rintro ⟨_, _, hsum⟩
            exact hne (Fin.ext (by dsimp [j₀]; omega))
          rw [ite_eq_right hnot]
          simp
        · simp
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hermiteSymBlock_canMonomial L R hkg hB u hu hab i j]
        have hnot : ¬(a ≤ i.1 ∧ i.1 ≤ a + c ∧ i.1 + j.1 = 2 * a + c) :=
          fun ⟨h1, h2, _⟩ => hi ⟨h1, h2⟩
        rw [ite_eq_right hnot]
        simp
    simp_rw [hrow]
    rw [add_pow x y c, Finset.mul_sum, Finset.mul_sum]
    let embT : Fin (c + 1) → Fin (k + 1) := fun t => ⟨a + t.1, by omega⟩
    have hinjT : Function.Injective embT := fun t₁ t₂ h =>
      Fin.ext (by have hv := congrArg Fin.val h; dsimp [embT] at hv; omega)
    have hsubT : Finset.univ.image embT ⊆ Finset.univ := fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_subset hsubT]
    · rw [Finset.sum_image (fun t₁ _ t₂ _ h => hinjT h), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hi : a ≤ (embT t).1 ∧ (embT t).1 ≤ a + c := by
        dsimp [embT]; omega
      rw [ite_eq_left hi]
      have hsub1 : (embT t).1 - a = t.1 := by dsimp [embT]; omega
      have hsub2 : 2 * a + c - (embT t).1 = a + (c - t.1) := by dsimp [embT]; omega
      have hemb_val : (embT t).1 = a + t.1 := rfl
      rw [hsub1, hsub2, hemb_val, pow_add, pow_add]
      ring
    · intro i _ hnot
      have hnot_hi : ¬(a ≤ i.1 ∧ i.1 ≤ a + c) := by
        rintro ⟨h1, h2⟩
        refine hnot (Finset.mem_image.mpr ⟨⟨i.1 - a, by omega⟩, Finset.mem_univ _, ?_⟩)
        exact Fin.ext (by dsimp [embT]; omega)
      exact ite_eq_right hnot_hi
  rw [hinner, ← Complex.ofReal_inv]
  push_cast at hfac_ne ⊢
  field_simp [hfac_ne]

private theorem deriv_monomial_pow (n : ℕ) (z : ℂ) :
    (n : ℂ) * z ^ (n - 1) = (Polynomial.derivative (Polynomial.X ^ n : ℂ[X])).eval z := by
  cases n with
  | zero => simp
  | succ m =>
      rw [Polynomial.derivative_X_pow]
      simp

private theorem symBlockGen_partials_canMonomial
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {a b : ℕ} (hab : a + b ≤ k) (x y : ℂ) :
    let c := k - (a + b)
    let B := hermiteSymBlock L hkg u (canMonomial L R k a b)
    symBlockGenDx B x y =
      ((if 1 ≤ a then (a : ℂ) * x ^ (a - 1) * y ^ a * (x + y) ^ c else 0) +
        (if 1 ≤ c then (c : ℂ) * x ^ a * y ^ a * (x + y) ^ (c - 1) else 0)) ∧
    symBlockGenDy B x y =
      ((if 1 ≤ a then (a : ℂ) * x ^ a * y ^ (a - 1) * (x + y) ^ c else 0) +
        (if 1 ≤ c then (c : ℂ) * x ^ a * y ^ a * (x + y) ^ (c - 1) else 0)) ∧
    symBlockGenDxy B x y =
      ((if 1 ≤ a then
          (a : ℂ) * ((a + c : ℕ) : ℂ) * x ^ (a - 1) * y ^ (a - 1) * (x + y) ^ c
        else 0) +
       (if 2 ≤ c then
          (c : ℂ) * ((c - 1 : ℕ) : ℂ) * x ^ a * y ^ a * (x + y) ^ (c - 2)
        else 0)) := by
  intro c B
  let Px (y₀ : ℂ) : ℂ[X] :=
    Polynomial.C ((Nat.factorial k : ℝ)⁻¹ : ℂ) *
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        Polynomial.C ((B i j : ℂ) * y₀ ^ j.1) * Polynomial.X ^ i.1
  have hPx_eq (y₀ : ℂ) :
      Px y₀ = Polynomial.X ^ a * Polynomial.C (y₀ ^ a) *
        (Polynomial.X + Polynomial.C y₀) ^ c := by
    apply Polynomial.funext
    intro x₀
    have hLHS : (Px y₀).eval x₀ = symBlockGenVal B x₀ y₀ := by
      dsimp [Px, symBlockGenVal]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_pow, Polynomial.eval_X]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hLHS, symBlockGenVal_canMonomial L R hkg hB u hu hab x₀ y₀]
    dsimp only [c]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add]
  have hDx_eval (x₀ y₀ : ℂ) : symBlockGenDx B x₀ y₀ = (Polynomial.derivative (Px y₀)).eval x₀ := by
    dsimp [Px, symBlockGenDx]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← deriv_monomial_pow]
    ring
  have hDx_formula (x₀ y₀ : ℂ) :
      symBlockGenDx B x₀ y₀ =
        (if 1 ≤ a then (a : ℂ) * x₀ ^ (a - 1) * y₀ ^ a * (x₀ + y₀) ^ c else 0) +
          (if 1 ≤ c then (c : ℂ) * x₀ ^ a * y₀ ^ a * (x₀ + y₀) ^ (c - 1) else 0) := by
    rw [hDx_eval x₀ y₀, hPx_eq y₀]
    have hd1 :
        Polynomial.derivative (Polynomial.X ^ a * Polynomial.C (y₀ ^ a) : ℂ[X]) =
          if 1 ≤ a then Polynomial.C ((a : ℂ) * y₀ ^ a) * Polynomial.X ^ (a - 1) else 0 := by
      cases a with
      | zero => simp
      | succ a' =>
          have h1 : 1 ≤ a' + 1 := Nat.succ_pos a'
          rw [ite_eq_left h1, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero,
            add_zero, Polynomial.derivative_X_pow]
          ext d
          simp [mul_comm, mul_left_comm, mul_assoc]
    have hd2 :
        Polynomial.derivative ((Polynomial.X + Polynomial.C y₀ : ℂ[X]) ^ c) =
          if 1 ≤ c then Polynomial.C (c : ℂ) * (Polynomial.X + Polynomial.C y₀) ^ (c - 1)
          else 0 := by
      cases c with
      | zero => simp
      | succ c' =>
          have h1 : 1 ≤ c' + 1 := Nat.succ_pos c'
          rw [ite_eq_left h1, Polynomial.derivative_pow, Polynomial.derivative_add,
            Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one,
            Nat.add_sub_cancel]
    rw [Polynomial.derivative_mul, hd1, hd2]
    by_cases ha : 1 ≤ a <;> by_cases hc : 1 ≤ c <;>
      (simp only [ha, hc, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_zero]
       try ring)
  have hSymmB (i j : Fin (k + 1)) : B i j = B j i :=
    hermiteSymBlock_symm_on_canonical L R hkg hB u hu
      (canMonomial_mem_canonicalCycleSpace L R k a b) i j
  have hDy_eq_Dx (x₀ y₀ : ℂ) : symBlockGenDy B x₀ y₀ = symBlockGenDx B y₀ x₀ := by
    unfold symBlockGenDy symBlockGenDx
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hSymmB i j]
    ring
  have hDy_formula (x₀ y₀ : ℂ) :
      symBlockGenDy B x₀ y₀ =
        (if 1 ≤ a then (a : ℂ) * x₀ ^ a * y₀ ^ (a - 1) * (x₀ + y₀) ^ c else 0) +
          (if 1 ≤ c then (c : ℂ) * x₀ ^ a * y₀ ^ a * (x₀ + y₀) ^ (c - 1) else 0) := by
    rw [hDy_eq_Dx x₀ y₀, hDx_formula y₀ x₀, add_comm y₀ x₀]
    congr 1 <;> (split_ifs <;> ring)
  let Qy (x₀ : ℂ) : ℂ[X] :=
    Polynomial.C ((Nat.factorial k : ℝ)⁻¹ : ℂ) *
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        Polynomial.C ((B i j : ℂ) * ((i.1 : ℂ) * x₀ ^ (i.1 - 1))) * Polynomial.X ^ j.1
  have hQy_eq (x₀ : ℂ) :
      Qy x₀ =
        (if 1 ≤ a then
          Polynomial.C ((a : ℂ) * x₀ ^ (a - 1)) * Polynomial.X ^ a *
            (Polynomial.C x₀ + Polynomial.X) ^ c
         else 0) +
        (if 1 ≤ c then
          Polynomial.C ((c : ℂ) * x₀ ^ a) * Polynomial.X ^ a *
            (Polynomial.C x₀ + Polynomial.X) ^ (c - 1)
         else 0) := by
    apply Polynomial.funext
    intro y₀
    have hLHS : (Qy x₀).eval y₀ = symBlockGenDx B x₀ y₀ := by
      dsimp [Qy, symBlockGenDx]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_pow, Polynomial.eval_X]
    rw [hLHS, hDx_formula x₀ y₀]
    by_cases ha : 1 ≤ a <;> by_cases hc : 1 ≤ c <;>
      simp only [ha, hc, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
  have hDxy_eval : symBlockGenDxy B x y = (Polynomial.derivative (Qy x)).eval y := by
    dsimp [Qy, symBlockGenDxy]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← deriv_monomial_pow]
  refine ⟨hDx_formula x y, hDy_formula x y, ?_⟩
  rw [hDxy_eval, hQy_eq x, Polynomial.derivative_add, Polynomial.eval_add]
  have hd_pow (n : ℕ) :
      Polynomial.derivative ((Polynomial.C x + Polynomial.X : ℂ[X]) ^ n) =
        if 1 ≤ n then Polynomial.C (n : ℂ) * (Polynomial.C x + Polynomial.X) ^ (n - 1) else 0 := by
    cases n with
    | zero => simp
    | succ n' =>
        have h1 : 1 ≤ n' + 1 := Nat.succ_pos n'
        rw [ite_eq_left h1, Polynomial.derivative_pow, Polynomial.derivative_add,
          Polynomial.derivative_C, Polynomial.derivative_X, zero_add, mul_one,
          Nat.add_sub_cancel, Polynomial.C_eq_natCast]
  have hd_X (n : ℕ) :
      Polynomial.derivative (Polynomial.X ^ n : ℂ[X]) =
        if 1 ≤ n then Polynomial.C (n : ℂ) * Polynomial.X ^ (n - 1) else 0 := by
    cases n with
    | zero => simp
    | succ n' =>
        have h1 : 1 ≤ n' + 1 := Nat.succ_pos n'
        rw [ite_eq_left h1, Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.C_eq_natCast]
  have hderiv_term (α_c : ℂ) (p q : ℕ) :
      (Polynomial.derivative
        (Polynomial.C α_c * Polynomial.X ^ p * (Polynomial.C x + Polynomial.X) ^ q)).eval y =
      (if 1 ≤ p then α_c * (p : ℂ) * y ^ (p - 1) * (x + y) ^ q else 0) +
        (if 1 ≤ q then α_c * y ^ p * (q : ℂ) * (x + y) ^ (q - 1) else 0) := by
    rw [mul_assoc, Polynomial.derivative_C_mul, Polynomial.derivative_mul, hd_X p, hd_pow q]
    by_cases hp : 1 ≤ p <;> by_cases hq : 1 ≤ q <;>
      (simp only [hp, hq, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_zero]
       try ring)
  cases a with
  | zero =>
      cases c with
      | zero =>
          simp only [show ¬(1 ≤ 0) by decide, show ¬(2 ≤ 0) by decide, ↓reduceIte,
            Polynomial.derivative_zero, Polynomial.eval_zero, add_zero]
      | succ c1 =>
          cases c1 with
          | zero =>
              have hc1 : 1 ≤ 1 := le_refl 1
              simp only [show ¬(1 ≤ 0) by decide, hc1, show ¬(2 ≤ 1) by decide, ↓reduceIte,
                Polynomial.derivative_zero, Polynomial.eval_zero, zero_add, add_zero,
                Nat.sub_self, hderiv_term]
          | succ c2 =>
              have hc1 : 1 ≤ c2 + 2 := by omega
              have hc2 : 2 ≤ c2 + 2 := by omega
              have hc1' : 1 ≤ c2 + 1 := by omega
              simp only [show ¬(1 ≤ 0) by decide, hc1, hc2, ↓reduceIte,
                Polynomial.derivative_zero, Polynomial.eval_zero, zero_add,
                show c2 + 2 - 1 = c2 + 1 from rfl, show c2 + 2 - 2 = c2 from rfl, hderiv_term]
              simp only [hc1', ↓reduceIte, Nat.add_sub_cancel, pow_zero, mul_one]
  | succ a' =>
      have ha1 : 1 ≤ a' + 1 := Nat.succ_pos a'
      cases c with
      | zero =>
          simp only [ha1, show ¬(1 ≤ 0) by decide, show ¬(2 ≤ 0) by decide, ↓reduceIte,
            Polynomial.derivative_zero, Polynomial.eval_zero, add_zero, Nat.add_sub_cancel,
            hderiv_term]
          ring
      | succ c1 =>
          have hc1 : 1 ≤ c1 + 1 := Nat.succ_pos c1
          cases c1 with
          | zero =>
              simp only [ha1, hc1, show ¬(2 ≤ 1) by decide, ↓reduceIte,
                Nat.add_sub_cancel, hderiv_term]
              simp only [show ¬(1 ≤ 0) by decide, ↓reduceIte,
                add_zero, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
              ring
          | succ c2 =>
              have hc1' : 1 ≤ c2 + 2 := by omega
              have hc2 : 2 ≤ c2 + 2 := by omega
              have hc1'' : 1 ≤ c2 + 1 := by omega
              simp only [ha1, hc1', hc2, ↓reduceIte, show c2 + 2 - 1 = c2 + 1 from rfl,
                show c2 + 2 - 2 = c2 from rfl, Nat.add_sub_cancel, hderiv_term]
              simp only [hc1'', ↓reduceIte, Nat.cast_add, Nat.cast_one, pow_succ]
              ring

/-- **Bezoutian Differential Identity on `CanonicalCycleSpace L R 2 (m + 2)` (`m + 2 ≤ g`)**:
For every `α ∈ N^{m + 2}_can(A × A)` and all `x, y ∈ ℂ`,
`(x - y)² * b1BlockGenVal (B₁ α) x y =
  -(m + 2) * (x - y) * (∂_x F_α(x, y) - ∂_y F_α(x, y)) - (x - y)² * ∂_x ∂_y F_α(x, y)`. -/
theorem bezoutian_gen_identity_on_canonical
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hkg : m + 2 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (m + 2))}
    (hα : α ∈ CanonicalCycleSpace L R 2 (m + 2)) (x y : ℂ) :
    let B₀ := hermiteSymBlock L hkg u α
    let B₁ := hermiteB1Block L hkg u α
    (x - y) ^ 2 * b1BlockGenVal B₁ x y =
      -(((m + 2 : ℕ) : ℂ) * (x - y) * (symBlockGenDx B₀ x y - symBlockGenDy B₀ x y)) -
        (x - y) ^ 2 * symBlockGenDxy B₀ x y := by
  have hmon :
      ∀ {a b : ℕ} (hab : a + b ≤ m + 2),
        let B₀ := hermiteSymBlock L hkg u (canMonomial L R (m + 2) a b)
        let B₁ := hermiteB1Block L hkg u (canMonomial L R (m + 2) a b)
        (x - y) ^ 2 * b1BlockGenVal B₁ x y =
          -(((m + 2 : ℕ) : ℂ) * (x - y) * (symBlockGenDx B₀ x y - symBlockGenDy B₀ x y)) -
            (x - y) ^ 2 * symBlockGenDxy B₀ x y := by
    intro a b hab B₀ B₁
    let hmg : m ≤ g := by omega
    let c := m + 2 - (a + b)
    have hQ :
        b1BlockGenVal B₁ x y =
          (if 1 ≤ a ∧ 1 ≤ b then
            (a : ℂ) * (b : ℂ) * x ^ (a - 1) * y ^ (a - 1) * (x + y) ^ c
           else 0) -
          (if 2 ≤ c then
            (c : ℂ) * ((c - 1 : ℕ) : ℂ) * x ^ a * y ^ a * (x + y) ^ (c - 2)
           else 0) := by
      unfold b1BlockGenVal
      have hentry (i j : Fin (m + 1)) :
          (B₁ i j : ℂ) =
            (if 1 ≤ a ∧ 1 ≤ b then
              (a : ℂ) * (b : ℂ) *
                (hermiteSymBlock L hmg u (canMonomial L R m (a - 1) (b - 1)) i j : ℂ)
             else 0) -
            (if 2 ≤ c then
              (c : ℂ) * ((c - 1 : ℕ) : ℂ) *
                (hermiteSymBlock L hmg u (canMonomial L R m a b) i j : ℂ)
             else 0) := by
        dsimp [B₁]
        rw [hermiteB1Block_canMonomial L R hkg hB u hu hab i j]
        push_cast
        by_cases h1 : 1 ≤ a ∧ 1 ≤ b <;> by_cases h2 : 2 ≤ c <;> simp [c, h1, h2]
      simp_rw [hentry, sub_mul, Finset.sum_sub_distrib, mul_sub]
      congr 1
      · by_cases hab1 : 1 ≤ a ∧ 1 ≤ b
        · simp only [hab1, and_self, ↓reduceIte]
          have hab_sub : (a - 1) + (b - 1) ≤ m := by omega
          have hc_eq : m - ((a - 1) + (b - 1)) = c := by omega
          have hpull :
              ((Nat.factorial m : ℝ)⁻¹ : ℂ) *
                (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  (a : ℂ) * (b : ℂ) *
                    (hermiteSymBlock L hmg u (canMonomial L R m (a - 1) (b - 1)) i j : ℂ) *
                    x ^ i.1 * y ^ j.1) =
              (a : ℂ) * (b : ℂ) *
                symBlockGenVal (hermiteSymBlock L hmg u (canMonomial L R m (a - 1) (b - 1))) x y := by
            unfold symBlockGenVal
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hpull, symBlockGenVal_canMonomial L R hmg hB u hu hab_sub x y, hc_eq]
          ring
        · have hif0 (z : ℂ) : (if 1 ≤ a ∧ 1 ≤ b then z else 0) = 0 := ite_eq_right hab1
          simp only [hif0, zero_mul, Finset.sum_const_zero, mul_zero]
      · by_cases hc2 : 2 ≤ c
        · simp only [hc2, ↓reduceIte]
          have hab_m : a + b ≤ m := by omega
          have hc_sub : m - (a + b) = c - 2 := by omega
          have hpull :
              ((Nat.factorial m : ℝ)⁻¹ : ℂ) *
                (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  (c : ℂ) * ((c - 1 : ℕ) : ℂ) *
                    (hermiteSymBlock L hmg u (canMonomial L R m a b) i j : ℂ) *
                    x ^ i.1 * y ^ j.1) =
              (c : ℂ) * ((c - 1 : ℕ) : ℂ) *
                symBlockGenVal (hermiteSymBlock L hmg u (canMonomial L R m a b)) x y := by
            unfold symBlockGenVal
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hpull, symBlockGenVal_canMonomial L R hmg hB u hu hab_m x y, hc_sub]
          ring
        · have hif0 (z : ℂ) : (if 2 ≤ c then z else 0) = 0 := ite_eq_right hc2
          simp only [hif0, zero_mul, Finset.sum_const_zero, mul_zero]
    obtain ⟨hDx, hDy, hDxy⟩ := symBlockGen_partials_canMonomial L R hkg hB u hu hab x y
    dsimp only [B₀] at hDx hDy hDxy ⊢
    have hc_eq_sub : m + 2 - (a + b) = c := rfl
    rw [hc_eq_sub] at hDx hDy hDxy
    rw [hQ, hDx, hDy, hDxy]
    have hsum_abc : a + b + c = m + 2 := by omega
    have hsum_cast : (a : ℂ) + (b : ℂ) + (c : ℂ) = ((m + 2 : ℕ) : ℂ) := by
      exact_mod_cast hsum_abc
    rw [← hsum_cast]
    have ha_cases :
        ∀ (c₀ : ℕ),
          (x - y) ^ 2 *
            ((if 1 ≤ a ∧ 1 ≤ b then
                (a : ℂ) * (b : ℂ) * x ^ (a - 1) * y ^ (a - 1) * (x + y) ^ c₀
              else 0) -
             (if 2 ≤ c₀ then
                (c₀ : ℂ) * ((c₀ - 1 : ℕ) : ℂ) * x ^ a * y ^ a * (x + y) ^ (c₀ - 2)
              else 0)) =
          -(((a : ℂ) + (b : ℂ) + (c₀ : ℂ)) * (x - y) *
              (((if 1 ≤ a then (a : ℂ) * x ^ (a - 1) * y ^ a * (x + y) ^ c₀ else 0) +
                (if 1 ≤ c₀ then (c₀ : ℂ) * x ^ a * y ^ a * (x + y) ^ (c₀ - 1) else 0)) -
               ((if 1 ≤ a then (a : ℂ) * x ^ a * y ^ (a - 1) * (x + y) ^ c₀ else 0) +
                (if 1 ≤ c₀ then (c₀ : ℂ) * x ^ a * y ^ a * (x + y) ^ (c₀ - 1) else 0)))) -
          (x - y) ^ 2 *
            ((if 1 ≤ a then
                (a : ℂ) * ((a + c₀ : ℕ) : ℂ) * x ^ (a - 1) * y ^ (a - 1) * (x + y) ^ c₀
              else 0) +
             (if 2 ≤ c₀ then
                (c₀ : ℂ) * ((c₀ - 1 : ℕ) : ℂ) * x ^ a * y ^ a * (x + y) ^ (c₀ - 2)
              else 0)) := by
      intro c₀
      cases a with
      | zero =>
          cases c₀ with
          | zero =>
              simp only [show ¬(2 ≤ 0) by decide, show ¬(1 ≤ 0) by decide,
                false_and, ↓reduceIte]
              ring
          | succ c1 =>
              have hc1 : 1 ≤ c1 + 1 := Nat.succ_pos c1
              cases c1 with
              | zero =>
                  simp only [show ¬(2 ≤ 1) by decide, show ¬(1 ≤ 0) by decide,
                    false_and, hc1, ↓reduceIte]
                  ring
              | succ c2 =>
                  have hc2 : 2 ≤ c2 + 2 := by omega
                  simp only [show ¬(1 ≤ 0) by decide, false_and,
                    hc1, hc2, ↓reduceIte, show c2 + 2 - 1 = c2 + 1 from rfl,
                    show c2 + 2 - 2 = c2 from rfl, pow_zero, pow_succ, Nat.cast_add,
                    Nat.cast_one]
                  ring
      | succ a' =>
          have ha1 : 1 ≤ a' + 1 := Nat.succ_pos a'
          cases b with
          | zero =>
              cases c₀ with
              | zero =>
                  simp only [ha1, show ¬(1 ≤ 0) by decide, show ¬(2 ≤ 0) by decide,
                    and_false, ↓reduceIte, Nat.add_sub_cancel, pow_succ, Nat.cast_add,
                    Nat.cast_zero, Nat.cast_one]
                  ring
              | succ c1 =>
                  have hc1 : 1 ≤ c1 + 1 := Nat.succ_pos c1
                  cases c1 with
                  | zero =>
                      simp only [ha1, hc1, show ¬(1 ≤ 0) by decide, show ¬(2 ≤ 1) by decide,
                        and_false, ↓reduceIte, Nat.add_sub_cancel, pow_succ, Nat.cast_add,
                        Nat.cast_zero, Nat.cast_one]
                      ring
                  | succ c2 =>
                      have hc2 : 2 ≤ c2 + 2 := by omega
                      simp only [ha1, hc1, hc2, show ¬(1 ≤ 0) by decide, and_false, ↓reduceIte,
                        show c2 + 2 - 1 = c2 + 1 by omega, show c2 + 2 - 2 = c2 by omega,
                        Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
                      ring
          | succ b' =>
              have hab_ok : 1 ≤ a' + 1 ∧ 1 ≤ b' + 1 := ⟨ha1, Nat.succ_pos b'⟩
              cases c₀ with
              | zero =>
                  simp only [hab_ok, and_self, show ¬(1 ≤ 0) by decide,
                    show ¬(2 ≤ 0) by decide, ↓reduceIte, Nat.add_sub_cancel, pow_succ,
                    Nat.cast_add, Nat.cast_zero, Nat.cast_one]
                  ring
              | succ c1 =>
                  have hc1 : 1 ≤ c1 + 1 := Nat.succ_pos c1
                  cases c1 with
                  | zero =>
                      simp only [hab_ok, and_self, hc1, show ¬(2 ≤ 1) by decide,
                        ↓reduceIte, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
                      ring
                  | succ c2 =>
                      have hc2 : 2 ≤ c2 + 2 := by omega
                      simp only [hab_ok, and_self, hc1, hc2, ↓reduceIte,
                        show c2 + 2 - 1 = c2 + 1 by omega, show c2 + 2 - 2 = c2 by omega,
                        Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
                      ring
    exact ha_cases c
  obtain ⟨μ, rfl⟩ := canonicalCycle_eq_sum_canMonomial L R hB (m + 2) hα
  have hlin_Q :
      b1BlockGenVal (hermiteB1Block L hkg u
        (∑ p ∈ canMonIndexSet (m + 2), (μ p : ℂ) • canMonomial L R (m + 2) p.1.1 p.2.1)) x y =
      ∑ p ∈ canMonIndexSet (m + 2),
        (μ p : ℂ) * b1BlockGenVal
          (hermiteB1Block L hkg u (canMonomial L R (m + 2) p.1.1 p.2.1)) x y := by
    unfold b1BlockGenVal
    rw [hermiteB1Block_sum, Finset.mul_sum]
    simp_rw [Matrix.sum_apply, hermiteB1Block_real_smul, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    trans ∑ i : Fin (m + 1), ∑ p ∈ canMonIndexSet (m + 2), ∑ j : Fin (m + 1),
        ((Nat.factorial m : ℝ)⁻¹ : ℂ) *
          ((μ p : ℂ) * (hermiteB1Block L hkg u (canMonomial L R (m + 2) p.1.1 p.2.1) i j : ℂ) *
            x ^ i.1 * y ^ j.1)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
  have hlin_Dx :
      symBlockGenDx (hermiteSymBlock L hkg u
        (∑ p ∈ canMonIndexSet (m + 2), (μ p : ℂ) • canMonomial L R (m + 2) p.1.1 p.2.1)) x y =
      ∑ p ∈ canMonIndexSet (m + 2),
        (μ p : ℂ) * symBlockGenDx
          (hermiteSymBlock L hkg u (canMonomial L R (m + 2) p.1.1 p.2.1)) x y := by
    unfold symBlockGenDx
    rw [hermiteSymBlock_sum, Finset.mul_sum]
    simp_rw [Matrix.sum_apply, hermiteSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    trans ∑ i : Fin (m + 3), ∑ p ∈ canMonIndexSet (m + 2), ∑ j : Fin (m + 3),
        ((Nat.factorial (m + 2) : ℝ)⁻¹ : ℂ) *
          ((μ p : ℂ) * (hermiteSymBlock L hkg u (canMonomial L R (m + 2) p.1.1 p.2.1) i j : ℂ) *
            ((i.1 : ℂ) * x ^ (i.1 - 1)) * y ^ j.1)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
  have hlin_Dy :
      symBlockGenDy (hermiteSymBlock L hkg u
        (∑ p ∈ canMonIndexSet (m + 2), (μ p : ℂ) • canMonomial L R (m + 2) p.1.1 p.2.1)) x y =
      ∑ p ∈ canMonIndexSet (m + 2),
        (μ p : ℂ) * symBlockGenDy
          (hermiteSymBlock L hkg u (canMonomial L R (m + 2) p.1.1 p.2.1)) x y := by
    unfold symBlockGenDy
    rw [hermiteSymBlock_sum, Finset.mul_sum]
    simp_rw [Matrix.sum_apply, hermiteSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    trans ∑ i : Fin (m + 3), ∑ p ∈ canMonIndexSet (m + 2), ∑ j : Fin (m + 3),
        ((Nat.factorial (m + 2) : ℝ)⁻¹ : ℂ) *
          ((μ p : ℂ) * (hermiteSymBlock L hkg u (canMonomial L R (m + 2) p.1.1 p.2.1) i j : ℂ) *
            x ^ i.1 * ((j.1 : ℂ) * y ^ (j.1 - 1)))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
  have hlin_Dxy :
      symBlockGenDxy (hermiteSymBlock L hkg u
        (∑ p ∈ canMonIndexSet (m + 2), (μ p : ℂ) • canMonomial L R (m + 2) p.1.1 p.2.1)) x y =
      ∑ p ∈ canMonIndexSet (m + 2),
        (μ p : ℂ) * symBlockGenDxy
          (hermiteSymBlock L hkg u (canMonomial L R (m + 2) p.1.1 p.2.1)) x y := by
    unfold symBlockGenDxy
    rw [hermiteSymBlock_sum, Finset.mul_sum]
    simp_rw [Matrix.sum_apply, hermiteSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    trans ∑ i : Fin (m + 3), ∑ p ∈ canMonIndexSet (m + 2), ∑ j : Fin (m + 3),
        ((Nat.factorial (m + 2) : ℝ)⁻¹ : ℂ) *
          ((μ p : ℂ) * (hermiteSymBlock L hkg u (canMonomial L R (m + 2) p.1.1 p.2.1) i j : ℂ) *
            ((i.1 : ℂ) * x ^ (i.1 - 1)) * ((j.1 : ℂ) * y ^ (j.1 - 1)))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
  dsimp only
  rw [hlin_Q, hlin_Dx, hlin_Dy, hlin_Dxy, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hab : p.1.1 + p.2.1 ≤ m + 2 := (Finset.mem_filter.mp hp).2
  have hm_id := hmon hab
  dsimp only at hm_id
  linear_combination (μ p : ℂ) * hm_id

end BezoutianBlockAndIdentity

/-! ### 3. Real-rootedness from Bezoutian semipositivity and Half 1 equivalence -/

section RealRootedAndHalf1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

private theorem b1BlockGenVal_conj_nonneg {m : ℕ}
    {B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hPSD : ∀ x : Fin (m + 1) → ℝ, 0 ≤ ∑ i, ∑ j, x i * B₁ i j * x j)
    (z : ℂ) :
    0 ≤ (b1BlockGenVal B₁ (starRingEnd ℂ z) z).re := by
  unfold b1BlockGenVal
  rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  let a : Fin (m + 1) → ℝ := fun i => (z ^ i.1).re
  let b : Fin (m + 1) → ℝ := fun i => (z ^ i.1).im
  have hrew :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (B₁ i j : ℂ) * (starRingEnd ℂ z) ^ i.1 * z ^ j.1).re =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a i * B₁ i j * a j) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), b i * B₁ i j * b j) := by
    simp only [← map_pow, Complex.re_sum]
    have hterm (i j : Fin (m + 1)) :
        ((B₁ i j : ℂ) * starRingEnd ℂ (z ^ i.1) * z ^ j.1).re =
          a i * B₁ i j * a j + b i * B₁ i j * b j := by
      dsimp only [a, b]
      generalize z ^ i.1 = w1, z ^ j.1 = w2
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  rw [hrew]
  exact add_nonneg (hPSD a) (hPSD b)

private def realVecPoly {k : ℕ} (w : Fin (k + 1) → ℝ) : ℂ[X] :=
  ∑ i : Fin (k + 1), Polynomial.C (w i : ℂ) * Polynomial.X ^ i.1

private theorem realVecPoly_eval_conj {k : ℕ} (w : Fin (k + 1) → ℝ) (z : ℂ) :
    (realVecPoly w).eval (starRingEnd ℂ z) = starRingEnd ℂ ((realVecPoly w).eval z) := by
  unfold realVecPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow, Complex.conj_ofReal]

private theorem realVecPoly_deriv_eval_conj {k : ℕ} (w : Fin (k + 1) → ℝ) (z : ℂ) :
    (Polynomial.derivative (realVecPoly w)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((Polynomial.derivative (realVecPoly w)).eval z) := by
  unfold realVecPoly
  simp only [map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, ← deriv_monomial_pow, map_mul, map_pow,
    map_natCast, Complex.conj_ofReal]

private theorem realVecPoly_ne_zero {k : ℕ} {w : Fin (k + 1) → ℝ} (hw : w ≠ 0) :
    realVecPoly w ≠ 0 := by
  intro h0
  apply hw
  ext i
  have hc := congrArg (fun P : ℂ[X] => (P.coeff i.1).re) h0
  unfold realVecPoly at hc
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, Complex.zero_re] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hne
    have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
    simp [hval]
  · simp

private theorem realVecPoly_roots_real_of_bezoutian
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g m : ℕ} (hkg : m + 2 ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * (m + 2))}
    (hsemi : α ∈ SemiCanonicalCone L R 2 (m + 2))
    {lam : ℝ} (hlam : 0 < lam) {w : Fin (m + 3) → ℝ} (hw : w ≠ 0)
    (hB0 : ∀ i j : Fin (m + 3), hermiteSymBlock L hkg u α i j = lam * w i * w j)
    {ξ : ℂ} (hroot : (realVecPoly w).eval ξ = 0) :
    ξ.im = 0 := by
  by_contra him_ne
  let P : ℂ[X] := realVecPoly w
  have hP_ne : P ≠ 0 := realVecPoly_ne_zero hw
  let mult : ℕ := P.rootMultiplicity ξ
  have hmult_pos : 1 ≤ mult :=
    (Polynomial.rootMultiplicity_pos hP_ne).mpr (Polynomial.IsRoot.def.mpr hroot)
  have hdvd : (Polynomial.X - Polynomial.C ξ) ^ mult ∣ P :=
    Polynomial.pow_rootMultiplicity_dvd P ξ
  obtain ⟨Rpoly, hP_fac⟩ := hdvd
  have hR_ne : Rpoly.eval ξ ≠ 0 := by
    intro hR0
    have hdvd1 : Polynomial.X - Polynomial.C ξ ∣ Rpoly :=
      Polynomial.dvd_iff_isRoot.mpr hR0
    obtain ⟨S, hR_fac⟩ := hdvd1
    have hdvd_succ : (Polynomial.X - Polynomial.C ξ) ^ (mult + 1) ∣ P := by
      refine ⟨S, ?_⟩
      rw [hP_fac, hR_fac, pow_succ]
      ring
    have hle : mult + 1 ≤ P.rootMultiplicity ξ :=
      (Polynomial.le_rootMultiplicity_iff hP_ne).mpr hdvd_succ
    dsimp [mult] at hle
    omega
  let B₀ := hermiteSymBlock L hkg u α
  let B₁ := hermiteB1Block L hkg u α
  let cLam : ℝ := lam * ((Nat.factorial (m + 2) : ℝ)⁻¹)
  have hcLam_pos : 0 < cLam :=
    mul_pos hlam (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (m + 2))))
  have hDx_P (x y : ℂ) :
      symBlockGenDx B₀ x y = (cLam : ℂ) * (Polynomial.derivative P).eval x * P.eval y := by
    unfold symBlockGenDx
    dsimp [B₀, cLam, P, realVecPoly]
    simp only [hB0, map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← deriv_monomial_pow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hDy_P (x y : ℂ) :
      symBlockGenDy B₀ x y = (cLam : ℂ) * P.eval x * (Polynomial.derivative P).eval y := by
    unfold symBlockGenDy
    dsimp [B₀, cLam, P, realVecPoly]
    simp only [hB0, map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← deriv_monomial_pow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hDxy_P (x y : ℂ) :
      symBlockGenDxy B₀ x y =
        (cLam : ℂ) * (Polynomial.derivative P).eval x * (Polynomial.derivative P).eval y := by
    unfold symBlockGenDxy
    dsimp [B₀, cLam, P, realVecPoly]
    simp only [hB0, map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, ← deriv_monomial_pow, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  let gFun (t : ℝ) : ℂ := Rpoly.eval (ξ + (t : ℂ))
  let hFun (t : ℝ) : ℂ := (Polynomial.derivative Rpoly).eval (ξ + (t : ℂ))
  let Φ (t : ℝ) : ℝ :=
    (-(((m + 2 : ℕ) : ℂ) * (starRingEnd ℂ ξ - ξ) * (t : ℂ) ^ 2 *
        (starRingEnd ℂ (hFun t) * gFun t - starRingEnd ℂ (gFun t) * hFun t)) +
      ((4 * ξ.im ^ 2 : ℝ) : ℂ) *
        starRingEnd ℂ ((mult : ℂ) * gFun t + (t : ℂ) * hFun t) *
        ((mult : ℂ) * gFun t + (t : ℂ) * hFun t)).re
  have hP_vt (t : ℝ) : P.eval (ξ + (t : ℂ)) = (t : ℂ) ^ mult * gFun t := by
    conv_lhs => rw [hP_fac]
    simp [gFun]
  have hdP_vt (t : ℝ) :
      (Polynomial.derivative P).eval (ξ + (t : ℂ)) =
        (t : ℂ) ^ (mult - 1) * ((mult : ℂ) * gFun t + (t : ℂ) * hFun t) := by
    have hd_fac :
        Polynomial.derivative P =
          Polynomial.C (mult : ℂ) * (Polynomial.X - Polynomial.C ξ) ^ (mult - 1) * Rpoly +
            (Polynomial.X - Polynomial.C ξ) ^ mult * Polynomial.derivative Rpoly := by
      conv_lhs => rw [hP_fac]
      rw [Polynomial.derivative_mul]
      congr 1
      congr 1
      obtain ⟨d, hd⟩ : ∃ d : ℕ, mult = d + 1 := ⟨mult - 1, by omega⟩
      rw [hd, Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
    rw [hd_fac]
    have hpow : (t : ℂ) ^ mult = (t : ℂ) ^ (mult - 1) * (t : ℂ) := by
      conv_lhs => rw [show mult = (mult - 1) + 1 by omega]
      rw [pow_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, add_sub_cancel_left]
    rw [hpow]
    dsimp [gFun, hFun]
    ring
  have hΦ_le_zero (t : ℝ) (ht : t ≠ 0) : Φ t ≤ 0 := by
    let vt : ℂ := ξ + (t : ℂ)
    let ut : ℂ := starRingEnd ℂ vt
    have hdiff : ut - vt = starRingEnd ℂ ξ - ξ := by
      dsimp [ut, vt]
      rw [map_add, Complex.conj_ofReal]
      ring
    have hdiff_sq : (ut - vt) ^ 2 = ((-4 * ξ.im ^ 2 : ℝ) : ℂ) := by
      rw [hdiff]
      apply Complex.ext
      · simp [pow_two, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
        ring
      · simp [pow_two, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    have hbez := bezoutian_gen_identity_on_canonical L R hkg hB u hu hsemi.2 ut vt
    dsimp only [B₀, B₁] at hbez ⊢
    have hLHS_le : ((ut - vt) ^ 2 * b1BlockGenVal B₁ ut vt).re ≤ 0 := by
      rw [hdiff_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hQ_nonneg : 0 ≤ (b1BlockGenVal B₁ ut vt).re :=
        b1BlockGenVal_conj_nonneg (hermiteB1Block_psd_of_semiPositive L hkg u hsemi.1) vt
      have hneg4 : -4 * ξ.im ^ 2 ≤ 0 := by nlinarith [sq_nonneg ξ.im]
      exact mul_nonpos_of_nonpos_of_nonneg hneg4 hQ_nonneg
    have hPu : P.eval ut = (t : ℂ) ^ mult * starRingEnd ℂ (gFun t) := by
      dsimp [ut, P]
      rw [realVecPoly_eval_conj, hP_vt t, map_mul, map_pow, Complex.conj_ofReal]
    have hdPu :
        (Polynomial.derivative P).eval ut =
          (t : ℂ) ^ (mult - 1) *
            ((mult : ℂ) * starRingEnd ℂ (gFun t) + (t : ℂ) * starRingEnd ℂ (hFun t)) := by
      dsimp [ut, P]
      rw [realVecPoly_deriv_eval_conj, hdP_vt t, map_mul, map_pow, map_add, map_mul, map_mul,
        map_natCast, Complex.conj_ofReal]
    have hRHS_eq :
        -(((m + 2 : ℕ) : ℂ) * (ut - vt) * (symBlockGenDx B₀ ut vt - symBlockGenDy B₀ ut vt)) -
            (ut - vt) ^ 2 * symBlockGenDxy B₀ ut vt =
          ((cLam * t ^ (2 * mult - 2) : ℝ) : ℂ) *
            (-(((m + 2 : ℕ) : ℂ) * (starRingEnd ℂ ξ - ξ) * (t : ℂ) ^ 2 *
                (starRingEnd ℂ (hFun t) * gFun t - starRingEnd ℂ (gFun t) * hFun t)) +
              ((4 * ξ.im ^ 2 : ℝ) : ℂ) *
                starRingEnd ℂ ((mult : ℂ) * gFun t + (t : ℂ) * hFun t) *
                ((mult : ℂ) * gFun t + (t : ℂ) * hFun t)) := by
      rw [hDx_P, hDy_P, hDxy_P, hPu, hdPu, hP_vt t, hdP_vt t, hdiff_sq, hdiff]
      have hpm : (t : ℂ) ^ mult = (t : ℂ) ^ (mult - 1) * (t : ℂ) := by
        conv_lhs => rw [show mult = (mult - 1) + 1 by omega]
        rw [pow_succ]
      have hp2 : ((t ^ (2 * mult - 2) : ℝ) : ℂ) =
          (t : ℂ) ^ (mult - 1) * (t : ℂ) ^ (mult - 1) := by
        rw [Complex.ofReal_pow, ← pow_add]
        congr 1; omega
      rw [Complex.ofReal_mul cLam, hpm, hp2]
      push_cast
      simp only [map_add, map_mul, map_natCast, Complex.conj_ofReal]
      ring
    rw [hbez, hRHS_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hLHS_le
    have ht_even_pos : 0 < t ^ (2 * mult - 2) := by
      have heven : 2 * mult - 2 = 2 * (mult - 1) := by omega
      rw [heven, pow_mul]
      exact pow_pos (sq_pos_of_ne_zero ht) (mult - 1)
    have hscale_pos : 0 < cLam * t ^ (2 * mult - 2) := mul_pos hcLam_pos ht_even_pos
    exact nonpos_of_mul_nonpos_right hLHS_le hscale_pos
  have hΦ_cont : Continuous Φ := by
    have hg_cont : Continuous gFun :=
      Rpoly.continuous.comp (continuous_const.add Complex.continuous_ofReal)
    have hh_cont : Continuous hFun :=
      (Polynomial.derivative Rpoly).continuous.comp
        (continuous_const.add Complex.continuous_ofReal)
    dsimp [Φ]
    fun_prop
  have hΦ0_le : Φ 0 ≤ 0 := by
    have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hΦ_seq : Filter.Tendsto (fun n : ℕ => Φ (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (Φ 0)) :=
      (hΦ_cont.tendsto 0).comp hseq
    refine le_of_tendsto' hΦ_seq fun n => ?_
    apply hΦ_le_zero
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact one_div_ne_zero hpos.ne'
  have hΦ0_pos : 0 < Φ 0 := by
    have hg0 : gFun 0 = Rpoly.eval ξ := by simp [gFun]
    have hΦ0_eq :
        Φ 0 = 4 * ξ.im ^ 2 * (mult : ℝ) ^ 2 *
          ((Rpoly.eval ξ).re ^ 2 + (Rpoly.eval ξ).im ^ 2) := by
      dsimp [Φ]
      rw [hg0]
      have hcast_m : (mult : ℂ) = ((mult : ℝ) : ℂ) := by norm_cast
      rw [hcast_m]
      generalize Rpoly.eval ξ = z0
      simp only [zero_pow (by positivity : 2 ≠ 0), mul_zero, zero_mul,
        add_zero, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.zero_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hΦ0_eq]
    have him_sq : 0 < ξ.im ^ 2 := sq_pos_of_ne_zero him_ne
    have hmult_sq : 0 < (mult : ℝ) ^ 2 := by
      have hm_pos : (0 : ℝ) < (mult : ℝ) := by exact_mod_cast hmult_pos
      positivity
    have hR_norm_pos : 0 < (Rpoly.eval ξ).re ^ 2 + (Rpoly.eval ξ).im ^ 2 := by
      by_contra hle
      push Not at hle
      have hre0 : (Rpoly.eval ξ).re = 0 := by
        nlinarith [sq_nonneg (Rpoly.eval ξ).re, sq_nonneg (Rpoly.eval ξ).im]
      have him0 : (Rpoly.eval ξ).im = 0 := by
        nlinarith [sq_nonneg (Rpoly.eval ξ).re, sq_nonneg (Rpoly.eval ξ).im]
      exact hR_ne (Complex.ext hre0 him0)
    positivity
  linarith

private theorem exists_polySymCoeff_of_all_roots_real :
    ∀ {k : ℕ} (_hk : 1 ≤ k) {w : Fin (k + 1) → ℝ} (_hw : w ≠ 0),
      (∀ ξ : ℂ, (realVecPoly w).eval ξ = 0 → ξ.im = 0) →
      ∃ v : Fin k → Fin 2 → ℝ, ∀ i : Fin (k + 1), w i = polySymCoeff k v i := by
  have hpoly_prod :
      ∀ (k : ℕ) (v : Fin k → Fin 2 → ℝ),
        (∑ i : Fin (k + 1), Polynomial.C (polySymCoeff k v i) * (Polynomial.X : ℝ[X]) ^ i.1) =
          ∏ m : Fin k, (Polynomial.C (v m 0) * Polynomial.X + Polynomial.C (v m 1)) := by
    intro k
    induction k with
    | zero =>
        intro v
        have h0 : polySymCoeff 0 v 0 = 1 := by
          unfold polySymCoeff
          rw [Finset.sum_eq_single ∅]
          · simp
          · intro S _ hne; exact False.elim (hne (Finset.eq_empty_of_isEmpty S))
          · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, rfl⟩))
        simp [h0]
    | succ k ih =>
        intro v
        rw [Fin.prod_univ_succ]
        change _ = (Polynomial.C (v 0 0) * Polynomial.X + Polynomial.C (v 0 1)) *
          ∏ m : Fin k, (Polynomial.C ((v ∘ Fin.succ) m 0) * Polynomial.X +
            Polynomial.C ((v ∘ Fin.succ) m 1))
        rw [← ih (v ∘ Fin.succ)]
        apply Polynomial.ext
        intro n
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hnk : n ≤ k + 1
        · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hnk⟩]
          · simp only [↓reduceIte, mul_one]
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
            have hX_mul (Q : ℝ[X]) :
                (Polynomial.X * Q).coeff n = if 1 ≤ n then Q.coeff (n - 1) else 0 := by
              cases n with
              | zero => simp
              | succ n' =>
                  rw [mul_comm, Polynomial.coeff_mul_X, Nat.add_sub_cancel]
                  simp
            rw [mul_assoc (Polynomial.C (v 0 0)), Polynomial.coeff_C_mul, hX_mul]
            conv_lhs => unfold polySymCoeff
            rw [← Finset.sum_filter_add_sum_filter_not
              (Finset.univ.filter (fun S : Finset (Fin (k + 1)) => S.card = n))
              (fun S => (0 : Fin (k + 1)) ∈ S)]
            congr 1
            · by_cases hn1 : 1 ≤ n
              · rw [ite_eq_left hn1]
                simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow]
                rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin (k + 1))]
                · simp only [↓reduceIte, mul_one]
                  unfold polySymCoeff
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij
                    (fun S _ => Finset.univ.filter (fun r : Fin k => r.succ ∈ S)) ?_ ?_ ?_ ?_
                  · intro S hS
                    obtain ⟨hc, h0⟩ := Finset.mem_filter.mp hS
                    have hSc : S.card = n := (Finset.mem_filter.mp hc).2
                    have hEqS : S = insert 0
                        ((Finset.univ.filter (fun r : Fin k => r.succ ∈ S)).map (Fin.succEmb k)) := by
                      ext m; cases m using Fin.cases with
                      | zero => simp [h0]
                      | succ r => simp
                    have hnot0 : (0 : Fin (k + 1)) ∉
                        (Finset.univ.filter (fun r : Fin k => r.succ ∈ S)).map (Fin.succEmb k) := by
                      simp
                    have hcard := congrArg Finset.card hEqS
                    rw [hSc, Finset.card_insert_of_notMem hnot0, Finset.card_map] at hcard
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                  · intro S₁ h₁ S₂ h₂ hEq
                    have h0₁ := (Finset.mem_filter.mp h₁).2
                    have h0₂ := (Finset.mem_filter.mp h₂).2
                    ext m; cases m using Fin.cases with
                    | zero => simp [h0₁, h0₂]
                    | succ r => simpa using Finset.ext_iff.mp hEq r
                  · intro S' hS'
                    have hS'c : S'.card = n - 1 := (Finset.mem_filter.mp hS').2
                    let S : Finset (Fin (k + 1)) := insert 0 (S'.map (Fin.succEmb k))
                    have hnot0 : (0 : Fin (k + 1)) ∉ S'.map (Fin.succEmb k) := by simp
                    refine ⟨S, ?_, by ext r; simp [S]⟩
                    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩,
                      Finset.mem_insert_self 0 _⟩
                    rw [Finset.card_insert_of_notMem hnot0, Finset.card_map, hS'c]; omega
                  · intro S hS
                    have h0 := (Finset.mem_filter.mp hS).2
                    rw [Fin.prod_univ_succ, ite_eq_left h0]
                    congr 1; exact Finset.prod_congr rfl fun r _ => by simp
                · intro j _ hne
                  have hv : n - 1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
                  simp [hv]
                · simp
              · rw [ite_eq_right hn1, mul_zero]
                refine Finset.sum_eq_zero fun S hS => ?_
                obtain ⟨hc, h0⟩ := Finset.mem_filter.mp hS
                have hSc : S.card = n := (Finset.mem_filter.mp hc).2
                have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0⟩
                omega
            · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow]
              by_cases hnk0 : n ≤ k
              · rw [Finset.sum_eq_single (⟨n, Nat.lt_succ_of_le hnk0⟩ : Fin (k + 1))]
                · simp only [↓reduceIte, mul_one]
                  unfold polySymCoeff
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij
                    (fun S _ => Finset.univ.filter (fun r : Fin k => r.succ ∈ S)) ?_ ?_ ?_ ?_
                  · intro S hS
                    obtain ⟨hc, hn0⟩ := Finset.mem_filter.mp hS
                    have hSc : S.card = n := (Finset.mem_filter.mp hc).2
                    have hEqS : S =
                        (Finset.univ.filter (fun r : Fin k => r.succ ∈ S)).map (Fin.succEmb k) := by
                      ext m; cases m using Fin.cases with
                      | zero => simp [hn0]
                      | succ r => simp
                    have hcard := congrArg Finset.card hEqS
                    rw [hSc, Finset.card_map] at hcard
                    simp [hcard.symm]
                  · intro S₁ h₁ S₂ h₂ hEq
                    have hn0₁ := (Finset.mem_filter.mp h₁).2
                    have hn0₂ := (Finset.mem_filter.mp h₂).2
                    ext m; cases m using Fin.cases with
                    | zero => simp [hn0₁, hn0₂]
                    | succ r => simpa using Finset.ext_iff.mp hEq r
                  · intro S' hS'
                    have hS'c : S'.card = n := (Finset.mem_filter.mp hS').2
                    let S : Finset (Fin (k + 1)) := S'.map (Fin.succEmb k)
                    refine ⟨S, ?_, by ext r; simp [S]⟩
                    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩, ?_⟩
                    · rw [Finset.card_map, hS'c]
                    · simp [S]
                  · intro S hS
                    have hn0 := (Finset.mem_filter.mp hS).2
                    rw [Fin.prod_univ_succ, ite_eq_right hn0]
                    congr 1; exact Finset.prod_congr rfl fun r _ => by simp
                · intro j _ hne
                  have hv : n ≠ j.1 := fun h => hne (Fin.ext h.symm)
                  simp [hv]
                · simp
              · have hsum_rhs0 :
                    (∑ x : Fin (k + 1), polySymCoeff k (v ∘ Fin.succ) x *
                      if n = x.1 then (1 : ℝ) else 0) = 0 := by
                  refine Finset.sum_eq_zero fun j _ => ?_
                  have hv : n ≠ j.1 := by omega
                  simp [hv]
                rw [hsum_rhs0, mul_zero]
                refine Finset.sum_eq_zero fun S hS => ?_
                obtain ⟨hc, hn0⟩ := Finset.mem_filter.mp hS
                have hSc : S.card = n := (Finset.mem_filter.mp hc).2
                have hn_eq : n = k + 1 := by omega
                have huniv : S = Finset.univ :=
                  Finset.eq_univ_of_card S (by simpa [hn_eq] using hSc)
                exact False.elim (hn0 (huniv ▸ Finset.mem_univ 0))
          · intro j _ hne
            have hv : n ≠ j.1 := fun h => hne (Fin.ext h.symm)
            simp [hv]
          · simp
        · have hlhs0 :
              (∑ i : Fin (k + 2), polySymCoeff (k + 1) v i *
                if n = i.1 then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hv : n ≠ i.1 := by omega
            simp [hv]
          rw [hlhs0]
          have hdeg1 : (Polynomial.C (v 0 0) * (Polynomial.X : ℝ[X]) +
              Polynomial.C (v 0 1)).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
            · simp
          have hdeg2 :
              (∑ i : Fin (k + 1),
                Polynomial.C (polySymCoeff k (v ∘ Fin.succ) i) *
                  (Polynomial.X : ℝ[X]) ^ i.1).natDegree ≤ k := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
            refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
            simp; omega
          have hdeg_mul :
              ((Polynomial.C (v 0 0) * Polynomial.X + Polynomial.C (v 0 1)) *
                ∑ i : Fin (k + 1),
                  Polynomial.C (polySymCoeff k (v ∘ Fin.succ) i) *
                    (Polynomial.X : ℝ[X]) ^ i.1).natDegree ≤ k + 1 := by
            refine le_trans Polynomial.natDegree_mul_le ?_
            omega
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  intro k hk w hw hreal_roots
  let PR : ℝ[X] := ∑ i : Fin (k + 1), Polynomial.C (w i) * Polynomial.X ^ i.1
  have hmap_PR : PR.map (Complex.ofRealHom : ℝ →+* ℂ) = realVecPoly w := by
    dsimp [PR, realVecPoly]
    simp [Polynomial.map_sum]
  have hPC_ne : realVecPoly w ≠ 0 := realVecPoly_ne_zero hw
  have hdeg_PR : PR.natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    simp; omega
  have hfac_C := IsAlgClosed.splits (realVecPoly w)
  obtain ⟨rootsList, hlist_len, hPC_prod⟩ :
      ∃ Lr : List ℝ, Lr.length = PR.natDegree ∧
        PR = Polynomial.C PR.leadingCoeff *
          (Lr.map fun r : ℝ => (Polynomial.X : ℝ[X]) - Polynomial.C r).prod := by
    let M : Multiset ℂ := (realVecPoly w).roots
    have hcardM : M.card = (realVecPoly w).natDegree :=
      (Polynomial.Splits.natDegree_eq_card_roots hfac_C).symm
    have hdeg_eq : (realVecPoly w).natDegree = PR.natDegree := by
      rw [← hmap_PR]
      exact PR.natDegree_map_eq_of_injective Complex.ofReal_injective
    let Lc : List ℂ := M.toList
    have hLc_mem : ∀ z ∈ Lc, z.im = 0 := by
      intro z hz
      have hmemM : z ∈ M := Multiset.mem_toList.mp hz
      exact hreal_roots z ((Polynomial.mem_roots hPC_ne).mp hmemM)
    let Lr : List ℝ := Lc.map Complex.re
    refine ⟨Lr, ?_, ?_⟩
    · simp [Lr, Lc, hcardM, hdeg_eq]
    · have hprod_eq := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcardM).symm
      have hLc_prod :
          (M.map fun z : ℂ => Polynomial.X - Polynomial.C z).prod =
            ((Lr.map fun r : ℝ => (Polynomial.X : ℝ[X]) - Polynomial.C r).prod).map
              (Complex.ofRealHom : ℝ →+* ℂ) := by
        have hM_list : (M.map fun z : ℂ => Polynomial.X - Polynomial.C z).prod =
            (Lc.map fun z : ℂ => Polynomial.X - Polynomial.C z).prod := by
          have hcoe : (Lc : Multiset ℂ) = M := Multiset.coe_toList M
          conv_lhs => rw [← hcoe]
          simp
        rw [hM_list, Polynomial.map_list_prod, List.map_map]
        congr 1
        dsimp [Lr]
        rw [List.map_map]
        refine List.map_congr_left fun z hz => ?_
        have hzim : z.im = 0 := hLc_mem z hz
        have hz_re : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl hzim.symm
        simp [Function.comp, hz_re]
      apply Polynomial.map_injective (Complex.ofRealHom : ℝ →+* ℂ) Complex.ofReal_injective
      rw [Polynomial.map_mul, Polynomial.map_C, ← hLc_prod, hmap_PR]
      have hlead : Complex.ofRealHom PR.leadingCoeff = (realVecPoly w).leadingCoeff := by
        rw [← hmap_PR]
        exact (PR.leadingCoeff_map_of_injective
          (f := (Complex.ofRealHom : ℝ →+* ℂ)) Complex.ofReal_injective).symm
      rw [hlead]
      exact hprod_eq
  let d := PR.natDegree
  have hdk : d ≤ k := hdeg_PR
  by_cases hd0 : d = 0
  · have hlen0 : rootsList = [] := List.eq_nil_of_length_eq_zero (hlist_len.trans hd0)
    let v : Fin k → Fin 2 → ℝ := fun m p =>
      if m.1 = 0 then (if p = 0 then 0 else PR.leadingCoeff)
      else (if p = 0 then 0 else 1)
    refine ⟨v, fun i => ?_⟩
    have hPR_const : PR = Polynomial.C PR.leadingCoeff := by
      rw [hPC_prod, hlen0]; simp
    have hprod_v :
        (∏ m : Fin k, (Polynomial.C (v m 0) * (Polynomial.X : ℝ[X]) + Polynomial.C (v m 1))) =
          Polynomial.C PR.leadingCoeff := by
      let m0 : Fin k := ⟨0, hk⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m0)]
      have hm0 : Polynomial.C (v m0 0) * (Polynomial.X : ℝ[X]) + Polynomial.C (v m0 1) =
          Polynomial.C PR.leadingCoeff := by
        dsimp [v, m0]; simp
      have hrest :
          (∏ m ∈ Finset.univ.erase m0,
            (Polynomial.C (v m 0) * (Polynomial.X : ℝ[X]) + Polynomial.C (v m 1))) = 1 := by
        refine Finset.prod_eq_one fun m hm => ?_
        have hne0 : m.1 ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
        dsimp [v]; simp [hne0]
      rw [hm0, hrest, mul_one]
    have hEqPoly : PR = ∑ j : Fin (k + 1), Polynomial.C (polySymCoeff k v j) * Polynomial.X ^ j.1 :=
      hPR_const.trans (hprod_v.symm.trans (hpoly_prod k v).symm)
    have hcoeff := congrArg (fun Q : ℝ[X] => Q.coeff i.1) hEqPoly
    dsimp [PR] at hcoeff
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      at hcoeff
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hne; simp [show i.1 ≠ j.1 from fun h => hne (Fin.ext h.symm)]
    · simp
    · intro j _ hne; simp [show i.1 ≠ j.1 from fun h => hne (Fin.ext h.symm)]
    · simp
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let getRoot (m : ℕ) (hm : m < d) : ℝ := rootsList.get ⟨m, by omega⟩
    let v : Fin k → Fin 2 → ℝ := fun m p =>
      if _ : m.1 = 0 then
        if p = 0 then PR.leadingCoeff else -PR.leadingCoeff * getRoot 0 hd_pos
      else if hmd : m.1 < d then
        if p = 0 then 1 else -getRoot m.1 hmd
      else
        if p = 0 then 0 else 1
    refine ⟨v, fun i => ?_⟩
    have hlist_prod_fin :
        (rootsList.map fun r : ℝ => (Polynomial.X : ℝ[X]) - Polynomial.C r).prod =
          ∏ j : Fin d, ((Polynomial.X : ℝ[X]) - Polynomial.C (getRoot j.1 j.2)) := by
      have hfn :
          rootsList.map (fun r : ℝ => (Polynomial.X : ℝ[X]) - Polynomial.C r) =
            List.ofFn (fun j : Fin rootsList.length =>
              (Polynomial.X : ℝ[X]) - Polynomial.C (rootsList.get j)) := by
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        simp
      rw [hfn, List.prod_ofFn]
      let eFin : Fin rootsList.length ≃ Fin d := finCongr hlist_len
      rw [← Equiv.prod_comp eFin.symm]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 2
    have hprod_v :
        (∏ m : Fin k, (Polynomial.C (v m 0) * (Polynomial.X : ℝ[X]) + Polynomial.C (v m 1))) =
          PR := by
      rw [hPC_prod, hlist_prod_fin]
      let embD : Fin d → Fin k := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hdk⟩
      have hinjD : Function.Injective embD := fun j₁ j₂ h =>
        Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      have hsplit :
          (∏ m ∈ Finset.univ.image embD,
            (Polynomial.C (v m 0) * (Polynomial.X : ℝ[X]) + Polynomial.C (v m 1))) =
          ∏ m : Fin k,
            (Polynomial.C (v m 0) * (Polynomial.X : ℝ[X]) + Polynomial.C (v m 1)) := by
        refine Finset.prod_subset (Finset.subset_univ _) fun m _ hnot_mem => ?_
        have hnot : ¬(m.1 < d) := fun hlt =>
          hnot_mem (Finset.mem_image.mpr ⟨⟨m.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hne0 : m.1 ≠ 0 := by omega
        dsimp [v]; simp [hne0, hnot]
      rw [← hsplit, Finset.prod_image (fun j₁ _ j₂ _ h => hinjD h)]
      let j0 : Fin d := ⟨0, hd_pos⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0),
        ← Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin d)))
          (f := fun j : Fin d => (Polynomial.X : ℝ[X]) - Polynomial.C (getRoot j.1 j.2))
          (a := j0) (Finset.mem_univ j0)]
      rw [← mul_assoc]
      congr 1
      · dsimp [v, embD, j0]
        ext n; simp [sub_eq_add_neg, mul_add, mul_neg]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hlt_j : j.1 < d := j.2
        dsimp [v, embD]
        simp only [hne0, hlt_j, ↓reduceDIte, ↓reduceIte]
        ext n; simp [sub_eq_add_neg]
    have hEqPoly : PR = ∑ j : Fin (k + 1), Polynomial.C (polySymCoeff k v j) * Polynomial.X ^ j.1 := by
      rw [hpoly_prod k v, hprod_v]
    have hcoeff := congrArg (fun Q : ℝ[X] => Q.coeff i.1) hEqPoly
    dsimp [PR] at hcoeff
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      at hcoeff
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hne; simp [show i.1 ≠ j.1 from fun h => hne (Fin.ext h.symm)]
    · simp
    · intro j _ hne; simp [show i.1 ≠ j.1 from fun h => hne (Fin.ext h.symm)]
    · simp

/-- **First Half of Rempel Question 4.7 (`1 ≤ k ≤ g`)**:
For every `g`-dimensional principally polarized complex torus `(V, L, R)`, every
Riemann-orthonormal basis `u` of `(V, R)`, every `1 ≤ k ≤ g`, and every
`α ∈ CanonicalCycleSpace L R 2 k`, `α` generates an extremal ray of
`SymPsef1CanonicalCone L R 2 k` if and only if `α ∈ SemiCanonicalCone L R 2 k` and
`Matrix.rank (hermiteSymBlock L hkg u α) = 1`. -/
theorem question4_7_firstHalf_iff
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    {g k : ℕ} (hk : 1 ≤ k) (hkg : k ≤ g) (hB : Nonempty (PrincipalMarking R (Fin g)))
    (u : Module.Basis (Fin g) ℂ V) (hu : IsRiemannOrthonormalBasis R u)
    {α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)}
    (hα_can : α ∈ CanonicalCycleSpace L R 2 k) :
    IsExtremalConeElement (SymPsef1CanonicalCone L R 2 k) α ↔
      (α ∈ SemiCanonicalCone L R 2 k ∧ Matrix.rank (hermiteSymBlock L hkg u α) = 1) := by
  have hg : 1 ≤ g := Nat.le_trans hk hkg
  have hsym_sub_semi : SymPsef1CanonicalCone L R 2 k ⊆ SemiCanonicalCone L R 2 k :=
    Set.Subset.trans (symPsef1Canonical_subset_strongCanonical L R 2 k)
      (strongCanonical_subset_semiCanonical L R 2 k)
  refine ⟨fun ⟨hα_sym, hα_ne, hextr⟩ => ?_, fun ⟨hα_semi, hrank⟩ => ?_⟩
  · refine ⟨hsym_sub_semi hα_sym, ?_⟩
    have hα_prod : α ∈ RankOneProductCone L R 2 k := by
      rw [← symPsef1Canonical_two_eq_rankOneProductCone L R hg hB k]
      exact hα_sym
    obtain ⟨m, c, v, hc, hsum⟩ := hα_prod
    let P (r : Fin m) : TorusDeRhamCohomology (powerLattice L 2) (2 * k) :=
      torusIterCupProduct (powerLattice L 2) k (fun j => rankOneDivisor L R 2 (v r j))
    have hP_mem (r : Fin m) : P r ∈ SymPsef1CanonicalCone L R 2 k := by
      rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB k]
      refine ⟨1, fun _ => 1, fun _ => v r, fun _ => zero_le_one, ?_⟩
      simp [P]
    have hex_r : ∃ r₀ : Fin m, ((c r₀ : ℂ) • P r₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hα_ne
      rw [hsum]
      exact Finset.sum_eq_zero fun r _ => hall r
    obtain ⟨r₀, hr₀_ne⟩ := hex_r
    let β := (c r₀ : ℂ) • P r₀
    let γ := ∑ r ∈ Finset.univ.erase r₀, (c r : ℂ) • P r
    have hβ_mem : β ∈ SymPsef1CanonicalCone L R 2 k := by
      rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB k]
      exact rankOneProductCone_real_smul L R 2 k (hc r₀) (by
        rw [← symPsef1Canonical_two_eq_rankOneProductCone L R hg hB k]
        exact hP_mem r₀)
    have hγ_mem : γ ∈ SymPsef1CanonicalCone L R 2 k := by
      rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB k]
      refine rankOneProductCone_sum L R 2 k (Finset.univ.erase r₀) _ fun r _ => ?_
      exact rankOneProductCone_real_smul L R 2 k (hc r) (by
        rw [← symPsef1Canonical_two_eq_rankOneProductCone L R hg hB k]
        exact hP_mem r)
    have hdecomp : α = β + γ := by
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    obtain ⟨t, _ht_nonneg, hβ_eq⟩ := hextr β hβ_mem γ hγ_mem hdecomp
    have ht_ne : t ≠ 0 := by
      intro ht0
      simp [ht0] at hβ_eq
      exact hr₀_ne hβ_eq
    have hc_ne : c r₀ ≠ 0 := by
      intro hc0
      apply hr₀_ne
      simp [hc0]
    have hα_single : α = ((c r₀ / t : ℝ) : ℂ) • P r₀ := by
      have h1 : (t : ℂ) • α = (c r₀ : ℂ) • P r₀ := hβ_eq.symm
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
      calc
        α = ((t : ℂ)⁻¹ * (t : ℂ)) • α := by rw [inv_mul_cancel₀ htC, one_smul]
        _ = (t : ℂ)⁻¹ • ((t : ℂ) • α) := mul_smul (t : ℂ)⁻¹ (t : ℂ) α
        _ = (t : ℂ)⁻¹ • ((c r₀ : ℂ) • P r₀) := by rw [h1]
        _ = ((c r₀ / t : ℝ) : ℂ) • P r₀ := by
            rw [smul_smul]; congr 1; push_cast; ring
    have hB_eq :
        hermiteSymBlock L hkg u α =
          Matrix.of fun i j : Fin (k + 1) =>
            ((c r₀ / t) * (Nat.factorial k : ℝ)) *
              polySymCoeff k (v r₀) i * polySymCoeff k (v r₀) j := by
      ext i j
      rw [hα_single, hermiteSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
        hermiteSymBlock_iterCup_rankOneDivisor L R hkg hB u hu (v r₀) i j]
      simp only [Matrix.of_apply]
      ring
    have hB_ne : hermiteSymBlock L hkg u α ≠ 0 :=
      fun h0 => hα_ne ((hermiteSymBlock_eq_zero_iff_on_canonical L R hkg hB u hu hα_can).mp h0)
    have hw_ne : polySymCoeff k (v r₀) ≠ 0 := by
      intro hw0
      apply hB_ne
      ext i j
      have hwi : polySymCoeff k (v r₀) i = 0 := congrFun hw0 i
      simp [hB_eq, hwi]
    have hμ_ne : (c r₀ / t) * (Nat.factorial k : ℝ) ≠ 0 :=
      mul_ne_zero (div_ne_zero hc_ne ht_ne)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    rw [hB_eq]
    exact matrix_rank_outerProduct_eq_one hμ_ne hw_ne
  · obtain ⟨lam, w, hlam_pos, hw_ne, hB0⟩ :=
      symm_psd_rank_one_eq_outerProduct
        (hermiteSymBlock_symm_on_canonical L R hkg hB u hu hα_can)
        (hermiteSymBlock_psd_of_semiPositive L hkg u hα_semi.1) hrank
    have hex_v : ∃ v : Fin k → Fin 2 → ℝ, ∀ i : Fin (k + 1), w i = polySymCoeff k v i := by
      by_cases hk1 : k = 1
      · subst hk1
        let v : Fin 1 → Fin 2 → ℝ := fun _ p => if p = 0 then w 1 else w 0
        refine ⟨v, fun i => ?_⟩
        fin_cases i
        · unfold polySymCoeff
          rw [Finset.sum_eq_single ∅]
          · simp [v]
          · intro S hS hne
            have hc : S.card = 0 := (Finset.mem_filter.mp hS).2
            exact False.elim (hne (Finset.card_eq_zero.mp hc))
          · intro hnot
            exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, rfl⟩))
        · unfold polySymCoeff
          rw [Finset.sum_eq_single Finset.univ]
          · simp [v]
          · intro S hS hne
            have hc : S.card = 1 := (Finset.mem_filter.mp hS).2
            exact False.elim (hne (Finset.eq_univ_of_card S (by simpa using hc)))
          · intro hnot
            exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
        exact exists_polySymCoeff_of_all_roots_real hk hw_ne fun ξ hroot =>
          realVecPoly_roots_real_of_bezoutian L R hkg hB u hu hα_semi hlam_pos hw_ne hB0 hroot
    obtain ⟨v, hv⟩ := hex_v
    let c₀ : ℝ := lam / (Nat.factorial k : ℝ)
    have hc₀_pos : 0 < c₀ :=
      div_pos hlam_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
    let P₀ : TorusDeRhamCohomology (powerLattice L 2) (2 * k) :=
      torusIterCupProduct (powerLattice L 2) k (fun m => rankOneDivisor L R 2 (v m))
    have hα_eq_prod : α = (c₀ : ℂ) • P₀ := by
      have hP₀_can : (c₀ : ℂ) • P₀ ∈ CanonicalCycleSpace L R 2 k :=
        canonicalCycleSpace_real_smul L R 2 k c₀
          (torusIterCupProduct_mem_canonicalCycleSpace L R 2 k _
            fun m => divisorOfSymMatrix_mem_canonicalDivisorSpace L R 2 _)
      refine hermiteSymBlock_injective_on_canonical L R hkg hB u hu hα_can hP₀_can ?_
      ext i j
      rw [hB0 i j, hv i, hv j, hermiteSymBlock_real_smul, Matrix.smul_apply, smul_eq_mul,
        hermiteSymBlock_iterCup_rankOneDivisor L R hkg hB u hu v i j]
      dsimp [c₀]
      have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac_ne]
    have hα_sym : α ∈ SymPsef1CanonicalCone L R 2 k := by
      rw [symPsef1Canonical_two_eq_rankOneProductCone L R hg hB k, hα_eq_prod]
      refine ⟨1, fun _ => c₀, fun _ => v, fun _ => le_of_lt hc₀_pos, ?_⟩
      simp [P₀]
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, hermiteSymBlock_zero, Matrix.rank_zero] at hrank
      omega
    refine ⟨hα_sym, hα_ne, fun β hβ γ hγ hsum => ?_⟩
    have hβ_semi : β ∈ SemiCanonicalCone L R 2 k := hsym_sub_semi hβ
    have hγ_semi : γ ∈ SemiCanonicalCone L R 2 k := hsym_sub_semi hγ
    have hB_sum :
        hermiteSymBlock L hkg u α =
          hermiteSymBlock L hkg u β + hermiteSymBlock L hkg u γ := by
      rw [hsum, hermiteSymBlock_add]
    obtain ⟨c, hc_nonneg, hBβ_smul⟩ :=
      symm_psd_le_rankOne_eq_smul hlam_pos hw_ne hB0
        (hermiteSymBlock_symm_on_canonical L R hkg hB u hu hβ_semi.2)
        (hermiteSymBlock_psd_of_semiPositive L hkg u hβ_semi.1)
        (hermiteSymBlock_psd_of_semiPositive L hkg u hγ_semi.1)
        hB_sum
    refine ⟨c, hc_nonneg, ?_⟩
    refine hermiteSymBlock_injective_on_canonical L R hkg hB u hu hβ_semi.2
      (canonicalCycleSpace_real_smul L R 2 k c hα_can) ?_
    rw [hermiteSymBlock_real_smul, hBβ_smul]

end RealRootedAndHalf1

end

end TruthMines.Results.AbelianCyclePositivityCones
