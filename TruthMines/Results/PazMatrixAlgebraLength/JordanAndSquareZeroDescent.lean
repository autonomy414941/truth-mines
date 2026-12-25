module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import TruthMines.Results.PazMatrixAlgebraLength.BaseChangeAndBurnside

/-!
# Jordan Block Decomposition and Sharpened Two-Branch Square-Zero Rank Descent

Over an algebraically closed field `K` (of arbitrary characteristic), this module proves from
first principles:

* **Fitting–Jordan Block Basis Decomposition** (`exists_jordanBasis`): every linear endomorphism
  `f : End K V` on a finite-dimensional `K`-vector space admits a Jordan chain basis indexed by
  `Σ b : Fin numBlocks, Fin (blockSize b)` with `blockSize b ≥ 1`.
* **Shitov Claim 10** (`exists_poly_rank_le_div_sq_zero_or_idem`): for every non-scalar matrix
  `A ∈ Mat_m(K)` (`m ≥ 1`), there exist `δ ≥ 2` and `ψ ∈ K[X]` with `ψ.natDegree ≤ δ - 1` such
  that `P = aeval A ψ` has `1 ≤ P.rank ≤ m / δ` and (`P * P = 0 ∨ P * P = P`).
* **Sharpened Initialization (Claim 11 with `- n / 2` Saving)**
  (`exists_initial_squareZero_sharpened`): for every irreducible `S ⊆ Mat_n(K)` (`n ≥ 2`), there
  exists a square-zero matrix `H ∈ wordSpan K S lam` of rank `rho ≥ 1` such that either
  (`rho = 1 ∧ lam ≤ 2 * n - 1`) or
  (`2 ≤ rho ∧ 2 * rho ≤ n ∧ (lam * rho : ℝ) + 2 * n * binLog rho ≤ 2 * n * binLog n - n / 2`).
* **Shitov Claim 12** (`exists_scalar_shift_rank_le_two_mul`): parity-paired Jordan-block proof
  that if `(P * A' * Q).rank ≤ r` for all `p, q ≥ 1` and `P ∈ K^{p × ρ}, Q ∈ K^{ρ × q}` with
  `P * Q = 0`, then `∃ μ : K, (A' - μ • 1).rank ≤ 2 * r`.
* **Sharpened `(k + 1)`-Quotient Claim 13** (`minimal_word_orth_rank_mul_succ_le`): if
  `P' * W * Q' = 0` for all `W ∈ exactWordSet S s` (`s < k`), then for every `W ∈ exactWordSet S k`,
  `(k + 1) * (P' * W * Q').rank ≤ n`.
* **Two-Branch Square-Zero Transition** (`exists_two_branch_squareZero_step`): simultaneous
  existence of Candidate A (minimal-polynomial branch) and Candidate B (linear-pencil branch) at
  the minimal non-vanishing word length `k ∈ [1, 2n - 1]`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators Polynomial

@[expose] public section

namespace TruthMines.Results.PazMatrixAlgebraLength

section JordanBasis

/-- Specification of a single Jordan block: its eigenvalue and positive size. -/
structure JordanBlockSpec (K : Type*) where
  eigenvalue : K
  blockSize : ℕ
  size_pos : 1 ≤ blockSize

/-- A Jordan chain basis for a linear endomorphism `f : Module.End K V`: a finite family of
`JordanBlockSpec K` blocks together with a `K`-basis of `V` on which `f` acts as
`λ • e_{b, 0}` at index `0` and `e_{b, j - 1} + λ • e_{b, j}` at index `j > 0`. -/
structure JordanDecomposition {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) where
  numBlocks : ℕ
  blocks : Fin numBlocks → JordanBlockSpec K
  basis : Module.Basis (Σ b : Fin numBlocks, Fin (blocks b).blockSize) K V
  map_zero : ∀ (b : Fin numBlocks) (hPos : 0 < (blocks b).blockSize),
    f (basis ⟨b, ⟨0, hPos⟩⟩) = (blocks b).eigenvalue • basis ⟨b, ⟨0, hPos⟩⟩
  map_succ : ∀ (b : Fin numBlocks) (j : ℕ) (hj : j + 1 < (blocks b).blockSize),
    f (basis ⟨b, ⟨j + 1, hj⟩⟩) =
      basis ⟨b, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ +
        (blocks b).eigenvalue • basis ⟨b, ⟨j + 1, hj⟩⟩

/-- Nilpotent Jordan chain decomposition: if `g ^ d = 0` on a `d`-dimensional vector space `W`,
then `g` admits a `JordanDecomposition` in which every block has `eigenvalue = 0`. -/
theorem exists_nilpotent_jordanDecomposition {K : Type*} [Field K] :
    ∀ (d : ℕ) {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = d →
      ∀ (g : Module.End K W) (m : ℕ), g ^ m = 0 →
        ∃ J : JordanDecomposition g, ∀ b : Fin J.numBlocks, (J.blocks b).eigenvalue = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W _ _ _ hDim g m hPowZero
    rcases Nat.eq_zero_or_pos d with rfl | hdPos
    · -- `d = 0`: `W` is trivial, 0 Jordan blocks
      have : Subsingleton W := Module.finrank_zero_iff.mp hDim
      let emptyIdx := Σ b : Fin 0, Fin (Fin.elim0 b : JordanBlockSpec K).blockSize
      have hEmpty : IsEmpty emptyIdx := ⟨fun ⟨b, _⟩ => Fin.elim0 b⟩
      refine ⟨{
        numBlocks := 0
        blocks := Fin.elim0
        basis := Module.Basis.empty W
        map_zero := fun b => Fin.elim0 b
        map_succ := fun b => Fin.elim0 b
      }, fun b => Fin.elim0 b⟩
    · -- `d > 0`: restrict `g` to `W' = LinearMap.range g`, which has `finrank < d`
      let W' : Submodule K W := LinearMap.range g
      have hW'lt : Module.finrank K W' < d := by
        have hLe : Module.finrank K W' ≤ d := hDim ▸ Submodule.finrank_le W'
        refine lt_of_le_of_ne hLe fun hEq => ?_
        have hTop : W' = ⊤ := Submodule.eq_top_of_finrank_eq (hEq.trans hDim.symm)
        have hSurj : Function.Surjective g := LinearMap.range_eq_top.mp hTop
        have hPowSurj : Function.Surjective (g ^ m) := by
          clear hPowZero
          induction m with
          | zero => exact Function.surjective_id
          | succ k ihSurj =>
              rw [pow_succ']
              exact hSurj.comp ihSurj
        have hNontriv : Nontrivial W := Module.nontrivial_of_finrank_pos (hDim.symm ▸ hdPos)
        obtain ⟨x, hxNe⟩ := exists_ne (0 : W)
        obtain ⟨y, hy⟩ := hPowSurj x
        rw [hPowZero, LinearMap.zero_apply] at hy
        exact hxNe hy.symm
      let g' : Module.End K W' :=
        { toFun := fun w => ⟨g (w : W), ⟨(w : W), rfl⟩⟩
          map_add' := fun u v => Subtype.ext (map_add g _ _)
          map_smul' := fun c u => Subtype.ext (map_smul g c _) }
      have hPow' : g' ^ m = 0 := by
        have hVal : ∀ (k : ℕ) (w : W'), (((g' ^ k) w : W') : W) = (g ^ k) (w : W) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
              intro w
              rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
              change g (((g' ^ k) w : W') : W) = g ((g ^ k) (w : W))
              rw [ihk w]
        ext w
        change (((g' ^ m) w : W') : W) = 0
        rw [hVal m w, hPowZero]
        rfl
      obtain ⟨J', hEig'⟩ := ih (Module.finrank K W') hW'lt rfl g' m hPow'
      -- Let `s = J'.numBlocks`. The vectors `J'.basis ⟨i, 0⟩` span `(ker g) ⊓ W'`:
      let s := J'.numBlocks
      let kerG : Submodule K W := LinearMap.ker g
      let kerInW' : Submodule K kerG :=
        Submodule.comap kerG.subtype W'
      -- Check that `i ↦ J'.basis ⟨i, 0⟩` is a basis of `kerInW'`:
      have hZeroInKer : ∀ i : Fin s,
          (J'.basis ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ : W) ∈ kerG := by
        intro i
        rw [LinearMap.mem_ker]
        have hZ := congrArg Subtype.val (J'.map_zero i (J'.blocks i).size_pos)
        change g (J'.basis ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ : W) =
          (J'.blocks i).eigenvalue • (J'.basis ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ : W) at hZ
        rw [hEig' i, zero_smul] at hZ
        exact hZ
      let kerRestVec (i : Fin s) : kerG :=
        ⟨(J'.basis ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ : W), hZeroInKer i⟩
      have hMemKerInW' : ∀ i : Fin s, kerRestVec i ∈ kerInW' :=
        fun i => (J'.basis ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩).coe_prop
      -- Every `z ∈ kerInW'` is a linear combination of `kerRestVec i`!
      have hSpanKerInW' : kerInW' ≤ Submodule.span K (Set.range kerRestVec) := by
        rintro ⟨z, hzKer⟩ hzW'
        let zw' : W' := ⟨z, hzW'⟩
        have hSum := J'.basis.sum_repr zw'
        -- Apply `g'` to `zw'`: `g' zw' = 0` because `z ∈ ker g`!
        have hgz : g' zw' = 0 := Subtype.ext hzKer
        have hCoeffZero : ∀ (i : Fin s) (j : ℕ) (hj : j + 1 < (J'.blocks i).blockSize),
            J'.basis.repr zw' ⟨i, ⟨j + 1, hj⟩⟩ = 0 := by
          intro i j hj
          have hMapSum : g' zw' = ∑ idx, J'.basis.repr zw' idx • g' (J'.basis idx) := by
            conv_lhs => rw [← hSum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun idx _ => map_smul g' _ _
          rw [hgz] at hMapSum
          -- Pairing with `J'.basis.repr · ⟨i, ⟨j, _⟩⟩`:
          have hEval := congrArg (fun u => J'.basis.repr u ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩) hMapSum.symm
          simp only [map_zero, map_sum, map_smul, Finsupp.coe_finsetSum,
            Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at hEval
          have hTerm : ∀ idx : Σ b : Fin s, Fin (J'.blocks b).blockSize,
              J'.basis.repr zw' idx *
                J'.basis.repr (g' (J'.basis idx)) ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ =
              if idx = ⟨i, ⟨j + 1, hj⟩⟩ then J'.basis.repr zw' ⟨i, ⟨j + 1, hj⟩⟩ else 0 := by
            rintro ⟨b, ⟨k, hk⟩⟩
            cases k with
            | zero =>
                have hM := J'.map_zero b (J'.blocks b).size_pos
                rw [hEig' b, zero_smul] at hM
                have hkZ : (⟨0, hk⟩ : Fin (J'.blocks b).blockSize) = ⟨0, (J'.blocks b).size_pos⟩ := rfl
                rw [hkZ, hM]
                have hNe : (⟨b, ⟨0, (J'.blocks b).size_pos⟩⟩ : Σ b', Fin (J'.blocks b').blockSize) ≠
                    ⟨i, ⟨j + 1, hj⟩⟩ := by
                  intro hEq
                  rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, hSnd⟩
                  have hFin : (0 : ℕ) = j + 1 := congrArg Fin.val (eq_of_heq hSnd)
                  omega
                simp [hNe]
            | succ k =>
                have hM := J'.map_succ b k hk
                rw [hEig' b, zero_smul, add_zero] at hM
                rw [hM, Module.Basis.repr_self]
                by_cases hbi : b = i
                · subst hbi
                  by_cases hkj : k = j
                  · subst hkj
                    simp
                  · have hNeLeft : (⟨b, ⟨k, Nat.lt_of_succ_lt hk⟩⟩ : Σ b', Fin (J'.blocks b').blockSize) ≠
                        ⟨b, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ := by
                      intro hEq
                      exact hkj (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2))
                    have hNeRight : (⟨b, ⟨k + 1, hk⟩⟩ : Σ b', Fin (J'.blocks b').blockSize) ≠
                        ⟨b, ⟨j + 1, hj⟩⟩ := by
                      intro hEq
                      exact hkj (Nat.succ.inj (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)))
                    simp [hNeLeft, hNeRight]
                · have hNeLeft : (⟨b, ⟨k, Nat.lt_of_succ_lt hk⟩⟩ : Σ b', Fin (J'.blocks b').blockSize) ≠
                      ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ := fun hEq => hbi (Sigma.mk.inj_iff.mp hEq).1
                  have hNeRight : (⟨b, ⟨k + 1, hk⟩⟩ : Σ b', Fin (J'.blocks b').blockSize) ≠
                      ⟨i, ⟨j + 1, hj⟩⟩ := fun hEq => hbi (Sigma.mk.inj_iff.mp hEq).1
                  simp [hNeLeft, hNeRight]
          simp [hTerm] at hEval
          exact hEval
        -- Therefore `zw'` is supported only on `k = 0`:
        have hOnlyZero : zw' = ∑ i : Fin s,
            J'.basis.repr zw' ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ •
              J'.basis ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ := by
          conv_lhs => rw [← hSum]
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hSingle : (∑ x : Fin (J'.blocks i).blockSize,
              J'.basis.repr zw' ⟨i, x⟩ • J'.basis ⟨i, x⟩) =
              J'.basis.repr zw' ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ •
                J'.basis ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ := by
            rw [Finset.sum_eq_single ⟨0, (J'.blocks i).size_pos⟩]
            · rintro ⟨k, hk⟩ _ hNe
              cases k with
              | zero => exact False.elim (hNe rfl)
              | succ k => rw [hCoeffZero i k hk, zero_smul]
            · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
          exact hSingle
        have hEqKer : (⟨z, hzKer⟩ : kerG) =
            ∑ i : Fin s, J'.basis.repr zw' ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ • kerRestVec i := by
          apply Subtype.ext
          have hVal := congrArg Subtype.val hOnlyZero
          simpa [kerRestVec] using hVal
        rw [hEqKer]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hEqKerSpan : Submodule.span K (Set.range kerRestVec) = kerInW' := by
        apply le_antisymm _ hSpanKerInW'
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hMemKerInW' i
      -- Choose a complement `Kext` of `kerInW'` inside `kerG`:
      obtain ⟨Kext, hComplKer⟩ := Submodule.exists_isCompl kerInW'
      let t := Module.finrank K Kext
      let bExt : Module.Basis (Fin t) K Kext := Module.finBasisOfFinrankEq K Kext rfl
      -- Linear independence of `kerRestVec`:
      have hLinIndKerRest : LinearIndependent K kerRestVec := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hVal : ∑ a : Fin s, c a • J'.basis ⟨a, ⟨0, (J'.blocks a).size_pos⟩⟩ = 0 := by
          apply Subtype.ext
          have hcVal := congrArg Subtype.val hc
          simpa [kerRestVec] using hcVal
        have hRep := congrArg (fun u => J'.basis.repr u ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩) hVal
        simp only [map_zero, Finsupp.zero_apply, map_sum, map_smul, Finsupp.coe_finsetSum,
          Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self] at hRep
        rw [Finset.sum_eq_single i] at hRep
        · simpa using hRep
        · intro a _ ha
          have hNeIdx : (⟨a, ⟨0, (J'.blocks a).size_pos⟩⟩ : Σ b', Fin (J'.blocks b').blockSize) ≠
              ⟨i, ⟨0, (J'.blocks i).size_pos⟩⟩ := fun h => ha (Sigma.mk.inj_iff.mp h).1
          simp [hNeIdx]
        · intro hAbs; exact False.elim (hAbs (Finset.mem_univ i))
      have hDimKerInW' : Module.finrank K kerInW' = s := by
        rw [← hEqKerSpan, finrank_span_eq_card hLinIndKerRest, Fintype.card_fin]
      have hDimKerG : Module.finrank K kerG = s + t := by
        have hSup := Submodule.finrank_sup_add_finrank_inf_eq kerInW' Kext
        rw [hComplKer.sup_eq_top, hComplKer.inf_eq_bot, finrank_top, finrank_bot,
          add_zero, hDimKerInW'] at hSup
        dsimp [t]
        omega
      -- For each `i : Fin s`, pick a preimage `uPre i : W` with `g (uPre i) = J'.basis ⟨i, c_i - 1⟩`:
      have hPreEx : ∀ i : Fin s,
          ∃ u : W, g u = (J'.basis ⟨i, ⟨(J'.blocks i).blockSize - 1,
            Nat.sub_lt (J'.blocks i).size_pos Nat.zero_lt_one⟩⟩ : W) :=
        fun i => (J'.basis ⟨i, ⟨(J'.blocks i).blockSize - 1,
          Nat.sub_lt (J'.blocks i).size_pos Nat.zero_lt_one⟩⟩).coe_prop
      choose uPre huPre using hPreEx
      -- Build the new blocks of count `s + t`:
      let eBlock : Fin s ⊕ Fin t ≃ Fin (s + t) := finSumFinEquiv
      let newBlocks (b : Fin (s + t)) : JordanBlockSpec K :=
        match eBlock.symm b with
        | Sum.inl i =>
            { eigenvalue := 0
              blockSize := (J'.blocks i).blockSize + 1
              size_pos := Nat.succ_le_succ (Nat.zero_le _) }
        | Sum.inr _ =>
            { eigenvalue := 0
              blockSize := 1
              size_pos := le_rfl }
      let newVec : (Σ b : Fin (s + t), Fin (newBlocks b).blockSize) → W := fun ⟨b, j⟩ =>
        match eBlock.symm b with
        | Sum.inl i =>
            if hj : j.val < (J'.blocks i).blockSize then
              (J'.basis ⟨i, ⟨j.val, hj⟩⟩ : W)
            else
              uPre i
        | Sum.inr r => ((bExt r : kerG) : W)
      -- Total index cardinality equals `finrank K W`:
      have hCardEq : Fintype.card (Σ b : Fin (s + t), Fin (newBlocks b).blockSize) =
          Module.finrank K W := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [← Equiv.sum_comp eBlock, Fintype.sum_sum_type]
        have hLeftSum : (∑ i : Fin s, (newBlocks (eBlock (Sum.inl i))).blockSize) =
            (∑ i : Fin s, (J'.blocks i).blockSize) + s := by
          have hEach : ∀ i : Fin s,
              (newBlocks (eBlock (Sum.inl i))).blockSize = (J'.blocks i).blockSize + 1 := by
            intro i; simp [newBlocks]
          simp only [hEach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]
        have hRightSum : (∑ r : Fin t, (newBlocks (eBlock (Sum.inr r))).blockSize) = t := by
          have hEach : ∀ r : Fin t, (newBlocks (eBlock (Sum.inr r))).blockSize = 1 := by
            intro r; simp [newBlocks]
          simp [hEach]
        have hW'dim : Module.finrank K W' = ∑ i : Fin s, (J'.blocks i).blockSize := by
          rw [Module.finrank_eq_card_basis J'.basis, Fintype.card_sigma]
          simp only [Fintype.card_fin]
          rfl
        have hRN := LinearMap.finrank_range_add_finrank_ker g
        change Module.finrank K W' + Module.finrank K kerG = Module.finrank K W at hRN
        omega
      -- Linear independence of `newVec`:
      have hLinIndNew : LinearIndependent K newVec := by
        rw [Fintype.linearIndependent_iff]
        intro coeff hComb
        -- Helper values of `newVec` on `eBlock (.inl i)` and `eBlock (.inr r)`:
        have hVecInlLt : ∀ (i : Fin s) (k : ℕ) (hk : k < (J'.blocks i).blockSize),
            newVec ⟨eBlock (Sum.inl i), ⟨k, by simp [newBlocks]; omega⟩⟩ =
              (J'.basis ⟨i, ⟨k, hk⟩⟩ : W) := by
          intro i k hk
          simp [newVec, hk]
        have hVecInlTop : ∀ (i : Fin s),
            newVec ⟨eBlock (Sum.inl i), ⟨(J'.blocks i).blockSize, by simp [newBlocks]⟩⟩ =
              uPre i := by
          intro i
          simp [newVec]
        have hVecInr : ∀ (r : Fin t) (j : Fin (newBlocks (eBlock (Sum.inr r))).blockSize),
            newVec ⟨eBlock (Sum.inr r), j⟩ = ((bExt r : kerG) : W) := by
          intro r j
          simp [newVec]
        -- Step 1: apply `g` to `hComb` to kill all `k = 0` and `Sum.inr r` terms!
        have hgComb : g (∑ idx, coeff idx • newVec idx) = 0 := by simp [hComb]
        rw [map_sum] at hgComb
        have hgSplit : (∑ idx, g (coeff idx • newVec idx)) =
            ∑ i : Fin s, (∑ k : Fin (J'.blocks i).blockSize,
              (if k.val + 1 < (J'.blocks i).blockSize then
                coeff ⟨eBlock (Sum.inl i), ⟨k.val + 1, by simp [newBlocks]⟩⟩
              else
                coeff ⟨eBlock (Sum.inl i), ⟨(J'.blocks i).blockSize, by simp [newBlocks]⟩⟩) •
                (J'.basis ⟨i, k⟩ : W)) := by
          rw [Fintype.sum_sigma, ← Equiv.sum_comp eBlock, Fintype.sum_sum_type]
          have hInrZero : (∑ r : Fin t, ∑ j : Fin (newBlocks (eBlock (Sum.inr r))).blockSize,
              g (coeff ⟨eBlock (Sum.inr r), j⟩ • newVec ⟨eBlock (Sum.inr r), j⟩)) = 0 := by
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
            rw [map_smul, hVecInr r j, (bExt r : kerG).coe_prop, smul_zero]
          rw [hInrZero, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hSzEq : (newBlocks (eBlock (Sum.inl i))).blockSize =
              (J'.blocks i).blockSize + 1 := by simp [newBlocks]
          -- Reindex `Fin ((J'.blocks i).blockSize + 1)` by splitting off `0`:
          let fTerm (mIdx : Fin (newBlocks (eBlock (Sum.inl i))).blockSize) : W :=
            g (coeff ⟨eBlock (Sum.inl i), mIdx⟩ • newVec ⟨eBlock (Sum.inl i), mIdx⟩)
          change (∑ mIdx, fTerm mIdx) = _
          rw [← Equiv.sum_comp (finCongr hSzEq.symm), Fin.sum_univ_succ]
          have hZeroTerm : fTerm ((finCongr hSzEq.symm) 0) = 0 := by
            dsimp [fTerm]
            rw [map_smul]
            have hEqZ : (finCongr hSzEq.symm) 0 =
                ⟨0, by simp [newBlocks]⟩ := rfl
            rw [hEqZ, hVecInlLt i 0 (J'.blocks i).size_pos, hZeroInKer i, smul_zero]
          rw [hZeroTerm, zero_add]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [fTerm]
          rw [map_smul]
          by_cases hk : k.val + 1 < (J'.blocks i).blockSize
          · simp only [hk, ↓reduceIte]
            have hFinEq : (finCongr hSzEq.symm) k.succ =
                ⟨k.val + 1, by simp [newBlocks]⟩ := rfl
            rw [hFinEq, hVecInlLt i (k.val + 1) hk]
            have hMapJ := congrArg Subtype.val (J'.map_succ i k.val hk)
            change g (J'.basis ⟨i, ⟨k.val + 1, hk⟩⟩ : W) =
              (J'.basis ⟨i, ⟨k.val, Nat.lt_of_succ_lt hk⟩⟩ : W) +
                (J'.blocks i).eigenvalue • (J'.basis ⟨i, ⟨k.val + 1, hk⟩⟩ : W) at hMapJ
            rw [hEig' i, zero_smul, add_zero] at hMapJ
            rw [hMapJ]
          · simp only [hk, ↓reduceIte]
            have hkLast : k.val = (J'.blocks i).blockSize - 1 := by omega
            have hFinEq : (finCongr hSzEq.symm) k.succ =
                ⟨(J'.blocks i).blockSize, by simp [newBlocks]⟩ := by
              ext; simp [Fin.val_succ]; omega
            rw [hFinEq, hVecInlTop i, huPre i]
            have hkEta : (⟨(J'.blocks i).blockSize - 1,
                Nat.sub_lt (J'.blocks i).size_pos Nat.zero_lt_one⟩ :
                  Fin (J'.blocks i).blockSize) = k :=
              Fin.ext hkLast.symm
            rw [hkEta]
        rw [hgSplit] at hgComb
        -- Lift `hgComb` back into `W'` and apply `J'.basis.linearIndependent`:
        have hgCombW' : ∑ idx : Σ i : Fin s, Fin (J'.blocks i).blockSize,
            (if idx.2.val + 1 < (J'.blocks idx.1).blockSize then
              coeff ⟨eBlock (Sum.inl idx.1), ⟨idx.2.val + 1, by simp [newBlocks]⟩⟩
            else
              coeff ⟨eBlock (Sum.inl idx.1), ⟨(J'.blocks idx.1).blockSize, by simp [newBlocks]⟩⟩) •
              J'.basis idx = 0 := by
          apply Subtype.ext
          push_cast
          rw [Fintype.sum_sigma]
          exact hgComb
        have hPosZero := Fintype.linearIndependent_iff.mp J'.basis.linearIndependent _ hgCombW'
        have hCoeffPosZero : ∀ (i : Fin s) (mVal : ℕ)
            (hmPos : 1 ≤ mVal) (hmLt : mVal < (newBlocks (eBlock (Sum.inl i))).blockSize),
            coeff ⟨eBlock (Sum.inl i), ⟨mVal, hmLt⟩⟩ = 0 := by
          intro i mVal hmPos hmLt
          have hSzI : (newBlocks (eBlock (Sum.inl i))).blockSize =
              (J'.blocks i).blockSize + 1 := by simp [newBlocks]
          have hmBound : mVal < (J'.blocks i).blockSize + 1 := hSzI ▸ hmLt
          let kPred : Fin (J'.blocks i).blockSize := ⟨mVal - 1, by omega⟩
          have hSpec := hPosZero ⟨i, kPred⟩
          have hkVal : kPred.val = mVal - 1 := rfl
          by_cases hk : kPred.val + 1 < (J'.blocks i).blockSize
          · simp only [hk, ↓reduceIte] at hSpec
            have hEqIdx : (⟨kPred.val + 1, by simp [newBlocks]⟩ :
                Fin (newBlocks (eBlock (Sum.inl i))).blockSize) = ⟨mVal, hmLt⟩ := by
              apply Fin.ext; dsimp [kPred]; omega
            rwa [hEqIdx] at hSpec
          · simp only [hk, ↓reduceIte] at hSpec
            have hEqIdx : (⟨(J'.blocks i).blockSize, by simp [newBlocks]⟩ :
                Fin (newBlocks (eBlock (Sum.inl i))).blockSize) = ⟨mVal, hmLt⟩ := by
              apply Fin.ext; dsimp; rw [hkVal] at hk; omega
            rwa [hEqIdx] at hSpec
        -- Step 2: now `hComb` reduces purely to `k = 0` on `Sum.inl i` and `0` on `Sum.inr r`!
        have hRemComb : (∑ i : Fin s,
            coeff ⟨eBlock (Sum.inl i), ⟨0, by simp [newBlocks]⟩⟩ • (kerRestVec i : W)) +
            (∑ r : Fin t,
              coeff ⟨eBlock (Sum.inr r), ⟨0, by simp [newBlocks]⟩⟩ • ((bExt r : kerG) : W)) = 0 := by
          rw [← hComb, Fintype.sum_sigma, ← Equiv.sum_comp eBlock, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single ⟨0, by simp [newBlocks]⟩]
            · rw [hVecInlLt i 0 (J'.blocks i).size_pos]
            · rintro ⟨mVal, hmLt⟩ _ hNeZ
              have hmPos : 1 ≤ mVal := by
                rcases Nat.eq_zero_or_pos mVal with rfl | hp
                · exact False.elim (hNeZ rfl)
                · exact hp
              rw [hCoeffPosZero i mVal hmPos hmLt, zero_smul]
            · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
          · refine Finset.sum_congr rfl fun r _ => ?_
            have hSzOne : (newBlocks (eBlock (Sum.inr r))).blockSize = 1 := by simp [newBlocks]
            rw [Finset.sum_eq_single ⟨0, by simp [newBlocks]⟩]
            · rw [hVecInr]
            · rintro ⟨mVal, hmLt⟩ _ hNeZ
              have hmLtOne : mVal < 1 := hSzOne ▸ hmLt
              have hmZero : mVal = 0 := by omega
              subst hmZero
              exact False.elim (hNeZ rfl)
            · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
        -- Lift `hRemComb` into `kerG = kerInW' ⊕ Kext`:
        let vInW' : kerG := ∑ i : Fin s,
          coeff ⟨eBlock (Sum.inl i), ⟨0, by simp [newBlocks]⟩⟩ • kerRestVec i
        let vExt : kerG := ∑ r : Fin t,
          coeff ⟨eBlock (Sum.inr r), ⟨0, by simp [newBlocks]⟩⟩ • (bExt r : kerG)
        have hvSumZero : vInW' + vExt = 0 := by
          apply Subtype.ext
          change (vInW' : W) + (vExt : W) = 0
          simpa [vInW', vExt] using hRemComb
        have hvInMem : vInW' ∈ kerInW' :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hMemKerInW' i)
        have hvExtMem : vExt ∈ Kext :=
          Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (bExt r).coe_prop
        have hvInZero : vInW' = 0 := by
          have hInf : vInW' ∈ kerInW' ⊓ Kext := by
            refine ⟨hvInMem, ?_⟩
            have hNeg : vInW' = -vExt := eq_neg_of_add_eq_zero_left hvSumZero
            rw [hNeg]
            exact Submodule.neg_mem _ hvExtMem
          rw [hComplKer.inf_eq_bot] at hInf
          exact hInf
        have hvExtZero : vExt = 0 := by
          rw [hvInZero, zero_add] at hvSumZero
          exact hvSumZero
        have hInlZeroCoeff := Fintype.linearIndependent_iff.mp hLinIndKerRest _ hvInZero
        have hExtZeroW : ∑ r : Fin t,
            coeff ⟨eBlock (Sum.inr r), ⟨0, by simp [newBlocks]⟩⟩ • bExt r = 0 := by
          apply Subtype.ext
          apply Subtype.ext
          push_cast
          have hVal : (vExt : W) = 0 := congrArg Subtype.val hvExtZero
          simpa [vExt] using hVal
        have hInrZeroCoeff := Fintype.linearIndependent_iff.mp bExt.linearIndependent _ hExtZeroW
        -- Conclude `coeff idx = 0` for every `idx`!
        rintro ⟨b, ⟨mVal, hmLt⟩⟩
        obtain ⟨i | r, rfl⟩ := eBlock.surjective b
        · rcases Nat.eq_zero_or_pos mVal with rfl | hmPos
          · exact hInlZeroCoeff i
          · exact hCoeffPosZero i mVal hmPos hmLt
        · have hmZ : (⟨mVal, hmLt⟩ : Fin (newBlocks (eBlock (Sum.inr r))).blockSize) =
              ⟨0, by simp [newBlocks]⟩ := by
            ext; simp [newBlocks] at hmLt; omega
          rw [hmZ]
          exact hInrZeroCoeff r
      let newBasis : Module.Basis (Σ b : Fin (s + t), Fin (newBlocks b).blockSize) K W :=
        basisOfLinearIndependentOfCardEqFinrank' newVec hLinIndNew hCardEq
      have hBasisApply : ∀ idx, newBasis idx = newVec idx :=
        fun idx => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' newVec hLinIndNew hCardEq) idx
      refine ⟨{
        numBlocks := s + t
        blocks := newBlocks
        basis := newBasis
        map_zero := fun b hPos => by
          rw [hBasisApply]
          obtain ⟨i | r, rfl⟩ := eBlock.surjective b
          · have hEigZ : (newBlocks (eBlock (Sum.inl i))).eigenvalue = 0 := by simp [newBlocks]
            rw [hEigZ, zero_smul]
            have hZeroLt : 0 < (J'.blocks i).blockSize := (J'.blocks i).size_pos
            have hVal : newVec ⟨eBlock (Sum.inl i), ⟨0, hPos⟩⟩ =
                (J'.basis ⟨i, ⟨0, hZeroLt⟩⟩ : W) := by
              simp [newVec, hZeroLt]
            rw [hVal]
            exact hZeroInKer i
          · have hEigZ : (newBlocks (eBlock (Sum.inr r))).eigenvalue = 0 := by simp [newBlocks]
            rw [hEigZ, zero_smul]
            have hVal : newVec ⟨eBlock (Sum.inr r), ⟨0, hPos⟩⟩ = ((bExt r : kerG) : W) := by
              simp [newVec]
            rw [hVal]
            exact (bExt r : kerG).coe_prop
        map_succ := fun b j hj => by
          rw [hBasisApply, hBasisApply]
          obtain ⟨i | r, rfl⟩ := eBlock.surjective b
          · have hEigZ : (newBlocks (eBlock (Sum.inl i))).eigenvalue = 0 := by simp [newBlocks]
            have hSzEq : (newBlocks (eBlock (Sum.inl i))).blockSize =
                (J'.blocks i).blockSize + 1 := by simp [newBlocks]
            rw [hEigZ, zero_smul, add_zero]
            by_cases hlt : j + 1 < (J'.blocks i).blockSize
            · have hL : newVec ⟨eBlock (Sum.inl i), ⟨j + 1, hj⟩⟩ =
                  (J'.basis ⟨i, ⟨j + 1, hlt⟩⟩ : W) := by simp [newVec, hlt]
              have hR : newVec ⟨eBlock (Sum.inl i), ⟨j, Nat.lt_of_succ_lt hj⟩⟩ =
                  (J'.basis ⟨i, ⟨j, Nat.lt_of_succ_lt hlt⟩⟩ : W) := by
                simp [newVec, Nat.lt_of_succ_lt hlt]
              rw [hL, hR]
              have hMap := congrArg Subtype.val (J'.map_succ i j hlt)
              change g (J'.basis ⟨i, ⟨j + 1, hlt⟩⟩ : W) =
                (J'.basis ⟨i, ⟨j, Nat.lt_of_succ_lt hlt⟩⟩ : W) +
                  (J'.blocks i).eigenvalue • (J'.basis ⟨i, ⟨j + 1, hlt⟩⟩ : W) at hMap
              rw [hEig' i, zero_smul, add_zero] at hMap
              exact hMap
            · have hjBound : j + 1 < (J'.blocks i).blockSize + 1 := hSzEq ▸ hj
              have hjEq : j = (J'.blocks i).blockSize - 1 := by omega
              have hL : newVec ⟨eBlock (Sum.inl i), ⟨j + 1, hj⟩⟩ = uPre i := by
                simp [newVec, hlt]
              have hR : newVec ⟨eBlock (Sum.inl i), ⟨j, Nat.lt_of_succ_lt hj⟩⟩ =
                  (J'.basis ⟨i, ⟨(J'.blocks i).blockSize - 1,
                    Nat.sub_lt (J'.blocks i).size_pos Nat.zero_lt_one⟩⟩ : W) := by
                have hSubLt : (J'.blocks i).blockSize - 1 < (J'.blocks i).blockSize :=
                  Nat.sub_lt (J'.blocks i).size_pos Nat.zero_lt_one
                simp [newVec, hjEq, hSubLt]
              rw [hL, hR, huPre i]
          · simp [newBlocks] at hj
      }, fun b => by
        obtain ⟨i | r, rfl⟩ := eBlock.surjective b <;> simp [newBlocks]⟩

/-- Fitting's decomposition + Nilpotent Jordan chains: over an algebraically closed field `K`,
every linear endomorphism `f : Module.End K V` on a finite-dimensional `K`-vector space admits a
`JordanDecomposition`. -/
theorem exists_jordanDecomposition {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = d →
      ∀ (f : Module.End K V), Nonempty (JordanDecomposition f) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hDim f
    rcases Nat.eq_zero_or_pos d with rfl | hdPos
    · have : Subsingleton V := Module.finrank_zero_iff.mp hDim
      let emptyIdx := Σ b : Fin 0, Fin (Fin.elim0 b : JordanBlockSpec K).blockSize
      have : IsEmpty emptyIdx := ⟨fun ⟨b, _⟩ => Fin.elim0 b⟩
      exact ⟨{
        numBlocks := 0
        blocks := Fin.elim0
        basis := Module.Basis.empty V
        map_zero := fun b => Fin.elim0 b
        map_succ := fun b => Fin.elim0 b
      }⟩
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (hDim.symm ▸ hdPos)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
      obtain ⟨vEig, hvEigMem, hvEigNe⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_genEigenspace_one] at hvEigMem
      let g : Module.End K V := f - μ • LinearMap.id
      -- `f` commutes with `g` and with every power `g ^ k`:
      have hCommG : ∀ x : V, f (g x) = g (f x) := by
        intro x
        simp [g, sub_eq_add_neg, map_add, map_neg, map_smul]
      have hCommPow : ∀ (k : ℕ) (x : V), f ((g ^ k) x) = (g ^ k) (f x) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
            intro x
            rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hCommG, ihk]
      -- Descending chain `LinearMap.range (g ^ k)` stabilizes at or before `k = d`:
      have hRangeMono : ∀ k : ℕ, LinearMap.range (g ^ (k + 1)) ≤ LinearMap.range (g ^ k) := by
        intro k
        rintro _ ⟨x, rfl⟩
        rw [pow_succ, Module.End.mul_apply]
        exact ⟨g x, rfl⟩
      have hStep : ∀ k : ℕ, LinearMap.range (g ^ (k + 1)) = LinearMap.range (g ^ k) →
          ∀ m : ℕ, LinearMap.range (g ^ (k + m)) = LinearMap.range (g ^ k) := by
        intro k hEq m
        induction m with
        | zero => rfl
        | succ m ihm =>
            rw [← Nat.add_assoc]
            apply le_antisymm (le_trans (hRangeMono (k + m)) (le_of_eq ihm))
            rintro _ ⟨x, rfl⟩
            have hInK : (g ^ k) x ∈ LinearMap.range (g ^ (k + 1)) := by
              rw [hEq]; exact ⟨x, rfl⟩
            rcases hInK with ⟨y, hy⟩
            rw [pow_succ', Module.End.mul_apply] at hy
            have hgy : (g ^ k) y ∈ LinearMap.range (g ^ (k + m)) := by
              rw [ihm]; exact ⟨y, rfl⟩
            rcases hgy with ⟨z, hz⟩
            refine ⟨z, ?_⟩
            rw [pow_succ', Module.End.mul_apply, hz, hy]
      have hRangeStabAtD : LinearMap.range (g ^ (d + 1)) = LinearMap.range (g ^ d) := by
        by_contra hNe
        have hStrict : ∀ k ≤ d,
            LinearMap.range (g ^ (k + 1)) < LinearMap.range (g ^ k) := by
          intro k hk
          refine lt_of_le_of_ne (hRangeMono k) fun hEq => hNe ?_
          have hLeft := hStep k hEq (d - k)
          have hRight := hStep k hEq (d + 1 - k)
          have hkLeft : k + (d - k) = d := by omega
          have hkRight : k + (d + 1 - k) = d + 1 := by omega
          rw [hkLeft] at hLeft
          rw [hkRight] at hRight
          exact hRight.trans hLeft.symm
        have hDesc : ∀ k ≤ d + 1,
            Module.finrank K (LinearMap.range (g ^ k)) + k ≤ d := by
          intro k
          induction k with
          | zero =>
              intro _
              have hLe := Submodule.finrank_le (LinearMap.range (g ^ 0))
              omega
          | succ k ihk =>
              intro hk
              have hLt := Submodule.finrank_lt_finrank_of_lt (hStrict k (by omega))
              have hPrev := ihk (by omega)
              omega
        have hAtSucc := hDesc (d + 1) le_rfl
        omega
      -- Conclude `range (g ^ (d + d)) = range (g ^ d)`:
      have hRangeTwoD : LinearMap.range (g ^ (d + d)) = LinearMap.range (g ^ d) :=
        hStep d hRangeStabAtD d
      -- Fitting's decomposition `V = Vnil ⊕ Vinv`:
      let Vnil : Submodule K V := LinearMap.ker (g ^ d)
      let Vinv : Submodule K V := LinearMap.range (g ^ d)
      have hInfBot : Vnil ⊓ Vinv = ⊥ := by
        -- Restriction of `g ^ d` to `Vinv` is surjective onto `Vinv`, hence injective!
        let gdInv : Vinv →ₗ[K] Vinv :=
          { toFun := fun w => ⟨(g ^ d) (w : V), ⟨(w : V), rfl⟩⟩
            map_add' := fun u v => Subtype.ext (map_add (g ^ d) _ _)
            map_smul' := fun c u => Subtype.ext (map_smul (g ^ d) c _) }
        have hSurjInv : Function.Surjective gdInv := by
          rintro ⟨z, hz⟩
          change z ∈ LinearMap.range (g ^ d) at hz
          rw [← hRangeTwoD] at hz
          rcases hz with ⟨x, rfl⟩
          refine ⟨⟨(g ^ d) x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
          change (g ^ d) ((g ^ d) x) = (g ^ (d + d)) x
          rw [pow_add, Module.End.mul_apply]
        have hInjInv : Function.Injective gdInv :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hSurjInv
        rw [eq_bot_iff]
        rintro x ⟨hxKer, hxRange⟩
        have hZeroApp : gdInv ⟨x, hxRange⟩ = 0 := Subtype.ext hxKer
        have hZeroSub : (⟨x, hxRange⟩ : Vinv) = 0 := hInjInv (hZeroApp.trans (map_zero gdInv).symm)
        exact congrArg Subtype.val hZeroSub
      have hRN := LinearMap.finrank_range_add_finrank_ker (g ^ d)
      change Module.finrank K Vinv + Module.finrank K Vnil = Module.finrank K V at hRN
      have hCompl : IsCompl Vnil Vinv := by
        refine IsCompl.of_eq hInfBot ?_
        have hSupDim := Submodule.finrank_sup_add_finrank_inf_eq Vnil Vinv
        rw [hInfBot, finrank_bot, add_zero] at hSupDim
        exact Submodule.eq_top_of_finrank_eq (by omega)
      -- `vEig ∈ Vnil` with `vEig ≠ 0`, so `1 ≤ finrank Vnil` and `finrank Vinv < d`:
      have hvEigInNil : vEig ∈ Vnil := by
        rw [LinearMap.mem_ker]
        have hgEig : g vEig = 0 := sub_eq_zero.mpr hvEigMem
        have hPowZ : ∀ k : ℕ, 1 ≤ k → (g ^ k) vEig = 0 := by
          intro k hk
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
          rw [pow_succ, Module.End.mul_apply, hgEig, map_zero]
        exact hPowZ d hdPos
      have hNilPos : 1 ≤ Module.finrank K Vnil := by
        have hBot : (⊥ : Submodule K V) < Vnil := by
          rw [bot_lt_iff_ne_bot]
          intro hB
          rw [hB] at hvEigInNil
          exact hvEigNe hvEigInNil
        have hLt := Submodule.finrank_lt_finrank_of_lt hBot
        omega
      have hInvLt : Module.finrank K Vinv < d := by omega
      -- Restrict `g` to `Vnil` (nilpotent!) and `f` to `Vinv`:
      have hgNilInv : ∀ x ∈ Vnil, g x ∈ Vnil := by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        have hComm : (g ^ d) (g x) = g ((g ^ d) x) := by
          calc
            (g ^ d) (g x) = (g ^ (d + 1)) x := by rw [pow_succ, Module.End.mul_apply]
            _ = g ((g ^ d) x) := by rw [pow_succ', Module.End.mul_apply]
        rw [hComm, hx, map_zero]
      let gNil : Module.End K Vnil :=
        { toFun := fun w => ⟨g (w : V), hgNilInv _ w.coe_prop⟩
          map_add' := fun u v => Subtype.ext (map_add g _ _)
          map_smul' := fun c u => Subtype.ext (map_smul g c _) }
      have hgNilPow : gNil ^ d = 0 := by
        have hVal : ∀ (k : ℕ) (w : Vnil), (((gNil ^ k) w : Vnil) : V) = (g ^ k) (w : V) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
              intro w
              rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
              change g (((gNil ^ k) w : Vnil) : V) = g ((g ^ k) (w : V))
              rw [ihk w]
        ext w
        change (((gNil ^ d) w : Vnil) : V) = 0
        rw [hVal d w]
        exact w.coe_prop
      obtain ⟨Jnil, hJnilZero⟩ :=
        exists_nilpotent_jordanDecomposition (Module.finrank K Vnil) rfl gNil d hgNilPow
      have hfInvSub : ∀ x ∈ Vinv, f x ∈ Vinv := by
        rintro _ ⟨y, rfl⟩
        rw [hCommPow d y]
        exact ⟨f y, rfl⟩
      let fInv : Module.End K Vinv :=
        { toFun := fun w => ⟨f (w : V), hfInvSub _ w.coe_prop⟩
          map_add' := fun u v => Subtype.ext (map_add f _ _)
          map_smul' := fun c u => Subtype.ext (map_smul f c _) }
      obtain ⟨Jinv⟩ := ih (Module.finrank K Vinv) hInvLt rfl fInv
      -- Combine `Jnil` (shifted to eigenvalue `μ`) and `Jinv` across `V = Vnil ⊕ Vinv`:
      let s := Jnil.numBlocks
      let t := Jinv.numBlocks
      let eBlock : Fin s ⊕ Fin t ≃ Fin (s + t) := finSumFinEquiv
      let combBlocks (b : Fin (s + t)) : JordanBlockSpec K :=
        match eBlock.symm b with
        | Sum.inl i =>
            { eigenvalue := μ
              blockSize := (Jnil.blocks i).blockSize
              size_pos := (Jnil.blocks i).size_pos }
        | Sum.inr r => Jinv.blocks r
      let combVec : (Σ b : Fin (s + t), Fin (combBlocks b).blockSize) → V := fun ⟨b, j⟩ =>
        match eBlock.symm b with
        | Sum.inl i =>
            if hj : j.val < (Jnil.blocks i).blockSize then
              (Jnil.basis ⟨i, ⟨j.val, hj⟩⟩ : V)
            else 0
        | Sum.inr r =>
            if hj : j.val < (Jinv.blocks r).blockSize then
              (Jinv.basis ⟨r, ⟨j.val, hj⟩⟩ : V)
            else 0
      have hCombCard : Fintype.card (Σ b : Fin (s + t), Fin (combBlocks b).blockSize) =
          Module.finrank K V := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [← Equiv.sum_comp eBlock, Fintype.sum_sum_type]
        have hL : (∑ i : Fin s, (combBlocks (eBlock (Sum.inl i))).blockSize) =
            Module.finrank K Vnil := by
          rw [Module.finrank_eq_card_basis Jnil.basis, Fintype.card_sigma]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [combBlocks]
        have hR : (∑ r : Fin t, (combBlocks (eBlock (Sum.inr r))).blockSize) =
            Module.finrank K Vinv := by
          rw [Module.finrank_eq_card_basis Jinv.basis, Fintype.card_sigma]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [combBlocks]
        omega
      have hCombLinInd : LinearIndependent K combVec := by
        rw [Fintype.linearIndependent_iff]
        intro coeff hSum
        rw [Fintype.sum_sigma, ← Equiv.sum_comp eBlock, Fintype.sum_sum_type] at hSum
        have hLterm : (∑ i : Fin s, ∑ j : Fin (combBlocks (eBlock (Sum.inl i))).blockSize,
            coeff ⟨eBlock (Sum.inl i), j⟩ • combVec ⟨eBlock (Sum.inl i), j⟩) =
            ((∑ idx : Σ i : Fin s, Fin (Jnil.blocks i).blockSize,
              coeff ⟨eBlock (Sum.inl idx.1), ⟨idx.2.val, by simp [combBlocks]⟩⟩ •
                Jnil.basis idx : Vnil) : V) := by
          push_cast
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hSz : (combBlocks (eBlock (Sum.inl i))).blockSize = (Jnil.blocks i).blockSize := by
            simp [combBlocks]
          rw [← Equiv.sum_comp (finCongr hSz.symm)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hFin : (finCongr hSz.symm) j = ⟨j.val, by simp [combBlocks]⟩ := rfl
          rw [hFin]
          simp [combVec, j.isLt]
        have hRterm : (∑ r : Fin t, ∑ j : Fin (combBlocks (eBlock (Sum.inr r))).blockSize,
            coeff ⟨eBlock (Sum.inr r), j⟩ • combVec ⟨eBlock (Sum.inr r), j⟩) =
            ((∑ idx : Σ r : Fin t, Fin (Jinv.blocks r).blockSize,
              coeff ⟨eBlock (Sum.inr idx.1), ⟨idx.2.val, by simp [combBlocks]⟩⟩ •
                Jinv.basis idx : Vinv) : V) := by
          push_cast
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hSz : (combBlocks (eBlock (Sum.inr r))).blockSize = (Jinv.blocks r).blockSize := by
            simp [combBlocks]
          rw [← Equiv.sum_comp (finCongr hSz.symm)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hFin : (finCongr hSz.symm) j = ⟨j.val, by simp [combBlocks]⟩ := rfl
          rw [hFin]
          simp [combVec, j.isLt]
        rw [hLterm, hRterm] at hSum
        let uNil : Vnil := ∑ idx : Σ i : Fin s, Fin (Jnil.blocks i).blockSize,
          coeff ⟨eBlock (Sum.inl idx.1), ⟨idx.2.val, by simp [combBlocks]⟩⟩ • Jnil.basis idx
        let uInv : Vinv := ∑ idx : Σ r : Fin t, Fin (Jinv.blocks r).blockSize,
          coeff ⟨eBlock (Sum.inr idx.1), ⟨idx.2.val, by simp [combBlocks]⟩⟩ • Jinv.basis idx
        have huNilZ : uNil = 0 := by
          have hInf : (uNil : V) ∈ Vnil ⊓ Vinv := by
            refine ⟨uNil.coe_prop, ?_⟩
            have hNeg : (uNil : V) = -(uInv : V) := eq_neg_of_add_eq_zero_left hSum
            rw [hNeg]
            exact Submodule.neg_mem _ uInv.coe_prop
          rw [hInfBot] at hInf
          exact Subtype.ext hInf
        have huInvZ : uInv = 0 := by
          have huNilV : (uNil : V) = 0 := congrArg Subtype.val huNilZ
          rw [huNilV, zero_add] at hSum
          exact Subtype.ext hSum
        have hCoeffL := Fintype.linearIndependent_iff.mp Jnil.basis.linearIndependent _ huNilZ
        have hCoeffR := Fintype.linearIndependent_iff.mp Jinv.basis.linearIndependent _ huInvZ
        rintro ⟨b, ⟨mVal, hmLt⟩⟩
        obtain ⟨i | r, rfl⟩ := eBlock.surjective b
        · have hmLt' : mVal < (Jnil.blocks i).blockSize := by simpa [combBlocks] using hmLt
          exact hCoeffL ⟨i, ⟨mVal, hmLt'⟩⟩
        · have hmLt' : mVal < (Jinv.blocks r).blockSize := by simpa [combBlocks] using hmLt
          exact hCoeffR ⟨r, ⟨mVal, hmLt'⟩⟩
      let combBasis : Module.Basis (Σ b : Fin (s + t), Fin (combBlocks b).blockSize) K V :=
        basisOfLinearIndependentOfCardEqFinrank' combVec hCombLinInd hCombCard
      have hApply : ∀ idx, combBasis idx = combVec idx :=
        fun idx => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' combVec hCombLinInd hCombCard) idx
      have hfEqG : ∀ x : V, f x = g x + μ • x := by
        intro x
        simp [g]
      exact ⟨{
        numBlocks := s + t
        blocks := combBlocks
        basis := combBasis
        map_zero := fun b hPos => by
          rw [hApply]
          obtain ⟨i | r, rfl⟩ := eBlock.surjective b
          · have hZeroLt : 0 < (Jnil.blocks i).blockSize := (Jnil.blocks i).size_pos
            have hVec : combVec ⟨eBlock (Sum.inl i), ⟨0, hPos⟩⟩ =
                (Jnil.basis ⟨i, ⟨0, hZeroLt⟩⟩ : V) := by simp [combVec, hZeroLt]
            have hEig : (combBlocks (eBlock (Sum.inl i))).eigenvalue = μ := by simp [combBlocks]
            rw [hVec, hEig, hfEqG]
            have hMap := congrArg Subtype.val (Jnil.map_zero i hZeroLt)
            change g (Jnil.basis ⟨i, ⟨0, hZeroLt⟩⟩ : V) =
              (Jnil.blocks i).eigenvalue • (Jnil.basis ⟨i, ⟨0, hZeroLt⟩⟩ : V) at hMap
            rw [hJnilZero i, zero_smul] at hMap
            rw [hMap, zero_add]
          · have hZeroLt : 0 < (Jinv.blocks r).blockSize := (Jinv.blocks r).size_pos
            have hVec : combVec ⟨eBlock (Sum.inr r), ⟨0, hPos⟩⟩ =
                (Jinv.basis ⟨r, ⟨0, hZeroLt⟩⟩ : V) := by simp [combVec, hZeroLt]
            have hEig : (combBlocks (eBlock (Sum.inr r))).eigenvalue = (Jinv.blocks r).eigenvalue := by
              simp [combBlocks]
            rw [hVec, hEig]
            exact congrArg Subtype.val (Jinv.map_zero r hZeroLt)
        map_succ := fun b j hj => by
          rw [hApply, hApply]
          obtain ⟨i | r, rfl⟩ := eBlock.surjective b
          · have hj' : j + 1 < (Jnil.blocks i).blockSize := by simpa [combBlocks] using hj
            have hVecSucc : combVec ⟨eBlock (Sum.inl i), ⟨j + 1, hj⟩⟩ =
                (Jnil.basis ⟨i, ⟨j + 1, hj'⟩⟩ : V) := by simp [combVec, hj']
            have hVecCurr : combVec ⟨eBlock (Sum.inl i), ⟨j, Nat.lt_of_succ_lt hj⟩⟩ =
                (Jnil.basis ⟨i, ⟨j, Nat.lt_of_succ_lt hj'⟩⟩ : V) := by
              simp [combVec, Nat.lt_of_succ_lt hj']
            have hEig : (combBlocks (eBlock (Sum.inl i))).eigenvalue = μ := by simp [combBlocks]
            rw [hVecSucc, hVecCurr, hEig, hfEqG]
            have hMap := congrArg Subtype.val (Jnil.map_succ i j hj')
            change g (Jnil.basis ⟨i, ⟨j + 1, hj'⟩⟩ : V) =
              (Jnil.basis ⟨i, ⟨j, Nat.lt_of_succ_lt hj'⟩⟩ : V) +
                (Jnil.blocks i).eigenvalue • (Jnil.basis ⟨i, ⟨j + 1, hj'⟩⟩ : V) at hMap
            rw [hJnilZero i, zero_smul, add_zero] at hMap
            rw [hMap]
          · have hj' : j + 1 < (Jinv.blocks r).blockSize := by simpa [combBlocks] using hj
            have hVecSucc : combVec ⟨eBlock (Sum.inr r), ⟨j + 1, hj⟩⟩ =
                (Jinv.basis ⟨r, ⟨j + 1, hj'⟩⟩ : V) := by simp [combVec, hj']
            have hVecCurr : combVec ⟨eBlock (Sum.inr r), ⟨j, Nat.lt_of_succ_lt hj⟩⟩ =
                (Jinv.basis ⟨r, ⟨j, Nat.lt_of_succ_lt hj'⟩⟩ : V) := by
              simp [combVec, Nat.lt_of_succ_lt hj']
            have hEig : (combBlocks (eBlock (Sum.inr r))).eigenvalue = (Jinv.blocks r).eigenvalue := by
              simp [combBlocks]
            rw [hVecSucc, hVecCurr, hEig]
            exact congrArg Subtype.val (Jinv.map_succ r j hj')
      }⟩

end JordanBasis

section Claims10And11

/-- `Matrix.mulVecLin` bundled as an `R`-algebra homomorphism `Mat_m(R) →ₐ[R] End R (R^m)`. -/
def mulVecAlgHom (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin m) (Fin m) R →ₐ[R] Module.End R (Fin m → R) where
  toFun := Matrix.mulVecLin
  map_one' := by ext v i; simp
  map_mul' A B := by ext v i; simp
  map_zero' := by ext v i; simp
  map_add' A B := by ext v i; simp
  commutes' r := by
    ext v i
    simp [Algebra.algebraMap_eq_smul_one]

theorem mulVecLin_injective {R : Type*} [CommRing R] {m : ℕ} :
    Function.Injective (Matrix.mulVecLin : Matrix (Fin m) (Fin m) R → Module.End R (Fin m → R)) := by
  intro A B hEq
  ext i j
  have hCol := congrFun (LinearMap.congr_fun hEq (Pi.single j (1 : R))) i
  simpa using hCol

theorem aeval_mulVecLin {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (p : Polynomial R) :
    (Polynomial.aeval A p).mulVecLin = Polynomial.aeval A.mulVecLin p := by
  change mulVecAlgHom R m (Polynomial.aeval A p) = Polynomial.aeval (mulVecAlgHom R m A) p
  exact (Polynomial.aeval_algHom_apply (mulVecAlgHom R m) A p).symm

/-- Evaluating a polynomial `ψ` of degree `≤ d` on `M ∈ wordSpan F S m` produces a matrix in
`wordSpan F S (d * m)`. -/
theorem aeval_mem_wordSpan_mul {F : Type*} [Field F] {n : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) F)) {m d : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : M ∈ wordSpan F S m)
    (ψ : Polynomial F) (hDeg : ψ.natDegree ≤ d) :
    Polynomial.aeval M ψ ∈ wordSpan F S (d * m) := by
  have hPowMem : ∀ t : ℕ, M ^ t ∈ wordSpan F S (t * m) := by
    intro t
    induction t with
    | zero =>
        simpa using one_mem_wordSpan F S 0
    | succ t ih =>
        rw [pow_succ', Nat.succ_mul, Nat.add_comm]
        exact mul_mem_wordSpan F S hM ih
  have hExpand : ψ = ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (ψ.coeff i) :=
    Polynomial.as_sum_range' ψ (d + 1) (Nat.lt_succ_of_le hDeg)
  rw [hExpand, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hiLe : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hTerm : Polynomial.aeval M (Polynomial.monomial i (ψ.coeff i)) = (ψ.coeff i) • (M ^ i) := by
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hTerm]
  exact Submodule.smul_mem _ _ (wordSpan_mono F S (Nat.mul_le_mul_right m hiLe) (hPowMem i))

/-- Iterated action of `(f - λ_b • 1) ^ t` on a Jordan chain vector `J.basis ⟨b, j⟩`. -/
theorem jordan_shift_pow_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} (J : JordanDecomposition f) (b : Fin J.numBlocks) :
    ∀ (t : ℕ) (j : Fin (J.blocks b).blockSize),
      ((f - (J.blocks b).eigenvalue • (1 : Module.End K V)) ^ t) (J.basis ⟨b, j⟩) =
        if _ht : t ≤ j.val then
          J.basis ⟨b, ⟨j.val - t, Nat.lt_of_le_of_lt (Nat.sub_le j.val t) j.isLt⟩⟩
        else 0 := by
  intro t
  induction t with
  | zero =>
      intro j
      simp
  | succ t ih =>
      intro j
      rw [pow_succ', Module.End.mul_apply, ih j]
      by_cases ht : t ≤ j.val
      · simp only [ht, ↓reduceDIte]
        by_cases hSucc : t + 1 ≤ j.val
        · simp only [hSucc, ↓reduceDIte]
          let kSub : ℕ := j.val - (t + 1)
          have hkEq : j.val - t = kSub + 1 := by omega
          have hkLt : kSub + 1 < (J.blocks b).blockSize := by omega
          have hFinEq : (⟨j.val - t, Nat.lt_of_le_of_lt (Nat.sub_le j.val t) j.isLt⟩ :
              Fin (J.blocks b).blockSize) = ⟨kSub + 1, hkLt⟩ := by
            ext; exact hkEq
          rw [hFinEq]
          simp [LinearMap.sub_apply, J.map_succ b kSub hkLt]
          rfl
        · simp only [hSucc, ↓reduceDIte]
          have hZeroEq : j.val - t = 0 := by omega
          have hPosB : 0 < (J.blocks b).blockSize := (J.blocks b).size_pos
          have hFinEq : (⟨j.val - t, Nat.lt_of_le_of_lt (Nat.sub_le j.val t) j.isLt⟩ :
              Fin (J.blocks b).blockSize) = ⟨0, hPosB⟩ := by
            ext; exact hZeroEq
          rw [hFinEq]
          simp [LinearMap.sub_apply, J.map_zero b hPosB]
      · simp only [ht, ↓reduceDIte, map_zero]
        have hNotSucc : ¬ (t + 1 ≤ j.val) := by omega
        simp [hNotSucc]

/-- Polynomial evaluation on an eigenvector `v` (`f v = μ • v`) acts by `p.eval μ`. -/
theorem aeval_eigenvector {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) {μ : K} {v : V} (hv : f v = μ • v) (p : Polynomial K) :
    (Polynomial.aeval f p) v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp [map_add, Polynomial.eval_add, add_smul, ihp, ihq]
  | monomial k a =>
      have hPow : ∀ t : ℕ, (f ^ t) v = (μ ^ t) • v := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
            rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ, mul_comm]
      have hTerm : Polynomial.aeval f (Polynomial.monomial k a) = a • (f ^ k) := by
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [hTerm, Polynomial.eval_monomial, LinearMap.smul_apply, hPow k, smul_smul]

/-- **Shitov Claim 10** (Jordan-block proof over an algebraically closed field `K`):
for every non-scalar matrix `A ∈ Mat_m(K)` (`m ≥ 1`), there exist an integer `δ ≥ 2` and a
polynomial `ψ ∈ K[X]` of degree `≤ δ - 1` such that `P := Polynomial.aeval A ψ` has
`1 ≤ P.rank`, `P.rank * δ ≤ m` (so `P.rank ≤ m / δ`), and `P * P = 0 ∨ P * P = P`. -/
theorem exists_poly_rank_le_div_sq_zero_or_idem {K : Type*} [Field K] [IsAlgClosed K]
    {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin m) (Fin m) K)
    (hNonScalar : ∀ c : K, A ≠ c • (1 : Matrix (Fin m) (Fin m) K)) :
    ∃ (δ : ℕ) (ψ : Polynomial K),
      2 ≤ δ ∧ ψ.natDegree ≤ δ - 1 ∧
        1 ≤ (Polynomial.aeval A ψ).rank ∧
        (Polynomial.aeval A ψ).rank * δ ≤ m ∧
        ((Polynomial.aeval A ψ) * (Polynomial.aeval A ψ) = 0 ∨
          (Polynomial.aeval A ψ) * (Polynomial.aeval A ψ) = Polynomial.aeval A ψ) := by
  classical
  let f : Module.End K (Fin m → K) := A.mulVecLin
  have hDimV : Module.finrank K (Fin m → K) = m := Module.finrank_fin_fun K
  obtain ⟨J⟩ := exists_jordanDecomposition m hDimV f
  have hSumSizes : (∑ b : Fin J.numBlocks, (J.blocks b).blockSize) = m := by
    have hCard := Module.finrank_eq_card_basis J.basis
    rw [hDimV, Fintype.card_sigma] at hCard
    simpa using hCard.symm
  have hNumPos : 0 < J.numBlocks := by
    by_contra hNot
    have hEmpty : IsEmpty (Fin J.numBlocks) := ⟨fun b => hNot (Nat.zero_lt_of_lt b.isLt)⟩
    have hSumZ : (∑ b : Fin J.numBlocks, (J.blocks b).blockSize) = 0 := by simp
    omega
  let bFirst : Fin J.numBlocks := ⟨0, hNumPos⟩
  let eigs : Finset K := Finset.univ.image (fun b : Fin J.numBlocks => (J.blocks b).eigenvalue)
  have hEigsNonempty : eigs.Nonempty :=
    ⟨(J.blocks bFirst).eigenvalue, Finset.mem_image_of_mem _ (Finset.mem_univ bFirst)⟩
  let blocksOf (μ : K) : Finset (Fin J.numBlocks) :=
    Finset.univ.filter (fun b : Fin J.numBlocks => (J.blocks b).eigenvalue = μ)
  have hBlocksNonempty : ∀ μ ∈ eigs, (blocksOf μ).Nonempty := by
    intro μ hμ
    rcases Finset.mem_image.mp hμ with ⟨b, _, rfl⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩
  let maxExp (μ : K) : ℕ :=
    (blocksOf μ).sup (fun b => (J.blocks b).blockSize)
  have hMaxExpPos : ∀ μ ∈ eigs, 1 ≤ maxExp μ := by
    intro μ hμ
    rcases hBlocksNonempty μ hμ with ⟨b, hb⟩
    exact le_trans (J.blocks b).size_pos (Finset.le_sup (f := fun b => (J.blocks b).blockSize) hb)
  have hSizeLeMaxExp : ∀ b : Fin J.numBlocks,
      (J.blocks b).blockSize ≤ maxExp (J.blocks b).eigenvalue := by
    intro b
    refine Finset.le_sup (f := fun b => (J.blocks b).blockSize) ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩
  let maxBlocksOf (μ : K) : Finset (Fin J.numBlocks) :=
    (blocksOf μ).filter (fun b => (J.blocks b).blockSize = maxExp μ)
  have hMaxBlocksNonempty : ∀ μ ∈ eigs, (maxBlocksOf μ).Nonempty := by
    intro μ hμ
    obtain ⟨b, hbMem, hbMax⟩ :=
      Finset.exists_max_image (blocksOf μ) (fun b => (J.blocks b).blockSize) (hBlocksNonempty μ hμ)
    refine ⟨b, Finset.mem_filter.mpr ⟨hbMem, le_antisymm ?_ ?_⟩⟩
    · exact Finset.le_sup (f := fun b => (J.blocks b).blockSize) hbMem
    · exact Finset.sup_le fun b' hb' => hbMax b' hb'
  let countMax (μ : K) : ℕ := (maxBlocksOf μ).card
  obtain ⟨lamStar, hLamStarMem, hLamStarMin⟩ :=
    Finset.exists_min_image eigs countMax hEigsNonempty
  let cCount : ℕ := countMax lamStar
  have hcPos : 1 ≤ cCount := Finset.Nonempty.card_pos (hMaxBlocksNonempty lamStar hLamStarMem)
  let δ : ℕ := ∑ μ ∈ eigs, maxExp μ
  have hcMulDelta : cCount * δ ≤ m := by
    calc
      cCount * δ = ∑ μ ∈ eigs, cCount * maxExp μ := by rw [Finset.mul_sum]
      _ ≤ ∑ μ ∈ eigs, countMax μ * maxExp μ := by
          refine Finset.sum_le_sum fun μ hμ => Nat.mul_le_mul_right _ (hLamStarMin μ hμ)
      _ ≤ ∑ μ ∈ eigs, ∑ b ∈ blocksOf μ, (J.blocks b).blockSize := by
          refine Finset.sum_le_sum fun μ _ => ?_
          calc
            countMax μ * maxExp μ = ∑ b ∈ maxBlocksOf μ, maxExp μ := by
              simp [countMax]
            _ = ∑ b ∈ maxBlocksOf μ, (J.blocks b).blockSize := by
              refine Finset.sum_congr rfl fun b hb => ?_
              exact (Finset.mem_filter.mp hb).2.symm
            _ ≤ ∑ b ∈ blocksOf μ, (J.blocks b).blockSize := by
              refine Finset.sum_le_sum_of_subset fun b hb => (Finset.mem_filter.mp hb).1
      _ = ∑ b : Fin J.numBlocks, (J.blocks b).blockSize := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext b
            simp [blocksOf, eigs]
          · intro μA _ μB _ hNe
            change Disjoint (blocksOf μA) (blocksOf μB)
            rw [Finset.disjoint_left]
            intro b hbA hbB
            have hEqA := (Finset.mem_filter.mp hbA).2
            have hEqB := (Finset.mem_filter.mp hbB).2
            exact hNe (hEqA.symm.trans hEqB)
      _ = m := hSumSizes
  have hDeltaGeTwo : 2 ≤ δ := by
    have hDeltaPos : 1 ≤ δ := by
      have hSub : maxExp lamStar ≤ δ :=
        Finset.single_le_sum (fun μ _ => Nat.zero_le (maxExp μ)) hLamStarMem
      exact le_trans (hMaxExpPos lamStar hLamStarMem) hSub
    by_contra hNotTwo
    have hDeltaOne : δ = 1 := by omega
    have hEraseEmpty : eigs.erase lamStar = ∅ := by
      by_contra hNeEmp
      rcases Finset.nonempty_iff_ne_empty.mpr hNeEmp with ⟨μ, hμErase⟩
      have hμMem : μ ∈ eigs := Finset.mem_of_mem_erase hμErase
      have hμNe : μ ≠ lamStar := Finset.ne_of_mem_erase hμErase
      have hPairSub : ({lamStar, μ} : Finset K) ⊆ eigs := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hLamStarMem
        · rcases Finset.mem_singleton.mp hx' with rfl
          exact hμMem
      have hSumPair : ∑ x ∈ ({lamStar, μ} : Finset K), maxExp x ≤ δ :=
        Finset.sum_le_sum_of_subset hPairSub
      rw [Finset.sum_pair hμNe.symm] at hSumPair
      have hOneA := hMaxExpPos lamStar hLamStarMem
      have hOneB := hMaxExpPos μ hμMem
      omega
    have hMaxOne : maxExp lamStar = 1 := by
      have hEqSum : δ = maxExp lamStar + ∑ μ ∈ eigs.erase lamStar, maxExp μ :=
        (Finset.add_sum_erase eigs maxExp hLamStarMem).symm
      rw [hEraseEmpty, Finset.sum_empty, add_zero] at hEqSum
      omega
    have hAllEig : ∀ b : Fin J.numBlocks, (J.blocks b).eigenvalue = lamStar := by
      intro b
      by_contra hNe
      have hbMem : (J.blocks b).eigenvalue ∈ eigs.erase lamStar :=
        Finset.mem_erase.mpr ⟨hNe, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
      rw [hEraseEmpty] at hbMem
      exact Finset.notMem_empty _ hbMem
    have hAllSize : ∀ b : Fin J.numBlocks, (J.blocks b).blockSize = 1 := by
      intro b
      have hLe := hSizeLeMaxExp b
      rw [hAllEig b, hMaxOne] at hLe
      have hGe := (J.blocks b).size_pos
      omega
    have hfBasis : ∀ idx : (Σ b : Fin J.numBlocks, Fin (J.blocks b).blockSize),
        f (J.basis idx) = lamStar • J.basis idx := by
      rintro ⟨b, ⟨jVal, hjLt⟩⟩
      have hjZ : jVal = 0 := by rw [hAllSize b] at hjLt; omega
      subst hjZ
      simpa [hAllEig b] using J.map_zero b hjLt
    have hfScalar : f = (lamStar • (1 : Matrix (Fin m) (Fin m) K)).mulVecLin := by
      apply J.basis.ext
      intro idx
      rw [hfBasis idx]
      ext i
      simp
    exact hNonScalar lamStar (mulVecLin_injective hfScalar)
  let eStar : ℕ := maxExp lamStar
  have heStarPos : 1 ≤ eStar := hMaxExpPos lamStar hLamStarMem
  let qPoly : Polynomial K :=
    ∏ μ ∈ eigs.erase lamStar, (Polynomial.X - Polynomial.C μ) ^ (maxExp μ)
  have hqEvalNe : qPoly.eval lamStar ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun μ hμ => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm)
  let cInv : K := (qPoly.eval lamStar)⁻¹
  let ψ : Polynomial K :=
    Polynomial.C cInv * (qPoly * (Polynomial.X - Polynomial.C lamStar) ^ (eStar - 1))
  have hqDeg : qPoly.natDegree ≤ ∑ μ ∈ eigs.erase lamStar, maxExp μ := by
    refine le_trans (Polynomial.natDegree_prod_le (eigs.erase lamStar) _) ?_
    refine Finset.sum_le_sum fun μ _ => ?_
    refine le_trans Polynomial.natDegree_pow_le ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
  have hPsiDeg : ψ.natDegree ≤ δ - 1 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hTailDeg : ((Polynomial.X - Polynomial.C lamStar) ^ (eStar - 1)).natDegree ≤ eStar - 1 := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      rw [Polynomial.natDegree_X_sub_C, mul_one]
    have hDeltaSplit : maxExp lamStar + ∑ μ ∈ eigs.erase lamStar, maxExp μ = δ :=
      Finset.add_sum_erase eigs maxExp hLamStarMem
    have hSumLe := Nat.add_le_add hqDeg hTailDeg
    change qPoly.natDegree + ((Polynomial.X - Polynomial.C lamStar) ^ (eStar - 1)).natDegree ≤
      (∑ μ ∈ eigs.erase lamStar, maxExp μ) + (eStar - 1) at hSumLe
    dsimp [eStar] at hTailDeg hSumLe ⊢
    omega
  let g : Module.End K (Fin m → K) := Polynomial.aeval f ψ
  have hgBasis : ∀ (b : Fin J.numBlocks) (j : Fin (J.blocks b).blockSize),
      g (J.basis ⟨b, j⟩) =
        if b ∈ maxBlocksOf lamStar ∧ j.val = eStar - 1 then
          J.basis ⟨b, ⟨0, (J.blocks b).size_pos⟩⟩
        else 0 := by
    intro b j
    by_cases hEigEq : (J.blocks b).eigenvalue = lamStar
    · have hgUnfold : g (J.basis ⟨b, j⟩) =
          cInv • (Polynomial.aeval f qPoly)
            (((f - lamStar • (1 : Module.End K (Fin m → K))) ^ (eStar - 1)) (J.basis ⟨b, j⟩)) := by
        have hSubAeval : Polynomial.aeval f ((Polynomial.X - Polynomial.C lamStar) ^ (eStar - 1)) =
            (f - lamStar • (1 : Module.End K (Fin m → K))) ^ (eStar - 1) := by
          rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one]
        dsimp [g, ψ]
        rw [map_mul, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, hSubAeval]
        simp [Module.End.mul_apply]
      rw [hgUnfold, ← hEigEq, jordan_shift_pow_basis J b (eStar - 1) j, hEigEq]
      have hSizeLeE : (J.blocks b).blockSize ≤ eStar := by
        have hLe := hSizeLeMaxExp b
        rwa [hEigEq] at hLe
      have hjBound : j.val < eStar := lt_of_lt_of_le j.isLt hSizeLeE
      by_cases ht : eStar - 1 ≤ j.val
      · have hjEq : j.val = eStar - 1 := by omega
        have hSizeMax : (J.blocks b).blockSize = eStar := by
          have hGt : eStar - 1 < (J.blocks b).blockSize := hjEq ▸ j.isLt
          omega
        have hbInMax : b ∈ maxBlocksOf lamStar :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hEigEq⟩, hSizeMax⟩
        simp only [ht, ↓reduceDIte]
        have hFinZ : (⟨j.val - (eStar - 1),
            Nat.lt_of_le_of_lt (Nat.sub_le j.val (eStar - 1)) j.isLt⟩ :
            Fin (J.blocks b).blockSize) = ⟨0, (J.blocks b).size_pos⟩ := by
          ext; dsimp; omega
        rw [hFinZ]
        simp only [hbInMax, hjEq, and_self, ↓reduceIte]
        have hEigVec : f (J.basis ⟨b, ⟨0, (J.blocks b).size_pos⟩⟩) =
            lamStar • J.basis ⟨b, ⟨0, (J.blocks b).size_pos⟩⟩ := by
          simpa [hEigEq] using J.map_zero b (J.blocks b).size_pos
        rw [aeval_eigenvector f hEigVec qPoly, smul_smul, inv_mul_cancel₀ hqEvalNe, one_smul]
      · have hNotCond : ¬ (b ∈ maxBlocksOf lamStar ∧ j.val = eStar - 1) := by
          rintro ⟨_, hjEq⟩; omega
        simp [ht, hNotCond]
    · let μ := (J.blocks b).eigenvalue
      have hμErase : μ ∈ eigs.erase lamStar :=
        Finset.mem_erase.mpr ⟨hEigEq, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
      have hqSplit : qPoly = (∏ ν ∈ (eigs.erase lamStar).erase μ,
          (Polynomial.X - Polynomial.C ν) ^ (maxExp ν)) *
            (Polynomial.X - Polynomial.C μ) ^ (maxExp μ) := by
        rw [mul_comm]
        exact (Finset.mul_prod_erase (eigs.erase lamStar) _ hμErase).symm
      let rPoly : Polynomial K :=
        Polynomial.C cInv * ((∏ ν ∈ (eigs.erase lamStar).erase μ,
          (Polynomial.X - Polynomial.C ν) ^ (maxExp ν)) *
            (Polynomial.X - Polynomial.C lamStar) ^ (eStar - 1))
      have hPsiFact : ψ = rPoly * (Polynomial.X - Polynomial.C μ) ^ (maxExp μ) := by
        dsimp [ψ, rPoly]
        rw [hqSplit]
        ring
      have hgZero : g (J.basis ⟨b, j⟩) = 0 := by
        dsimp [g]
        rw [hPsiFact, map_mul, Module.End.mul_apply]
        have hSubAeval : Polynomial.aeval f ((Polynomial.X - Polynomial.C μ) ^ (maxExp μ)) =
            (f - μ • (1 : Module.End K (Fin m → K))) ^ (maxExp μ) := by
          rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one]
        rw [hSubAeval]
        have hKill := jordan_shift_pow_basis J b (maxExp μ) j
        have hNotLe : ¬ (maxExp μ ≤ j.val) :=
          not_le.mpr (lt_of_lt_of_le j.isLt (hSizeLeMaxExp b))
        dsimp [μ] at hKill hNotLe ⊢
        rw [hKill]
        simp [hNotLe]
      have hNotInMax : b ∉ maxBlocksOf lamStar := by
        intro hb
        exact hEigEq (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      rw [hgZero]
      simp [hNotInMax]
  let P : Matrix (Fin m) (Fin m) K := Polynomial.aeval A ψ
  have hPmulVec : P.mulVecLin = g := aeval_mulVecLin A ψ
  have hSqOrIdem : P * P = 0 ∨ P * P = P := by
    by_cases heTwo : 2 ≤ eStar
    · left
      apply mulVecLin_injective
      have hMul : (P * P).mulVecLin = g * g := by
        change mulVecAlgHom K m (P * P) = g * g
        rw [map_mul, ← hPmulVec]
        rfl
      rw [hMul]
      apply J.basis.ext
      rintro ⟨b, j⟩
      rw [Module.End.mul_apply, hgBasis b j]
      split_ifs with hCond
      · rw [hgBasis b ⟨0, (J.blocks b).size_pos⟩]
        have hNeZero : (0 : ℕ) ≠ eStar - 1 := by omega
        simp [hNeZero]
      · simp
    · right
      apply mulVecLin_injective
      have hMul : (P * P).mulVecLin = g * g := by
        change mulVecAlgHom K m (P * P) = g * g
        rw [map_mul, ← hPmulVec]
        rfl
      rw [hMul, hPmulVec]
      apply J.basis.ext
      rintro ⟨b, j⟩
      rw [Module.End.mul_apply, hgBasis b j]
      split_ifs with hCond
      · rw [hgBasis b ⟨0, (J.blocks b).size_pos⟩]
        have hZeroEq : (0 : ℕ) = eStar - 1 := by omega
        simp [hCond.1, hZeroEq]
      · simp
  let subVec : maxBlocksOf lamStar → (Fin m → K) :=
    fun b => J.basis ⟨b.1, ⟨0, (J.blocks b.1).size_pos⟩⟩
  have hSubInj : Function.Injective (fun b : maxBlocksOf lamStar =>
      (⟨b.1, ⟨0, (J.blocks b.1).size_pos⟩⟩ :
        Σ b : Fin J.numBlocks, Fin (J.blocks b).blockSize)) := by
    intro bA bB hEq
    exact Subtype.ext (congrArg Sigma.fst hEq)
  have hSubLinInd : LinearIndependent K subVec :=
    J.basis.linearIndependent.comp _ hSubInj
  have hRangeEq : LinearMap.range g = Submodule.span K (Set.range subVec) := by
    apply le_antisymm
    · rw [LinearMap.range_eq_map, ← J.basis.span_eq, Submodule.map_span_le]
      rintro _ ⟨⟨b, j⟩, rfl⟩
      change g (J.basis ⟨b, j⟩) ∈ Submodule.span K (Set.range subVec)
      rw [hgBasis b j]
      split_ifs with hCond
      · exact Submodule.subset_span ⟨⟨b, hCond.1⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨b, hb⟩, rfl⟩
      have hbSize : (J.blocks b).blockSize = eStar := (Finset.mem_filter.mp hb).2
      have hTopLt : eStar - 1 < (J.blocks b).blockSize := by omega
      refine ⟨J.basis ⟨b, ⟨eStar - 1, hTopLt⟩⟩, ?_⟩
      rw [hgBasis b ⟨eStar - 1, hTopLt⟩]
      simp [hb, subVec]
  have hRankEq : P.rank = cCount := by
    change Module.finrank K (LinearMap.range P.mulVecLin) = cCount
    rw [hPmulVec, hRangeEq, finrank_span_eq_card hSubLinInd, Fintype.card_coe]
  exact ⟨δ, ψ, hDeltaGeTwo, hPsiDeg, hRankEq ▸ hcPos, hRankEq ▸ hcMulDelta, hSqOrIdem⟩

/-- Over a space of dimension `n ≥ 2`, every irreducible matrix set contains a non-scalar matrix. -/
theorem exists_nonScalar_of_irreducible {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) {S : Set (Matrix (Fin n) (Fin n) F)}
    (hIrr : IsIrreducibleMatrixSet F S) :
    ∃ A ∈ S, ∀ c : F, A ≠ c • (1 : Matrix (Fin n) (Fin n) F) := by
  by_contra hAllScalar
  push Not at hAllScalar
  let eZero : Fin n → F := Pi.single ⟨0, by omega⟩ (1 : F)
  have heZeroNe : eZero ≠ 0 := by
    intro hZ
    have hAt : eZero ⟨0, by omega⟩ = 0 := congrFun hZ ⟨0, by omega⟩
    simp [eZero] at hAt
  let W : Submodule F (Fin n → F) := Submodule.span F {eZero}
  have hInv : IsInvariantSubspace F S W := by
    intro A hA v hv
    obtain ⟨c, rfl⟩ := hAllScalar A hA
    have hMul : (c • (1 : Matrix (Fin n) (Fin n) F)).mulVec v = c • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMul]
    exact Submodule.smul_mem W c hv
  have hNeBot : W ≠ ⊥ := by
    intro hBot
    have hIn : eZero ∈ W := Submodule.subset_span (Set.mem_singleton eZero)
    rw [hBot] at hIn
    exact heZeroNe hIn
  have hNeTop : W ≠ ⊤ := by
    intro hTop
    have hDimW : Module.finrank F W = 1 := finrank_span_singleton heZeroNe
    rw [hTop, finrank_top, Module.finrank_fin_fun] at hDimW
    omega
  rcases hIrr W hInv with hBot | hTop
  · exact hNeBot hBot
  · exact hNeTop hTop

/-- Elementary real inequality for `δ ≥ 2`:
`2 - 1 / δ - 2 log₂ δ ≤ - 1 / 2` (with equality at `δ = 2`). -/
theorem two_sub_inv_sub_two_binLog_le_neg_half {δ : ℕ} (hδ : 2 ≤ δ) :
    (2 : ℝ) - 1 / (δ : ℝ) - 2 * binLog (δ : ℝ) ≤ -(1 / 2 : ℝ) := by
  unfold binLog
  have hTwoGt : (1 : ℝ) < 2 := by norm_num
  rcases eq_or_lt_of_le hδ with rfl | hGtTwo
  · push_cast
    rw [Real.logb_self_eq_one hTwoGt]
    norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hGtTwo) with rfl | hGtThree
    · have hLePow : ((2 : ℝ) ^ (3 : ℕ)) ≤ (3 : ℝ) ^ (2 : ℕ) := by norm_num
      have hLogLe := Real.logb_le_logb_of_le hTwoGt (by norm_num) hLePow
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hTwoGt] at hLogLe
      push_cast at hLogLe ⊢
      linarith
    · have hFourLe : (4 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hGtThree)
      have hEqPow : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have hLogGe : (2 : ℝ) ≤ Real.logb 2 (δ : ℝ) := by
        have hLogLe := Real.logb_le_logb_of_le hTwoGt (by norm_num) hFourLe
        rw [hEqPow, Real.logb_pow, Real.logb_self_eq_one hTwoGt] at hLogLe
        push_cast at hLogLe
        linarith
      have hInvNonneg : (0 : ℝ) ≤ 1 / (δ : ℝ) := by positivity
      linarith

/-- **Sharpened Initialization (Shitov Claim 11 with `- n / 2` Saving)**:
for every irreducible subset `S ⊆ Mat_n(K)` (`n ≥ 2`) over an algebraically closed field `K`,
there exist a word-length budget `lam : ℕ` and a square-zero matrix `H ∈ wordSpan K S lam` of
rank `ρ = H.rank ≥ 1` such that either:
* `ρ = 1 ∧ lam ≤ 2 * n - 1`, or
* `2 ≤ ρ ∧ 2 * ρ ≤ n ∧ (lam : ℝ) * (ρ : ℝ) + 2 * (n : ℝ) * binLog (ρ : ℝ) ≤ 2 * (n : ℝ) * binLog (n : ℝ) - (n : ℝ) / 2`. -/
theorem exists_initial_squareZero_sharpened {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (hn : 2 ≤ n) {S : Set (Matrix (Fin n) (Fin n) K)}
    (hIrr : IsIrreducibleMatrixSet K S) :
    ∃ (lam : ℕ) (H : Matrix (Fin n) (Fin n) K),
      H ∈ wordSpan K S lam ∧ H * H = 0 ∧ 1 ≤ H.rank ∧
        ((H.rank = 1 ∧ lam ≤ 2 * n - 1) ∨
          (2 ≤ H.rank ∧ 2 * H.rank ≤ n ∧
            (lam : ℝ) * (H.rank : ℝ) + 2 * (n : ℝ) * binLog (H.rank : ℝ) ≤
              2 * (n : ℝ) * binLog (n : ℝ) - (n : ℝ) / 2)) := by
  classical
  obtain ⟨A, hA, hNonScalar⟩ := exists_nonScalar_of_irreducible hn hIrr
  obtain ⟨δ, ψ, hDeltaGeTwo, hPsiDeg, hPRankPos, hPRankMulLe, hPSqOrIdem⟩ :=
    exists_poly_rank_le_div_sq_zero_or_idem (by omega) A hNonScalar
  let P : Matrix (Fin n) (Fin n) K := Polynomial.aeval A ψ
  change 1 ≤ P.rank at hPRankPos
  change P.rank * δ ≤ n at hPRankMulLe
  have hPmem : P ∈ wordSpan K S (δ - 1) := by
    have hAspan : A ∈ wordSpan K S 1 := subset_wordSpan_one K S hA
    simpa [Nat.mul_one] using aeval_mem_wordSpan_mul S hAspan ψ hPsiDeg
  have hDeltaLeN : δ ≤ n := by
    calc
      δ = 1 * δ := (Nat.one_mul δ).symm
      _ ≤ P.rank * δ := Nat.mul_le_mul_right δ hPRankPos
      _ ≤ n := hPRankMulLe
  have hUnified : ∃ (lam : ℕ) (H : Matrix (Fin n) (Fin n) K),
      H ∈ wordSpan K S lam ∧ H * H = 0 ∧ 1 ≤ H.rank ∧ H.rank * δ ≤ n ∧ lam ≤ 2 * δ - 1 := by
    rcases hPSqOrIdem with hPSqZ | hPIdem
    · exact ⟨δ - 1, P, hPmem, hPSqZ, hPRankPos, hPRankMulLe, by omega⟩
    · change P * P = P at hPIdem
      let W : Submodule K (Fin n → K) := LinearMap.range P.mulVecLin
      have hWneBot : W ≠ ⊥ := by
        intro hBot
        have hDim : P.rank = 0 := by
          change Module.finrank K W = 0
          rw [hBot, finrank_bot]
        omega
      have hWneTop : W ≠ ⊤ := by
        intro hTop
        have hDim : P.rank = n := by
          change Module.finrank K W = n
          rw [hTop, finrank_top, Module.finrank_fin_fun]
        have hTwoMul : P.rank * 2 ≤ P.rank * δ := Nat.mul_le_mul_left P.rank hDeltaGeTwo
        omega
      have hNotInv : ¬ IsInvariantSubspace K S W := by
        intro hInv
        rcases hIrr W hInv with hBot | hTop
        · exact hWneBot hBot
        · exact hWneTop hTop
      unfold IsInvariantSubspace at hNotInv
      push Not at hNotInv
      rcases hNotInv with ⟨B, hB, v, hvW, hBvNotW⟩
      rcases hvW with ⟨u, rfl⟩
      let H : Matrix (Fin n) (Fin n) K := (1 - P) * B * P
      have hHneZero : H ≠ 0 := by
        intro hHz
        have hVecZ : H.mulVec u = 0 := by simp [hHz]
        have hExpand : H.mulVec u = B.mulVec (P.mulVec u) - P.mulVec (B.mulVec (P.mulVec u)) := by
          dsimp [H]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
            ← Matrix.mulVec_mulVec]
        rw [hExpand, sub_eq_zero] at hVecZ
        exact hBvNotW ⟨B.mulVec (P.mulVec u), hVecZ.symm⟩
      have hHrankPos : 1 ≤ H.rank := by
        by_contra hNotPos
        have hRankZ : H.rank = 0 := by omega
        change Module.finrank K (LinearMap.range H.mulVecLin) = 0 at hRankZ
        have hBot := Submodule.finrank_eq_zero.mp hRankZ
        have hAllZ : H.mulVecLin = 0 := LinearMap.range_eq_bot.mp hBot
        exact hHneZero (mulVecLin_injective (by simpa using hAllZ))
      have hHsq : H * H = 0 := by
        have hPkill : P * (1 - P) = 0 := by
          rw [mul_sub, mul_one, hPIdem, sub_self]
        calc
          H * H = ((1 - P) * B) * (P * (1 - P)) * (B * P) := by
            dsimp [H]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPkill, mul_zero, zero_mul]
      have hHrankLeP : H.rank ≤ P.rank := Matrix.rank_mul_le_right ((1 - P) * B) P
      have hHmem : H ∈ wordSpan K S (2 * δ - 1) := by
        have hOneMinusP : (1 : Matrix (Fin n) (Fin n) K) - P ∈ wordSpan K S (δ - 1) :=
          Submodule.sub_mem _ (one_mem_wordSpan K S (δ - 1)) hPmem
        have hBspan : B ∈ wordSpan K S 1 := subset_wordSpan_one K S hB
        have hProd := mul_mem_wordSpan K S (mul_mem_wordSpan K S hOneMinusP hBspan) hPmem
        have hEqLen : δ - 1 + 1 + (δ - 1) = 2 * δ - 1 := by omega
        rwa [hEqLen] at hProd
      exact ⟨2 * δ - 1, H, hHmem, hHsq, hHrankPos,
        le_trans (Nat.mul_le_mul_right δ hHrankLeP) hPRankMulLe, le_rfl⟩
  rcases hUnified with ⟨lam, H, hHmem, hHsq, hHpos, hHmulLe, hLamLe⟩
  refine ⟨lam, H, hHmem, hHsq, hHpos, ?_⟩
  rcases eq_or_lt_of_le hHpos with hRankOne | hRankGtOne
  · left
    exact ⟨hRankOne.symm, by omega⟩
  · right
    have hRankGeTwo : 2 ≤ H.rank := Nat.succ_le_of_lt hRankGtOne
    have hTwoRhoLe : 2 * H.rank ≤ n := by
      calc
        2 * H.rank = H.rank * 2 := Nat.mul_comm _ _
        _ ≤ H.rank * δ := Nat.mul_le_mul_left H.rank hDeltaGeTwo
        _ ≤ n := hHmulLe
    refine ⟨hRankGeTwo, hTwoRhoLe, ?_⟩
    have hDeltaPosR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
    have hNPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hRhoPosR : (0 : ℝ) < (H.rank : ℝ) := by exact_mod_cast (by omega : 0 < H.rank)
    have hRhoLeDiv : (H.rank : ℝ) ≤ (n : ℝ) / (δ : ℝ) := by
      rw [le_div_iff₀ hDeltaPosR]
      exact_mod_cast hHmulLe
    have hLamLeR : (lam : ℝ) ≤ 2 * (δ : ℝ) - 1 := by
      have hNat : lam + 1 ≤ 2 * δ := by omega
      have hReal : (lam : ℝ) + 1 ≤ 2 * (δ : ℝ) := by exact_mod_cast hNat
      linarith
    have hTwoDeltaNonneg : (0 : ℝ) ≤ 2 * (δ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hDeltaGeTwo
      linarith
    have hLogRhoLe : binLog (H.rank : ℝ) ≤ binLog (n : ℝ) - binLog (δ : ℝ) := by
      unfold binLog
      have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) hRhoPosR hRhoLeDiv
      rwa [Real.logb_div (ne_of_gt hNPosR) (ne_of_gt hDeltaPosR)] at hLe
    have hTermOne : (lam : ℝ) * (H.rank : ℝ) ≤ (2 * (δ : ℝ) - 1) * ((n : ℝ) / (δ : ℝ)) :=
      mul_le_mul hLamLeR hRhoLeDiv (le_of_lt hRhoPosR) hTwoDeltaNonneg
    have hTermOneEq : (2 * (δ : ℝ) - 1) * ((n : ℝ) / (δ : ℝ)) = (n : ℝ) * (2 - 1 / (δ : ℝ)) := by
      field_simp [ne_of_gt hDeltaPosR]
    have hKey := two_sub_inv_sub_two_binLog_le_neg_half hDeltaGeTwo
    have hMulKey : (n : ℝ) * (2 - 1 / (δ : ℝ) - 2 * binLog (δ : ℝ)) ≤ (n : ℝ) * (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hKey (le_of_lt hNPosR)
    have hTermTwo : 2 * (n : ℝ) * binLog (H.rank : ℝ) ≤
        2 * (n : ℝ) * (binLog (n : ℝ) - binLog (δ : ℝ)) :=
      mul_le_mul_of_nonneg_left hLogRhoLe (by positivity)
    linarith

end Claims10And11

section Claims12And13

/-- **Shitov Claim 12** (constructive orthogonal-pair witness over `[IsAlgClosed K]`):
for every matrix `A' ∈ Mat_ρ(K)`, there exist a scalar `μ : K` and square matrices
`P, Q ∈ Mat_ρ(K)` satisfying `P * Q = 0` and `(A' - μ • 1).rank ≤ 2 * (P * A' * Q).rank`. -/
theorem exists_orth_pair_for_scalar_shift {K : Type*} [Field K] [IsAlgClosed K]
    {ρ : ℕ} (A' : Matrix (Fin ρ) (Fin ρ) K) :
    ∃ (μ : K) (P Q : Matrix (Fin ρ) (Fin ρ) K),
      P * Q = 0 ∧ (A' - μ • (1 : Matrix (Fin ρ) (Fin ρ) K)).rank ≤ 2 * (P * A' * Q).rank := by
  classical
  rcases Nat.eq_zero_or_pos ρ with rfl | hRhoPos
  · refine ⟨0, 0, 0, by simp, ?_⟩
    have hLe : (A' - (0 : K) • (1 : Matrix (Fin 0) (Fin 0) K)).rank ≤ 0 := by
      simpa using Matrix.rank_le_card_width (A' - (0 : K) • (1 : Matrix (Fin 0) (Fin 0) K))
    omega
  · let f : Module.End K (Fin ρ → K) := A'.mulVecLin
    have hDimV : Module.finrank K (Fin ρ → K) = ρ := Module.finrank_fin_fun K
    obtain ⟨J⟩ := exists_jordanDecomposition ρ hDimV f
    have hSumSizes : (∑ b : Fin J.numBlocks, (J.blocks b).blockSize) = ρ := by
      have hCard := Module.finrank_eq_card_basis J.basis
      rw [hDimV, Fintype.card_sigma] at hCard
      simpa using hCard.symm
    have hNumPos : 0 < J.numBlocks := by
      by_contra hNot
      have hEmpty : IsEmpty (Fin J.numBlocks) := ⟨fun b => hNot (Nat.zero_lt_of_lt b.isLt)⟩
      have hSumZ : (∑ b : Fin J.numBlocks, (J.blocks b).blockSize) = 0 := by simp
      omega
    let bFirst : Fin J.numBlocks := ⟨0, hNumPos⟩
    let blocksOf (μ : K) : Finset (Fin J.numBlocks) :=
      Finset.univ.filter (fun b : Fin J.numBlocks => (J.blocks b).eigenvalue = μ)
    let eigCount (μ : K) : ℕ := (blocksOf μ).card
    let eigs : Finset K := Finset.univ.image (fun b : Fin J.numBlocks => (J.blocks b).eigenvalue)
    have hEigsNonempty : eigs.Nonempty :=
      ⟨(J.blocks bFirst).eigenvalue, Finset.mem_image_of_mem _ (Finset.mem_univ bFirst)⟩
    obtain ⟨μStar, hμStarMem, hμStarMax⟩ :=
      Finset.exists_max_image eigs eigCount hEigsNonempty
    let k : ℕ := eigCount μStar
    have hkPos : 1 ≤ k := by
      rcases Finset.mem_image.mp hμStarMem with ⟨b, _, rfl⟩
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩
    have hCountLeK : ∀ b : Fin J.numBlocks, eigCount (J.blocks b).eigenvalue ≤ k :=
      fun b => hμStarMax _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    -- 1. Rank-nullity gives `(A' - μStar • 1).rank + k ≤ ρ`:
    have hShiftRankAddK : (A' - μStar • (1 : Matrix (Fin ρ) (Fin ρ) K)).rank + k ≤ ρ := by
      let gShift : Module.End K (Fin ρ → K) :=
        (A' - μStar • (1 : Matrix (Fin ρ) (Fin ρ) K)).mulVecLin
      have hRN := LinearMap.finrank_range_add_finrank_ker gShift
      rw [hDimV] at hRN
      let kerVec : blocksOf μStar → LinearMap.ker gShift := fun b =>
        ⟨J.basis ⟨b.1, ⟨0, (J.blocks b.1).size_pos⟩⟩, by
          rw [LinearMap.mem_ker]
          have hEig : (J.blocks b.1).eigenvalue = μStar := (Finset.mem_filter.mp b.2).2
          have hMap := J.map_zero b.1 (J.blocks b.1).size_pos
          rw [hEig] at hMap
          change (A' - μStar • (1 : Matrix (Fin ρ) (Fin ρ) K)).mulVec
              (J.basis ⟨b.1, ⟨0, (J.blocks b.1).size_pos⟩⟩) = 0
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          exact sub_eq_zero.mpr hMap⟩
      have hKerInj : Function.Injective (fun b : blocksOf μStar =>
          (⟨b.1, ⟨0, (J.blocks b.1).size_pos⟩⟩ :
            Σ b : Fin J.numBlocks, Fin (J.blocks b).blockSize)) := by
        intro bA bB hEq
        exact Subtype.ext (congrArg Sigma.fst hEq)
      have hKerValLinInd : LinearIndependent K (fun b : blocksOf μStar => (kerVec b : Fin ρ → K)) :=
        J.basis.linearIndependent.comp _ hKerInj
      have hKerLinInd : LinearIndependent K kerVec := by
        rw [Fintype.linearIndependent_iff] at hKerValLinInd ⊢
        intro coeff hZ
        apply hKerValLinInd coeff
        have hVal := congrArg Subtype.val hZ
        simpa using hVal
      have hkLeKer : k ≤ Module.finrank K (LinearMap.ker gShift) := by
        have hCardLe := hKerLinInd.fintype_card_le_finrank
        rwa [Fintype.card_coe] at hCardLe
      change Module.finrank K (LinearMap.range gShift) + k ≤ ρ
      omega
    -- 2. Rainbow grouping `groupOf : Fin J.numBlocks → Fin k` (injective on eigenvalues per group):
    let prevSame (b : Fin J.numBlocks) : Finset (Fin J.numBlocks) :=
      Finset.univ.filter (fun b' : Fin J.numBlocks =>
        b' < b ∧ (J.blocks b').eigenvalue = (J.blocks b).eigenvalue)
    have hPrevLtK : ∀ b : Fin J.numBlocks, (prevSame b).card < k := by
      intro b
      have hSSub : prevSame b ⊂ blocksOf (J.blocks b).eigenvalue := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun b' hb' => Finset.mem_filter.mpr
            ⟨Finset.mem_univ b', (Finset.mem_filter.mp hb').2.2⟩, ?_⟩
        intro hEq
        have hbIn : b ∈ blocksOf (J.blocks b).eigenvalue :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩
        rw [← hEq] at hbIn
        exact lt_irrefl b (Finset.mem_filter.mp hbIn).2.1
      exact lt_of_lt_of_le (Finset.card_lt_card hSSub) (hCountLeK b)
    let groupOf (b : Fin J.numBlocks) : Fin k := ⟨(prevSame b).card, hPrevLtK b⟩
    have hRainbow : ∀ {bA bB : Fin J.numBlocks},
        groupOf bA = groupOf bB → bA ≠ bB →
          (J.blocks bA).eigenvalue ≠ (J.blocks bB).eigenvalue := by
      intro bA bB hGrp hNe hEigEq
      have hCardEq : (prevSame bA).card = (prevSame bB).card := congrArg Fin.val hGrp
      rcases lt_or_gt_of_ne hNe with hLt | hGt
      · have hSSub : prevSame bA ⊂ prevSame bB := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun b' hb' => ?_, ?_⟩
          · have hF := (Finset.mem_filter.mp hb').2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ b', lt_trans hF.1 hLt, hF.2.trans hEigEq⟩
          · intro hEqSet
            have hbAin : bA ∈ prevSame bB :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ bA, hLt, hEigEq⟩
            rw [← hEqSet] at hbAin
            exact lt_irrefl bA (Finset.mem_filter.mp hbAin).2.1
        exact ne_of_lt (Finset.card_lt_card hSSub) hCardEq
      · have hSSub : prevSame bB ⊂ prevSame bA := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun b' hb' => ?_, ?_⟩
          · have hF := (Finset.mem_filter.mp hb').2
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ b', lt_trans hF.1 hGt, hF.2.trans hEigEq.symm⟩
          · intro hEqSet
            have hbBin : bB ∈ prevSame bA :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ bB, hGt, hEigEq.symm⟩
            rw [← hEqSet] at hbBin
            exact lt_irrefl bB (Finset.mem_filter.mp hbBin).2.1
        exact ne_of_lt (Finset.card_lt_card hSSub) hCardEq.symm
    -- 3. Odd-sized blocks per group and total pair index type `PairIdx`:
    let oddSet (t : Fin k) : Finset (Fin J.numBlocks) :=
      Finset.univ.filter (fun b : Fin J.numBlocks =>
        groupOf b = t ∧ (J.blocks b).blockSize % 2 = 1)
    let numOdd (t : Fin k) : ℕ := Fintype.card (oddSet t)
    let eOdd (t : Fin k) : Fin (numOdd t) ≃ oddSet t := (Fintype.equivFin (oddSet t)).symm
    let PairIdx : Type :=
      (Σ b : Fin J.numBlocks, Fin ((J.blocks b).blockSize / 2)) ⊕
        (Σ t : Fin k, Fin (numOdd t / 2))
    let R : ℕ := Fintype.card PairIdx
    let ePair : Fin R ≃ PairIdx := (Fintype.equivFin PairIdx).symm
    have hRFormula : R = (∑ b : Fin J.numBlocks, (J.blocks b).blockSize / 2) +
        (∑ t : Fin k, numOdd t / 2) := by
      dsimp [R, PairIdx]
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
      simp
    have hSumNumOdd : (∑ t : Fin k, numOdd t) =
        ∑ b : Fin J.numBlocks, (J.blocks b).blockSize % 2 := by
      have hCardEq : ∀ t : Fin k, numOdd t = (oddSet t).card := fun t => Fintype.card_coe (oddSet t)
      simp_rw [hCardEq]
      have hBiU : (Finset.univ.biUnion oddSet).card = ∑ t : Fin k, (oddSet t).card := by
        refine Finset.card_biUnion fun tA _ tB _ hNe => ?_
        change Disjoint (oddSet tA) (oddSet tB)
        rw [Finset.disjoint_left]
        intro b hbA hbB
        exact hNe ((Finset.mem_filter.mp hbA).2.1.symm.trans (Finset.mem_filter.mp hbB).2.1)
      have hUnionEq : Finset.univ.biUnion oddSet =
          Finset.univ.filter (fun b : Fin J.numBlocks => (J.blocks b).blockSize % 2 = 1) := by
        ext b
        simp [oddSet]
      rw [← hBiU, hUnionEq]
      calc
        (Finset.univ.filter (fun b : Fin J.numBlocks => (J.blocks b).blockSize % 2 = 1)).card
            = ∑ b : Fin J.numBlocks, (if (J.blocks b).blockSize % 2 = 1 then 1 else 0) := by
              rw [Finset.card_filter]
        _ = ∑ b : Fin J.numBlocks, (J.blocks b).blockSize % 2 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hMod : (J.blocks b).blockSize % 2 = 0 ∨ (J.blocks b).blockSize % 2 = 1 :=
                Nat.mod_two_eq_zero_or_one _
              rcases hMod with hZ | hO
              · simp [hZ]
              · simp [hO]
    have hRhoDecomp : ρ = 2 * (∑ b : Fin J.numBlocks, (J.blocks b).blockSize / 2) +
        (∑ t : Fin k, numOdd t) := by
      rw [hSumNumOdd, Finset.mul_sum, ← Finset.sum_add_distrib]
      conv_lhs => rw [← hSumSizes]
      refine Finset.sum_congr rfl fun b _ => (Nat.div_add_mod ((J.blocks b).blockSize) 2).symm
    have hTwoRLeRho : 2 * R ≤ ρ := by
      have hOddLe : 2 * (∑ t : Fin k, numOdd t / 2) ≤ ∑ t : Fin k, numOdd t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ => Nat.mul_div_le (numOdd t) 2
      omega
    have hRhoLeTwoRAddK : ρ ≤ 2 * R + k := by
      have hOddUpper : (∑ t : Fin k, numOdd t) ≤ 2 * (∑ t : Fin k, numOdd t / 2) + k := by
        have hStep : (∑ t : Fin k, numOdd t) ≤ ∑ t : Fin k, (2 * (numOdd t / 2) + 1) :=
          Finset.sum_le_sum fun t _ => by omega
        have hEval : (∑ t : Fin k, (2 * (numOdd t / 2) + 1)) =
            2 * (∑ t : Fin k, numOdd t / 2) + k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        omega
      omega
    have hRLeRho : R ≤ ρ := by omega
    -- 4. Functional/vector pairs `(phiOf p, vecOf p)` and nonzero diagonal scalars `cOf p`:
    let idxType := Σ b : Fin J.numBlocks, Fin (J.blocks b).blockSize
    let phiOf : PairIdx → ((Fin ρ → K) →ₗ[K] K)
      | Sum.inl ⟨b, a⟩ =>
          if hEven : (J.blocks b).blockSize % 2 = 0 then
            J.basis.coord ⟨b, ⟨2 * a.val, by omega⟩⟩
          else
            J.basis.coord ⟨b, ⟨2 * a.val + 1, by omega⟩⟩
      | Sum.inr ⟨t, r⟩ =>
          let bL := (eOdd t ⟨2 * r.val, by omega⟩).1
          let bR := (eOdd t ⟨2 * r.val + 1, by omega⟩).1
          J.basis.coord ⟨bL, ⟨0, (J.blocks bL).size_pos⟩⟩ -
            J.basis.coord ⟨bR, ⟨0, (J.blocks bR).size_pos⟩⟩
    let vecOf : PairIdx → (Fin ρ → K)
      | Sum.inl ⟨b, a⟩ =>
          if hEven : (J.blocks b).blockSize % 2 = 0 then
            J.basis ⟨b, ⟨2 * a.val + 1, by omega⟩⟩
          else
            J.basis ⟨b, ⟨2 * a.val + 2, by omega⟩⟩
      | Sum.inr ⟨t, r⟩ =>
          let bL := (eOdd t ⟨2 * r.val, by omega⟩).1
          let bR := (eOdd t ⟨2 * r.val + 1, by omega⟩).1
          J.basis ⟨bL, ⟨0, (J.blocks bL).size_pos⟩⟩ +
            J.basis ⟨bR, ⟨0, (J.blocks bR).size_pos⟩⟩
    let cOf : PairIdx → K
      | Sum.inl _ => 1
      | Sum.inr ⟨t, r⟩ =>
          let bL := (eOdd t ⟨2 * r.val, by omega⟩).1
          let bR := (eOdd t ⟨2 * r.val + 1, by omega⟩).1
          (J.blocks bL).eigenvalue - (J.blocks bR).eigenvalue
    have hcOfNe : ∀ p : PairIdx, cOf p ≠ 0 := by
      rintro (⟨b, a⟩ | ⟨t, r⟩)
      · exact one_ne_zero
      · dsimp [cOf]
        let sL := eOdd t ⟨2 * r.val, by omega⟩
        let sR := eOdd t ⟨2 * r.val + 1, by omega⟩
        have hsNe : sL ≠ sR := fun h => by
          have hFin := eOdd t |>.injective h
          have hVal := congrArg Fin.val hFin
          dsimp at hVal
          omega
        have hbNe : sL.1 ≠ sR.1 := fun h => hsNe (Subtype.ext h)
        have hGrpL : groupOf sL.1 = t := (Finset.mem_filter.mp sL.2).2.1
        have hGrpR : groupOf sR.1 = t := (Finset.mem_filter.mp sR.2).2.1
        exact sub_ne_zero.mpr (hRainbow (hGrpL.trans hGrpR.symm) hbNe)
    have hCoordSelf : ∀ idxA idxB : idxType,
        J.basis.coord idxA (J.basis idxB) = if idxA = idxB then (1 : K) else 0 := by
      intro idxA idxB
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
    have hCoordDiffBlock : ∀ {bA bB : Fin J.numBlocks} (hNe : bA ≠ bB)
        (jA : Fin (J.blocks bA).blockSize) (jB : Fin (J.blocks bB).blockSize),
        J.basis.coord ⟨bA, jA⟩ (J.basis ⟨bB, jB⟩) = 0 := by
      intro bA bB hNe jA jB
      rw [hCoordSelf]
      have hIdxNe : (⟨bA, jA⟩ : idxType) ≠ ⟨bB, jB⟩ := fun h => hNe (congrArg Sigma.fst h)
      simp [hIdxNe]
    have hCoordSameBlock : ∀ (b : Fin J.numBlocks) (jA jB : Fin (J.blocks b).blockSize),
        J.basis.coord ⟨b, jA⟩ (J.basis ⟨b, jB⟩) = if jA.val = jB.val then (1 : K) else 0 := by
      intro b jA jB
      rw [hCoordSelf]
      by_cases hEq : jA.val = jB.val
      · have hFin : jA = jB := Fin.ext hEq
        subst hFin; simp
      · have hIdxNe : (⟨b, jA⟩ : idxType) ≠ ⟨b, jB⟩ := fun h =>
          hEq (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        simp [hEq, hIdxNe]
    -- Orthogonality `phiOf p (vecOf q) = 0`:
    have hPhiVecZero : ∀ p q : PairIdx, phiOf p (vecOf q) = 0 := by
      rintro (⟨bA, aA⟩ | ⟨tA, rA⟩) (⟨bB, aB⟩ | ⟨tB, rB⟩)
      · -- `inl` vs `inl`:
        dsimp [phiOf, vecOf]
        by_cases hEqB : bA = bB
        · subst hEqB
          by_cases hEven : (J.blocks bA).blockSize % 2 = 0
          · simp only [hEven, ↓reduceDIte, hCoordSameBlock]
            have hParity : 2 * aA.val ≠ 2 * aB.val + 1 := by omega
            simp [hParity]
          · simp only [hEven, ↓reduceDIte, hCoordSameBlock]
            have hParity : 2 * aA.val ≠ 2 * aB.val + 1 := by omega
            simp [hParity]
        · split_ifs <;> exact hCoordDiffBlock hEqB _ _
      · -- `inl` vs `inr`:
        dsimp [phiOf, vecOf]
        rw [map_add]
        by_cases hEven : (J.blocks bA).blockSize % 2 = 0
        · simp only [hEven, ↓reduceDIte]
          -- `bA` has even size, whereas `inr` blocks lie in `oddSet tB` (odd size), so `bA ≠ bL, bR`!
          have hNeL : bA ≠ (eOdd tB ⟨2 * rB.val, by omega⟩).1 := by
            intro hEq
            have hOdd := (Finset.mem_filter.mp (eOdd tB ⟨2 * rB.val, by omega⟩).2).2.2
            rw [← hEq] at hOdd; omega
          have hNeR : bA ≠ (eOdd tB ⟨2 * rB.val + 1, by omega⟩).1 := by
            intro hEq
            have hOdd := (Finset.mem_filter.mp (eOdd tB ⟨2 * rB.val + 1, by omega⟩).2).2.2
            rw [← hEq] at hOdd; omega
          rw [hCoordDiffBlock hNeL, hCoordDiffBlock hNeR, add_zero]
        · simp only [hEven, ↓reduceDIte]
          have hZeroTerm : ∀ bO : Fin J.numBlocks,
              J.basis.coord ⟨bA, ⟨2 * aA.val + 1, by omega⟩⟩
                (J.basis ⟨bO, ⟨0, (J.blocks bO).size_pos⟩⟩) = 0 := by
            intro bO
            by_cases hEq : bA = bO
            · subst hEq
              rw [hCoordSameBlock]
              simp
            · exact hCoordDiffBlock hEq _ _
          rw [hZeroTerm, hZeroTerm, add_zero]
      · -- `inr` vs `inl`:
        dsimp [phiOf, vecOf]
        have hZeroTerm : ∀ (sO : oddSet tA),
            J.basis.coord ⟨sO.1, ⟨0, (J.blocks sO.1).size_pos⟩⟩
              (if hEven : (J.blocks bB).blockSize % 2 = 0 then
                J.basis ⟨bB, ⟨2 * aB.val + 1, by omega⟩⟩
              else
                J.basis ⟨bB, ⟨2 * aB.val + 2, by omega⟩⟩) = 0 := by
          intro sO
          by_cases hEven : (J.blocks bB).blockSize % 2 = 0
          · simp only [hEven, ↓reduceDIte]
            have hNe : sO.1 ≠ bB := by
              intro hEq
              have hOdd := (Finset.mem_filter.mp sO.2).2.2
              rw [hEq] at hOdd; omega
            exact hCoordDiffBlock hNe _ _
          · simp only [hEven, ↓reduceDIte]
            by_cases hEq : sO.1 = bB
            · cases sO with | mk bO hbO =>
              dsimp at hEq ⊢
              subst hEq
              rw [hCoordSameBlock]
              simp
            · exact hCoordDiffBlock hEq _ _
        rw [hZeroTerm, hZeroTerm, sub_zero]
      · -- `inr` vs `inr`:
        dsimp [phiOf, vecOf]
        let sAL := eOdd tA ⟨2 * rA.val, by omega⟩
        let sAR := eOdd tA ⟨2 * rA.val + 1, by omega⟩
        let sBL := eOdd tB ⟨2 * rB.val, by omega⟩
        let sBR := eOdd tB ⟨2 * rB.val + 1, by omega⟩
        change (J.basis.coord ⟨sAL.1, _⟩ - J.basis.coord ⟨sAR.1, _⟩)
            (J.basis ⟨sBL.1, _⟩ + J.basis ⟨sBR.1, _⟩) = 0
        rw [LinearMap.sub_apply, map_add, map_add]
        by_cases hT : tA = tB
        · subst hT
          by_cases hR : rA = rB
          · subst hR
            have hNeLR : sAL.1 ≠ sAR.1 := by
              intro hEq
              have hSub : sAL = sAR := Subtype.ext hEq
              have hFin := (eOdd tA).injective hSub
              have hVal := congrArg Fin.val hFin
              dsimp at hVal; omega
            rw [hCoordSameBlock, hCoordDiffBlock hNeLR, hCoordDiffBlock hNeLR.symm, hCoordSameBlock]
            simp
          · have hValNe : rA.val ≠ rB.val := fun h => hR (Fin.ext h)
            have hDisj : ∀ (uA uB : Fin (numOdd tA)),
                (uA.val = 2 * rA.val ∨ uA.val = 2 * rA.val + 1) →
                (uB.val = 2 * rB.val ∨ uB.val = 2 * rB.val + 1) →
                (eOdd tA uA).1 ≠ (eOdd tA uB).1 := by
              intro uA uB huA huB hEq
              have hFin : uA = uB := (eOdd tA).injective (Subtype.ext hEq)
              have hVal := congrArg Fin.val hFin
              omega
            rw [hCoordDiffBlock (hDisj _ _ (Or.inl rfl) (Or.inl rfl)),
              hCoordDiffBlock (hDisj _ _ (Or.inl rfl) (Or.inr rfl)),
              hCoordDiffBlock (hDisj _ _ (Or.inr rfl) (Or.inl rfl)),
              hCoordDiffBlock (hDisj _ _ (Or.inr rfl) (Or.inr rfl))]
            simp
        · have hDiffGrp : ∀ (sA : oddSet tA) (sB : oddSet tB), sA.1 ≠ sB.1 := by
            intro sA sB hEq
            have hGA := (Finset.mem_filter.mp sA.2).2.1
            have hGB := (Finset.mem_filter.mp sB.2).2.1
            rw [hEq] at hGA
            exact hT (hGA.symm.trans hGB)
          rw [hCoordDiffBlock (hDiffGrp sAL sBL), hCoordDiffBlock (hDiffGrp sAL sBR),
            hCoordDiffBlock (hDiffGrp sAR sBL), hCoordDiffBlock (hDiffGrp sAR sBR)]
          simp
    -- Diagonalized `A'`-pairing `phiOf p (A'.mulVec (vecOf q)) = if p = q then cOf p else 0`:
    have hPhiAVec : ∀ p q : PairIdx,
        phiOf p (A'.mulVec (vecOf q)) = if p = q then cOf p else 0 := by
      have hfSucc : ∀ (b : Fin J.numBlocks) (mVal : ℕ) (hm : mVal + 1 < (J.blocks b).blockSize),
          A'.mulVec (J.basis ⟨b, ⟨mVal + 1, hm⟩⟩) =
            J.basis ⟨b, ⟨mVal, Nat.lt_of_succ_lt hm⟩⟩ +
              (J.blocks b).eigenvalue • J.basis ⟨b, ⟨mVal + 1, hm⟩⟩ :=
        fun b mVal hm => J.map_succ b mVal hm
      have hfZero : ∀ (b : Fin J.numBlocks),
          A'.mulVec (J.basis ⟨b, ⟨0, (J.blocks b).size_pos⟩⟩) =
            (J.blocks b).eigenvalue • J.basis ⟨b, ⟨0, (J.blocks b).size_pos⟩⟩ :=
        fun b => J.map_zero b (J.blocks b).size_pos
      rintro (⟨bA, aA⟩ | ⟨tA, rA⟩) (⟨bB, aB⟩ | ⟨tB, rB⟩)
      · -- `inl` vs `inl`:
        dsimp [phiOf, vecOf, cOf]
        by_cases hEqB : bA = bB
        · subst hEqB
          by_cases hEven : (J.blocks bA).blockSize % 2 = 0
          · simp only [hEven, ↓reduceDIte]
            rw [hfSucc bA (2 * aB.val) (by omega), map_add, map_smul, smul_eq_mul,
              hCoordSameBlock, hCoordSameBlock]
            have hNeOdd : 2 * aA.val ≠ 2 * aB.val + 1 := by omega
            simp only [hNeOdd, ↓reduceIte, mul_zero, add_zero]
            by_cases hEqA : aA = aB
            · subst hEqA; simp
            · have hValNe : aA.val ≠ aB.val := fun h => hEqA (Fin.ext h)
              have hSumNe : (Sum.inl ⟨bA, aA⟩ : PairIdx) ≠ Sum.inl ⟨bA, aB⟩ :=
                fun h => hEqA (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)
              simp [hValNe, hSumNe]
          · simp only [hEven, ↓reduceDIte]
            have hIdxEq : (⟨2 * aB.val + 2, by omega⟩ : Fin (J.blocks bA).blockSize) =
                ⟨(2 * aB.val + 1) + 1, by omega⟩ := rfl
            rw [hIdxEq, hfSucc bA (2 * aB.val + 1) (by omega), map_add, map_smul, smul_eq_mul,
              hCoordSameBlock, hCoordSameBlock]
            have hNeEven : 2 * aA.val + 1 ≠ (2 * aB.val + 1) + 1 := by omega
            simp only [hNeEven, ↓reduceIte, mul_zero, add_zero]
            by_cases hEqA : aA = aB
            · subst hEqA; simp
            · have hValNe : aA.val ≠ aB.val := fun h => hEqA (Fin.ext h)
              have hSumNe : (Sum.inl ⟨bA, aA⟩ : PairIdx) ≠ Sum.inl ⟨bA, aB⟩ :=
                fun h => hEqA (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)
              simp [hValNe, hSumNe]
        · have hSumNe : (Sum.inl ⟨bA, aA⟩ : PairIdx) ≠ Sum.inl ⟨bB, aB⟩ :=
            fun h => hEqB (congrArg Sigma.fst (Sum.inl.inj h))
          simp only [hSumNe, ↓reduceIte]
          by_cases hEvenB : (J.blocks bB).blockSize % 2 = 0
          · simp only [hEvenB, ↓reduceDIte]
            rw [hfSucc bB (2 * aB.val) (by omega), map_add, map_smul, smul_eq_mul]
            by_cases hEvenA : (J.blocks bA).blockSize % 2 = 0 <;>
              simp [hEvenA, hCoordDiffBlock hEqB]
          · simp only [hEvenB, ↓reduceDIte]
            have hIdxEq : (⟨2 * aB.val + 2, by omega⟩ : Fin (J.blocks bB).blockSize) =
                ⟨(2 * aB.val + 1) + 1, by omega⟩ := rfl
            rw [hIdxEq, hfSucc bB (2 * aB.val + 1) (by omega), map_add, map_smul, smul_eq_mul]
            by_cases hEvenA : (J.blocks bA).blockSize % 2 = 0 <;>
              simp [hEvenA, hCoordDiffBlock hEqB]
      · -- `inl` vs `inr`:
        have hNeInlInr : (Sum.inl ⟨bA, aA⟩ : PairIdx) ≠ Sum.inr ⟨tB, rB⟩ := Sum.inl_ne_inr
        simp only [hNeInlInr, ↓reduceIte]
        dsimp [phiOf, vecOf]
        rw [Matrix.mulVec_add, hfZero, hfZero, map_add, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul]
        by_cases hEven : (J.blocks bA).blockSize % 2 = 0
        · simp only [hEven, ↓reduceDIte]
          have hNeL : bA ≠ (eOdd tB ⟨2 * rB.val, by omega⟩).1 := by
            intro hEq
            have hOdd := (Finset.mem_filter.mp (eOdd tB ⟨2 * rB.val, by omega⟩).2).2.2
            rw [← hEq] at hOdd; omega
          have hNeR : bA ≠ (eOdd tB ⟨2 * rB.val + 1, by omega⟩).1 := by
            intro hEq
            have hOdd := (Finset.mem_filter.mp (eOdd tB ⟨2 * rB.val + 1, by omega⟩).2).2.2
            rw [← hEq] at hOdd; omega
          simp [hCoordDiffBlock hNeL, hCoordDiffBlock hNeR]
        · simp only [hEven, ↓reduceDIte]
          have hZ : ∀ bO : Fin J.numBlocks,
              J.basis.coord ⟨bA, ⟨2 * aA.val + 1, by omega⟩⟩
                (J.basis ⟨bO, ⟨0, (J.blocks bO).size_pos⟩⟩) = 0 := by
            intro bO
            by_cases hEq : bA = bO
            · subst hEq
              rw [hCoordSameBlock]
              simp
            · exact hCoordDiffBlock hEq _ _
          simp [hZ]
      · -- `inr` vs `inl`:
        have hNeInrInl : (Sum.inr ⟨tA, rA⟩ : PairIdx) ≠ Sum.inl ⟨bB, aB⟩ := Sum.inr_ne_inl
        simp only [hNeInrInl, ↓reduceIte]
        dsimp [phiOf, vecOf]
        have hZeroTerm : ∀ (sO : oddSet tA),
            J.basis.coord ⟨sO.1, ⟨0, (J.blocks sO.1).size_pos⟩⟩
              (A'.mulVec (if hEven : (J.blocks bB).blockSize % 2 = 0 then
                J.basis ⟨bB, ⟨2 * aB.val + 1, by omega⟩⟩
              else
                J.basis ⟨bB, ⟨2 * aB.val + 2, by omega⟩⟩)) = 0 := by
          intro sO
          by_cases hEven : (J.blocks bB).blockSize % 2 = 0
          · simp only [hEven, ↓reduceDIte]
            rw [hfSucc bB (2 * aB.val) (by omega), map_add, map_smul, smul_eq_mul]
            have hNe : sO.1 ≠ bB := by
              intro hEq
              have hOdd := (Finset.mem_filter.mp sO.2).2.2
              rw [hEq] at hOdd; omega
            simp [hCoordDiffBlock hNe]
          · simp only [hEven, ↓reduceDIte]
            have hIdxEq : (⟨2 * aB.val + 2, by omega⟩ : Fin (J.blocks bB).blockSize) =
                ⟨(2 * aB.val + 1) + 1, by omega⟩ := rfl
            rw [hIdxEq, hfSucc bB (2 * aB.val + 1) (by omega), map_add, map_smul, smul_eq_mul]
            by_cases hEq : sO.1 = bB
            · cases sO with | mk bO hbO =>
              dsimp at hEq ⊢
              subst hEq
              rw [hCoordSameBlock, hCoordSameBlock]
              simp
            · simp [hCoordDiffBlock hEq]
        rw [hZeroTerm, hZeroTerm, sub_zero]
      · -- `inr` vs `inr`:
        dsimp [phiOf, vecOf, cOf]
        let sAL := eOdd tA ⟨2 * rA.val, by omega⟩
        let sAR := eOdd tA ⟨2 * rA.val + 1, by omega⟩
        let sBL := eOdd tB ⟨2 * rB.val, by omega⟩
        let sBR := eOdd tB ⟨2 * rB.val + 1, by omega⟩
        change (J.basis.coord ⟨sAL.1, _⟩ - J.basis.coord ⟨sAR.1, _⟩)
            (A'.mulVec (J.basis ⟨sBL.1, _⟩ + J.basis ⟨sBR.1, _⟩)) = _
        rw [Matrix.mulVec_add, hfZero, hfZero, LinearMap.sub_apply, map_add, map_add,
          map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        by_cases hT : tA = tB
        · subst hT
          by_cases hR : rA = rB
          · subst hR
            have hNeLR : sAL.1 ≠ sAR.1 := by
              intro hEq
              have hFin := (eOdd tA).injective (Subtype.ext hEq)
              have hVal := congrArg Fin.val hFin
              dsimp at hVal; omega
            rw [hCoordSameBlock, hCoordDiffBlock hNeLR, hCoordDiffBlock hNeLR.symm, hCoordSameBlock]
            simp
            rfl
          · have hValNe : rA.val ≠ rB.val := fun h => hR (Fin.ext h)
            have hSumNe : (Sum.inr ⟨tA, rA⟩ : PairIdx) ≠ Sum.inr ⟨tA, rB⟩ :=
              fun h => hR (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            have hDisj : ∀ (uA uB : Fin (numOdd tA)),
                (uA.val = 2 * rA.val ∨ uA.val = 2 * rA.val + 1) →
                (uB.val = 2 * rB.val ∨ uB.val = 2 * rB.val + 1) →
                (eOdd tA uA).1 ≠ (eOdd tA uB).1 := by
              intro uA uB huA huB hEq
              have hFin : uA = uB := (eOdd tA).injective (Subtype.ext hEq)
              have hVal := congrArg Fin.val hFin
              omega
            rw [hCoordDiffBlock (hDisj _ _ (Or.inl rfl) (Or.inl rfl)),
              hCoordDiffBlock (hDisj _ _ (Or.inl rfl) (Or.inr rfl)),
              hCoordDiffBlock (hDisj _ _ (Or.inr rfl) (Or.inl rfl)),
              hCoordDiffBlock (hDisj _ _ (Or.inr rfl) (Or.inr rfl))]
            simp [hSumNe]
        · have hSumNe : (Sum.inr ⟨tA, rA⟩ : PairIdx) ≠ Sum.inr ⟨tB, rB⟩ :=
            fun h => hT (congrArg Sigma.fst (Sum.inr.inj h))
          have hDiffGrp : ∀ (sA : oddSet tA) (sB : oddSet tB), sA.1 ≠ sB.1 := by
            intro sA sB hEq
            have hGA := (Finset.mem_filter.mp sA.2).2.1
            have hGB := (Finset.mem_filter.mp sB.2).2.1
            rw [hEq] at hGA
            exact hT (hGA.symm.trans hGB)
          rw [hCoordDiffBlock (hDiffGrp sAL sBL), hCoordDiffBlock (hDiffGrp sAL sBR),
            hCoordDiffBlock (hDiffGrp sAR sBL), hCoordDiffBlock (hDiffGrp sAR sBR)]
          simp [hSumNe]
    -- 5. Assemble `P, Q ∈ Mat_ρ(K)` with `P * Q = 0` and `(P * A' * Q).rank = R`:
    let P : Matrix (Fin ρ) (Fin ρ) K := fun i u =>
      if hi : i.val < R then
        (cOf (ePair ⟨i.val, hi⟩))⁻¹ * phiOf (ePair ⟨i.val, hi⟩) (Pi.single u (1 : K))
      else 0
    let Q : Matrix (Fin ρ) (Fin ρ) K := fun u j =>
      if hj : j.val < R then vecOf (ePair ⟨j.val, hj⟩) u else 0
    have hRowEval : ∀ (p : PairIdx) (x : Fin ρ → K),
        (∑ u : Fin ρ, phiOf p (Pi.single u (1 : K)) * x u) = phiOf p x := by
      intro p x
      have hDecomp : x = ∑ u : Fin ρ, x u • Pi.single u (1 : K) := by
        ext v; simp [Pi.single_apply]
      conv_rhs => rw [hDecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hPQZero : P * Q = 0 := by
      ext i j
      change (∑ u : Fin ρ, P i u * Q u j) = 0
      dsimp [P, Q]
      by_cases hi : i.val < R
      · by_cases hj : j.val < R
        · simp only [hi, hj, ↓reduceDIte]
          have hPull : (∑ u : Fin ρ,
              (cOf (ePair ⟨i.val, hi⟩))⁻¹ *
                phiOf (ePair ⟨i.val, hi⟩) (Pi.single u (1 : K)) *
                vecOf (ePair ⟨j.val, hj⟩) u) =
              (cOf (ePair ⟨i.val, hi⟩))⁻¹ *
                (∑ u : Fin ρ, phiOf (ePair ⟨i.val, hi⟩) (Pi.single u (1 : K)) *
                  vecOf (ePair ⟨j.val, hj⟩) u) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _
          rw [hPull, hRowEval, hPhiVecZero, mul_zero]
        · simp [hj]
      · simp [hi]
    have hPAQEntry : ∀ i j : Fin ρ,
        (P * A' * Q) i j = if i = j ∧ i.val < R then (1 : K) else 0 := by
      intro i j
      rw [Matrix.mul_assoc]
      change (∑ u : Fin ρ, P i u * (A' * Q) u j) = _
      have hAQ : ∀ u : Fin ρ, (A' * Q) u j =
          if hj : j.val < R then A'.mulVec (vecOf (ePair ⟨j.val, hj⟩)) u else 0 := by
        intro u
        change (∑ v : Fin ρ, A' u v * Q v j) = _
        dsimp [Q]
        by_cases hj : j.val < R
        · simp [hj, Matrix.mulVec, dotProduct]
        · simp [hj]
      simp_rw [hAQ]
      dsimp [P]
      by_cases hi : i.val < R
      · by_cases hj : j.val < R
        · simp only [hi, hj, ↓reduceDIte]
          have hPull : (∑ u : Fin ρ,
              (cOf (ePair ⟨i.val, hi⟩))⁻¹ *
                phiOf (ePair ⟨i.val, hi⟩) (Pi.single u (1 : K)) *
                A'.mulVec (vecOf (ePair ⟨j.val, hj⟩)) u) =
              (cOf (ePair ⟨i.val, hi⟩))⁻¹ *
                (∑ u : Fin ρ, phiOf (ePair ⟨i.val, hi⟩) (Pi.single u (1 : K)) *
                  A'.mulVec (vecOf (ePair ⟨j.val, hj⟩)) u) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _
          rw [hPull, hRowEval, hPhiAVec]
          by_cases hEqIJ : i = j
          · subst hEqIJ
            simp [inv_mul_cancel₀ (hcOfNe _)]
          · have hFinNe : (⟨i.val, hi⟩ : Fin R) ≠ ⟨j.val, hj⟩ :=
              fun h => hEqIJ (Fin.ext (Fin.mk.inj h))
            have hPairNe : ePair ⟨i.val, hi⟩ ≠ ePair ⟨j.val, hj⟩ :=
              fun h => hFinNe (ePair.injective h)
            simp [hEqIJ, hPairNe]
        · have hNe : i ≠ j := fun h => hj (h ▸ hi)
          simp [hj, hNe]
      · simp [hi]
    -- Compute `(P * A' * Q).rank = R`:
    let stdSub : Fin R → (Fin ρ → K) :=
      fun s => Pi.single ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩ (1 : K)
    have hStdLinInd : LinearIndependent K stdSub := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hZ s
      have hAt := congrFun hZ ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩
      have hEval : (∑ r : Fin R, coeff r • stdSub r) ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩ =
          coeff s := by
        rw [Finset.sum_apply, Finset.sum_eq_single s]
        · simp [stdSub]
        · intro r _ hNe
          have hFinNe : (⟨r.val, lt_of_lt_of_le r.isLt hRLeRho⟩ : Fin ρ) ≠
              ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩ :=
            fun h => hNe (Fin.ext (Fin.mk.inj h))
          simp [stdSub, hFinNe.symm]
        · intro hAbs; exact False.elim (hAbs (Finset.mem_univ s))
      rwa [hEval] at hAt
    have hRangePAQ : LinearMap.range (P * A' * Q).mulVecLin =
        Submodule.span K (Set.range stdSub) := by
      have hMulVecPAQ : ∀ x : Fin ρ → K,
          (P * A' * Q).mulVec x = ∑ s : Fin R, x ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩ • stdSub s := by
        intro x
        ext i
        change (∑ j : Fin ρ, (P * A' * Q) i j * x j) = _
        simp_rw [hPAQEntry i]
        rw [Finset.sum_apply]
        by_cases hi : i.val < R
        · have hL : (∑ j : Fin ρ, (if i = j ∧ i.val < R then (1 : K) else 0) * x j) = x i := by
            rw [Finset.sum_eq_single i]
            · simp [hi]
            · intro j _ hNe; simp [hNe.symm]
            · intro hAbs; exact False.elim (hAbs (Finset.mem_univ i))
          have hR : (∑ s : Fin R, (x ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩ • stdSub s) i) = x i := by
            rw [Finset.sum_eq_single ⟨i.val, hi⟩]
            · simp [stdSub]
            · intro s _ hNe
              have hFinNe : i ≠ ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩ :=
                fun h => hNe (Fin.ext (congrArg Fin.val h).symm)
              simp [stdSub, hFinNe]
            · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
          rw [hL, hR]
        · have hL : (∑ j : Fin ρ, (if i = j ∧ i.val < R then (1 : K) else 0) * x j) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [hi]
          have hR : (∑ s : Fin R, (x ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩ • stdSub s) i) = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            have hFinNe : i ≠ ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩ :=
              fun h => hi (h ▸ s.isLt)
            simp [stdSub, hFinNe]
          rw [hL, hR]
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        change (P * A' * Q).mulVec x ∈ Submodule.span K (Set.range stdSub)
        rw [hMulVecPAQ x]
        exact Submodule.sum_mem _ fun s _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        refine ⟨stdSub s, ?_⟩
        change (P * A' * Q).mulVec (stdSub s) = stdSub s
        rw [hMulVecPAQ (stdSub s), Finset.sum_eq_single s]
        · simp [stdSub]
        · intro r _ hNe
          have hFinNe : (⟨r.val, lt_of_lt_of_le r.isLt hRLeRho⟩ : Fin ρ) ≠
              ⟨s.val, lt_of_lt_of_le s.isLt hRLeRho⟩ :=
            fun h => hNe (Fin.ext (Fin.mk.inj h))
          simp [stdSub, hFinNe]
        · intro hAbs; exact False.elim (hAbs (Finset.mem_univ s))
    have hRankPAQ : (P * A' * Q).rank = R := by
      change Module.finrank K (LinearMap.range (P * A' * Q).mulVecLin) = R
      rw [hRangePAQ, finrank_span_eq_card hStdLinInd, Fintype.card_fin]
    refine ⟨μStar, P, Q, hPQZero, ?_⟩
    rw [hRankPAQ]
    omega

/-- Corollary form of **Shitov Claim 12**: if `(P * A' * Q).rank ≤ r` for all `P, Q ∈ Mat_ρ(K)`
with `P * Q = 0`, then `∃ μ : K, (A' - μ • 1).rank ≤ 2 * r`. -/
theorem exists_scalar_shift_rank_le_two_mul {K : Type*} [Field K] [IsAlgClosed K]
    {ρ r : ℕ} (A' : Matrix (Fin ρ) (Fin ρ) K)
    (hOrth : ∀ P Q : Matrix (Fin ρ) (Fin ρ) K, P * Q = 0 → (P * A' * Q).rank ≤ r) :
    ∃ μ : K, (A' - μ • (1 : Matrix (Fin ρ) (Fin ρ) K)).rank ≤ 2 * r := by
  obtain ⟨μ, P, Q, hPQ, hLe⟩ := exists_orth_pair_for_scalar_shift A'
  exact ⟨μ, le_trans hLe (Nat.mul_le_mul_left 2 (hOrth P Q hPQ))⟩

/-- Factoring an exact-length matrix word `W ∈ exactWordSet S (a + b)` into a prefix of length `a`
and a suffix of length `b`. -/
theorem exactWordSet_split {R : Type*} [Semiring R] {m : ℕ}
    {S : Set (Matrix (Fin m) (Fin m) R)} {a b : ℕ}
    {W : Matrix (Fin m) (Fin m) R} (hW : W ∈ exactWordSet S (a + b)) :
    ∃ U ∈ exactWordSet S a, ∃ V ∈ exactWordSet S b, W = U * V := by
  induction a generalizing W with
  | zero =>
      rw [Nat.zero_add] at hW
      exact ⟨1, rfl, W, hW, (one_mul W).symm⟩
  | succ a ih =>
      rw [Nat.succ_add] at hW
      rcases hW with ⟨A, hA, W', hW', rfl⟩
      rcases ih hW' with ⟨U, hU, V, hV, rfl⟩
      exact ⟨A * U, ⟨A, hA, U, hU, rfl⟩, V, hV, (mul_assoc A U V).symm⟩

/-- **Sharpened `(k + 1)`-Quotient Claim 13**:
if `P' * U * Q' = 0` for every word `U ∈ exactWordSet S s` of length `s < k` (including `s = 0`,
which forces `P' * Q' = 0` when `k ≥ 1`), then for every word `W ∈ exactWordSet S k`,
`(k + 1) * (P' * W * Q').rank ≤ n`. -/
theorem minimal_word_orth_rank_mul_succ_le {F : Type*} [Field F] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) F)} {k : ℕ}
    (P' Q' : Matrix (Fin n) (Fin n) F)
    (hZeroBelow : ∀ s < k, ∀ U ∈ exactWordSet S s, P' * U * Q' = 0)
    {W : Matrix (Fin n) (Fin n) F} (hW : W ∈ exactWordSet S k) :
    (k + 1) * (P' * W * Q').rank ≤ n := by
  classical
  let r : ℕ := (P' * W * Q').rank
  let VSub (t : ℕ) : Submodule F (Fin n → F) :=
    ⨆ (s : ℕ) (_ : s ≤ t) (U : Matrix (Fin n) (Fin n) F) (_ : U ∈ exactWordSet S s),
      LinearMap.range (U * Q').mulVecLin
  have hVMono : ∀ t : ℕ, VSub t ≤ VSub (t + 1) := by
    intro t
    refine iSup₂_le fun s hs => iSup₂_le fun U hU => ?_
    exact le_iSup₂_of_le s (Nat.le_succ_of_le hs) (le_iSup₂_of_le U hU le_rfl)
  -- Base term: `r ≤ finrank F (VSub 0)`:
  have hBaseLe : r ≤ Module.finrank F (VSub 0) := by
    have hQLe : LinearMap.range Q'.mulVecLin ≤ VSub 0 := by
      have hOne : LinearMap.range ((1 : Matrix (Fin n) (Fin n) F) * Q').mulVecLin ≤ VSub 0 :=
        le_iSup₂_of_le 0 le_rfl (le_iSup₂_of_le 1 rfl le_rfl)
      simpa [one_mul] using hOne
    have hRankLeQ : r ≤ Q'.rank := Matrix.rank_mul_le_right (P' * W) Q'
    exact le_trans hRankLeQ (Submodule.finrank_mono hQLe)
  -- Vanishing of `(P' * U).mulVecLin` on `VSub t` whenever `m + t < k` and `U ∈ exactWordSet S m`:
  have hKillOnV : ∀ {m t : ℕ}, m + t < k → ∀ {U : Matrix (Fin n) (Fin n) F},
      U ∈ exactWordSet S m → ∀ v ∈ VSub t, (P' * U).mulVec v = 0 := by
    intro m t hmt U hU
    suffices hLeKer : VSub t ≤ LinearMap.ker (P' * U).mulVecLin by
      intro v hv
      exact LinearMap.mem_ker.mp (hLeKer hv)
    refine iSup₂_le fun s hs => iSup₂_le fun U' hU' => ?_
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change (P' * U).mulVec ((U' * Q').mulVec x) = 0
    have hAssoc : (P' * U).mulVec ((U' * Q').mulVec x) = (P' * (U * U') * Q').mulVec x := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hAssoc, hZeroBelow (m + s) (lt_of_le_of_lt (Nat.add_le_add_left hs m) hmt)
      (U * U') (mul_mem_exactWordSet hU hU'), Matrix.zero_mulVec]
  -- Quotient/complement step: for every `t < k`, `r + finrank (VSub t) ≤ finrank (VSub (t + 1))`:
  have hStepLe : ∀ t < k,
      r + Module.finrank F (VSub t) ≤ Module.finrank F (VSub (t + 1)) := by
    intro t htLt
    have hSplitEq : (k - 1 - t) + (t + 1) = k := by omega
    obtain ⟨Ut, hUt, Bt, hBt, hWfact⟩ := exactWordSet_split (hSplitEq.symm ▸ hW)
    have hBtRangeLe : LinearMap.range (Bt * Q').mulVecLin ≤ VSub (t + 1) :=
      le_iSup₂_of_le (t + 1) le_rfl (le_iSup₂_of_le Bt hBt le_rfl)
    let St : Submodule F (VSub (t + 1)) := (VSub t).comap (VSub (t + 1)).subtype
    obtain ⟨Ct, hCompl⟩ := Submodule.exists_isCompl St
    have hDimAdd : Module.finrank F St + Module.finrank F Ct = Module.finrank F (VSub (t + 1)) :=
      Submodule.finrank_add_eq_of_isCompl hCompl
    have hMapSt : Submodule.map (VSub (t + 1)).subtype St = VSub t := by
      ext x
      simp only [St, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hx; exact ⟨⟨x, hVMono t hx⟩, hx, rfl⟩
    have hStInj : Function.Injective (VSub (t + 1)).subtype := Subtype.val_injective
    have hDimSt : Module.finrank F St = Module.finrank F (VSub t) := by
      rw [← hMapSt]
      exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (VSub (t + 1)).subtype hStInj St)
    let projMap : Ct →ₗ[F] (Fin n → F) :=
      ((P' * Ut).mulVecLin.comp (VSub (t + 1)).subtype).comp Ct.subtype
    have hRangeSub : LinearMap.range (P' * W * Q').mulVecLin ≤ LinearMap.range projMap := by
      rintro _ ⟨x, rfl⟩
      have hFactVec : (P' * W * Q').mulVec x = (P' * Ut).mulVec ((Bt * Q').mulVec x) := by
        rw [hWfact]
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      let w : VSub (t + 1) := ⟨(Bt * Q').mulVec x, hBtRangeLe ⟨x, rfl⟩⟩
      have hwTop : w ∈ St ⊔ Ct := by rw [hCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hwTop with ⟨sVec, hsMem, cVec, hcMem, hscEq⟩
      have hKillS : (P' * Ut).mulVec (sVec : Fin n → F) = 0 :=
        hKillOnV (by omega : (k - 1 - t) + t < k) hUt (sVec : Fin n → F) hsMem
      refine ⟨⟨cVec, hcMem⟩, ?_⟩
      change (P' * Ut).mulVec (cVec : Fin n → F) = (P' * W * Q').mulVec x
      rw [hFactVec]
      have hwVal : (w : Fin n → F) = (sVec : Fin n → F) + (cVec : Fin n → F) := by
        simpa using (congrArg Subtype.val hscEq).symm
      change (P' * Ut).mulVec (cVec : Fin n → F) = (P' * Ut).mulVec (w : Fin n → F)
      rw [hwVal, Matrix.mulVec_add, hKillS, zero_add]
    have hRLeCt : r ≤ Module.finrank F Ct := by
      have hFirst : r ≤ Module.finrank F (LinearMap.range projMap) :=
        Submodule.finrank_mono hRangeSub
      have hSecond : Module.finrank F (LinearMap.range projMap) ≤ Module.finrank F Ct := by
        rw [LinearMap.range_eq_map]
        exact le_trans (Submodule.finrank_map_le projMap ⊤) (by rw [finrank_top])
      exact le_trans hFirst hSecond
    omega
  -- Telescope across `0 ≤ t < k`:
  have hTelescope : ∀ m ≤ k, (m + 1) * r ≤ Module.finrank F (VSub m) := by
    intro m
    induction m with
    | zero =>
        intro _
        simpa using hBaseLe
    | succ m ih =>
        intro hmSucc
        have hmLe : m ≤ k := Nat.le_of_succ_le hmSucc
        have hmLt : m < k := Nat.lt_of_succ_le hmSucc
        have hPrev := ih hmLe
        have hStep := hStepLe m hmLt
        calc
          (m + 1 + 1) * r = r + (m + 1) * r := by ring
          _ ≤ r + Module.finrank F (VSub m) := Nat.add_le_add_left hPrev r
          _ ≤ Module.finrank F (VSub (m + 1)) := hStep
  have hVkLeN : Module.finrank F (VSub k) ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (VSub k)
  exact le_trans (hTelescope k le_rfl) hVkLeN

end Claims12And13


section TwoBranchTransition

/-- Standard-form basis for a square-zero matrix `H ∈ Mat_n(F)` (`H * H = 0`):
`2 * H.rank ≤ n` and there exists a basis `bStd : Module.Basis (Fin n) F (Fin n → F)` on which
`H` kills the first `n - H.rank` basis vectors and sends the last `H.rank` basis vectors to the
first `H.rank` basis vectors. -/
theorem exists_squareZero_standard_basis {F : Type*} [Field F] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) F) (hHsq : H * H = 0) :
    2 * H.rank ≤ n ∧
      ∃ bStd : Module.Basis (Fin n) F (Fin n → F),
        ∀ (j : Fin n) (_hTwo : 2 * H.rank ≤ n),
          H.mulVec (bStd j) =
            if hj : n - H.rank ≤ j.val then
              bStd ⟨j.val - (n - H.rank), by omega⟩
            else 0 := by
  classical
  let ρ : ℕ := H.rank
  let imgH : Submodule F (Fin n → F) := LinearMap.range H.mulVecLin
  let kerH : Submodule F (Fin n → F) := LinearMap.ker H.mulVecLin
  have hImgDim : Module.finrank F imgH = ρ := rfl
  have hDimFn : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  have hRN : Module.finrank F imgH + Module.finrank F kerH = n := by
    simpa [imgH, kerH, hDimFn] using LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  have hImgLeKer : imgH ≤ kerH := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change H.mulVec (H.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, hHsq, Matrix.zero_mulVec]
  have hRhoLeKer : ρ ≤ Module.finrank F kerH := by
    rw [← hImgDim]
    exact Submodule.finrank_mono hImgLeKer
  have hTwoRhoLe : 2 * ρ ≤ n := by omega
  refine ⟨hTwoRhoLe, ?_⟩
  obtain ⟨U, hComplU⟩ := Submodule.exists_isCompl kerH
  have hKerAddU : Module.finrank F kerH + Module.finrank F U = n := by
    simpa [hDimFn] using Submodule.finrank_add_eq_of_isCompl hComplU
  have hUDim : Module.finrank F U = ρ := by omega
  let bU : Module.Basis (Fin ρ) F U := Module.finBasisOfFinrankEq F U hUDim
  -- Build a first-level complement `Cfn ≤ kerH` of `imgH` inside `kerH`:
  let imgInKer : Submodule F kerH := imgH.comap kerH.subtype
  have hMapImgInKer : Submodule.map kerH.subtype imgInKer = imgH := by
    ext x
    simp only [imgInKer, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hx; exact ⟨⟨x, hImgLeKer hx⟩, hx, rfl⟩
  have hImgInKerDim : Module.finrank F imgInKer = ρ := by
    have hEq := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective kerH.subtype Subtype.val_injective imgInKer)
    rwa [hMapImgInKer, hImgDim] at hEq
  obtain ⟨Csub, hComplC⟩ := Submodule.exists_isCompl imgInKer
  have hImgAddC : Module.finrank F imgInKer + Module.finrank F Csub = Module.finrank F kerH :=
    Submodule.finrank_add_eq_of_isCompl hComplC
  let Cfn : Submodule F (Fin n → F) := Submodule.map kerH.subtype Csub
  have hCfnLeKer : Cfn ≤ kerH := by
    rintro _ ⟨w, _, rfl⟩
    exact w.coe_prop
  have hImgInfCfn : imgH ⊓ Cfn = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxImg, w, hwC, rfl⟩
    have hwImg : w ∈ imgInKer := hxImg
    have hwInf : w ∈ imgInKer ⊓ Csub := ⟨hwImg, hwC⟩
    rw [hComplC.inf_eq_bot] at hwInf
    have hwZ : w = 0 := hwInf
    simp [hwZ]
  have hCfnDim : Module.finrank F Cfn = n - 2 * ρ := by
    have hEq := (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective kerH.subtype Subtype.val_injective Csub)).symm
    rw [hEq]
    omega
  let bC : Module.Basis (Fin (n - 2 * ρ)) F Cfn := Module.finBasisOfFinrankEq F Cfn hCfnDim
  let ThreeIdx : Type := (Fin ρ ⊕ Fin (n - 2 * ρ)) ⊕ Fin ρ
  let threeVec : ThreeIdx → (Fin n → F)
    | Sum.inl (Sum.inl r) => H.mulVec (bU r : Fin n → F)
    | Sum.inl (Sum.inr c) => (bC c : Fin n → F)
    | Sum.inr r => (bU r : Fin n → F)
  have hThreeLinInd : LinearIndependent F threeVec := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hSumZ
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hSumZ
    let vImgSum : Fin n → F := ∑ r : Fin ρ, coeff (Sum.inl (Sum.inl r)) • H.mulVec (bU r : Fin n → F)
    let vCSum : Fin n → F := ∑ c : Fin (n - 2 * ρ), coeff (Sum.inl (Sum.inr c)) • (bC c : Fin n → F)
    let uHigh : U := ∑ r : Fin ρ, coeff (Sum.inr r) • bU r
    have hvImgMem : vImgSum ∈ imgH :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ⟨(bU r : Fin n → F), rfl⟩
    have hvCMem : vCSum ∈ Cfn :=
      Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (bC c).coe_prop
    have hKerPart : vImgSum + vCSum ∈ kerH :=
      Submodule.add_mem _ (hImgLeKer hvImgMem) (hCfnLeKer hvCMem)
    have hEqAll : (vImgSum + vCSum) + (uHigh : Fin n → F) = 0 := by
      have huVal : (uHigh : Fin n → F) = ∑ r : Fin ρ, coeff (Sum.inr r) • (bU r : Fin n → F) := by
        push_cast [uHigh]; rfl
      simpa [vImgSum, vCSum, threeVec, huVal] using hSumZ
    have huHighZ : uHigh = 0 := by
      have huInKer : (uHigh : Fin n → F) ∈ kerH := by
        rw [eq_neg_of_add_eq_zero_right hEqAll]
        exact Submodule.neg_mem _ hKerPart
      have hInf : (uHigh : Fin n → F) ∈ kerH ⊓ U := ⟨huInKer, uHigh.coe_prop⟩
      rw [hComplU.inf_eq_bot] at hInf
      exact Subtype.ext hInf
    have hHighCoeff := Fintype.linearIndependent_iff.mp bU.linearIndependent _ huHighZ
    have hKerSumZ : vImgSum + vCSum = 0 := by
      have huValZ : (uHigh : Fin n → F) = 0 := congrArg Subtype.val huHighZ
      rwa [huValZ, add_zero] at hEqAll
    have hvImgZ : vImgSum = 0 := by
      have hInf : vImgSum ∈ imgH ⊓ Cfn := by
        refine ⟨hvImgMem, ?_⟩
        rw [eq_neg_of_add_eq_zero_left hKerSumZ]
        exact Submodule.neg_mem _ hvCMem
      rwa [hImgInfCfn] at hInf
    have hvCZ : vCSum = 0 := by
      rwa [hvImgZ, zero_add] at hKerSumZ
    have hCCoeff : ∀ c : Fin (n - 2 * ρ), coeff (Sum.inl (Sum.inr c)) = 0 := by
      let cSub : Cfn := ∑ c : Fin (n - 2 * ρ), coeff (Sum.inl (Sum.inr c)) • bC c
      have hcSubZ : cSub = 0 := by
        apply Subtype.ext
        have hVal : (cSub : Fin n → F) = vCSum := by push_cast [cSub, vCSum]; rfl
        rw [hVal, hvCZ]
        rfl
      exact Fintype.linearIndependent_iff.mp bC.linearIndependent _ hcSubZ
    have hImgCoeff : ∀ r : Fin ρ, coeff (Sum.inl (Sum.inl r)) = 0 := by
      let uLow : U := ∑ r : Fin ρ, coeff (Sum.inl (Sum.inl r)) • bU r
      have huLowKer : (uLow : Fin n → F) ∈ kerH := by
        rw [LinearMap.mem_ker]
        change H.mulVec (uLow : Fin n → F) = 0
        have hPush : (uLow : Fin n → F) =
            ∑ r : Fin ρ, coeff (Sum.inl (Sum.inl r)) • (bU r : Fin n → F) := by
          push_cast [uLow]; rfl
        rw [hPush]
        have hMap : H.mulVecLin (∑ r : Fin ρ, coeff (Sum.inl (Sum.inl r)) • (bU r : Fin n → F)) =
            vImgSum := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun r _ => map_smul H.mulVecLin _ _
        exact hMap.trans hvImgZ
      have hInf : (uLow : Fin n → F) ∈ kerH ⊓ U := ⟨huLowKer, uLow.coe_prop⟩
      rw [hComplU.inf_eq_bot] at hInf
      exact Fintype.linearIndependent_iff.mp bU.linearIndependent _ (Subtype.ext hInf)
    rintro ((r | c) | r)
    · exact hImgCoeff r
    · exact hCCoeff c
    · exact hHighCoeff r
  have hThreeCard : Fintype.card ThreeIdx = Module.finrank F (Fin n → F) := by
    simp only [ThreeIdx, Fintype.card_sum, Fintype.card_fin, hDimFn]
    omega
  let bThree : Module.Basis ThreeIdx F (Fin n → F) :=
    basisOfLinearIndependentOfCardEqFinrank' threeVec hThreeLinInd hThreeCard
  have hbThreeApply : ∀ idx : ThreeIdx, bThree idx = threeVec idx :=
    fun idx => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' threeVec hThreeLinInd hThreeCard) idx
  let eLow : Fin ρ ⊕ Fin (n - 2 * ρ) ≃ Fin (n - ρ) :=
    finSumFinEquiv.trans (finCongr (by omega : ρ + (n - 2 * ρ) = n - ρ))
  let idxEquiv : ThreeIdx ≃ Fin n :=
    (eLow.sumCongr (Equiv.refl (Fin ρ))).trans
      (finSumFinEquiv.trans (finCongr (by omega : (n - ρ) + ρ = n)))
  let bStd : Module.Basis (Fin n) F (Fin n → F) := bThree.reindex idxEquiv
  refine ⟨bStd, fun j _ => ?_⟩
  have hReindex : ∀ idx : ThreeIdx, bStd (idxEquiv idx) = threeVec idx := by
    intro idx
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, hbThreeApply]
  obtain ⟨(r | c) | r, rfl⟩ := idxEquiv.surjective j
  · have hVal : (idxEquiv (Sum.inl (Sum.inl r))).val = r.val := rfl
    have hNotGe : ¬ (n - H.rank ≤ (idxEquiv (Sum.inl (Sum.inl r))).val) := by
      rw [hVal]; change ¬ (n - ρ ≤ r.val); omega
    simp only [hNotGe, ↓reduceDIte]
    rw [hReindex]
    dsimp [threeVec]
    exact LinearMap.mem_ker.mp (hImgLeKer ⟨(bU r : Fin n → F), rfl⟩)
  · have hVal : (idxEquiv (Sum.inl (Sum.inr c))).val = ρ + c.val := rfl
    have hNotGe : ¬ (n - H.rank ≤ (idxEquiv (Sum.inl (Sum.inr c))).val) := by
      rw [hVal]; change ¬ (n - ρ ≤ ρ + c.val); omega
    simp only [hNotGe, ↓reduceDIte]
    rw [hReindex]
    dsimp [threeVec]
    exact LinearMap.mem_ker.mp (hCfnLeKer (bC c).coe_prop)
  · have hVal : (idxEquiv (Sum.inr r)).val = (n - ρ) + r.val := rfl
    have hGe : n - H.rank ≤ (idxEquiv (Sum.inr r)).val := by
      rw [hVal]; change n - ρ ≤ (n - ρ) + r.val; omega
    simp only [hGe, ↓reduceDIte]
    rw [hReindex]
    dsimp [threeVec]
    have hTarget : (⟨(idxEquiv (Sum.inr r)).val - (n - H.rank), by omega⟩ : Fin n) =
        idxEquiv (Sum.inl (Sum.inl r)) := by
      apply Fin.ext
      change (idxEquiv (Sum.inr r)).val - (n - ρ) = r.val
      rw [hVal]
      omega
    rw [hTarget, hReindex]

/-- **Two-Branch Square-Zero Rank-Descent Transition**:
given an irreducible subset `S ⊆ Mat_n(K)` over `[IsAlgClosed K]` and a square-zero matrix
`H ∈ wordSpan K S lam` of rank `ρ = H.rank ≥ 2`, there exist a minimal non-vanishing word length
`k` (`1 ≤ k` and `k + 1 ≤ n`), a degree/divisor `δ ≥ 2`, and two square-zero matrices `HA`
(Candidate A, minimal-polynomial branch) and `HB` (Candidate B, linear-pencil branch) satisfying:
* `HA ∈ wordSpan K S (δ * lam + (δ - 1) * k)`, `HA * HA = 0`, `1 ≤ HA.rank`, `HA.rank * δ ≤ H.rank`,
* `HB ∈ wordSpan K S (2 * lam + k)`, `HB * HB = 0`, `1 ≤ HB.rank`, `(k + 1) * HB.rank ≤ 2 * n`. -/
theorem exists_two_branch_squareZero_step {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) K)}
    (hIrr : IsIrreducibleMatrixSet K S) {lam : ℕ}
    {H : Matrix (Fin n) (Fin n) K} (hHspan : H ∈ wordSpan K S lam)
    (hHsq : H * H = 0) (hRhoGe : 2 ≤ H.rank) :
    ∃ (k δ : ℕ) (HA HB : Matrix (Fin n) (Fin n) K),
      1 ≤ k ∧ k + 1 ≤ n ∧ 2 ≤ δ ∧
        HA ∈ wordSpan K S (δ * lam + (δ - 1) * k) ∧
        HA * HA = 0 ∧ 1 ≤ HA.rank ∧ HA.rank * δ ≤ H.rank ∧
        HB ∈ wordSpan K S (2 * lam + k) ∧
        HB * HB = 0 ∧ 1 ≤ HB.rank ∧ (k + 1) * HB.rank ≤ 2 * n := by
  classical
  let ρ : ℕ := H.rank
  obtain ⟨hTwoRhoLe, bStd, hHbStdRaw⟩ := exists_squareZero_standard_basis H hHsq
  change 2 * ρ ≤ n at hTwoRhoLe
  have hHbStd : ∀ j : Fin n,
      H.mulVec (bStd j) =
        if hj : n - ρ ≤ j.val then bStd ⟨j.val - (n - ρ), by omega⟩ else 0 :=
    fun j => hHbStdRaw j hTwoRhoLe
  have hnPos : 1 ≤ n := by omega
  -- 1. Conjugate `Mat_n(K)` via `L = bStd.equivFun.symm`:
  let L : (Fin n → K) ≃ₗ[K] (Fin n → K) := bStd.equivFun.symm
  let Umat : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' L.toLinearMap
  let Vmat : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' L.symm.toLinearMap
  have hUV : Umat * Vmat = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hComp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => L.apply_symm_apply x
    rw [hComp, LinearMap.toMatrix'_id]
  have hVU : Vmat * Umat = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hComp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => L.symm_apply_apply x
    rw [hComp, LinearMap.toMatrix'_id]
  let φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
    conjReindexAlgEquiv (Equiv.refl (Fin n)) Vmat Umat hVU hUV
  have hPhiApply : ∀ M : Matrix (Fin n) (Fin n) K, φ M = Vmat * M * Umat := by
    intro M
    change Vmat * Matrix.reindex (Equiv.refl _) (Equiv.refl _) M * Umat = Vmat * M * Umat
    have hRe : Matrix.reindex (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) M = M := by
      ext r c; rfl
    rw [hRe]
  have hPhiSymmApply : ∀ M : Matrix (Fin n) (Fin n) K, φ.symm M = Umat * M * Vmat := by
    intro M
    apply φ.injective
    rw [φ.apply_symm_apply, hPhiApply]
    calc
      M = (Vmat * Umat) * M * (Vmat * Umat) := by rw [hVU, one_mul, mul_one]
      _ = Vmat * (Umat * M * Vmat) * Umat := by simp only [Matrix.mul_assoc]
  have hRankPhiSymm : ∀ M : Matrix (Fin n) (Fin n) K, (φ.symm M).rank = M.rank := by
    intro M
    apply le_antisymm
    · rw [hPhiSymmApply]
      exact le_trans (Matrix.rank_mul_le_left _ Vmat) (Matrix.rank_mul_le_right Umat M)
    · have hBack : M = Vmat * (φ.symm M) * Umat := by
        rw [← hPhiApply, φ.apply_symm_apply]
      conv_lhs => rw [hBack]
      exact le_trans (Matrix.rank_mul_le_left _ Umat) (Matrix.rank_mul_le_right Vmat _)
  let S' : Set (Matrix (Fin n) (Fin n) K) := φ '' S
  have hSpanMap : ∀ m : ℕ, wordSpan K S' m = Submodule.map φ.toLinearMap (wordSpan K S m) := by
    intro m
    unfold wordSpan
    rw [algEquiv_image_wordSet φ S m, Submodule.map_span]
    rfl
  have hSymmMemSpan : ∀ {m : ℕ} {M : Matrix (Fin n) (Fin n) K},
      M ∈ wordSpan K S' m → φ.symm M ∈ wordSpan K S m := by
    intro m M hM
    rw [hSpanMap m] at hM
    rcases hM with ⟨N, hN, rfl⟩
    simpa using hN
  have hGenTopS : generatedSubalgebra K S = ⊤ :=
    burnside_generatedSubalgebra_eq_top hnPos hIrr
  have hGenTopS' : generatedSubalgebra K S' = ⊤ := by
    have hMap : generatedSubalgebra K S' = (generatedSubalgebra K S).map φ.toAlgHom := by
      unfold generatedSubalgebra
      exact (AlgHom.map_adjoin φ.toAlgHom S).symm
    rw [hMap, hGenTopS, eq_top_iff]
    intro M _
    exact ⟨φ.symm M, trivial, φ.apply_symm_apply M⟩
  -- 2. Coordinate block matrices `Jtop`, `Jbot`, `embedTR`, and `botLeft`:
  let Jtop : Matrix (Fin ρ) (Fin n) K := fun r i => if r.val = i.val then 1 else 0
  let Jbot : Matrix (Fin ρ) (Fin n) K := fun r i => if n - ρ + r.val = i.val then 1 else 0
  have hJtopOrth : Jtop * Jtopᵀ = 1 := by
    ext r c
    change (∑ i : Fin n, Jtop r i * Jtop c i) = (1 : Matrix (Fin ρ) (Fin ρ) K) r c
    rw [Finset.sum_eq_single ⟨r.val, by omega⟩]
    · dsimp [Jtop]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hValNe : c.val ≠ r.val := fun h => hrc (Fin.ext h.symm)
        simp [hrc, hValNe]
    · intro i _ hNe
      have hValNe : r.val ≠ i.val := fun h => hNe (Fin.ext h.symm)
      simp [Jtop, hValNe]
    · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
  have hJbotOrth : Jbot * Jbotᵀ = 1 := by
    ext r c
    change (∑ i : Fin n, Jbot r i * Jbot c i) = (1 : Matrix (Fin ρ) (Fin ρ) K) r c
    rw [Finset.sum_eq_single ⟨n - ρ + r.val, by omega⟩]
    · dsimp [Jbot]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hValNe : c.val ≠ r.val := fun h => hrc (Fin.ext h.symm)
        simp [hrc, hValNe]
    · intro i _ hNe
      have hValNe : n - ρ + r.val ≠ i.val := fun h => hNe (Fin.ext h.symm)
      simp [Jbot, hValNe]
    · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
  have hJbotJtop : Jbot * Jtopᵀ = 0 := by
    ext r c
    change (∑ i : Fin n, Jbot r i * Jtop c i) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp [Jbot, Jtop]
    by_cases hB : n - ρ + r.val = i.val
    · have hNotT : c.val ≠ i.val := by omega
      simp [hB, hNotT]
    · simp [hB]
  let embedTR (M : Matrix (Fin ρ) (Fin ρ) K) : Matrix (Fin n) (Fin n) K := Jtopᵀ * M * Jbot
  let botLeft (W : Matrix (Fin n) (Fin n) K) : Matrix (Fin ρ) (Fin ρ) K := Jbot * W * Jtopᵀ
  have hEmbedMul : ∀ A B : Matrix (Fin ρ) (Fin ρ) K, embedTR A * embedTR B = 0 := by
    intro A B
    calc
      (Jtopᵀ * A * Jbot) * (Jtopᵀ * B * Jbot)
          = Jtopᵀ * A * (Jbot * Jtopᵀ) * B * Jbot := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hJbotJtop]
  have hEmbedRank : ∀ M : Matrix (Fin ρ) (Fin ρ) K, (embedTR M).rank = M.rank := by
    intro M
    apply le_antisymm
    · exact le_trans (Matrix.rank_mul_le_left _ Jbot) (Matrix.rank_mul_le_right Jtopᵀ M)
    · have hRec : Jtop * (embedTR M) * Jbotᵀ = M := by
        calc
          Jtop * (Jtopᵀ * M * Jbot) * Jbotᵀ
              = (Jtop * Jtopᵀ) * M * (Jbot * Jbotᵀ) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [hJtopOrth, hJbotOrth, one_mul, mul_one]
      conv_lhs => rw [← hRec]
      exact le_trans (Matrix.rank_mul_le_left _ Jbotᵀ) (Matrix.rank_mul_le_right Jtop _)
  let Hstd : Matrix (Fin n) (Fin n) K := φ H
  have hHstdSpan : Hstd ∈ wordSpan K S' lam := by
    rw [hSpanMap lam]
    exact ⟨H, hHspan, rfl⟩
  have hHstdEq : Hstd = embedTR (1 : Matrix (Fin ρ) (Fin ρ) K) := by
    ext i j
    have hColEq : Hstd i j = (Hstd.mulVec (Pi.single j (1 : K))) i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hLCol : Hstd.mulVec (Pi.single j (1 : K)) =
        if hj : n - ρ ≤ j.val then Pi.single ⟨j.val - (n - ρ), by omega⟩ (1 : K) else 0 := by
      change (Vmat * H * Umat).mulVec (Pi.single j (1 : K)) = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hUcol : Umat.mulVec (Pi.single j (1 : K)) = bStd j := by
        rw [LinearMap.toMatrix'_mulVec]
        change bStd.equivFun.symm (Pi.single j (1 : K)) = bStd j
        simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]
      rw [hUcol, hHbStd j]
      by_cases hj : n - ρ ≤ j.val
      · simp only [hj, ↓reduceDIte]
        rw [LinearMap.toMatrix'_mulVec]
        change bStd.equivFun (bStd ⟨j.val - (n - ρ), by omega⟩) = _
        ext u
        simp [Pi.single_apply, eq_comm]
      · simp [hj]
    rw [hColEq, hLCol]
    dsimp [embedTR]
    rw [Matrix.mul_one]
    change _ = ∑ r : Fin ρ, Jtop r i * Jbot r j
    by_cases hj : n - ρ ≤ j.val
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - (n - ρ), by omega⟩]
      · dsimp [Jtop, Jbot]
        have hBotTrue : n - ρ + (j.val - (n - ρ)) = j.val := by omega
        simp only [hBotTrue, ↓reduceIte, mul_one]
        by_cases hiEq : i = ⟨j.val - (n - ρ), by omega⟩
        · subst hiEq; simp
        · have hValNe : j.val - (n - ρ) ≠ i.val :=
            fun h => hiEq (Fin.ext h.symm)
          simp [hiEq, hValNe]
      · intro r _ hNe
        have hrNeJ : r.val ≠ j.val - (n - ρ) := fun h => hNe (Fin.ext h)
        have hValNe : n - ρ + r.val ≠ j.val := by omega
        simp [Jbot, hValNe]
      · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
    · simp only [hj, ↓reduceDIte, Pi.zero_apply]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      have hValNe : n - ρ + r.val ≠ j.val := by omega
      simp [Jbot, hValNe]
  have hIntertwine : ∀ (W : Matrix (Fin n) (Fin n) K) (p : Polynomial K),
      (Polynomial.aeval (Hstd * W) p) * Hstd = embedTR (Polynomial.aeval (botLeft W) p) := by
    intro W p
    have hStepMul : ∀ M : Matrix (Fin ρ) (Fin ρ) K,
        (Hstd * W) * embedTR M = embedTR (botLeft W * M) := by
      intro M
      rw [hHstdEq]
      dsimp [embedTR, botLeft]
      rw [Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have hPowEq : ∀ t : ℕ, ((Hstd * W) ^ t) * Hstd = embedTR ((botLeft W) ^ t) := by
      intro t
      induction t with
      | zero => simp [hHstdEq]
      | succ t ih =>
          rw [pow_succ', Matrix.mul_assoc, ih, hStepMul, pow_succ']
    have hEmbedAdd : ∀ A B : Matrix (Fin ρ) (Fin ρ) K,
        embedTR (A + B) = embedTR A + embedTR B := by
      intro A B; dsimp [embedTR]; simp [Matrix.mul_add, Matrix.add_mul]
    have hEmbedSmul : ∀ (c : K) (A : Matrix (Fin ρ) (Fin ρ) K),
        embedTR (c • A) = c • embedTR A := by
      intro c A; dsimp [embedTR]; simp [Matrix.mul_smul, Matrix.smul_mul]
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
        rw [map_add, add_mul, ihp, ihq, map_add, hEmbedAdd]
    | monomial t a =>
        have hL : Polynomial.aeval (Hstd * W) (Polynomial.monomial t a) =
            a • ((Hstd * W) ^ t) := by
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        have hR : Polynomial.aeval (botLeft W) (Polynomial.monomial t a) =
            a • ((botLeft W) ^ t) := by
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rw [hL, smul_mul_assoc, hPowEq t, hR, hEmbedSmul]
  -- 3. Minimal non-vanishing word length `k ≥ 1`:
  let GoodLen (m : ℕ) : Prop :=
    ∃ P Q : Matrix (Fin ρ) (Fin ρ) K, P * Q = 0 ∧
      ∃ W ∈ exactWordSet S' m, P * botLeft W * Q ≠ 0
  have hGoodNonempty : { m : ℕ | GoodLen m }.Nonempty := by
    let rZero : Fin ρ := ⟨0, by omega⟩
    let rOne : Fin ρ := ⟨1, by omega⟩
    have hrNe : rZero ≠ rOne := fun h => by
      have hVal : (0 : ℕ) = 1 := Fin.mk.inj h
      omega
    let Ptest : Matrix (Fin ρ) (Fin ρ) K :=
      fun r c => if r = rZero ∧ c = rZero then 1 else 0
    let Qtest : Matrix (Fin ρ) (Fin ρ) K :=
      fun r c => if r = rOne ∧ c = rOne then 1 else 0
    have hPQtest : Ptest * Qtest = 0 := by
      ext r c
      change (∑ u : Fin ρ, Ptest r u * Qtest u c) = 0
      refine Finset.sum_eq_zero fun u _ => ?_
      dsimp [Ptest, Qtest]
      by_cases hu : u = rZero
      · subst hu; simp [hrNe]
      · simp [hu]
    let Etarget : Matrix (Fin ρ) (Fin ρ) K :=
      fun r c => if r = rZero ∧ c = rOne then 1 else 0
    let Mtarget : Matrix (Fin n) (Fin n) K := Jbotᵀ * Etarget * Jtop
    have hBotMtarget : botLeft Mtarget = Etarget := by
      calc
        Jbot * (Jbotᵀ * Etarget * Jtop) * Jtopᵀ
            = (Jbot * Jbotᵀ) * Etarget * (Jtop * Jtopᵀ) := by simp only [Matrix.mul_assoc]
        _ = Etarget := by rw [hJbotOrth, hJtopOrth, one_mul, mul_one]
    have hTestTargetNe : Ptest * botLeft Mtarget * Qtest ≠ 0 := by
      rw [hBotMtarget]
      intro hZ
      have hEntry : (Ptest * Etarget * Qtest) rZero rOne = 0 := by simp [hZ]
      have hComp : (Ptest * Etarget * Qtest) rZero rOne = 1 := by
        rw [Matrix.mul_assoc]
        change (∑ u : Fin ρ, Ptest rZero u * (∑ v : Fin ρ, Etarget u v * Qtest v rOne)) = 1
        rw [Finset.sum_eq_single rZero]
        · rw [Finset.sum_eq_single rOne]
          · simp [Ptest, Etarget, Qtest]
          · intro v _ hNe; simp [Qtest, hNe]
          · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
        · intro u _ hNe; simp [Ptest, hNe]
        · intro hAbs; exact False.elim (hAbs (Finset.mem_univ _))
      exact one_ne_zero (hComp.symm.trans hEntry)
    have hSpanTop : wordSpan K S' (subsetLength K S') = ⊤ := by
      rw [wordSpan_subsetLength_eq, hGenTopS']
      rfl
    have hMemTarget : Mtarget ∈ wordSpan K S' (subsetLength K S') := by
      rw [hSpanTop]; trivial
    have hExWord : ∃ W ∈ wordSet S' (subsetLength K S'), Ptest * botLeft W * Qtest ≠ 0 := by
      by_contra hAllZ
      push Not at hAllZ
      let linTest : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin ρ) (Fin ρ) K :=
        { toFun := fun M => Ptest * botLeft M * Qtest
          map_add' := fun A B => by
            dsimp [botLeft]; simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c A => by
            dsimp [botLeft]; simp [Matrix.mul_smul, Matrix.smul_mul] }
      have hSubKer : wordSpan K S' (subsetLength K S') ≤ LinearMap.ker linTest := by
        unfold wordSpan
        rw [Submodule.span_le]
        intro W hW
        exact hAllZ W hW
      exact hTestTargetNe (hSubKer hMemTarget)
    rcases hExWord with ⟨W, ⟨m, _, hWm⟩, hWne⟩
    exact ⟨m, Ptest, Qtest, hPQtest, W, hWm, hWne⟩
  let k : ℕ := sInf { m : ℕ | GoodLen m }
  have hkSpec : GoodLen k := Nat.sInf_mem hGoodNonempty
  have hkMin : ∀ s < k, ¬ GoodLen s :=
    fun s hs hGs => not_lt_of_ge (Nat.sInf_le hGs) hs
  have hkPos : 1 ≤ k := by
    by_contra hNotPos
    have hkZero : k = 0 := by omega
    rw [hkZero] at hkSpec
    rcases hkSpec with ⟨P, Q, _, W, hW, hNe⟩
    rcases hW with rfl
    have hBotOne : botLeft (1 : Matrix (Fin n) (Fin n) K) = 0 := by
      dsimp [botLeft]
      rw [Matrix.mul_one, hJbotJtop]
    rw [hBotOne, mul_zero, zero_mul] at hNe
    exact hNe rfl
  rcases hkSpec with ⟨Pwit, Qwit, hPQwit, W, hWk, hWitNe⟩
  have hClaim13Bot : ∀ P Q : Matrix (Fin ρ) (Fin ρ) K,
      P * Q = 0 → (k + 1) * (P * botLeft W * Q).rank ≤ n := by
    intro P Q hPQ
    let P' : Matrix (Fin n) (Fin n) K := Jtopᵀ * P * Jbot
    let Q' : Matrix (Fin n) (Fin n) K := Jtopᵀ * Q * Jtop
    have hFactPUQ : ∀ U : Matrix (Fin n) (Fin n) K,
        P' * U * Q' = Jtopᵀ * (P * botLeft U * Q) * Jtop := by
      intro U
      dsimp [P', Q', botLeft]
      simp only [Matrix.mul_assoc]
    have hZeroBelow : ∀ s < k, ∀ U ∈ exactWordSet S' s, P' * U * Q' = 0 := by
      intro s hs U hU
      have hNotG := hkMin s hs
      have hBotZ : P * botLeft U * Q = 0 := by
        by_contra hNe
        exact hNotG ⟨P, Q, hPQ, U, hU, hNe⟩
      simp [hFactPUQ U, hBotZ]
    have hBoundN := minimal_word_orth_rank_mul_succ_le P' Q' hZeroBelow hWk
    have hRankEq : (P' * W * Q').rank = (P * botLeft W * Q).rank := by
      apply le_antisymm
      · rw [hFactPUQ W]
        exact le_trans (Matrix.rank_mul_le_left _ Jtop) (Matrix.rank_mul_le_right Jtopᵀ _)
      · have hRec : Jtop * (P' * W * Q') * Jtopᵀ = P * botLeft W * Q := by
          rw [hFactPUQ W]
          calc
            Jtop * (Jtopᵀ * (P * botLeft W * Q) * Jtop) * Jtopᵀ
                = (Jtop * Jtopᵀ) * (P * botLeft W * Q) * (Jtop * Jtopᵀ) := by
                  simp only [Matrix.mul_assoc]
            _ = P * botLeft W * Q := by rw [hJtopOrth, one_mul, mul_one]
        conv_lhs => rw [← hRec]
        exact le_trans (Matrix.rank_mul_le_left _ Jtopᵀ) (Matrix.rank_mul_le_right Jtop _)
    rwa [hRankEq] at hBoundN
  have hWitRankPos : 1 ≤ (Pwit * botLeft W * Qwit).rank := by
    by_contra hNot
    have hRankZ : (Pwit * botLeft W * Qwit).rank = 0 := by omega
    change Module.finrank K (LinearMap.range (Pwit * botLeft W * Qwit).mulVecLin) = 0 at hRankZ
    have hBot := Submodule.finrank_eq_zero.mp hRankZ
    have hAllZ := LinearMap.range_eq_bot.mp hBot
    exact hWitNe (mulVecLin_injective (by simpa using hAllZ))
  have hkSuccLeN : k + 1 ≤ n := by
    calc
      k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) * (Pwit * botLeft W * Qwit).rank := Nat.mul_le_mul_left (k + 1) hWitRankPos
      _ ≤ n := hClaim13Bot Pwit Qwit hPQwit
  let A' : Matrix (Fin ρ) (Fin ρ) K := botLeft W
  have hA'NonScalar : ∀ c : K, A' ≠ c • (1 : Matrix (Fin ρ) (Fin ρ) K) := by
    intro c hEq
    have hZ : Pwit * A' * Qwit = 0 := by
      rw [hEq, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hPQwit, smul_zero]
    exact hWitNe hZ
  have hWspan : W ∈ wordSpan K S' k :=
    Submodule.subset_span ⟨k, le_rfl, hWk⟩
  -- 4. Candidate A via Claim 10 on `A'`:
  obtain ⟨δ, ψ, hDeltaGeTwo, hPsiDeg, hPApos, hPAmulLe, _⟩ :=
    exists_poly_rank_le_div_sq_zero_or_idem (by omega : 1 ≤ ρ) A' hA'NonScalar
  let HAstd : Matrix (Fin n) (Fin n) K := (Polynomial.aeval (Hstd * W) ψ) * Hstd
  have hHAstdEq : HAstd = embedTR (Polynomial.aeval A' ψ) := hIntertwine W ψ
  have hHAstdSq : HAstd * HAstd = 0 := by
    rw [hHAstdEq]
    exact hEmbedMul _ _
  have hHAstdRank : HAstd.rank = (Polynomial.aeval A' ψ).rank := by
    rw [hHAstdEq, hEmbedRank]
  have hHAstdSpan : HAstd ∈ wordSpan K S' (δ * lam + (δ - 1) * k) := by
    have hHWspan : Hstd * W ∈ wordSpan K S' (lam + k) :=
      mul_mem_wordSpan K S' hHstdSpan hWspan
    have hAevalSpan : Polynomial.aeval (Hstd * W) ψ ∈ wordSpan K S' ((δ - 1) * (lam + k)) :=
      aeval_mem_wordSpan_mul S' hHWspan ψ hPsiDeg
    have hProdSpan : HAstd ∈ wordSpan K S' ((δ - 1) * (lam + k) + lam) :=
      mul_mem_wordSpan K S' hAevalSpan hHstdSpan
    have hLenEq : (δ - 1) * (lam + k) + lam = δ * lam + (δ - 1) * k := by
      have hSub : (δ - 1) + 1 = δ := by omega
      calc
        (δ - 1) * (lam + k) + lam = ((δ - 1) + 1) * lam + (δ - 1) * k := by ring
        _ = δ * lam + (δ - 1) * k := by rw [hSub]
    rwa [hLenEq] at hProdSpan
  -- 5. Candidate B via Claim 12 + Claim 13 on `A'`:
  obtain ⟨μ, PB, QB, hPQB, hShiftLe⟩ := exists_orth_pair_for_scalar_shift A'
  let HBstd : Matrix (Fin n) (Fin n) K := Hstd * W * Hstd - μ • Hstd
  have hHBstdEq : HBstd = embedTR (A' - μ • (1 : Matrix (Fin ρ) (Fin ρ) K)) := by
    have hHWH : Hstd * W * Hstd = embedTR A' := by
      simpa [A'] using hIntertwine W Polynomial.X
    dsimp [HBstd]
    rw [hHWH, hHstdEq]
    dsimp [embedTR]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hHBstdSq : HBstd * HBstd = 0 := by
    rw [hHBstdEq]
    exact hEmbedMul _ _
  have hHBstdRank : HBstd.rank = (A' - μ • (1 : Matrix (Fin ρ) (Fin ρ) K)).rank := by
    rw [hHBstdEq, hEmbedRank]
  have hHBpos : 1 ≤ HBstd.rank := by
    rw [hHBstdRank]
    by_contra hNot
    have hRankZ : (A' - μ • (1 : Matrix (Fin ρ) (Fin ρ) K)).rank = 0 := by omega
    change Module.finrank K
      (LinearMap.range (A' - μ • (1 : Matrix (Fin ρ) (Fin ρ) K)).mulVecLin) = 0 at hRankZ
    have hBot := Submodule.finrank_eq_zero.mp hRankZ
    have hAllZ := LinearMap.range_eq_bot.mp hBot
    have hMatZ : A' - μ • (1 : Matrix (Fin ρ) (Fin ρ) K) = 0 :=
      mulVecLin_injective (by simpa using hAllZ)
    exact hA'NonScalar μ (sub_eq_zero.mp hMatZ)
  have hHBmulLe : (k + 1) * HBstd.rank ≤ 2 * n := by
    rw [hHBstdRank]
    have hClaim13 := hClaim13Bot PB QB hPQB
    calc
      (k + 1) * (A' - μ • (1 : Matrix (Fin ρ) (Fin ρ) K)).rank
          ≤ (k + 1) * (2 * (PB * A' * QB).rank) := Nat.mul_le_mul_left (k + 1) hShiftLe
      _ = 2 * ((k + 1) * (PB * A' * QB).rank) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hClaim13
  have hHBstdSpan : HBstd ∈ wordSpan K S' (2 * lam + k) := by
    have hHWH : Hstd * W * Hstd ∈ wordSpan K S' (lam + k + lam) :=
      mul_mem_wordSpan K S' (mul_mem_wordSpan K S' hHstdSpan hWspan) hHstdSpan
    have hLenEq : lam + k + lam = 2 * lam + k := by omega
    rw [hLenEq] at hHWH
    have hHmono : Hstd ∈ wordSpan K S' (2 * lam + k) :=
      wordSpan_mono K S' (by omega : lam ≤ 2 * lam + k) hHstdSpan
    exact Submodule.sub_mem _ hHWH (Submodule.smul_mem _ μ hHmono)
  -- 6. Pull back `HAstd` and `HBstd` along `φ.symm`:
  let HA : Matrix (Fin n) (Fin n) K := φ.symm HAstd
  let HB : Matrix (Fin n) (Fin n) K := φ.symm HBstd
  have hHAsq : HA * HA = 0 := by
    dsimp [HA]
    rw [← map_mul, hHAstdSq, map_zero]
  have hHBsq : HB * HB = 0 := by
    dsimp [HB]
    rw [← map_mul, hHBstdSq, map_zero]
  refine ⟨k, δ, HA, HB, hkPos, hkSuccLeN, hDeltaGeTwo,
    hSymmMemSpan hHAstdSpan, hHAsq, ?_, ?_,
    hSymmMemSpan hHBstdSpan, hHBsq, ?_, ?_⟩
  · rw [hRankPhiSymm, hHAstdRank]; exact hPApos
  · rw [hRankPhiSymm, hHAstdRank]; exact hPAmulLe
  · rw [hRankPhiSymm]; exact hHBpos
  · rw [hRankPhiSymm]; exact hHBmulLe

end TwoBranchTransition

end TruthMines.Results.PazMatrixAlgebraLength
