import TruthMines.MultiCenterPadeDeterminantBarriers.MultiCenterPadeDeterminantObstruction

/-!
# `gridS` vs. `MCGrid` Rank Analysis, Certified Cost Envelopes, and Conditional Fixed-Cost Saddle-Point Implications

This module analyzes the row/column rank of multi-center Hasse–Schmidt Taylor cones when restricted
from the full monomial grid `MCGrid k m q` to the actual determinant columns `PastenCol m q v_vec`
(`gridS m q v_vec`), and derives both unconditional cost-envelope lower bounds and conditional
fixed-cost reverse-balance saddle-point implications:

1. **Full-Cone Rank-Drop Witness on `gridS` (`gridS_twoCenter_fullCone_rank_drop_witness`)**:
   Over `ℚ` at `k = m = q = 2`, `v_vec = ![0, 1]`, centers `![1, -1]`, and `Bset _ = {0}`, on every
   determinant column `s ∈ gridS 2 2 ![0, 1]` the shifted exponent `n = shiftedX 2 2 s` satisfies
   `2 ≤ n ≤ 6` and the six full-cone rows `(±1, (r, 0))` (`r = 0, 1, 2`) satisfy
   `15 R(1,0) - 7 R(1,1) + 2 R(1,2) = 15 R(-1,0) + 7 R(-1,1) + 2 R(-1,2) = (n - 3)(n - 5)`,
   proving `¬ LinearIndependent ℚ` on `PastenCol 2 2 ![0, 1]`. Thus the full `k`-center additive
   sum `∑_j #minimalTaylorCone(B_j) ≤ #ιA` requires independent full-grid `MCGrid` spanning.

2. **Unconditional `gridS` Order-Zero Column-Rank Bounds for Nonzero Centers
   (`gridS_zeroOrderCone_single_linearIndependent`, `gridS_zeroOrderCone_pair_linearIndependent`,
   `gridS_rowReduction_nonzero_row_budget`)**:
   On `PastenCol m q v_vec` (`gridS m q v_vec`, `2 ≤ m`, `2 ≤ q`, `∀ i, 2 * |v_vec i| ≤ m * q`),
   the `r = 0` slices `zeroOrderTaylorCone m q (Bset j)` are `K`-linearly independent for every
   single nonzero center `z j ≠ 0` and jointly `K`-linearly independent across every distinct pair
   `z j₁ ≠ z j₂` (`z j₁, z j₂ ≠ 0`), yielding single-center and pairwise two-center exponential
   row-budget bounds directly under `hSpanGrid` on `gridS m q v_vec`.

3. **Certified Cost Envelopes & Conditional Fixed-Cost Saddle-Point Implications
   (`multiCenter_certifiedUpperBound_obstruction`, `gridS_certifiedUpperBound_obstruction`,
   `multiCenter_pade_family_saddle_point_obstruction`,
   `gridS_pade_family_saddle_point_obstruction`)**:
   Unconditional `min (1 / 6) (c₀ / 4) * (W / Real.log W)` lower bounds on the cost envelope
   `(W / (m + 1) + c₀ * (#ιA / N₁)) / α_max` (under `MCGrid` spanning `hSpan`, or on `gridS` under
   `hSpanGrid` for nonzero centers), together with conditional fixed-cost implications deriving
   `min (1 / 6) (c₀ / 4) * (W / Real.log W) ≤ G_tot` under `W ≤ t + G_tot` (`16 ≤ W`, `0 < c₀`) and
   the explicit reverse-balance lower bound
   `hContra : (t + G_tot) / (m + 1) + c₀ * (#ιA / N₁) ≤ ∑ j, avgValuationGain m q (Bset j) * G j`.
-/

set_option autoImplicit false

namespace TruthMines.MultiCenterPadeDeterminantBarriers

open scoped Classical Finset BigOperators Matrix NumberField
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 3: `gridS` vs. `MCGrid` Rank Analysis, Certified Cost Envelopes, and Conditional Fixed-Cost Saddle-Point Implications -/

/-- On `gridS 2 2 ![0, 1]`, the shifted first exponent `shiftedX 2 2 s` takes only the five values
`2, 3, 4, 5, 6`. -/
lemma gridS_two_two_shiftedX_bounds {s : ℤ × (Fin 2 → ℕ)}
    (hs : s ∈ gridS 2 2 (![0, 1] : Fin 2 → ℤ)) :
    (2 ≤ shiftedX 2 2 s ∧ shiftedX 2 2 s ≤ 6) ∧
      (shiftedX 2 2 s = 2 ∨ shiftedX 2 2 s = 3 ∨ shiftedX 2 2 s = 4 ∨
        shiftedX 2 2 s = 5 ∨ shiftedX 2 2 s = 6) := by
  have hv22 : ∀ i : Fin 2, 2 * |((![0, 1] : Fin 2 → ℤ) i)| ≤ (2 : ℤ) * (2 : ℤ) := by
    intro i; fin_cases i <;> norm_num
  have hV_x : ∀ p ∈ gridV 2 2 (![0, 1] : Fin 2 → ℤ), -2 ≤ p.1 ∧ p.1 ≤ 1 := by
    intro p hp
    rcases p with ⟨x, y⟩
    obtain ⟨hy, h0, hlt⟩ := (mem_gridV_iff (by decide) (by decide) hv22).mp hp
    rw [Fin.sum_univ_two] at hy h0 hlt
    dsimp only [paramK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hy h0 hlt
    omega
  have hs_x : -2 ≤ s.1 ∧ s.1 ≤ 2 := by
    rcases Finset.mem_union.mp hs with hV | himg
    · have hx := hV_x s hV
      omega
    · rcases Finset.mem_image.mp himg with ⟨p, hp, rfl⟩
      have hx := hV_x p hp
      dsimp only
      omega
  have hsc : (shiftC 2 2 : ℤ) = 4 := by decide
  dsimp only [shiftedX]
  rw [hsc]
  omega

/-- **Full-Cone Rank-Drop Witness on `gridS 2 2 ![0, 1]`**:
Over `ℚ`, for `k = m = q = 2`, `v_vec = ![0, 1]`, centers `+1` and `-1`, and shift sets `{0}`,
all six jet rows `(±1, (r, 0))` (`r = 0, 1, 2`) belong to `minimalTaylorCone 2 2 {0}`, yet on every
determinant column `s ∈ gridS 2 2 ![0, 1]` their shifted exponent `n = shiftedX 2 2 s` satisfies
`2 ≤ n ≤ 6` and
`15 R(1,(0,0)) s - 7 R(1,(1,0)) s + 2 R(1,(2,0)) s =
 15 R(-1,(0,0)) s + 7 R(-1,(1,0)) s + 2 R(-1,(2,0)) s = (n - 3) * (n - 5)`.
Consequently, the full two-center Taylor-cone family fails to be `ℚ`-linearly independent when
restricted from `MCGrid 2 2 2` to `PastenCol 2 2 ![0, 1]`. -/
theorem gridS_twoCenter_fullCone_rank_drop_witness :
    let v22 : Fin 2 → ℤ := ![0, 1]
    let z22 : Fin 2 → ℚ := ![1, -1]
    let B0 : Finset (Fin 2 → ℕ) := {(0 : Fin 2 → ℕ)}
    (∀ r : Fin 3, (r.1, (0 : Fin 2 → ℕ)) ∈ minimalTaylorCone 2 2 B0) ∧
    (∀ s ∈ gridS 2 2 v22,
      2 ≤ shiftedX 2 2 s ∧ shiftedX 2 2 s ≤ 6 ∧
      15 * mcCenterHasseGridRow 2 2 (1 : ℚ) (0, (0 : Fin 2 → ℕ)) s -
        7 * mcCenterHasseGridRow 2 2 (1 : ℚ) (1, (0 : Fin 2 → ℕ)) s +
        2 * mcCenterHasseGridRow 2 2 (1 : ℚ) (2, (0 : Fin 2 → ℕ)) s =
          ((shiftedX 2 2 s : ℚ) - 3) * ((shiftedX 2 2 s : ℚ) - 5) ∧
      15 * mcCenterHasseGridRow 2 2 (-1 : ℚ) (0, (0 : Fin 2 → ℕ)) s +
        7 * mcCenterHasseGridRow 2 2 (-1 : ℚ) (1, (0 : Fin 2 → ℕ)) s +
        2 * mcCenterHasseGridRow 2 2 (-1 : ℚ) (2, (0 : Fin 2 → ℕ)) s =
          ((shiftedX 2 2 s : ℚ) - 3) * ((shiftedX 2 2 s : ℚ) - 5)) ∧
    ¬ LinearIndependent ℚ
      (fun idx : Fin 2 × {p // p ∈ minimalTaylorCone 2 2 B0} =>
        fun s : PastenCol 2 2 v22 =>
          mcCenterHasseGridRow 2 2 (z22 idx.1) idx.2.1 s.1) := by
  intro v22 z22 B0
  have hMem : ∀ r : Fin 3, (r.1, (0 : Fin 2 → ℕ)) ∈ minimalTaylorCone 2 2 B0 := by
    intro r
    rw [mem_minimalTaylorCone_iff, mem_AIndex_iff (by decide)]
    refine ⟨?_, (0 : Fin 2 → ℕ), Finset.mem_singleton_self _, fun _ => le_rfl⟩
    rw [Fin.sum_univ_two]
    dsimp only [paramD, Pi.zero_apply]
    fin_cases r <;> decide
  have hId : ∀ s ∈ gridS 2 2 v22,
      2 ≤ shiftedX 2 2 s ∧ shiftedX 2 2 s ≤ 6 ∧
      15 * mcCenterHasseGridRow 2 2 (1 : ℚ) (0, (0 : Fin 2 → ℕ)) s -
        7 * mcCenterHasseGridRow 2 2 (1 : ℚ) (1, (0 : Fin 2 → ℕ)) s +
        2 * mcCenterHasseGridRow 2 2 (1 : ℚ) (2, (0 : Fin 2 → ℕ)) s =
          ((shiftedX 2 2 s : ℚ) - 3) * ((shiftedX 2 2 s : ℚ) - 5) ∧
      15 * mcCenterHasseGridRow 2 2 (-1 : ℚ) (0, (0 : Fin 2 → ℕ)) s +
        7 * mcCenterHasseGridRow 2 2 (-1 : ℚ) (1, (0 : Fin 2 → ℕ)) s +
        2 * mcCenterHasseGridRow 2 2 (-1 : ℚ) (2, (0 : Fin 2 → ℕ)) s =
          ((shiftedX 2 2 s : ℚ) - 3) * ((shiftedX 2 2 s : ℚ) - 5) := by
    intro s hs
    obtain ⟨⟨hlo, hhi⟩, hcases⟩ := gridS_two_two_shiftedX_bounds hs
    refine ⟨hlo, hhi, ?_⟩
    have hprod : (∏ i : Fin 2, ((s.2 i).choose ((0 : Fin 2 → ℕ) i) : ℚ)) = 1 := by
      rw [Fin.prod_univ_two]; simp
    dsimp only [mcCenterHasseGridRow]
    rw [hprod]
    rcases hcases with hn | hn | hn | hn | hn <;> rw [hn]
    · have c0 : Nat.choose 2 0 = 1 := by decide
      have c1 : Nat.choose 2 1 = 2 := by decide
      have c2 : Nat.choose 2 2 = 1 := by decide
      rw [c0, c1, c2]; constructor <;> norm_num
    · have c0 : Nat.choose 3 0 = 1 := by decide
      have c1 : Nat.choose 3 1 = 3 := by decide
      have c2 : Nat.choose 3 2 = 3 := by decide
      rw [c0, c1, c2]; constructor <;> norm_num
    · have c0 : Nat.choose 4 0 = 1 := by decide
      have c1 : Nat.choose 4 1 = 4 := by decide
      have c2 : Nat.choose 4 2 = 6 := by decide
      rw [c0, c1, c2]; constructor <;> norm_num
    · have c0 : Nat.choose 5 0 = 1 := by decide
      have c1 : Nat.choose 5 1 = 5 := by decide
      have c2 : Nat.choose 5 2 = 10 := by decide
      rw [c0, c1, c2]; constructor <;> norm_num
    · have c0 : Nat.choose 6 0 = 1 := by decide
      have c1 : Nat.choose 6 1 = 6 := by decide
      have c2 : Nat.choose 6 2 = 15 := by decide
      rw [c0, c1, c2]; constructor <;> norm_num
  refine ⟨hMem, hId, ?_⟩
  intro hLin
  let Idx := Fin 2 × {p // p ∈ minimalTaylorCone 2 2 B0}
  let emb6 : Fin 6 → Idx :=
    ![(0, ⟨(0, 0), hMem 0⟩),
      (0, ⟨(1, 0), hMem 1⟩),
      (0, ⟨(2, 0), hMem 2⟩),
      (1, ⟨(0, 0), hMem 0⟩),
      (1, ⟨(1, 0), hMem 1⟩),
      (1, ⟨(2, 0), hMem 2⟩)]
  have hproj : ∀ x : Fin 6, ((emb6 x).1.1, (emb6 x).2.1.1) = (x.1 / 3, x.1 % 3) := by
    intro x; fin_cases x <;> rfl
  have hemb_inj : Function.Injective emb6 := by
    intro a b hab
    have hp : (a.1 / 3, a.1 % 3) = (b.1 / 3, b.1 % 3) :=
      (hproj a).symm.trans ((congrArg (fun u : Idx => (u.1.1, u.2.1.1)) hab).trans (hproj b))
    have hdiv : a.1 / 3 = b.1 / 3 := (Prod.mk.inj hp).1
    have hmod : a.1 % 3 = b.1 % 3 := (Prod.mk.inj hp).2
    ext
    omega
  have hLin6 := hLin.comp emb6 hemb_inj
  let w : Fin 6 → ℚ := ![15, -7, 2, -15, -7, -2]
  have hw_rel :
      ∑ a : Fin 6,
        w a • (fun s : PastenCol 2 2 v22 =>
          mcCenterHasseGridRow 2 2 (z22 (emb6 a).1) (emb6 a).2.1 s.1) = 0 := by
    ext s
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
    change 15 * mcCenterHasseGridRow 2 2 1 (0, 0) s.1 +
      (-7) * mcCenterHasseGridRow 2 2 1 (1, 0) s.1 +
      2 * mcCenterHasseGridRow 2 2 1 (2, 0) s.1 +
      (-15) * mcCenterHasseGridRow 2 2 (-1) (0, 0) s.1 +
      (-7) * mcCenterHasseGridRow 2 2 (-1) (1, 0) s.1 +
      (-2) * mcCenterHasseGridRow 2 2 (-1) (2, 0) s.1 = 0
    obtain ⟨_, _, hpos, hneg⟩ := hId s.1 s.2
    linarith
  have hw0 := Fintype.linearIndependent_iff.mp hLin6 w hw_rel 0
  dsimp only [w, Matrix.cons_val_zero] at hw0
  norm_num at hw0

private lemma eval_zeroOrderCone_at_minimal {K : Type*} [Field K]
    {k m q : ℕ} (z : Fin k → K) (Bset : Fin k → Finset (Fin m → ℕ))
    (c : ((j : Fin k) × {ν // ν ∈ zeroOrderTaylorCone m q (Bset j)}) → K)
    (ν_star : Fin m → ℕ)
    (hMinLe : ∀ idx : (j : Fin k) × {ν // ν ∈ zeroOrderTaylorCone m q (Bset j)},
      c idx ≠ 0 → ∑ i : Fin m, ν_star i ≤ ∑ i : Fin m, idx.2.1 i)
    (x : ℤ) :
    (∑ idx : (j : Fin k) × {ν // ν ∈ zeroOrderTaylorCone m q (Bset j)},
        c idx * mcCenterHasseGridRow m q (z idx.1) (0, idx.2.1) (x, ν_star)) =
      ∑ j : Fin k,
        (if h : ν_star ∈ zeroOrderTaylorCone m q (Bset j) then
          c ⟨j, ⟨ν_star, h⟩⟩
        else 0) * (z j) ^ (shiftedX m q (x, ν_star)) := by
  let Idx := (j : Fin k) × {ν // ν ∈ zeroOrderTaylorCone m q (Bset j)}
  let c_slice : Fin k → K := fun j =>
    if h : ν_star ∈ zeroOrderTaylorCone m q (Bset j) then c ⟨j, ⟨ν_star, h⟩⟩ else 0
  change (∑ idx : Idx, c idx * mcCenterHasseGridRow m q (z idx.1) (0, idx.2.1) (x, ν_star)) =
    ∑ j : Fin k, c_slice j * (z j) ^ (shiftedX m q (x, ν_star))
  have hFilter :
      (∑ idx : Idx, c idx * mcCenterHasseGridRow m q (z idx.1) (0, idx.2.1) (x, ν_star)) =
        ∑ idx ∈ (Finset.univ : Finset Idx).filter (fun idx => idx.2.1 = ν_star),
          c idx * (z idx.1) ^ (shiftedX m q (x, ν_star)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ => ?_
    by_cases hci : c idx = 0
    · simp [hci]
    · have hSumGe := hMinLe idx hci
      by_cases hEqNu : idx.2.1 = ν_star
      · simp only [hEqNu, ↓reduceIte, mcCenterHasseGridRow, Nat.choose_zero_right, Nat.sub_zero,
          Nat.cast_one, one_mul]
        have hOne : (∏ i : Fin m, ((ν_star i).choose (ν_star i) : K)) = 1 :=
          Finset.prod_eq_one fun i _ => by simp
        rw [hOne, mul_one]
      · simp only [hEqNu, ↓reduceIte]
        have hGt : ∃ i₀ : Fin m, ν_star i₀ < idx.2.1 i₀ := by
          by_contra hAllLe
          apply hEqNu
          ext i
          have hAllLe' : ∀ i' : Fin m, idx.2.1 i' ≤ ν_star i' := fun i' => by
            by_contra hNotLe'
            exact hAllLe ⟨i', Nat.lt_of_not_le hNotLe'⟩
          have hSumEq : (∑ i', idx.2.1 i') = ∑ i', ν_star i' :=
            le_antisymm (Finset.sum_le_sum fun i' _ => hAllLe' i') hSumGe
          have hSub : (∑ i', (ν_star i' - idx.2.1 i')) = 0 := by
            rw [Finset.sum_tsub_distrib _ fun i' _ => hAllLe' i', hSumEq, Nat.sub_self]
          have hiSub0 : ν_star i - idx.2.1 i = 0 :=
            Nat.eq_zero_of_le_zero
              ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
                hSub.le)
          have hiLe := hAllLe' i
          omega
        obtain ⟨i₀, hi₀⟩ := hGt
        have hProdZero : (∏ i : Fin m, ((ν_star i).choose (idx.2.1 i) : K)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        simp [mcCenterHasseGridRow, hProdZero]
  rw [hFilter]
  symm
  rw [show (∑ j : Fin k, c_slice j * (z j) ^ (shiftedX m q (x, ν_star))) =
        ∑ j ∈ (Finset.univ : Finset (Fin k)).filter
          (fun j => ν_star ∈ zeroOrderTaylorCone m q (Bset j)),
          c_slice j * (z j) ^ (shiftedX m q (x, ν_star)) by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hMem : ν_star ∈ zeroOrderTaylorCone m q (Bset j)
        · simp [hMem]
        · simp [c_slice, hMem]]
  refine Finset.sum_bij
    (fun j hj => (⟨j, ⟨ν_star, (Finset.mem_filter.mp hj).2⟩⟩ : Idx))
    (fun _ _ => by simp)
    (fun j₁ _ j₂ _ hEq => congrArg Sigma.fst hEq)
    (fun idx hIdx => by
      have hNu : idx.2.1 = ν_star := (Finset.mem_filter.mp hIdx).2
      have hMem : ν_star ∈ zeroOrderTaylorCone m q (Bset idx.1) := hNu ▸ idx.2.2
      refine ⟨idx.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMem⟩, ?_⟩
      rcases idx with ⟨j, ⟨ν, hν⟩⟩
      dsimp only at hNu ⊢
      subst hNu
      rfl)
    (fun j hj => by
      have hMem := (Finset.mem_filter.mp hj).2
      simp [c_slice, hMem])

/-- **Single-Center `r = 0` Taylor-Cone Slice Linear Independence on `PastenCol m q v_vec` (`gridS`)**:
For any field `K`, `2 ≤ m`, `2 ≤ q`, `∀ i, 2 * |v_vec i| ≤ m * q`, and nonzero center `z₀ ≠ 0`,
the order-zero Taylor-cone rows `ν ↦ (s ↦ mcCenterHasseGridRow m q z₀ (0, ν) s.1)` are
`K`-linearly independent directly on the actual determinant columns `PastenCol m q v_vec`. -/
theorem gridS_zeroOrderCone_single_linearIndependent {K : Type*} [Field K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z₀ : K} (hz₀ : z₀ ≠ 0) (B : Finset (Fin m → ℕ)) :
    LinearIndependent K
      (fun ν : {ν // ν ∈ zeroOrderTaylorCone m q B} =>
        fun s : PastenCol m q v_vec => mcCenterHasseGridRow m q z₀ (0, ν.1) s.1) := by
  let z1 : Fin 1 → K := fun _ => z₀
  let B1 : Fin 1 → Finset (Fin m → ℕ) := fun _ => B
  let Idx := (j : Fin 1) × {ν // ν ∈ zeroOrderTaylorCone m q (B1 j)}
  suffices hSig : LinearIndependent K
      (fun idx : Idx =>
        fun s : PastenCol m q v_vec => mcCenterHasseGridRow m q (z1 idx.1) (0, idx.2.1) s.1) by
    exact hSig.comp (fun ν => (⟨0, ν⟩ : Idx))
      (fun _ _ hab => by cases hab; rfl)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hNotAllZero
  have hSuppNe : ((Finset.univ : Finset Idx).filter (fun idx => c idx ≠ 0)).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hNotAllZero
    intro idx
    by_contra hNe
    have hMem : idx ∈ (Finset.univ : Finset Idx).filter (fun idx => c idx ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hNe⟩
    rw [hEmp] at hMem
    exact Finset.notMem_empty idx hMem
  let S_act := (Finset.univ : Finset Idx).filter (fun idx => c idx ≠ 0)
  obtain ⟨idx_min, hIdxMinMem, hMinLe⟩ :=
    Finset.exists_min_image S_act (fun idx : Idx => ∑ i : Fin m, idx.2.1 i) hSuppNe
  have hcMinNe : c idx_min ≠ 0 := (Finset.mem_filter.mp hIdxMinMem).2
  rcases idx_min with ⟨j_m, ⟨ν_star, hν_m⟩⟩
  have hν_le_K : ∑ i : Fin m, ν_star i ≤ paramK m q := by
    have hD_le_K : paramD m q ≤ paramK m q := by dsimp only [paramD, paramK]; nlinarith
    have hle_D := mem_multiIndicesLe.mp (Finset.mem_filter.mp hν_m).1
    exact hle_D.trans hD_le_K
  obtain ⟨x₀, hx₀⟩ := exists_mem_gridV_of_sum_le hm hq hv hν_le_K
  let s₀ : PastenCol m q v_vec := ⟨(x₀, ν_star), Finset.mem_union_left _ hx₀⟩
  have hEval₀ := congrFun hc s₀
  rw [Finset.sum_apply, Pi.zero_apply] at hEval₀
  simp only [Pi.smul_apply, smul_eq_mul] at hEval₀
  have hCollapse :=
    eval_zeroOrderCone_at_minimal z1 B1 c ν_star
      (fun idx hci => hMinLe idx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hci⟩)) x₀
  dsimp only [s₀] at hEval₀
  rw [hCollapse, Fin.sum_univ_one] at hEval₀
  have hj_m : j_m = 0 := Subsingleton.elim j_m 0
  subst hj_m
  simp only [hν_m, ↓reduceDIte, z1] at hEval₀
  exact (mul_ne_zero hcMinNe (pow_ne_zero _ hz₀)) hEval₀

/-- **Two-Center `r = 0` Taylor-Cone Slice Linear Independence on `PastenCol m q v_vec` (`gridS`)**:
For any field `K`, `2 ≤ m`, `2 ≤ q`, `∀ i, 2 * |v_vec i| ≤ m * q`, and any **two distinct nonzero**
centers `z : Fin 2 → K` (`z 0 ≠ 0`, `z 1 ≠ 0`, `z 0 ≠ z 1`), the combined two-center order-zero
Taylor-cone rows `(b, ν) ↦ (s ↦ mcCenterHasseGridRow m q (z b) (0, ν) s.1)` are jointly `K`-linearly
independent directly on the actual determinant columns `PastenCol m q v_vec` (`gridS m q v_vec`),
because `gridS = gridV ∪ (gridV + (1, 0))` supplies two consecutive shifted exponents `(n₀, n₀ + 1)`
at every multi-index `ν_star` with `∑ i, ν_star i ≤ paramK m q`. -/
theorem gridS_zeroOrderCone_pair_linearIndependent {K : Type*} [Field K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z : Fin 2 → K} (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) (hne : z 0 ≠ z 1)
    (B : Fin 2 → Finset (Fin m → ℕ)) :
    LinearIndependent K
      (fun idx : (b : Fin 2) × {ν // ν ∈ zeroOrderTaylorCone m q (B b)} =>
        fun s : PastenCol m q v_vec => mcCenterHasseGridRow m q (z idx.1) (0, idx.2.1) s.1) := by
  let Idx := (b : Fin 2) × {ν // ν ∈ zeroOrderTaylorCone m q (B b)}
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hNotAllZero
  have hSuppNe : ((Finset.univ : Finset Idx).filter (fun idx => c idx ≠ 0)).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hNotAllZero
    intro idx
    by_contra hNe
    have hMem : idx ∈ (Finset.univ : Finset Idx).filter (fun idx => c idx ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hNe⟩
    rw [hEmp] at hMem
    exact Finset.notMem_empty idx hMem
  let S_act := (Finset.univ : Finset Idx).filter (fun idx => c idx ≠ 0)
  obtain ⟨idx_min, hIdxMinMem, hMinLe⟩ :=
    Finset.exists_min_image S_act (fun idx : Idx => ∑ i : Fin m, idx.2.1 i) hSuppNe
  have hcMinNe : c idx_min ≠ 0 := (Finset.mem_filter.mp hIdxMinMem).2
  rcases idx_min with ⟨b_m, ⟨ν_star, hν_m⟩⟩
  have hν_le_K : ∑ i : Fin m, ν_star i ≤ paramK m q := by
    have hD_le_K : paramD m q ≤ paramK m q := by dsimp only [paramD, paramK]; nlinarith
    have hle_D := mem_multiIndicesLe.mp (Finset.mem_filter.mp hν_m).1
    exact hle_D.trans hD_le_K
  obtain ⟨x₀, hx₀⟩ := exists_mem_gridV_of_sum_le hm hq hv hν_le_K
  have hs₀_mem : (x₀, ν_star) ∈ gridS m q v_vec := Finset.mem_union_left _ hx₀
  have hs₁_mem : (x₀ + 1, ν_star) ∈ gridS m q v_vec :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x₀, ν_star), hx₀, rfl⟩)
  let s₀ : PastenCol m q v_vec := ⟨(x₀, ν_star), hs₀_mem⟩
  let s₁ : PastenCol m q v_vec := ⟨(x₀ + 1, ν_star), hs₁_mem⟩
  set n₀ := shiftedX m q (x₀, ν_star)
  have hn₁ : shiftedX m q (x₀ + 1, ν_star) = n₀ + 1 := by
    have hZ₀ := (gridS_bounds hm hq hv hs₀_mem).2.2.1
    have hZ₁ := (gridS_bounds hm hq hv hs₁_mem).2.2.1
    have hCast : ((shiftedX m q (x₀ + 1, ν_star) : ℕ) : ℤ) = ((n₀ + 1 : ℕ) : ℤ) := by
      push_cast
      dsimp only [n₀] at *
      linarith
    exact_mod_cast hCast
  let d : Fin 2 → K := fun b =>
    if h : ν_star ∈ zeroOrderTaylorCone m q (B b) then c ⟨b, ⟨ν_star, h⟩⟩ else 0
  have hEq₀ : d 0 * (z 0) ^ n₀ + d 1 * (z 1) ^ n₀ = 0 := by
    have hEval₀ := congrFun hc s₀
    rw [Finset.sum_apply, Pi.zero_apply] at hEval₀
    simp only [Pi.smul_apply, smul_eq_mul] at hEval₀
    dsimp only [s₀] at hEval₀
    rw [eval_zeroOrderCone_at_minimal z B c ν_star
      (fun idx hci => hMinLe idx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hci⟩)) x₀,
      Fin.sum_univ_two] at hEval₀
    exact hEval₀
  have hEq₁ : d 0 * (z 0) ^ (n₀ + 1) + d 1 * (z 1) ^ (n₀ + 1) = 0 := by
    have hEval₁ := congrFun hc s₁
    rw [Finset.sum_apply, Pi.zero_apply] at hEval₁
    simp only [Pi.smul_apply, smul_eq_mul] at hEval₁
    dsimp only [s₁] at hEval₁
    rw [eval_zeroOrderCone_at_minimal z B c ν_star
      (fun idx hci => hMinLe idx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hci⟩)) (x₀ + 1),
      Fin.sum_univ_two, hn₁] at hEval₁
    exact hEval₁
  have hd0_mul : d 0 * (z 0) ^ n₀ * (z 0 - z 1) = 0 := by
    have hlin :
        d 0 * (z 0) ^ n₀ * (z 0 - z 1) =
          (d 0 * (z 0) ^ (n₀ + 1) + d 1 * (z 1) ^ (n₀ + 1)) -
            z 1 * (d 0 * (z 0) ^ n₀ + d 1 * (z 1) ^ n₀) := by
      simp only [pow_succ]; ring
    rw [hlin, hEq₁, hEq₀]; ring
  have hd0 : d 0 = 0 := by
    rcases mul_eq_zero.mp hd0_mul with h01 | hdiff
    · rcases mul_eq_zero.mp h01 with hd0 | hpow0
      · exact hd0
      · exact False.elim (pow_ne_zero n₀ hz0 hpow0)
    · exact False.elim (hne (sub_eq_zero.mp hdiff))
  have hd1 : d 1 = 0 := by
    rw [hd0, zero_mul, zero_add] at hEq₀
    rcases mul_eq_zero.mp hEq₀ with hd1 | hpow1
    · exact hd1
    · exact False.elim (pow_ne_zero n₀ hz1 hpow1)
  have hdb : d b_m = 0 := by
    fin_cases b_m
    · exact hd0
    · exact hd1
  dsimp only [d] at hdb
  simp only [hν_m, ↓reduceDIte] at hdb
  exact hcMinNe hdb

/-- **Unconditional `gridS` Column-Rank and Exponential Row-Budget Bounds for Nonzero Centers**:
Under the actual `gridS`-spanning hypothesis `hSpanGrid` of `reducedMultiCenterSubmatrix_inr` and
`multiCenter_adelic_determinant_balance` (`2 ≤ m`, `2 ≤ q`, `1 ≤ N₁`, `∀ i, 2 * |v_vec i| ≤ m * q`,
`#(Bset j) = N₁`, `∑ i, β i < paramD m q`), whenever the injective centers `z : Fin k → K` are all
nonzero (`∀ j, z j ≠ 0`):
1. For every center `j : Fin k`, `(zeroOrderTaylorCone m q (Bset j)).card ≤ Fintype.card ιA` and
   `(avgValuationGain m q (Bset j) / 4) * Real.exp (avgValuationGain m q (Bset j) * m / 3) ≤ #ιA / N₁`;
2. For every distinct pair `j₁ ≠ j₂` in `Fin k`,
   `(zeroOrderTaylorCone m q (Bset j₁)).card + (zeroOrderTaylorCone m q (Bset j₂)).card ≤ Fintype.card ιA`
   and `(α_{j₁} / 4) * exp (α_{j₁} * m / 3) + (α_{j₂} / 4) * exp (α_{j₂} * m / 3) ≤ #ιA / N₁`. -/
theorem gridS_rowReduction_nonzero_row_budget {K ιA : Type*} [Field K] [Fintype ιA]
    {k m q N₁ : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hN₁ : 1 ≤ N₁)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z : Fin k → K} (hz : Function.Injective z) (hz_nz : ∀ j : Fin k, z j ≠ 0)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K)
    (hSpanGrid : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∀ s ∈ gridS m q v_vec,
        ∑ a : ιA, X_coeff j p a * rowA a s = mcCenterHasseGridRow m q (z j) p s) :
    (∀ j : Fin k,
      (zeroOrderTaylorCone m q (Bset j)).card ≤ Fintype.card ιA ∧
      (avgValuationGain m q (Bset j) / 4) *
        Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3) ≤
          (Fintype.card ιA : ℝ) / (N₁ : ℝ)) ∧
    (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      (zeroOrderTaylorCone m q (Bset j₁)).card +
        (zeroOrderTaylorCone m q (Bset j₂)).card ≤ Fintype.card ιA ∧
      (avgValuationGain m q (Bset j₁) / 4) *
        Real.exp (avgValuationGain m q (Bset j₁) * (m : ℝ) / 3) +
      (avgValuationGain m q (Bset j₂) / 4) *
        Real.exp (avgValuationGain m q (Bset j₂) * (m : ℝ) / 3) ≤
          (Fintype.card ιA : ℝ) / (N₁ : ℝ)) := by
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN₁)
  let pullRowA : ιA → (PastenCol m q v_vec → K) := fun a s => rowA a s.1
  let V : Submodule K (PastenCol m q v_vec → K) := Submodule.span K (Set.range pullRowA)
  have hFinrankLe : Module.finrank K V ≤ Fintype.card ιA := finrank_range_le_card pullRowA
  have hMemV : ∀ (j : Fin k) (ν : {ν // ν ∈ zeroOrderTaylorCone m q (Bset j)}),
      (fun s : PastenCol m q v_vec => mcCenterHasseGridRow m q (z j) (0, ν.1) s.1) ∈ V := by
    intro j ν
    have hpCone : ((0 : ℕ), ν.1) ∈ minimalTaylorCone m q (Bset j) :=
      (mem_zeroOrderTaylorCone_iff (by omega : 1 ≤ q)).mp ν.2
    have hEq :
        (fun s : PastenCol m q v_vec => mcCenterHasseGridRow m q (z j) (0, ν.1) s.1) =
          ∑ a : ιA, X_coeff j (0, ν.1) a • pullRowA a := by
      ext s
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, pullRowA]
      exact (hSpanGrid j (0, ν.1) hpCone s.1 s.2).symm
    rw [hEq]
    exact Submodule.sum_mem V fun a _ =>
      Submodule.smul_mem V (X_coeff j (0, ν.1) a) (Submodule.subset_span ⟨a, rfl⟩)
  have hOneExp : ∀ j : Fin k,
      (avgValuationGain m q (Bset j) / 4) *
        Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3) * (N₁ : ℝ) ≤
          ((zeroOrderTaylorCone m q (Bset j)).card : ℝ) := by
    intro j
    have hNe : (Bset j).Nonempty := Finset.card_pos.mp (by rw [hB_card j]; omega)
    have hCardJ := zeroOrderTaylorCone_card_ge (by omega : 1 ≤ m) hq hNe (hB_lt j)
    dsimp only at hCardJ
    rwa [hB_card j] at hCardJ
  refine ⟨fun j => ?_, fun j₁ j₂ hj12 => ?_⟩
  · let vSub : {ν // ν ∈ zeroOrderTaylorCone m q (Bset j)} → V :=
      fun ν => ⟨_, hMemV j ν⟩
    have hComp1 : V.subtype ∘ vSub =
        fun ν : {ν // ν ∈ zeroOrderTaylorCone m q (Bset j)} =>
          fun s : PastenCol m q v_vec => mcCenterHasseGridRow m q (z j) (0, ν.1) s.1 := rfl
    have hLinSub : LinearIndependent K vSub :=
      LinearIndependent.of_comp V.subtype
        (hComp1 ▸ gridS_zeroOrderCone_single_linearIndependent hm hq hv (hz_nz j) (Bset j))
    have hCardNat : (zeroOrderTaylorCone m q (Bset j)).card ≤ Fintype.card ιA := by
      simpa using hLinSub.fintype_card_le_finrank.trans hFinrankLe
    refine ⟨hCardNat, ?_⟩
    rw [le_div_iff₀ hN₁_pos]
    exact (hOneExp j).trans (by exact_mod_cast hCardNat)
  · let jMap : Fin 2 → Fin k := ![j₁, j₂]
    let z2 : Fin 2 → K := fun b => z (jMap b)
    let B2 : Fin 2 → Finset (Fin m → ℕ) := fun b => Bset (jMap b)
    let Idx2 := (b : Fin 2) × {ν // ν ∈ zeroOrderTaylorCone m q (B2 b)}
    let vSub2 : Idx2 → V := fun idx => ⟨_, hMemV (jMap idx.1) idx.2⟩
    have hComp2 : V.subtype ∘ vSub2 =
        fun idx : Idx2 =>
          fun s : PastenCol m q v_vec =>
            mcCenterHasseGridRow m q (z2 idx.1) (0, idx.2.1) s.1 := rfl
    have hLinRaw : LinearIndependent K
        (fun idx : Idx2 =>
          fun s : PastenCol m q v_vec =>
            mcCenterHasseGridRow m q (z2 idx.1) (0, idx.2.1) s.1) :=
      gridS_zeroOrderCone_pair_linearIndependent (z := z2) hm hq hv
        (hz_nz j₁) (hz_nz j₂) (fun hEq => hj12 (hz hEq)) B2
    have hLinSub2 : LinearIndependent K vSub2 :=
      LinearIndependent.of_comp V.subtype (hComp2 ▸ hLinRaw)
    have hCardIdx2 :
        Fintype.card Idx2 =
          (zeroOrderTaylorCone m q (Bset j₁)).card +
            (zeroOrderTaylorCone m q (Bset j₂)).card := by
      simp [Idx2, B2, Fin.sum_univ_two, jMap]
    have hCardNat2 :
        (zeroOrderTaylorCone m q (Bset j₁)).card +
          (zeroOrderTaylorCone m q (Bset j₂)).card ≤ Fintype.card ιA := by
      rw [← hCardIdx2]
      exact hLinSub2.fintype_card_le_finrank.trans hFinrankLe
    refine ⟨hCardNat2, ?_⟩
    rw [le_div_iff₀ hN₁_pos, add_mul]
    have hSumExp := add_le_add (hOneExp j₁) (hOneExp j₂)
    exact hSumExp.trans (by exact_mod_cast hCardNat2)

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
        mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  rw [Real.exp_neg] at hquarter
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_le_mul_of_nonneg_right hquarter he1_pos.le
  rw [inv_mul_cancel₀ he1_pos.ne'] at hmul
  linarith

private lemma saddle_point_core_bound
    {c₀ W α_max : ℝ} {m : ℕ} (hc₀ : 0 < c₀) (hW : 16 ≤ W) (hm : 1 ≤ m)
    (hα_pos : 0 < α_max) (_hα_le1 : α_max ≤ 1) :
    min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤
      (W / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3))) / α_max := by
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  rw [le_div_iff₀ hα_pos]
  by_cases hcase : α_max * ((m : ℝ) + 1) ≤ 6 * Real.log W
  · have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hTermNn : 0 ≤ c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) :=
      mul_nonneg hc₀.le (mul_nonneg (by linarith) (Real.exp_pos _).le)
    have h1 : (1 / 6 : ℝ) * (W / Real.log W) * α_max ≤ W / ((m : ℝ) + 1) := by
      rw [le_div_iff₀ hm1_pos]
      have hMul : ((1 / 6 : ℝ) * (W / Real.log W) * α_max) * ((m : ℝ) + 1) =
          (W / Real.log W) * ((α_max * ((m : ℝ) + 1)) / 6) := by ring
      rw [hMul]
      have hFracLe : (α_max * ((m : ℝ) + 1)) / 6 ≤ Real.log W := by linarith
      calc
        (W / Real.log W) * ((α_max * ((m : ℝ) + 1)) / 6)
          ≤ (W / Real.log W) * Real.log W :=
            mul_le_mul_of_nonneg_left hFracLe (div_nonneg (by linarith) hlogW_pos.le)
        _ = W := div_mul_cancel₀ W hlogW_pos.ne'
    calc
      min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) * α_max
        ≤ (1 / 6 : ℝ) * (W / Real.log W) * α_max :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg (by linarith) hlogW_pos.le))
            hα_pos.le
      _ ≤ W / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) := by
          linarith
  · have hgt : 6 * Real.log W < α_max * ((m : ℝ) + 1) := lt_of_not_ge hcase
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp_gt : W ≤ Real.exp (α_max * (m : ℝ) / 3) := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < W)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hlogW_ge1 : (1 : ℝ) ≤ Real.log W :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans exp_one_le_four (by linarith))
    have hDivLe : W / Real.log W ≤ W := div_le_self (by linarith) hlogW_ge1
    have hPos1 : 0 ≤ W / ((m : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
    calc
      min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) * α_max
        ≤ (c₀ / 4) * (W / Real.log W) * α_max :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg (by linarith) hlogW_pos.le))
            hα_pos.le
      _ ≤ (c₀ / 4) * W * α_max :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDivLe (by positivity)) hα_pos.le
      _ = c₀ * ((α_max / 4) * W) := by ring
      _ ≤ c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_gt (by linarith)) hc₀.le
      _ ≤ W / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) := by
          linarith

/-- **Certified Cost-Envelope Lower Bound under Full-Grid `MCGrid` Spanning**:
For every `k ≥ 1`, `m ≥ 1`, `q ≥ 2`, `N₁ ≥ 1`, injective centers `z : Fin k → K`, per-center
shift families `Bset : Fin k → Finset (Fin m → ℕ)` (`#(Bset j) = N₁`, `∑ β_i < paramD m q`), and
shared base row family `rowA : ιA → Grid → K` spanning all multi-center Hasse–Schmidt Taylor-cone
jets on the full monomial grid `MCGrid k m q` along `emb : MCGrid k m q → Grid`,
`multicenter_coprime_jet_dvd` forces the cost envelope `(W / (m + 1) + c₀ * (#ιA / N₁)) / α_max`
to be at least `min (1 / 6) (c₀ / 4) * (W / Real.log W)` for all `W ≥ 16` and `c₀ > 0`. -/
theorem multiCenter_certifiedUpperBound_obstruction {K : Type*} [Field K]
    {c₀ W : ℝ} (hc₀ : 0 < c₀) (hW : 16 ≤ W)
    {k m q N₁ : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q) (hN₁ : 1 ≤ N₁)
    {z : Fin k → K} (hz : Function.Injective z)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    {Grid ιA : Type*} [Fintype ιA]
    (emb : MCGrid k m q → Grid) (rowA : ιA → Grid → K)
    (hSpan : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∃ c : ιA → K, ∀ s : MCGrid k m q,
        ∑ a : ιA, c a * rowA a (emb s) = mcJetRow k m q (z j) p s) :
    ∃ j_max : Fin k,
      min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤
        (W / ((m : ℝ) + 1) + c₀ * ((Fintype.card ιA : ℝ) / (N₁ : ℝ))) /
          avgValuationGain m q (Bset j_max) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  obtain ⟨j_max, _, _⟩ := Finset.exists_max_image Finset.univ
    (fun j => avgValuationGain m q (Bset j)) hne
  refine ⟨j_max, ?_⟩
  have hBne : (Bset j_max).Nonempty := Finset.card_pos.mp (by rw [hB_card j_max]; omega)
  obtain ⟨hα_pos, hα_le1⟩ := avgValuationGain_bounds (by omega : 1 ≤ q) hBne (hB_lt j_max)
  have hRowAdd :=
    multicenter_rowReduction_additive_row_budget hm hq hN₁ hz Bset hB_card hB_lt emb rowA hSpan
  have hSingleLe :
      (avgValuationGain m q (Bset j_max) / 4) *
          Real.exp (avgValuationGain m q (Bset j_max) * (m : ℝ) / 3) ≤
        (Fintype.card ιA : ℝ) / (N₁ : ℝ) := by
    refine le_trans ?_ hRowAdd
    exact Finset.single_le_sum
      (f := fun j : Fin k =>
        (avgValuationGain m q (Bset j) / 4) *
          Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3))
      (fun j _ => by
        have hNeJ : (Bset j).Nonempty := Finset.card_pos.mp (by rw [hB_card j]; omega)
        have hPosJ := (avgValuationGain_bounds (by omega : 1 ≤ q) hNeJ (hB_lt j)).1
        exact mul_nonneg (by linarith) (Real.exp_pos _).le)
      (Finset.mem_univ j_max)
  refine (saddle_point_core_bound hc₀ hW hm hα_pos hα_le1).trans ?_
  exact div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSingleLe hc₀.le)) hα_pos.le

/-- **Certified Cost-Envelope Lower Bound on `gridS` for Nonzero Centers**:
For `1 ≤ k`, `2 ≤ m`, `2 ≤ q`, `1 ≤ N₁`, `∀ i, 2 * |v_vec i| ≤ m * q`, injective **nonzero**
centers `z : Fin k → K` (`∀ j, z j ≠ 0`), and any base row family `rowA : ιA → _ → K` satisfying
`hSpanGrid` on the actual determinant columns `gridS m q v_vec` alone, the `r = 0` column-rank
bound `gridS_rowReduction_nonzero_row_budget` forces the cost envelope
`(W / (m + 1) + c₀ * (#ιA / N₁)) / α_max` to be at least `min (1 / 6) (c₀ / 4) * (W / Real.log W)`
for all `W ≥ 16` and `c₀ > 0`. -/
theorem gridS_certifiedUpperBound_obstruction {K ιA : Type*} [Field K] [Fintype ιA]
    {c₀ W : ℝ} (hc₀ : 0 < c₀) (hW : 16 ≤ W)
    {k m q N₁ : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hq : 2 ≤ q) (hN₁ : 1 ≤ N₁)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z : Fin k → K} (hz : Function.Injective z) (hz_nz : ∀ j : Fin k, z j ≠ 0)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K)
    (hSpanGrid : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∀ s ∈ gridS m q v_vec,
        ∑ a : ιA, X_coeff j p a * rowA a s = mcCenterHasseGridRow m q (z j) p s) :
    ∃ j_max : Fin k,
      min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤
        (W / ((m : ℝ) + 1) + c₀ * ((Fintype.card ιA : ℝ) / (N₁ : ℝ))) /
          avgValuationGain m q (Bset j_max) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  obtain ⟨j_max, _, _⟩ := Finset.exists_max_image Finset.univ
    (fun j => avgValuationGain m q (Bset j)) hne
  refine ⟨j_max, ?_⟩
  have hBne : (Bset j_max).Nonempty := Finset.card_pos.mp (by rw [hB_card j_max]; omega)
  obtain ⟨hα_pos, hα_le1⟩ := avgValuationGain_bounds (by omega : 1 ≤ q) hBne (hB_lt j_max)
  have hSingleLe :=
    ((gridS_rowReduction_nonzero_row_budget hm hq hN₁ hv hz hz_nz Bset hB_card hB_lt
      rowA X_coeff hSpanGrid).1 j_max).2
  refine (saddle_point_core_bound hc₀ hW (by omega : 1 ≤ m) hα_pos hα_le1).trans ?_
  exact div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSingleLe hc₀.le)) hα_pos.le

/-- **Conditional Fixed-Cost Reverse-Balance Saddle-Point Implication (Full-Grid `MCGrid` Spanning)**:
Over any number field `K`, for injective `1`-separated centers `z : Fin k → K` (`1 ≤ k`) and any
base row family `rowA : ιA → Grid → K` spanning all multi-center Hasse–Schmidt Taylor-cone jets on
the full monomial grid `MCGrid k m q` along `emb : MCGrid k m q → Grid` (`1 ≤ m`, `2 ≤ q`,
`#(Bset j) = N₁ ≥ 1`), combining the proved `1`-separated adelic gain partition
(`separated_centers_adelic_gain_partition`) and full-grid additive exponential row budget
(`multicenter_rowReduction_additive_row_budget`) conditionally implies
`min (1 / 6) (c₀ / 4) * (W / Real.log W) ≤ G_tot` under `W ≤ t + G_tot` (`16 ≤ W`, `0 < c₀`) and
the explicit reverse-balance lower-bound hypothesis
`hContra : (t + G_tot) / (m + 1) + c₀ * (#ιA / N₁) ≤ ∑ j, avgValuationGain m q (Bset j) * G j`. -/
theorem multiCenter_pade_family_saddle_point_obstruction
    {K : Type*} [Field K] [NumberField K]
    {c₀ W t : ℝ} (hc₀ : 0 < c₀) (hW : 16 ≤ W)
    {k m q N₁ : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q) (hN₁ : 1 ≤ N₁)
    {z : Fin k → K} (hz : Function.Injective z) (z_tilde : K)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    {Grid ιA : Type*} [Fintype ιA]
    (emb : MCGrid k m q → Grid) (rowA : ιA → Grid → K)
    (hSpan : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∃ c : ιA → K, ∀ s : MCGrid k m q,
        ∑ a : ιA, c a * rowA a (emb s) = mcJetRow k m q (z j) p s)
    (S_fin : Finset (NumberField.FinitePlace K))
    (g_fin : NumberField.FinitePlace K → ℝ)
    (g_arch : NumberField.InfinitePlace K → ℝ)
    (g_fin_c : Fin k → NumberField.FinitePlace K → ℝ)
    (g_arch_c : Fin k → NumberField.InfinitePlace K → ℝ)
    (hsep_fin : ∀ v ∈ S_fin, ∀ i j : Fin k, i ≠ j → 1 ≤ v (z i - z j))
    (hsep_arch : ∀ (w : NumberField.InfinitePlace K) (i j : Fin k), i ≠ j → 1 ≤ w (z i - z j))
    (hg_fin_nn : ∀ v ∈ S_fin, 0 ≤ g_fin v)
    (hg_arch_nn : ∀ w : NumberField.InfinitePlace K, 0 ≤ g_arch w)
    (hfc_nn : ∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → 0 ≤ g_fin_c j v)
    (hfc_le : ∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → g_fin_c j v ≤ g_fin v)
    (hfc_supp : ∀ (j : Fin k) (v : NumberField.FinitePlace K),
      v ∈ S_fin → 0 < g_fin_c j v → v (z_tilde - z j) < 1)
    (hac_nn : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), 0 ≤ g_arch_c j w)
    (hac_le : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), g_arch_c j w ≤ g_arch w)
    (hac_supp : ∀ (j : Fin k) (w : NumberField.InfinitePlace K),
      0 < g_arch_c j w → w (z_tilde - z j) < 1 / 2)
    (hW_tot : W ≤ t + ((∑ v ∈ S_fin, g_fin v) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w))
    (hContra :
      (t + ((∑ v ∈ S_fin, g_fin v) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) / ((m : ℝ) + 1) +
        c₀ * ((Fintype.card ιA : ℝ) / (N₁ : ℝ)) ≤
      ∑ j : Fin k,
        avgValuationGain m q (Bset j) *
          ((∑ v ∈ S_fin, g_fin_c j v) +
            ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c j w)) :
    min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤
      (∑ v ∈ S_fin, g_fin v) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w := by
  set G : Fin k → ℝ := fun j =>
    (∑ v ∈ S_fin, g_fin_c j v) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c j w
  set G_tot : ℝ :=
    (∑ v ∈ S_fin, g_fin v) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
  -- 1. Proved gain partition inequality
  obtain ⟨hG_nn, hG_sum⟩ :=
    separated_centers_adelic_gain_partition z z_tilde S_fin g_fin g_arch g_fin_c g_arch_c
      hsep_fin hsep_arch hg_fin_nn hg_arch_nn hfc_nn hfc_le hfc_supp hac_nn hac_le hac_supp
  -- 2. Proved additive CRT Hasse-Schmidt row-budget inequality
  have hRowAdd :=
    multicenter_rowReduction_additive_row_budget hm hq hN₁ hz Bset hB_card hB_lt emb rowA hSpan
  -- 3. Maximize α_j across Fin k and apply saddle_point_core_bound
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ
    (fun j => avgValuationGain m q (Bset j)) hne
  set α_max := avgValuationGain m q (Bset j_max)
  have hBneMax : (Bset j_max).Nonempty := Finset.card_pos.mp (by rw [hB_card j_max]; omega)
  obtain ⟨hαm_pos, hαm_le1⟩ := avgValuationGain_bounds (by omega : 1 ≤ q) hBneMax (hB_lt j_max)
  have hGainLe : (∑ j : Fin k, avgValuationGain m q (Bset j) * G j) ≤ α_max * G_tot := by
    calc
      ∑ j : Fin k, avgValuationGain m q (Bset j) * G j
        ≤ ∑ j : Fin k, α_max * G j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hj_max j hj) (hG_nn j)
      _ = α_max * ∑ j : Fin k, G j := (Finset.mul_sum _ _ _).symm
      _ ≤ α_max * G_tot := mul_le_mul_of_nonneg_left hG_sum hαm_pos.le
  have hSingleRow :
      (α_max / 4) * Real.exp (α_max * (m : ℝ) / 3) ≤ (Fintype.card ιA : ℝ) / (N₁ : ℝ) := by
    refine le_trans ?_ hRowAdd
    exact Finset.single_le_sum
      (f := fun j : Fin k =>
        (avgValuationGain m q (Bset j) / 4) *
          Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3))
      (fun j _ => by
        have hNeJ : (Bset j).Nonempty := Finset.card_pos.mp (by rw [hB_card j]; omega)
        have hPosJ := (avgValuationGain_bounds (by omega : 1 ≤ q) hNeJ (hB_lt j)).1
        exact mul_nonneg (by linarith) (Real.exp_pos _).le)
      (Finset.mem_univ j_max)
  have hEnvLeGtot :
      (W / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3))) / α_max ≤
        G_tot := by
    rw [div_le_iff₀ hαm_pos, mul_comm G_tot α_max]
    have hWdiv : W / ((m : ℝ) + 1) ≤ (t + G_tot) / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_right hW_tot (by positivity)
    have hCostLe := mul_le_mul_of_nonneg_left hSingleRow hc₀.le
    linarith [hContra, hGainLe]
  exact (saddle_point_core_bound hc₀ hW hm hαm_pos hαm_le1).trans hEnvLeGtot

/-- **Conditional Fixed-Cost Reverse-Balance Saddle-Point Implication on `gridS` for Nonzero Centers**:
Over any number field `K`, for injective `1`-separated **nonzero** centers `z : Fin k → K`
(`1 ≤ k`, `∀ j, z j ≠ 0`) and any base row family `rowA : ιA → _ → K` satisfying `hSpanGrid` on
the actual determinant columns `gridS m q v_vec` alone (`2 ≤ m`, `2 ≤ q`, `#(Bset j) = N₁ ≥ 1`,
`∀ i, 2 * |v_vec i| ≤ m * q`), combining `separated_centers_adelic_gain_partition` with
`gridS_rowReduction_nonzero_row_budget` conditionally implies
`min (1 / 6) (c₀ / 4) * (W / Real.log W) ≤ G_tot` under `W ≤ t + G_tot` (`16 ≤ W`, `0 < c₀`) and
the explicit reverse-balance lower-bound hypothesis `hContra`. -/
theorem gridS_pade_family_saddle_point_obstruction
    {K ιA : Type*} [Field K] [NumberField K] [Fintype ιA]
    {c₀ W t : ℝ} (hc₀ : 0 < c₀) (hW : 16 ≤ W)
    {k m q N₁ : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hq : 2 ≤ q) (hN₁ : 1 ≤ N₁)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z : Fin k → K} (hz : Function.Injective z) (hz_nz : ∀ j : Fin k, z j ≠ 0) (z_tilde : K)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K)
    (hSpanGrid : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∀ s ∈ gridS m q v_vec,
        ∑ a : ιA, X_coeff j p a * rowA a s = mcCenterHasseGridRow m q (z j) p s)
    (S_fin : Finset (NumberField.FinitePlace K))
    (g_fin : NumberField.FinitePlace K → ℝ)
    (g_arch : NumberField.InfinitePlace K → ℝ)
    (g_fin_c : Fin k → NumberField.FinitePlace K → ℝ)
    (g_arch_c : Fin k → NumberField.InfinitePlace K → ℝ)
    (hsep_fin : ∀ v ∈ S_fin, ∀ i j : Fin k, i ≠ j → 1 ≤ v (z i - z j))
    (hsep_arch : ∀ (w : NumberField.InfinitePlace K) (i j : Fin k), i ≠ j → 1 ≤ w (z i - z j))
    (hg_fin_nn : ∀ v ∈ S_fin, 0 ≤ g_fin v)
    (hg_arch_nn : ∀ w : NumberField.InfinitePlace K, 0 ≤ g_arch w)
    (hfc_nn : ∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → 0 ≤ g_fin_c j v)
    (hfc_le : ∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → g_fin_c j v ≤ g_fin v)
    (hfc_supp : ∀ (j : Fin k) (v : NumberField.FinitePlace K),
      v ∈ S_fin → 0 < g_fin_c j v → v (z_tilde - z j) < 1)
    (hac_nn : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), 0 ≤ g_arch_c j w)
    (hac_le : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), g_arch_c j w ≤ g_arch w)
    (hac_supp : ∀ (j : Fin k) (w : NumberField.InfinitePlace K),
      0 < g_arch_c j w → w (z_tilde - z j) < 1 / 2)
    (hW_tot : W ≤ t + ((∑ v ∈ S_fin, g_fin v) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w))
    (hContra :
      (t + ((∑ v ∈ S_fin, g_fin v) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) / ((m : ℝ) + 1) +
        c₀ * ((Fintype.card ιA : ℝ) / (N₁ : ℝ)) ≤
      ∑ j : Fin k,
        avgValuationGain m q (Bset j) *
          ((∑ v ∈ S_fin, g_fin_c j v) +
            ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c j w)) :
    min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤
      (∑ v ∈ S_fin, g_fin v) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w := by
  set G : Fin k → ℝ := fun j =>
    (∑ v ∈ S_fin, g_fin_c j v) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c j w
  set G_tot : ℝ :=
    (∑ v ∈ S_fin, g_fin v) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
  obtain ⟨hG_nn, hG_sum⟩ :=
    separated_centers_adelic_gain_partition z z_tilde S_fin g_fin g_arch g_fin_c g_arch_c
      hsep_fin hsep_arch hg_fin_nn hg_arch_nn hfc_nn hfc_le hfc_supp hac_nn hac_le hac_supp
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ
    (fun j => avgValuationGain m q (Bset j)) hne
  set α_max := avgValuationGain m q (Bset j_max)
  have hBneMax : (Bset j_max).Nonempty := Finset.card_pos.mp (by rw [hB_card j_max]; omega)
  obtain ⟨hαm_pos, hαm_le1⟩ := avgValuationGain_bounds (by omega : 1 ≤ q) hBneMax (hB_lt j_max)
  have hGainLe : (∑ j : Fin k, avgValuationGain m q (Bset j) * G j) ≤ α_max * G_tot := by
    calc
      ∑ j : Fin k, avgValuationGain m q (Bset j) * G j
        ≤ ∑ j : Fin k, α_max * G j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hj_max j hj) (hG_nn j)
      _ = α_max * ∑ j : Fin k, G j := (Finset.mul_sum _ _ _).symm
      _ ≤ α_max * G_tot := mul_le_mul_of_nonneg_left hG_sum hαm_pos.le
  have hSingleRow :
      (α_max / 4) * Real.exp (α_max * (m : ℝ) / 3) ≤ (Fintype.card ιA : ℝ) / (N₁ : ℝ) :=
    ((gridS_rowReduction_nonzero_row_budget hm hq hN₁ hv hz hz_nz Bset hB_card hB_lt
      rowA X_coeff hSpanGrid).1 j_max).2
  have hEnvLeGtot :
      (W / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3))) / α_max ≤
        G_tot := by
    rw [div_le_iff₀ hαm_pos, mul_comm G_tot α_max]
    have hWdiv : W / ((m : ℝ) + 1) ≤ (t + G_tot) / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_right hW_tot (by positivity)
    have hCostLe := mul_le_mul_of_nonneg_left hSingleRow hc₀.le
    linarith [hContra, hGainLe]
  exact (saddle_point_core_bound hc₀ hW (by omega : 1 ≤ m) hαm_pos hαm_le1).trans hEnvLeGtot

end TruthMines.MultiCenterPadeDeterminantBarriers
