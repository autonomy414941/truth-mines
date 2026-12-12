import TruthMines.HodgeConjecture.GottscheFockAndWittTransfer

/-!
# Factorwise Hard Lefschetz Künneth Reduction and Real-Multiplication Multi-Orthogonal Invariants

Establishes two unconditional improvements over the December 2026 level-symmetric Hodge-conjecture
bounds on products of projective hyper-Kähler varieties of `K3^[n]`-type (`hodge_conjecture_226` v2,
Dec 6, 2026; `hodge_conjecture_227` v2, Dec 7, 2026) using **only** `SO`-equivariant motivic
retractions (requiring **no** `O(T)`-action or `det = -1` reflection compatibility on target
cohomology and **no** de Cataldo–Migliorini Hilbert-scheme transfer):

1. **Exact Variational Equivalence with Paper 226's Multiset Sum `c_{n,m}(r)` and Capacity-Constrained
   Factorwise Onset `capacityConstrainedOnset`**:
   Defines Paper 226's pooled multiset threshold `paper226MultisetCost n m r : WithTop ℕ` (the
   minimum of `∑_{(f, j) ∈ S} j` over `r`-element level subsets of `{1, ..., n - 1}^m`, or `⊤` when
   `m * (n - 1) < r`), proves its exact variational characterization and logical equivalence
   `(((n * m : ℕ) : WithTop ℕ) < paper226MultisetCost n m r) ↔ FreePolynomialDeterminantFree n m r`,
   and defines the factorwise capacity-constrained onset `capacityConstrainedOnset nVec r : WithTop ℕ`
   for arbitrary heterogeneous factor dimensions `nVec : Fin m → ℕ`.

2. **Factorwise Algebraic Hard Lefschetz Before Floccari–Fu Level Expansion (`E(X) = ℚ`)**:
   In Paper 226 (§3.1–3.3, Theorem C, Corollary D(3)), Hard Lefschetz was applied only once to the
   diagonal ample class on the total product `∏_{f=1}^m X_f`, enforcing only the pooled weight bound
   `∑_{f,j} j k_{f,j} ≤ min(p, 2nm - p)`. Applying Charles–Markman's algebraic Hard Lefschetz
   isomorphism `h^{2p_f}(X_f) ≅ h^{2 q_f}(X_f)(q_f - p_f)` with `q_f = min(p_f, 2n_f - p_f) ≤ n_f`
   on **each individual Künneth factor** before expanding `h^{2 q_f}(X_f)` via Floccari–Fu Prop.
   2.2(4) & Lemma 2.3 enforces the **factorwise** weight constraint
   `∑_{j=1}^{n_f - 1} j k_{f,j} ≤ min(p_f, 2n_f - p_f) ≤ n_f` on every factor `f`. Because the
   source tensor modules carry a natural `O(V, B)`-action whose `O(V, B)`-invariants map to
   algebraic classes (via algebraic coevaluation pairing contractions, Lemma 2.8(a)), an
   **`SO(V, B)`-only** motivic retraction forces `Alg p = soOnlyFixedSubmodule B (ρSO p)` in every
   degree `2p` with `min(p, 2 ∑ n_f - p) < capacityConstrainedOnset nVec (finrank K V)` (and in
   **all** degrees whenever `∑_f maxStaircaseParts (n_f) < finrank K V`), strictly improving Paper
   226 Theorem C by an unbounded gap `q - q / m → ∞` along `r = q * m + 1` (resolving `n ∈ [31, 35]`
   for `m = 3`, `n ∈ [18, 20]` for `m = 4`, `n ∈ [12, 14]` for `m = 5` at `r = 22`, plus mixed
   products such as `(145, 10, 2)` and `(170, 17)`).

3. **Real-Multiplication Multi-Orthogonal Invariant Equality (`∏_{σ=1}^e SO(W_σ, B_σ)`)**:
   For `e` nondegenerate `d`-dimensional bilinear spaces `(W_σ, B_σ)` (modeling Zarhin's real-
   multiplication Hodge group `(Res_{E/ℚ} SO_E(T))_{K̄} ≅ ∏_{σ=1}^e SO(W_σ)` in Paper 227 Theorem 1),
   single-coordinate splitting `(∀ σ, W_σ) ≃ₗ[K] W_{σ₀} × ker(proj_{σ₀})` reduces single-factor
   reflections to `gottscheDirectSumOrthAction`, proving that every block-symmetric
   `∏_σ SO(W_σ)`-invariant with fewer than `d` active blocks is automatically `∏_σ O(W_σ)`-invariant
   (`multiOrthogonal_blockSymmetric_soFixed_eq_oFixed_of_card_lt`) and upgrading Paper 227 Theorem 1
   & Corollary 3 to `capacityConstrainedOnset nVec d` (`realMultiplication_factorwise_hardLefschetz_product_hodge_eq_algebraic`,
   e.g. resolving `n = 5` on `X^2` at `d = 5`, `r = 10`, where Paper 227's `c_{5,2}(5) = 9 ≤ 10` fails).
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators

section Paper226MultisetVsCapacityConstrainedOnset

/-- Paper 226 §1.1 pooled multiset threshold `c_{n,m}(r) : WithTop ℕ`:
`⊤` when the multiset `{1^m, 2^m, ..., (n - 1)^m}` has fewer than `r` elements (`m * (n - 1) < r`),
and `((balancedPartitionCost m r : ℕ) : WithTop ℕ)` otherwise. -/
def paper226MultisetCost (n m r : ℕ) : WithTop ℕ :=
  if m * (n - 1) < r then ⊤ else ((balancedPartitionCost m r : ℕ) : WithTop ℕ)

/-- Paper 226 Theorem C's all-degrees inequality `n * m < c_{n,m}(r)` is logically equivalent to
`FreePolynomialDeterminantFree n m r`. -/
theorem paper226_allDegrees_criterion_iff_freePolynomialDeterminantFree (n m r : ℕ) :
    (((n * m : ℕ) : WithTop ℕ) < paper226MultisetCost n m r) ↔
      FreePolynomialDeterminantFree n m r := by
  dsimp [paper226MultisetCost, FreePolynomialDeterminantFree]
  split_ifs with hSlots
  · constructor
    · intro _; exact Or.inl hSlots
    · intro _; exact WithTop.coe_lt_top (n * m)
  · constructor
    · intro hLt
      exact Or.inr (WithTop.coe_lt_coe.mp hLt)
    · rintro (hS | hCost)
      · exact False.elim (hSlots hS)
      · exact WithTop.coe_lt_coe.mpr hCost

/-- **Exact Variational Characterization of `paper226MultisetCost`**:
1. Every level subset `S ⊆ univ ×ˢ Icc 1 (n - 1)` of size `r ≤ S.card` has total weight
   `paper226MultisetCost n m r ≤ ↑(∑ p ∈ S, p.2)`;
2. Whenever `1 ≤ m`, `1 ≤ r`, and `r ≤ m * (n - 1)`, there exists `S₀ ⊆ univ ×ˢ Icc 1 (n - 1)` with
   `S₀.card = r` attaining `∑ p ∈ S₀, p.2 = balancedPartitionCost m r`. -/
theorem paper226MultisetCost_variational_spec
    {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (∀ S : Finset (Fin m × ℕ),
      S ⊆ Finset.univ ×ˢ Finset.Icc 1 (n - 1) →
      r ≤ S.card →
      paper226MultisetCost n m r ≤ (((∑ p ∈ S, p.2 : ℕ)) : WithTop ℕ)) ∧
    (r ≤ m * (n - 1) →
      ∃ S₀ : Finset (Fin m × ℕ),
        S₀ ⊆ Finset.univ ×ˢ Finset.Icc 1 (n - 1) ∧
        S₀.card = r ∧
        (∑ p ∈ S₀, p.2) = balancedPartitionCost m r) := by
  constructor
  · intro S hSub hCardGe
    have hPoolCard :
        (Finset.univ ×ˢ Finset.Icc 1 (n - 1) : Finset (Fin m × ℕ)).card = m * (n - 1) := by
      simp
    have hSlotLe : r ≤ m * (n - 1) :=
      le_trans hCardGe (hPoolCard ▸ Finset.card_le_card hSub)
    dsimp [paper226MultisetCost]
    split_ifs with hLt
    · omega
    · refine WithTop.coe_le_coe.mpr ?_
      let Sf : Fin m → Finset ℕ := fun f => (S.filter (fun p => p.1 = f)).image Prod.snd
      have hCardFiber :
          ∀ f : Fin m, (Sf f).card = (S.filter (fun p => p.1 = f)).card := by
        intro f
        refine Finset.card_image_of_injOn ?_
        intro p₁ hp₁ p₂ hp₂ hSnd
        have hf₁ : p₁.1 = f := (Finset.mem_filter.mp hp₁).2
        have hf₂ : p₂.1 = f := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (hf₁.trans hf₂.symm) hSnd
      have hSumAlloc : r ≤ ∑ f : Fin m, (Sf f).card := by
        have hEqCard : (∑ f : Fin m, (Sf f).card) = S.card := by
          simp_rw [hCardFiber]
          simpa using
            (Finset.card_eq_sum_card_fiberwise
              (s := S) (t := (Finset.univ : Finset (Fin m)))
              (f := Prod.fst) (fun p _ => Finset.mem_univ p.1)).symm
        omega
      have hFactorTri :
          ∀ f : Fin m,
            triangularNum (Sf f).card ≤ ∑ p ∈ S.filter (fun p => p.1 = f), p.2 := by
        intro f
        have hPos : ∀ x ∈ Sf f, 1 ≤ x := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          have hpMem := hSub (Finset.mem_filter.mp hp).1
          exact (Finset.mem_Icc.mp (Finset.mem_product.mp hpMem).2).1
        have hTriLe : triangularNum (Sf f).card ≤ ∑ x ∈ Sf f, x :=
          (triangularNum_le_sum_pos_and_eq_iff (Sf f).card (Sf f) rfl hPos).1
        have hImgSum :
            (∑ x ∈ Sf f, x) = ∑ p ∈ S.filter (fun p => p.1 = f), p.2 := by
          dsimp [Sf]
          refine Finset.sum_image ?_
          intro p₁ hp₁ p₂ hp₂ hSnd
          have hf₁ : p₁.1 = f := (Finset.mem_filter.mp hp₁).2
          have hf₂ : p₂.1 = f := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (hf₁.trans hf₂.symm) hSnd
        omega
      calc
        balancedPartitionCost m r ≤ ∑ f : Fin m, triangularNum (Sf f).card :=
          balancedPartitionCost_le_sum_of_sum_ge hm (fun f => (Sf f).card) hSumAlloc
        _ ≤ ∑ f : Fin m, ∑ p ∈ S.filter (fun p => p.1 = f), p.2 :=
          Finset.sum_le_sum fun f _ => hFactorTri f
        _ = ∑ p ∈ S, p.2 := by
          simpa using
            (Finset.sum_fiberwise_of_maps_to
              (s := S) (t := (Finset.univ : Finset (Fin m)))
              (g := Prod.fst) (fun p _ => Finset.mem_univ p.1) (f := Prod.snd))
  · intro hSlotLe
    let S₀ : Finset (Fin m × ℕ) :=
      Finset.univ.biUnion fun f : Fin m =>
        (Finset.Icc 1 (balancedAlloc m r f)).image (fun j => (f, j))
    have hAllocLe : ∀ f : Fin m, balancedAlloc m r f ≤ n - 1 := by
      intro f
      have hCeilLe : ceilDiv r m ≤ n - 1 := by
        rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRem0, hEq⟩ | ⟨hRemPos, hEq⟩
        · rw [hEq]
          have hDivMod := Nat.div_add_mod r m
          rw [hRem0, add_zero] at hDivMod
          have hLe : m * (r / m) ≤ m * (n - 1) := by omega
          exact Nat.le_of_mul_le_mul_left hLe (by omega)
        · rw [hEq]
          have hDivMod := Nat.div_add_mod r m
          have hStrict : m * (r / m) < m * (n - 1) := by omega
          have hLt : r / m < n - 1 :=
            lt_of_not_ge fun hGe => not_le_of_gt hStrict (Nat.mul_le_mul_left m hGe)
          omega
      dsimp [balancedAlloc]
      rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRem0, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq] at hCeilLe
        rw [hRem0]
        simp [hCeilLe]
      · rw [hEq] at hCeilLe
        split_ifs <;> omega
    have hDisj :
        Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
          (fun f : Fin m => (Finset.Icc 1 (balancedAlloc m r f)).image (fun j => (f, j))) := by
      intro f₁ _ f₂ _ hNe
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, hEq⟩
      exact hNe (Prod.mk.inj hEq).1.symm
    refine ⟨S₀, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨f, _, hpF⟩
      rcases Finset.mem_image.mp hpF with ⟨j, hj, rfl⟩
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ f, Finset.mem_Icc.mpr ?_⟩
      have hjIcc := Finset.mem_Icc.mp hj
      exact ⟨hjIcc.1, le_trans hjIcc.2 (hAllocLe f)⟩
    · dsimp [S₀]
      rw [Finset.card_biUnion hDisj]
      have hCardEach :
          ∀ f : Fin m,
            ((Finset.Icc 1 (balancedAlloc m r f)).image (fun j => (f, j))).card =
              balancedAlloc m r f := by
        intro f
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Icc]
        omega
      simp_rw [hCardEach]
      exact balancedAlloc_sum_eq hm
    · dsimp [S₀]
      rw [Finset.sum_biUnion hDisj]
      have hSumEach :
          ∀ f : Fin m,
            (∑ p ∈ (Finset.Icc 1 (balancedAlloc m r f)).image (fun j => (f, j)), p.2) =
              triangularNum (balancedAlloc m r f) := by
        intro f
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        exact sum_Icc_one_eq_triangularNum (balancedAlloc m r f)
      simp_rw [hSumEach]
      exact balancedAlloc_cost_eq hm

/-- Set of attainable factorwise capacity-feasible onset costs `c ∈ [0, ∑_f nVec f]`. -/
noncomputable def feasibleCapacityCosts {m : ℕ} (nVec : Fin m → ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 (∑ f : Fin m, nVec f)).filter fun c =>
    ∃ a : Fin m → ℕ,
      r ≤ (∑ f : Fin m, a f) ∧
      (∀ f : Fin m, a f ≤ nVec f - 1 ∧ triangularNum (a f) ≤ nVec f) ∧
      (∑ f : Fin m, triangularNum (a f)) = c

theorem mem_feasibleCapacityCosts_iff {m : ℕ} {nVec : Fin m → ℕ} {r c : ℕ} :
    c ∈ feasibleCapacityCosts nVec r ↔
      ∃ a : Fin m → ℕ,
        r ≤ (∑ f : Fin m, a f) ∧
        (∀ f : Fin m, a f ≤ nVec f - 1 ∧ triangularNum (a f) ≤ nVec f) ∧
        (∑ f : Fin m, triangularNum (a f)) = c := by
  classical
  unfold feasibleCapacityCosts
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, hSum, hB, rfl⟩
    exact ⟨⟨Nat.zero_le _, Finset.sum_le_sum fun f _ => (hB f).2⟩, a, hSum, hB, rfl⟩

/-- Factorwise Hard Lefschetz capacity-constrained onset half-degree
`capacityConstrainedOnset nVec r : WithTop ℕ`: minimum of `∑_f triangularNum (a_f)` over all
factorwise feasible allocations, or `⊤` when none exists. -/
noncomputable def capacityConstrainedOnset {m : ℕ} (nVec : Fin m → ℕ) (r : ℕ) : WithTop ℕ :=
  if h : (feasibleCapacityCosts nVec r).Nonempty then
    (((feasibleCapacityCosts nVec r).min' h : ℕ) : WithTop ℕ)
  else
    ⊤

theorem maxStaircaseParts_le_pred_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    maxStaircaseParts n ≤ n - 1 := by
  have hTri : triangularNum (maxStaircaseParts n) ≤ n :=
    (triangularNum_le_iff_le_maxStaircaseParts (maxStaircaseParts n) n).mpr le_rfl
  have hTwo := two_mul_triangularNum (maxStaircaseParts n)
  by_contra hGt
  have hGe : n ≤ maxStaircaseParts n := by omega
  nlinarith

theorem capacityConstrainedOnset_le_sum_of_feasible
    {m r : ℕ} (nVec : Fin m → ℕ) (alloc : Fin m → ℕ)
    (hSum : r ≤ ∑ f : Fin m, alloc f)
    (hPred : ∀ f : Fin m, alloc f ≤ nVec f - 1)
    (hTri : ∀ f : Fin m, triangularNum (alloc f) ≤ nVec f) :
    capacityConstrainedOnset nVec r ≤
      (((∑ f : Fin m, triangularNum (alloc f) : ℕ)) : WithTop ℕ) := by
  have hcMem : (∑ f : Fin m, triangularNum (alloc f)) ∈ feasibleCapacityCosts nVec r :=
    mem_feasibleCapacityCosts_iff.mpr ⟨alloc, hSum, fun f => ⟨hPred f, hTri f⟩, rfl⟩
  dsimp [capacityConstrainedOnset]
  split_ifs with hNe
  · exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ hcMem)
  · exact False.elim (hNe ⟨_, hcMem⟩)

/-- For factors of half-dimension `n_f ≥ 2`, `capacityConstrainedOnset nVec r = ⊤` holds **if and
only if** `(∑ f : Fin m, maxStaircaseParts (nVec f)) < r`. -/
theorem capacityConstrainedOnset_eq_top_iff
    {m r : ℕ} {nVec : Fin m → ℕ} (hn : ∀ f : Fin m, 2 ≤ nVec f) :
    capacityConstrainedOnset nVec r = ⊤ ↔ (∑ f : Fin m, maxStaircaseParts (nVec f)) < r := by
  constructor
  · intro hTop
    by_contra hNotLt
    have hGe : r ≤ ∑ f : Fin m, maxStaircaseParts (nVec f) := Nat.le_of_not_lt hNotLt
    have hLe :=
      capacityConstrainedOnset_le_sum_of_feasible (r := r) nVec
        (fun f => maxStaircaseParts (nVec f)) hGe
        (fun f => maxStaircaseParts_le_pred_of_two_le (hn f))
        (fun f => (triangularNum_le_iff_le_maxStaircaseParts _ _).mpr le_rfl)
    rw [hTop] at hLe
    exact WithTop.not_top_le_coe _ hLe
  · intro hLt
    dsimp [capacityConstrainedOnset]
    split_ifs with hNe
    · exfalso
      obtain ⟨c, hc⟩ := hNe
      obtain ⟨a, hSumGe, hBounds, _⟩ := mem_feasibleCapacityCosts_iff.mp hc
      have hSumLe :
          (∑ f : Fin m, a f) ≤ ∑ f : Fin m, maxStaircaseParts (nVec f) :=
        Finset.sum_le_sum fun f _ =>
          (triangularNum_le_iff_le_maxStaircaseParts _ _).mp (hBounds f).2
      omega
    · rfl

/-- On equal-dimension self-powers (`n ≥ 2`), `capacityConstrainedOnset` coincides with
`partitionOnsetHalfDegree n m r` and dominates `paper226MultisetCost n m r`. -/
theorem capacityConstrainedOnset_const_eq_and_ge_paper226
    {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    capacityConstrainedOnset (fun _ : Fin m => n) r = partitionOnsetHalfDegree n m r ∧
    paper226MultisetCost n m r ≤ capacityConstrainedOnset (fun _ : Fin m => n) r := by
  have hEq :
      capacityConstrainedOnset (fun _ : Fin m => n) r = partitionOnsetHalfDegree n m r := by
    by_cases hFeas : triangularNum (ceilDiv r m) ≤ n
    · rw [partitionOnsetHalfDegree_eq_coe_of_feasible hFeas]
      apply le_antisymm
      · have hTriAlloc : ∀ f : Fin m, triangularNum (balancedAlloc m r f) ≤ n := by
          intro f
          dsimp [balancedAlloc]
          rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRem0, hCEq⟩ | ⟨_, hCEq⟩
          · rw [hCEq] at hFeas; rw [hRem0]; simp [hFeas]
          · rw [hCEq] at hFeas
            split_ifs
            · exact hFeas
            · exact le_trans (triangularNum_mono (Nat.le_succ _)) hFeas
        have hPredAlloc : ∀ f : Fin m, balancedAlloc m r f ≤ n - 1 := fun f =>
          le_trans ((triangularNum_le_iff_le_maxStaircaseParts _ _).mp (hTriAlloc f))
            (maxStaircaseParts_le_pred_of_two_le hn)
        have hLe :=
          capacityConstrainedOnset_le_sum_of_feasible (r := r) (fun _ : Fin m => n)
            (balancedAlloc m r) (by rw [balancedAlloc_sum_eq hm]) hPredAlloc hTriAlloc
        have hCostEq :
            (((∑ f : Fin m, triangularNum (balancedAlloc m r f) : ℕ)) : WithTop ℕ) =
              ((balancedPartitionCost m r : ℕ) : WithTop ℕ) :=
          congrArg Nat.cast (balancedAlloc_cost_eq hm)
        exact hCostEq ▸ hLe
      · dsimp [capacityConstrainedOnset]
        split_ifs with hNe
        · refine WithTop.coe_le_coe.mpr ?_
          obtain ⟨a, hSumGe, _, hEqMin⟩ :=
            mem_feasibleCapacityCosts_iff.mp
              (Finset.min'_mem (feasibleCapacityCosts (fun _ : Fin m => n) r) hNe)
          rw [← hEqMin]
          exact balancedPartitionCost_le_sum_of_sum_ge hm a hSumGe
        · exact le_top
    · have hInfeas : PartitionCapacityDeterminantFree n m r := Nat.lt_of_not_ge hFeas
      rw [(partitionOnsetHalfDegree_eq_top_iff n m r).mpr hInfeas]
      rw [capacityConstrainedOnset_eq_top_iff (fun _ => hn)]
      have hMaxLt : maxStaircaseParts n < ceilDiv r m := by
        by_contra hGe
        have hTriLe :=
          (triangularNum_le_iff_le_maxStaircaseParts (ceilDiv r m) n).mpr (Nat.le_of_not_lt hGe)
        exact hFeas hTriLe
      have hCeilPred : ceilDiv r m - 1 = (r - 1) / m := by
        dsimp [ceilDiv]
        have hSplit : r + m - 1 = (r - 1) + m := by omega
        rw [hSplit, Nat.add_div_right (r - 1) (by omega : 0 < m), Nat.add_sub_cancel]
      have hMaxLe : maxStaircaseParts n ≤ (r - 1) / m := by omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 : m * maxStaircaseParts n ≤ m * ((r - 1) / m) := Nat.mul_le_mul_left m hMaxLe
      have h2 : m * ((r - 1) / m) ≤ r - 1 := Nat.mul_div_le (r - 1) m
      omega
  refine ⟨hEq, ?_⟩
  rw [hEq]
  by_cases hFeas : triangularNum (ceilDiv r m) ≤ n
  · rw [partitionOnsetHalfDegree_eq_coe_of_feasible hFeas]
    have hNotSlots : ¬ (m * (n - 1) < r) := by
      intro hSlots
      have hInfeas := freePolynomial_implies_partitionCapacity hm hr hn (Or.inl hSlots)
      dsimp [PartitionCapacityDeterminantFree] at hInfeas
      omega
    unfold paper226MultisetCost
    simp [hNotSlots]
  · have hInfeas : PartitionCapacityDeterminantFree n m r := Nat.lt_of_not_ge hFeas
    rw [(partitionOnsetHalfDegree_eq_top_iff n m r).mpr hInfeas]
    exact le_top

end Paper226MultisetVsCapacityConstrainedOnset

section SOOnlyTargetRetractionAndFactorwiseFloccariFu

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Canonical subgroup inclusion homomorphism `SO(V, B) →* O(V, B)`. -/
def soToOrthogonalHom (B : LinearMap.BilinForm K V) :
    SpecialOrthogonalSubgroup B →* OrthogonalSubgroup B where
  toFun g := ⟨g.1, g.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The `SO(V, B)`-invariant ("Hodge class") submodule of a representation `ρSO` of
`SpecialOrthogonalSubgroup B` alone (requiring **no** `O(V, B)`-action on `H`). -/
def soOnlyFixedSubmodule (B : LinearMap.BilinForm K V)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρSO : SpecialOrthogonalSubgroup B →* (H ≃ₗ[K] H)) : Submodule K H where
  carrier := {y : H | ∀ g : SpecialOrthogonalSubgroup B, ρSO g y = y}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c {x} hx g := by rw [map_smul, hx g]

/-- Reflection-parity collapse on ambient `O(V, B)`-modules: if `P ≤ W` is an `O(V, B)`-stable
submodule with `P ⊓ oDetEigenSubmodule B ρ = ⊥`, then every `x ∈ P ⊓ soFixedSubmodule B ρ` lies in
`P ⊓ oFixedSubmodule B ρ`. -/
theorem mem_oFixed_of_mem_soFixed_and_inter_oDetEigen_eq_bot
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W))
    (P : Submodule K W)
    (hStable : ∀ (g : OrthogonalSubgroup B) {z : W}, z ∈ P → ρ g z ∈ P)
    (hInterBot : P ⊓ oDetEigenSubmodule B ρ = ⊥)
    {x : W} (hxP : x ∈ P) (hxSO : x ∈ soFixedSubmodule B ρ) :
    x ∈ oFixedSubmodule B ρ := by
  obtain ⟨s, hsSq, hsDet⟩ := exists_orthogonal_reflection_det_neg_one B hSymm hNondegen
  have hReflSO : ρ s x ∈ soFixedSubmodule B ρ := by
    intro g hg
    have hConjSO : ((s * g * s : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
        SpecialOrthogonalSubgroup B := by
      refine ⟨(s * g * s).property, ?_⟩
      change orthDet B (s * g * s) = 1
      have hgDet : orthDet B g = 1 := hg.2
      rw [orthDet_mul, orthDet_mul, hsDet, hgDet]
      ring
    have hMulEq : g * s = s * (s * g * s) := by
      calc
        g * s = 1 * g * s := by simp
        _ = (s * s) * g * s := by rw [hsSq]
        _ = s * (s * g * s) := by simp [mul_assoc]
    calc
      ρ g (ρ s x) = ρ (g * s) x := by rw [map_mul]; rfl
      _ = ρ (s * (s * g * s)) x := by rw [hMulEq]
      _ = ρ s (ρ (s * g * s) x) := by rw [map_mul]; rfl
      _ = ρ s x := by rw [hxSO (s * g * s) hConjSO]
  let xOdd : W := x - ρ s x
  have hxOddP : xOdd ∈ P := P.sub_mem hxP (hStable s hxP)
  have hxOddSO : xOdd ∈ soFixedSubmodule B ρ := (soFixedSubmodule B ρ).sub_mem hxSO hReflSO
  have hxOddDet : xOdd ∈ oDetEigenSubmodule B ρ := by
    rw [soFixed_mem_oDetEigen_iff_reflection_neg B hNondegen ρ hsDet hxOddSO]
    dsimp [xOdd]
    have hInvol : ρ s (ρ s x) = x := by
      change (ρ s * ρ s) x = x
      rw [← map_mul, hsSq, map_one]; rfl
    rw [map_sub, hInvol, neg_sub]
  have hxOddZero : xOdd = 0 := by
    have hMem : xOdd ∈ P ⊓ oDetEigenSubmodule B ρ := ⟨hxOddP, hxOddDet⟩
    rw [hInterBot, Submodule.mem_bot] at hMem
    exact hMem
  have hsFix : ρ s x = x := (sub_eq_zero.mp hxOddZero).symm
  exact (soFixed_mem_oFixed_iff_reflection_eq B hNondegen ρ hsDet hxSO).mpr hsFix

/-- **`SO(V, B)`-Only Submodule-Retraction Principle**:
Let `(H, ρSO)` carry **only** an `SO(V, B)`-action with algebraic submodule
`Alg ≤ soOnlyFixedSubmodule B ρSO`. If `H` is retracted on `SO(V, B)`-invariants through a finite
family of `O(V, B)`-stable submodules `P a ≤ W a` (`sec a y ∈ P a`, `∑_a proj a (sec a y) = y`,
`sec a` is `SO(V, B)`-equivariant, and `proj a` sends `P a ⊓ oFixedSubmodule` into `Alg`), then
`P a ⊓ oDetEigenSubmodule = ⊥` for every `a` forces `Alg = soOnlyFixedSubmodule B ρSO` with **zero
`O(V, B)`-action or `det = -1` reflection hypothesis on `H`**. -/
theorem soRetraction_algebraic_eq_hodge_of_source_detEigen_eq_bot
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρSO : SpecialOrthogonalSubgroup B →* (H ≃ₗ[K] H))
    (Alg : Submodule K H)
    (hAlgLe : Alg ≤ soOnlyFixedSubmodule B ρSO)
    {α : Type*} [Fintype α]
    {W : α → Type*} [∀ a, AddCommGroup (W a)] [∀ a, Module K (W a)]
    (ρFam : ∀ a : α, OrthogonalSubgroup B →* (W a ≃ₗ[K] W a))
    (P : ∀ a : α, Submodule K (W a))
    (hPStable : ∀ (a : α) (g : OrthogonalSubgroup B) {z : W a}, z ∈ P a → ρFam a g z ∈ P a)
    (sec : ∀ a : α, H →ₗ[K] W a)
    (hSecMemP : ∀ (a : α) (y : H), sec a y ∈ P a)
    (proj : ∀ a : α, W a →ₗ[K] H)
    (hSecSOEquiv : ∀ (a : α) (g : SpecialOrthogonalSubgroup B) (y : H),
      sec a (ρSO g y) = ρFam a (soToOrthogonalHom B g) (sec a y))
    (hRetract : ∀ y ∈ soOnlyFixedSubmodule B ρSO, (∑ a : α, proj a (sec a y)) = y)
    (hProjOInv : ∀ (a : α) {x : W a},
      x ∈ P a → x ∈ oFixedSubmodule B (ρFam a) → proj a x ∈ Alg)
    (hDetBot : ∀ a : α, P a ⊓ oDetEigenSubmodule B (ρFam a) = ⊥) :
    Alg = soOnlyFixedSubmodule B ρSO := by
  apply le_antisymm hAlgLe
  intro y hySO
  rw [← hRetract y hySO]
  refine Submodule.sum_mem Alg fun a _ => ?_
  have hSecInSO : sec a y ∈ soFixedSubmodule B (ρFam a) := by
    intro g hg
    let gSO : SpecialOrthogonalSubgroup B := ⟨g.1, hg⟩
    have hEqG : g = soToOrthogonalHom B gSO := Subtype.ext rfl
    rw [hEqG, ← hSecSOEquiv a gSO y, hySO gSO]
  have hSecInO : sec a y ∈ oFixedSubmodule B (ρFam a) :=
    mem_oFixed_of_mem_soFixed_and_inter_oDetEigen_eq_bot
      B hSymm hNondegen (ρFam a) (P a) (hPStable a) (hDetBot a) (hSecMemP a y) hSecInSO
  exact hProjOInv a (hSecMemP a y) hSecInO

/-- Multi-factor Floccari–Fu + Künneth level-symmetric summand (Paper 226 Prop. 2.2(4) & Lemma 2.3
applied factorwise at reduced half-degrees `qVec f ≤ nVec f` after factorwise algebraic Hard
Lefschetz on each factor `f : Fin m`). -/
structure FactorwiseFloccariFuSummand {m : ℕ} (nVec qVec : Fin m → ℕ) (N : ℕ) where
  factorOf : Fin N → Fin m
  levelOf : Fin N → ℕ
  level_pos : ∀ s : Fin N, 1 ≤ levelOf s
  level_le_pred : ∀ s : Fin N, levelOf s ≤ nVec (factorOf s) - 1
  factor_weight_le :
    ∀ f : Fin m,
      (∑ s ∈ Finset.univ.filter (fun s : Fin N => factorOf s = f), levelOf s) ≤ qVec f

/-- Combined level label `(factorOf s, levelOf s)` of slot `s : Fin N`. -/
def FactorwiseFloccariFuSummand.blockOf {m N : ℕ} {nVec qVec : Fin m → ℕ}
    (S : FactorwiseFloccariFuSummand nVec qVec N) (s : Fin N) : Fin m × ℕ :=
  (S.factorOf s, S.levelOf s)

/-- Active level set `{levelOf s | factorOf s = f}` on factor `f : Fin m`. -/
def FactorwiseFloccariFuSummand.activeLevels {m N : ℕ} {nVec qVec : Fin m → ℕ}
    (S : FactorwiseFloccariFuSummand nVec qVec N) (f : Fin m) : Finset ℕ :=
  (Finset.univ.filter (fun s : Fin N => S.factorOf s = f)).image S.levelOf

private theorem sum_image_le_sum_of_nonneg {α : Type*} [DecidableEq α]
    (T : Finset α) (w : α → ℕ) :
    (∑ j ∈ T.image w, j) ≤ ∑ s ∈ T, w s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T' haNot ih =>
    rw [Finset.image_insert, Finset.sum_insert haNot]
    by_cases hwMem : w a ∈ T'.image w
    · rw [Finset.insert_eq_of_mem hwMem]
      exact le_trans ih (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hwMem]
      exact Nat.add_le_add_left ih (w a)

/-- **Factorwise Floccari–Fu Determinant Lower-Bound Lemma**:
Every nonzero block-symmetric `O(V, B)` `det`-eigenform on a `FactorwiseFloccariFuSummand nVec qVec N`
with `∀ f, qVec f ≤ nVec f` forces
`capacityConstrainedOnset nVec (Module.finrank K V) ≤ ↑(∑ f : Fin m, qVec f)`. -/
theorem capacityConstrainedOnset_le_sum_of_factorwiseFloccariFu_detEigen_ne_zero
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {m N : ℕ} {nVec qVec : Fin m → ℕ} (hqLe : ∀ f : Fin m, qVec f ≤ nVec f)
    (S : FactorwiseFloccariFuSummand nVec qVec N)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hSym : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) S.blockOf)
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N))
    (hNe : Φ ≠ 0) :
    capacityConstrainedOnset nVec (Module.finrank K V) ≤
      (((∑ f : Fin m, qVec f : ℕ)) : WithTop ℕ) := by
  have hBlocksGe :=
    card_active_blocks_ge_finrank_of_blockSymmetric_detEigen_ne_zero
      B hSymm hNondegen S.blockOf hSym hDet hNe
  have hImgSub :
      Finset.univ.image S.blockOf ⊆
        Finset.univ.biUnion (fun f : Fin m => (S.activeLevels f).image (fun j => (f, j))) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨S.factorOf s, Finset.mem_univ _, Finset.mem_image.mpr ⟨S.levelOf s, ?_, rfl⟩⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩, rfl⟩
  have hSumGe : Module.finrank K V ≤ ∑ f : Fin m, (S.activeLevels f).card := by
    calc
      Module.finrank K V ≤ (Finset.univ.image S.blockOf).card := hBlocksGe
      _ ≤ (Finset.univ.biUnion (fun f : Fin m => (S.activeLevels f).image (fun j => (f, j)))).card :=
        Finset.card_le_card hImgSub
      _ ≤ ∑ f : Fin m, ((S.activeLevels f).image (fun j => (f, j))).card := Finset.card_biUnion_le
      _ ≤ ∑ f : Fin m, (S.activeLevels f).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hPred : ∀ f : Fin m, (S.activeLevels f).card ≤ nVec f - 1 := by
    intro f
    have hSubIcc : S.activeLevels f ⊆ Finset.Icc 1 (nVec f - 1) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
      have hf : S.factorOf s = f := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_Icc]
      refine ⟨S.level_pos s, ?_⟩
      have hLP := S.level_le_pred s
      rwa [hf] at hLP
    calc
      (S.activeLevels f).card ≤ (Finset.Icc 1 (nVec f - 1)).card := Finset.card_le_card hSubIcc
      _ = nVec f - 1 := by simp
  have hTriLeQ : ∀ f : Fin m, triangularNum (S.activeLevels f).card ≤ qVec f := by
    intro f
    have hPos : ∀ j ∈ S.activeLevels f, 1 ≤ j := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨s, _, rfl⟩
      exact S.level_pos s
    calc
      triangularNum (S.activeLevels f).card ≤ ∑ j ∈ S.activeLevels f, j :=
        (triangularNum_le_sum_pos_and_eq_iff _ _ rfl hPos).1
      _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin N => S.factorOf s = f), S.levelOf s :=
        sum_image_le_sum_of_nonneg _ S.levelOf
      _ ≤ qVec f := S.factor_weight_le f
  have hTriLeN : ∀ f : Fin m, triangularNum (S.activeLevels f).card ≤ nVec f :=
    fun f => le_trans (hTriLeQ f) (hqLe f)
  calc
    capacityConstrainedOnset nVec (Module.finrank K V) ≤
        (((∑ f : Fin m, triangularNum (S.activeLevels f).card : ℕ)) : WithTop ℕ) :=
      capacityConstrainedOnset_le_sum_of_feasible nVec (fun f => (S.activeLevels f).card)
        hSumGe hPred hTriLeN
    _ ≤ (((∑ f : Fin m, qVec f : ℕ)) : WithTop ℕ) :=
      WithTop.coe_le_coe.mpr (Finset.sum_le_sum fun f _ => hTriLeQ f)

/-- For any Künneth tuple `pVec` (`∑_f pVec f = p`, `∀ f, pVec f ≤ 2 * nVec f`), the factorwise
Hard Lefschetz reduced half-degrees `qVec f = min (pVec f) (2 * nVec f - pVec f)` satisfy both
`∀ f, qVec f ≤ nVec f` and `∑_f qVec f ≤ min p (2 * ∑_f nVec f - p)`. -/
theorem factorwise_min_halfDeg_bounds {m p : ℕ} (nVec pVec : Fin m → ℕ)
    (hSumP : (∑ f : Fin m, pVec f) = p)
    (hLeTwo : ∀ f : Fin m, pVec f ≤ 2 * nVec f) :
    (∀ f : Fin m, min (pVec f) (2 * nVec f - pVec f) ≤ nVec f) ∧
    (∑ f : Fin m, min (pVec f) (2 * nVec f - pVec f)) ≤
      min p (2 * (∑ f : Fin m, nVec f) - p) := by
  refine ⟨fun f => by omega, le_min ?_ ?_⟩
  · calc
      (∑ f : Fin m, min (pVec f) (2 * nVec f - pVec f)) ≤ ∑ f : Fin m, pVec f :=
        Finset.sum_le_sum fun f _ => Nat.min_le_left _ _
      _ = p := hSumP
  · have hSumComp :
        (∑ f : Fin m, (2 * nVec f - pVec f)) + p = 2 * (∑ f : Fin m, nVec f) := by
      rw [← hSumP, ← Finset.sum_add_distrib]
      have hTermEq :
          (∑ f : Fin m, (2 * nVec f - pVec f + pVec f)) = ∑ f : Fin m, (2 * nVec f) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        have hLf := hLeTwo f
        omega
      rw [hTermEq, ← Finset.mul_sum]
    have hLeComp :
        (∑ f : Fin m, min (pVec f) (2 * nVec f - pVec f)) ≤
          ∑ f : Fin m, (2 * nVec f - pVec f) :=
      Finset.sum_le_sum fun f _ => Nat.min_le_right _ _
    omega

/-- Below `capacityConstrainedOnset nVec (finrank K V)`, every factorwise Hard Lefschetz reduced
Floccari–Fu summand at Künneth tuple `pVec` (`∑ pVec = p`, `pVec f ≤ 2 * nVec f`) has trivial
intersection `blockSymmetricSubmodule S.blockOf ⊓ oDetEigenSubmodule B (multilinearOrthAction B N) = ⊥`. -/
theorem factorwiseFloccariFuSummand_detEigen_eq_bot_of_lt_onset
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {m p N : ℕ} {nVec pVec : Fin m → ℕ}
    (hSumP : (∑ f : Fin m, pVec f) = p)
    (hLeTwo : ∀ f : Fin m, pVec f ≤ 2 * nVec f)
    (hDegLt :
      ((min p (2 * (∑ f : Fin m, nVec f) - p) : ℕ) : WithTop ℕ) <
        capacityConstrainedOnset nVec (Module.finrank K V))
    (S : FactorwiseFloccariFuSummand nVec
      (fun f => min (pVec f) (2 * nVec f - pVec f)) N) :
    blockSymmetricSubmodule (K := K) (V := V) S.blockOf ⊓
      oDetEigenSubmodule B (multilinearOrthAction B N) = ⊥ := by
  rw [eq_bot_iff]
  intro Φ ⟨hSym, hDet⟩
  rw [Submodule.mem_bot]
  by_contra hNe
  obtain ⟨hqLeN, hSumQLe⟩ := factorwise_min_halfDeg_bounds nVec pVec hSumP hLeTwo
  have hOnsetLe :=
    capacityConstrainedOnset_le_sum_of_factorwiseFloccariFu_detEigen_ne_zero
      B hSymm hNondegen hqLeN S hSym hDet hNe
  exact not_le_of_gt hDegLt (le_trans hOnsetLe (WithTop.coe_le_coe.mpr hSumQLe))

/-- Künneth tuple type `{pVec : Fin m → ℕ // ∑_f pVec f = p ∧ ∀ f, pVec f ≤ 2 * nVec f}`,
encoded via `Fin (2 * nVec f + 1)` so it carries an automatic `Fintype` instance. -/
abbrev KunnethTuple {m : ℕ} (nVec : Fin m → ℕ) (p : ℕ) : Type :=
  {pv : ∀ f : Fin m, Fin (2 * nVec f + 1) // (∑ f : Fin m, (pv f : ℕ)) = p}

/-- Formalization of the published motivic inputs of Paper 226 (§2.1, Prop. 2.2(4), Lemma 2.3,
Lemma 2.8(a), §3.1) on an `m`-factor product `∏_{f=1}^m X_f` with factorwise algebraic Hard
Lefschetz applied on each Künneth factor (`q_f = min(p_f, 2n_f - p_f) ≤ n_f`), requiring **only**
an `SO(V, B)` Hodge-group action on target cohomology `Hdeg p`. -/
structure FactorwiseHardLefschetzProductSystem
    (B : LinearMap.BilinForm K V) {m : ℕ} (nVec : Fin m → ℕ) where
  Hdeg : ℕ → Type*
  [addCommGroupH : ∀ p, AddCommGroup (Hdeg p)]
  [moduleH : ∀ p, Module K (Hdeg p)]
  ρSO : ∀ p : ℕ, SpecialOrthogonalSubgroup B →* (Hdeg p ≃ₗ[K] Hdeg p)
  Alg : ∀ p : ℕ, Submodule K (Hdeg p)
  alg_le_hodge : ∀ p : ℕ, Alg p ≤ soOnlyFixedSubmodule B (ρSO p)
  SummandIdx : ∀ (p : ℕ), KunnethTuple nVec p → Type*
  [fintypeIdx : ∀ (p : ℕ) (pv : KunnethTuple nVec p), Fintype (SummandIdx p pv)]
  slots : ∀ (p : ℕ) (pv : KunnethTuple nVec p), SummandIdx p pv → ℕ
  summand :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv),
      FactorwiseFloccariFuSummand nVec
        (fun f => min ((pv.1 f : ℕ)) (2 * nVec f - (pv.1 f : ℕ)))
        (slots p pv a)
  sec :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv),
      Hdeg p →ₗ[K] MultilinearMap K (fun _ : Fin (slots p pv a) => V) K
  sec_mem_blockSymmetric :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv) (y : Hdeg p),
      sec p pv a y ∈ blockSymmetricSubmodule (K := K) (V := V) (summand p pv a).blockOf
  proj :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv),
      MultilinearMap K (fun _ : Fin (slots p pv a) => V) K →ₗ[K] Hdeg p
  sec_soEquiv :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv)
      (g : SpecialOrthogonalSubgroup B) (y : Hdeg p),
      sec p pv a (ρSO p g y) =
        multilinearOrthAction B (slots p pv a) (soToOrthogonalHom B g) (sec p pv a y)
  retract_hodge :
    ∀ {p : ℕ}, p ≤ 2 * (∑ f : Fin m, nVec f) →
      ∀ y ∈ soOnlyFixedSubmodule B (ρSO p),
        (∑ pv : KunnethTuple nVec p, ∑ a : SummandIdx p pv,
          proj p pv a (sec p pv a y)) = y
  proj_oFixed_mem_alg :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv)
      {x : MultilinearMap K (fun _ : Fin (slots p pv a) => V) K},
      x ∈ blockSymmetricSubmodule (K := K) (V := V) (summand p pv a).blockOf →
      x ∈ oFixedSubmodule B (multilinearOrthAction B (slots p pv a)) →
      proj p pv a x ∈ Alg p

attribute [instance] FactorwiseHardLefschetzProductSystem.addCommGroupH
attribute [instance] FactorwiseHardLefschetzProductSystem.moduleH
attribute [instance] FactorwiseHardLefschetzProductSystem.fintypeIdx

/-- **Factorwise Hard Lefschetz Künneth Hodge-Algebraicity Theorem (Sharpening Paper 226 Theorem C
and Corollary D(3) Without Any `O(V, B)` Target Action)**:
For any `FactorwiseHardLefschetzProductSystem B nVec` over a characteristic-zero field `K` on a
finite-dimensional nonzero nondegenerate symmetric bilinear space `(V, B)`:
1. **Bounded-degree criterion**: In every half-degree `p ≤ 2 * ∑_f nVec f` with
   `↑(min p (2 * ∑_f nVec f - p)) < capacityConstrainedOnset nVec (Module.finrank K V)`,
   `sys.Alg p = soOnlyFixedSubmodule B (sys.ρSO p)` (every Hodge class in degree `2p` is algebraic);
2. **All-degrees heterogeneous criterion**: Whenever `∀ f, 2 ≤ nVec f` and
   `(∑ f : Fin m, maxStaircaseParts (nVec f)) < Module.finrank K V`,
   `sys.Alg p = soOnlyFixedSubmodule B (sys.ρSO p)` holds for **every** `p ≤ 2 * ∑_f nVec f`. -/
theorem factorwise_hardLefschetz_product_hodge_eq_algebraic
    [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {m : ℕ} {nVec : Fin m → ℕ}
    (sys : FactorwiseHardLefschetzProductSystem B nVec) :
    (∀ {p : ℕ}, p ≤ 2 * (∑ f : Fin m, nVec f) →
      ((min p (2 * (∑ f : Fin m, nVec f) - p) : ℕ) : WithTop ℕ) <
        capacityConstrainedOnset nVec (Module.finrank K V) →
      sys.Alg p = soOnlyFixedSubmodule B (sys.ρSO p)) ∧
    ((∀ f : Fin m, 2 ≤ nVec f) →
      (∑ f : Fin m, maxStaircaseParts (nVec f)) < Module.finrank K V →
      ∀ p ≤ 2 * (∑ f : Fin m, nVec f),
        sys.Alg p = soOnlyFixedSubmodule B (sys.ρSO p)) := by
  have hBounded :
      ∀ {p : ℕ}, p ≤ 2 * (∑ f : Fin m, nVec f) →
        ((min p (2 * (∑ f : Fin m, nVec f) - p) : ℕ) : WithTop ℕ) <
          capacityConstrainedOnset nVec (Module.finrank K V) →
        sys.Alg p = soOnlyFixedSubmodule B (sys.ρSO p) := by
    intro p hpLe hDegLt
    let IdxPair := Σ pv : KunnethTuple nVec p, sys.SummandIdx p pv
    refine soRetraction_algebraic_eq_hodge_of_source_detEigen_eq_bot
      B hSymm hNondegen (sys.ρSO p) (sys.Alg p) (sys.alg_le_hodge p)
      (α := IdxPair)
      (fun idx => multilinearOrthAction B (sys.slots p idx.1 idx.2))
      (fun idx => blockSymmetricSubmodule (K := K) (V := V) (sys.summand p idx.1 idx.2).blockOf)
      (fun idx g {_} hz =>
        multilinearOrthAction_mem_blockSymmetricSubmodule B
          (sys.summand p idx.1 idx.2).blockOf g hz)
      (fun idx => sys.sec p idx.1 idx.2)
      (fun idx y => sys.sec_mem_blockSymmetric p idx.1 idx.2 y)
      (fun idx => sys.proj p idx.1 idx.2)
      (fun idx g y => sys.sec_soEquiv p idx.1 idx.2 g y)
      (fun y hy => ?_)
      (fun idx {_} hxP hxO => sys.proj_oFixed_mem_alg p idx.1 idx.2 hxP hxO)
      (fun idx => factorwiseFloccariFuSummand_detEigen_eq_bot_of_lt_onset
        B hSymm hNondegen idx.1.2 (fun f => Nat.le_of_lt_succ (idx.1.1 f).isLt) hDegLt
        (sys.summand p idx.1 idx.2))
    rw [Fintype.sum_sigma]
    exact sys.retract_hodge hpLe y hy
  refine ⟨hBounded, fun hn hCapLt p hpLe => ?_⟩
  have hTop : capacityConstrainedOnset nVec (Module.finrank K V) = ⊤ :=
    (capacityConstrainedOnset_eq_top_iff hn).mpr hCapLt
  refine hBounded hpLe ?_
  rw [hTop]
  exact WithTop.coe_lt_top _

/-- Single-factor Floccari–Fu level-symmetric summand on a single variety `X_f` of complex dimension
`2 * n` at reduced half-degree `q ≤ n` (Paper 226 Prop. 2.2(4) & Lemma 2.3): `N` transcendental
slots at levels `1 ≤ levelOf s ≤ n - 1` with total weight `∑ s, levelOf s ≤ q`. -/
structure SingleFactorFloccariFuSummand (n q N : ℕ) where
  levelOf : Fin N → ℕ
  level_pos : ∀ s : Fin N, 1 ≤ levelOf s
  level_le_pred : ∀ s : Fin N, levelOf s ≤ n - 1
  weight_le : (∑ s : Fin N, levelOf s) ≤ q

/-- Concatenates an `m`-tuple of single-factor Floccari–Fu summands (at below-middle-degree reduced
half-degrees `qVec f`) across Künneth factors into a `FactorwiseFloccariFuSummand nVec qVec (∑_f N f)`. -/
noncomputable def stitchSingleFactorFloccariFuSummands
    {m : ℕ} {nVec qVec N : Fin m → ℕ}
    (Sf : ∀ f : Fin m, SingleFactorFloccariFuSummand (nVec f) (qVec f) (N f)) :
    FactorwiseFloccariFuSummand nVec qVec (∑ f : Fin m, N f) :=
  let eSigma : Fin (∑ f : Fin m, N f) ≃ Σ f : Fin m, Fin (N f) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm
  { factorOf := fun s => (eSigma s).1
    levelOf := fun s => (Sf (eSigma s).1).levelOf (eSigma s).2
    level_pos := fun s => (Sf (eSigma s).1).level_pos (eSigma s).2
    level_le_pred := fun s => (Sf (eSigma s).1).level_le_pred (eSigma s).2
    factor_weight_le := fun f => by
      let emb : Fin (N f) → Fin (∑ f' : Fin m, N f') := fun k => eSigma.symm ⟨f, k⟩
      have hEmbInj : Function.Injective emb := fun k₁ k₂ h => by
        have hEq := eSigma.symm.injective h
        exact eq_of_heq (Sigma.mk.inj hEq).2
      have hFiltEq :
          Finset.univ.filter (fun s : Fin (∑ f' : Fin m, N f') => (eSigma s).1 = f) =
            Finset.univ.image emb := by
        ext s
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, hf⟩
          rcases hEs : eSigma s with ⟨f', k'⟩
          rw [hEs] at hf
          dsimp at hf
          subst hf
          refine ⟨k', Finset.mem_univ _, ?_⟩
          dsimp [emb]
          rw [← hEs, eSigma.symm_apply_apply]
        · rintro ⟨k, _, rfl⟩
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp [emb]
          rw [eSigma.apply_symm_apply]
      rw [hFiltEq, Finset.sum_image (fun _ _ _ _ h => hEmbInj h)]
      have hTerm :
          ∀ k : Fin (N f),
            (Sf (eSigma (emb k)).1).levelOf (eSigma (emb k)).2 = (Sf f).levelOf k := by
        intro k
        dsimp [emb]
        rw [eSigma.apply_symm_apply]
      simp_rw [hTerm]
      exact (Sf f).weight_le }

/-- Pointwise tensor-product multilinear form on `Fin (∑_f N f)` stitched from an `m`-tuple of
single-factor multilinear forms `Φ f` on `Fin (N f)`:
`v ↦ ∏_{f : Fin m} Φ f (fun k => v (eSigma.symm ⟨f, k⟩))`. -/
noncomputable def stitchMultilinearProduct
    {m : ℕ} {N : Fin m → ℕ}
    (Φ : ∀ f : Fin m, MultilinearMap K (fun _ : Fin (N f) => V) K) :
    MultilinearMap K (fun _ : Fin (∑ f : Fin m, N f) => V) K :=
  let eSigma : Fin (∑ f : Fin m, N f) ≃ Σ f : Fin m, Fin (N f) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm
  { toFun := fun v => ∏ f : Fin m, Φ f (fun k => v (eSigma.symm ⟨f, k⟩))
    map_update_add' := fun v s x y => by
      let f₀ : Fin m := (eSigma s).1
      let k₀ : Fin (N f₀) := (eSigma s).2
      have hsEq : eSigma.symm ⟨f₀, k₀⟩ = s := eSigma.symm_apply_apply s
      have hSplit :
          ∀ z : V,
            (∏ f : Fin m, Φ f (fun k => Function.update v s z (eSigma.symm ⟨f, k⟩))) =
              Φ f₀ (Function.update (fun k => v (eSigma.symm ⟨f₀, k⟩)) k₀ z) *
                ∏ f ∈ Finset.univ.erase f₀, Φ f (fun k => v (eSigma.symm ⟨f, k⟩)) := by
        intro z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f₀)]
        congr 1
        · congr 1
          ext k
          by_cases hk : k = k₀
          · subst hk; rw [hsEq, Function.update_self, Function.update_self]
          · have hNe : eSigma.symm ⟨f₀, k⟩ ≠ s := by
              intro hEq
              apply hk
              have hSig : (⟨f₀, k⟩ : Σ f, Fin (N f)) = ⟨f₀, k₀⟩ :=
                eSigma.symm.injective (hEq.trans hsEq.symm)
              exact eq_of_heq (Sigma.mk.inj hSig).2
            rw [Function.update_of_ne hNe, Function.update_of_ne hk]
        · refine Finset.prod_congr rfl fun f hf => ?_
          have hfNe : f ≠ f₀ := (Finset.mem_erase.mp hf).1
          congr 1
          ext k
          have hNe : eSigma.symm ⟨f, k⟩ ≠ s := by
            intro hEq
            apply hfNe
            have hAp := congrArg (fun u => (eSigma u).1) hEq
            simpa [f₀] using hAp
          rw [Function.update_of_ne hNe]
      rw [hSplit (x + y), hSplit x, hSplit y, (Φ f₀).map_update_add, add_mul]
    map_update_smul' := fun v s c x => by
      let f₀ : Fin m := (eSigma s).1
      let k₀ : Fin (N f₀) := (eSigma s).2
      have hsEq : eSigma.symm ⟨f₀, k₀⟩ = s := eSigma.symm_apply_apply s
      have hSplit :
          ∀ z : V,
            (∏ f : Fin m, Φ f (fun k => Function.update v s z (eSigma.symm ⟨f, k⟩))) =
              Φ f₀ (Function.update (fun k => v (eSigma.symm ⟨f₀, k⟩)) k₀ z) *
                ∏ f ∈ Finset.univ.erase f₀, Φ f (fun k => v (eSigma.symm ⟨f, k⟩)) := by
        intro z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f₀)]
        congr 1
        · congr 1
          ext k
          by_cases hk : k = k₀
          · subst hk; rw [hsEq, Function.update_self, Function.update_self]
          · have hNe : eSigma.symm ⟨f₀, k⟩ ≠ s := by
              intro hEq
              apply hk
              have hSig : (⟨f₀, k⟩ : Σ f, Fin (N f)) = ⟨f₀, k₀⟩ :=
                eSigma.symm.injective (hEq.trans hsEq.symm)
              exact eq_of_heq (Sigma.mk.inj hSig).2
            rw [Function.update_of_ne hNe, Function.update_of_ne hk]
        · refine Finset.prod_congr rfl fun f hf => ?_
          have hfNe : f ≠ f₀ := (Finset.mem_erase.mp hf).1
          congr 1
          ext k
          have hNe : eSigma.symm ⟨f, k⟩ ≠ s := by
            intro hEq
            apply hfNe
            have hAp := congrArg (fun u => (eSigma u).1) hEq
            simpa [f₀] using hAp
          rw [Function.update_of_ne hNe]
      rw [hSplit (c • x), hSplit x, (Φ f₀).map_update_smul]
      simp only [smul_eq_mul, mul_assoc] }

omit [CharZero K] in
/-- `stitchMultilinearProduct` is `O(V, B)`-equivariant and preserves block symmetry across
`stitchSingleFactorFloccariFuSummands`: if each single-factor form `Φ f` is block-symmetric for
`(Sf f).levelOf`, their product is block-symmetric for `(stitchSingleFactorFloccariFuSummands Sf).blockOf`
and transforms diagonally under `multilinearOrthAction`. -/
theorem stitchMultilinearProduct_equivariant_and_blockSymmetric
    (B : LinearMap.BilinForm K V)
    {m : ℕ} {nVec qVec N : Fin m → ℕ}
    (Sf : ∀ f : Fin m, SingleFactorFloccariFuSummand (nVec f) (qVec f) (N f))
    (Φ : ∀ f : Fin m, MultilinearMap K (fun _ : Fin (N f) => V) K)
    (hSymF : ∀ f : Fin m,
      Φ f ∈ blockSymmetricSubmodule (K := K) (V := V) (Sf f).levelOf) :
    stitchMultilinearProduct Φ ∈
      blockSymmetricSubmodule (K := K) (V := V)
        (stitchSingleFactorFloccariFuSummands Sf).blockOf ∧
    ∀ g : OrthogonalSubgroup B,
      multilinearOrthAction B (∑ f : Fin m, N f) g (stitchMultilinearProduct Φ) =
        stitchMultilinearProduct (fun f => multilinearOrthAction B (N f) g (Φ f)) := by
  let eSigma : Fin (∑ f : Fin m, N f) ≃ Σ f : Fin m, Fin (N f) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm
  refine ⟨?_, fun g => by ext v; rfl⟩
  intro σ hσ
  ext v
  change (∏ f : Fin m, Φ f (fun k => v (σ (eSigma.symm ⟨f, k⟩)))) =
    ∏ f : Fin m, Φ f (fun k => v (eSigma.symm ⟨f, k⟩))
  refine Finset.prod_congr rfl fun f _ => ?_
  have hFactorPres : ∀ k : Fin (N f), (eSigma (σ (eSigma.symm ⟨f, k⟩))).1 = f := by
    intro k
    have hBlk := hσ (eSigma.symm ⟨f, k⟩)
    have hFst := (Prod.mk.inj hBlk).1
    dsimp [stitchSingleFactorFloccariFuSummands] at hFst
    simpa [eSigma] using hFst
  have hValLt : ∀ k : Fin (N f), ((eSigma (σ (eSigma.symm ⟨f, k⟩))).2 : ℕ) < N f := by
    intro k
    rcases hEs : eSigma (σ (eSigma.symm ⟨f, k⟩)) with ⟨f₁, j₁⟩
    have hf₁ : f₁ = f := by simpa [hEs] using hFactorPres k
    rw [← hf₁]
    exact j₁.isLt
  let τFun : Fin (N f) → Fin (N f) := fun k =>
    ⟨((eSigma (σ (eSigma.symm ⟨f, k⟩))).2 : ℕ), hValLt k⟩
  have hSigPair :
      ∀ k : Fin (N f), eSigma (σ (eSigma.symm ⟨f, k⟩)) = ⟨f, τFun k⟩ := by
    intro k
    rcases hEs : eSigma (σ (eSigma.symm ⟨f, k⟩)) with ⟨f₁, j₁⟩
    have hf₁ : f = f₁ := by
      have hTmp := hFactorPres k
      rw [hEs] at hTmp
      exact hTmp.symm
    cases hf₁
    congr
    apply Fin.ext
    change j₁.val = ((eSigma (σ (eSigma.symm ⟨f, k⟩))).2 : ℕ)
    rw [hEs]
  have hτInj : Function.Injective τFun := by
    intro k₁ k₂ hEq
    have hPairEq : eSigma (σ (eSigma.symm ⟨f, k₁⟩)) = eSigma (σ (eSigma.symm ⟨f, k₂⟩)) := by
      rw [hSigPair k₁, hSigPair k₂, hEq]
    have hEmbEq := eSigma.symm.injective (σ.injective (eSigma.injective hPairEq))
    exact eq_of_heq (Sigma.mk.inj hEmbEq).2
  let τ : Equiv.Perm (Fin (N f)) := Equiv.ofBijective τFun ((Finite.injective_iff_bijective).mp hτInj)
  have hτEq : ∀ k : Fin (N f), τ k = τFun k := fun _ => rfl
  have hτBlock : τ ∈ BlockPermSubgroup (Sf f).levelOf := by
    intro k
    have hBlk := hσ (eSigma.symm ⟨f, k⟩)
    have hSnd := (Prod.mk.inj hBlk).2
    dsimp [stitchSingleFactorFloccariFuSummands] at hSnd
    change (Sf (eSigma (σ (eSigma.symm ⟨f, k⟩))).1).levelOf
        (eSigma (σ (eSigma.symm ⟨f, k⟩))).2 =
      (Sf (eSigma (eSigma.symm ⟨f, k⟩)).1).levelOf
        (eSigma (eSigma.symm ⟨f, k⟩)).2 at hSnd
    rw [hSigPair k, eSigma.apply_symm_apply, ← hτEq k] at hSnd
    exact hSnd
  have hArgEq :
      (fun k : Fin (N f) => v (σ (eSigma.symm ⟨f, k⟩))) =
        (fun k : Fin (N f) => v (eSigma.symm ⟨f, τ k⟩)) := by
    ext k
    congr 1
    apply eSigma.injective
    rw [eSigma.apply_symm_apply, hτEq k]
    exact hSigPair k
  rw [hArgEq]
  exact MultilinearMap.congr_fun (hSymF f τ hτBlock) (fun k => v (eSigma.symm ⟨f, k⟩))

end SOOnlyTargetRetractionAndFactorwiseFloccariFu

section RealMultiplicationMultiOrthogonalUpgrade

variable {K : Type*} [Field K] [CharZero K]

/-- Product of orthogonal groups `∏_{σ : Fin e} O(W_σ, B_σ)` modeling the real-multiplication
pairing-automorphism group over `K̄`. -/
abbrev MultiOrthogonalGroup {e : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ)) : Type _ :=
  ∀ σ : Fin e, OrthogonalSubgroup (B σ)

/-- Product of special orthogonal groups `∏_{σ : Fin e} SO(W_σ, B_σ)` modeling Zarhin's
real-multiplication Hodge group `(Res_{E/ℚ} SO_E(T))_{K̄}` (Paper 227 §3). -/
abbrev MultiSpecialOrthogonalGroup {e : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ)) : Type _ :=
  ∀ σ : Fin e, SpecialOrthogonalSubgroup (B σ)

/-- Coordinatewise inclusion `∏_σ SO(W_σ, B_σ) →* ∏_σ O(W_σ, B_σ)`. -/
def multiSOToMultiOHom {e : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ)) :
    MultiSpecialOrthogonalGroup B →* MultiOrthogonalGroup B where
  toFun g σ := ⟨(g σ).1, (g σ).2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The `∏_σ SO(W_σ, B_σ)`-invariant submodule of a representation `ρSO` of
`MultiSpecialOrthogonalGroup B` alone. -/
def multiSOOnlyFixedSubmodule {e : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ))
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρSO : MultiSpecialOrthogonalGroup B →* (H ≃ₗ[K] H)) : Submodule K H where
  carrier := {y : H | ∀ g : MultiSpecialOrthogonalGroup B, ρSO g y = y}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c {x} hx g := by rw [map_smul, hx g]

/-- Coordinatewise `K`-linear equivalence on `∀ σ : Fin e, W σ` induced by `g ∈ ∏_σ O(W_σ, B_σ)`. -/
def multiProdLinearEquiv {e : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ))
    (g : MultiOrthogonalGroup B) :
    (∀ σ : Fin e, W σ) ≃ₗ[K] (∀ σ : Fin e, W σ) where
  toFun x σ := ((g σ : W σ ≃ₗ[K] W σ) (x σ))
  map_add' x y := by ext σ; simp [map_add]
  map_smul' c x := by ext σ; simp [map_smul]
  invFun x σ := ((g σ : W σ ≃ₗ[K] W σ).symm (x σ))
  left_inv x := by ext σ; exact (g σ : W σ ≃ₗ[K] W σ).symm_apply_apply (x σ)
  right_inv x := by ext σ; exact (g σ : W σ ≃ₗ[K] W σ).apply_symm_apply (x σ)

/-- Diagonal `∏_σ O(W_σ, B_σ)`-representation on `N`-slot multilinear forms over `∀ σ : Fin e, W σ`. -/
def multiOrthMultilinearAction {e : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ)) (N : ℕ) :
    MultiOrthogonalGroup B →*
      (MultilinearMap K (fun _ : Fin N => ∀ σ : Fin e, W σ) K ≃ₗ[K]
        MultilinearMap K (fun _ : Fin N => ∀ σ : Fin e, W σ) K) where
  toFun g :=
    { toLinearMap := multilinearPullback N (multiProdLinearEquiv B g⁻¹).toLinearMap
      invFun := multilinearPullback N (multiProdLinearEquiv B g).toLinearMap
      left_inv := fun Ψ => by
        ext v
        have hEq :
            (fun i => multiProdLinearEquiv B g⁻¹ (multiProdLinearEquiv B g (v i))) = v := by
          ext i σ
          exact (g σ : W σ ≃ₗ[K] W σ).symm_apply_apply (v i σ)
        change Ψ (fun i => multiProdLinearEquiv B g⁻¹ (multiProdLinearEquiv B g (v i))) = Ψ v
        rw [hEq]
      right_inv := fun Ψ => by
        ext v
        have hEq :
            (fun i => multiProdLinearEquiv B g (multiProdLinearEquiv B g⁻¹ (v i))) = v := by
          ext i σ
          exact (g σ : W σ ≃ₗ[K] W σ).apply_symm_apply (v i σ)
        change Ψ (fun i => multiProdLinearEquiv B g (multiProdLinearEquiv B g⁻¹ (v i))) = Ψ v
        rw [hEq] }
  map_one' := by ext Ψ v; rfl
  map_mul' _ _ := by ext Ψ v; rfl

private def coordSplitEquiv {e : ℕ} (W : Fin e → Type*)
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)] (σ₀ : Fin e) :
    (W σ₀ × LinearMap.ker (LinearMap.proj (R := K) (φ := W) σ₀)) ≃ₗ[K]
      (∀ σ : Fin e, W σ) where
  toFun p := Pi.single σ₀ p.1 + p.2.1
  map_add' p q := by
    ext σ
    change Pi.single σ₀ (p.1 + q.1) σ + (p.2.1 σ + q.2.1 σ) =
      (Pi.single σ₀ p.1 σ + p.2.1 σ) + (Pi.single σ₀ q.1 σ + q.2.1 σ)
    rw [Pi.single_add, Pi.add_apply]
    abel
  map_smul' c p := by
    ext σ
    simp [Pi.smul_apply, Pi.single_smul, smul_add]
  invFun x :=
    (x σ₀,
      ⟨x - Pi.single σ₀ (x σ₀), by
        change (x - Pi.single σ₀ (x σ₀)) σ₀ = 0
        simp⟩)
  left_inv p := by
    apply Prod.ext
    · have hp2 : p.2.1 σ₀ = 0 := p.2.2
      simp [hp2]
    · apply Subtype.ext
      ext σ
      have hp2 : p.2.1 σ₀ = 0 := p.2.2
      by_cases hσ : σ = σ₀
      · subst hσ; simp [hp2]
      · simp [Pi.single_eq_of_ne hσ]
  right_inv x := by
    ext σ
    simp

/-- **Real-Multiplication Multi-Orthogonal Invariant Theorem**:
Let `(W_σ, B_σ)` (`σ : Fin e`) be finite-dimensional nonzero nondegenerate symmetric bilinear
spaces over a characteristic-zero field `K`. For any block assignment `blockOf : Fin N → BIdx` with
`(Finset.univ.image blockOf).card < Module.finrank K (W σ)` for all `σ : Fin e`, every
block-symmetric multilinear form `Ψ` on `∀ σ : Fin e, W σ` fixed by `∏_σ SO(W_σ, B_σ)` is
automatically fixed by the full product `∏_σ O(W_σ, B_σ)`. -/
theorem multiOrthogonal_blockSymmetric_soFixed_eq_oFixed_of_card_lt
    {e N : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    [∀ σ, FiniteDimensional K (W σ)] [∀ σ, Nontrivial (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ))
    (hSymm : ∀ σ : Fin e, (B σ).IsSymm)
    (hNondegen : ∀ σ : Fin e, (B σ).Nondegenerate)
    {BIdx : Type*} [DecidableEq BIdx] (blockOf : Fin N → BIdx)
    (hCardLt : ∀ σ : Fin e, (Finset.univ.image blockOf).card < Module.finrank K (W σ))
    {Ψ : MultilinearMap K (fun _ : Fin N => ∀ σ : Fin e, W σ) K}
    (hSym : Ψ ∈ blockSymmetricSubmodule (K := K) (V := ∀ σ : Fin e, W σ) blockOf)
    (hSO : ∀ g : MultiSpecialOrthogonalGroup B,
      multiOrthMultilinearAction B N (multiSOToMultiOHom B g) Ψ = Ψ) :
    ∀ g : MultiOrthogonalGroup B, multiOrthMultilinearAction B N g Ψ = Ψ := by
  have hSingleCoord :
      ∀ (σ₀ : Fin e) (h : OrthogonalSubgroup (B σ₀)),
        multiOrthMultilinearAction B N (Function.update (1 : MultiOrthogonalGroup B) σ₀ h) Ψ = Ψ := by
    intro σ₀ h
    let U₀ := LinearMap.ker (LinearMap.proj (R := K) (φ := W) σ₀)
    let split := coordSplitEquiv (K := K) W σ₀
    let Ψpull : MultilinearMap K (fun _ : Fin N => W σ₀ × U₀) K :=
      Ψ.compLinearMap (fun _ => split.toLinearMap)
    have hPullSym : Ψpull ∈ blockSymmetricSubmodule (K := K) (V := W σ₀ × U₀) blockOf := by
      intro τ hτ
      ext w
      exact MultilinearMap.congr_fun (hSym τ hτ) (fun i => split (w i))
    have hIntertwine :
        ∀ (h' : OrthogonalSubgroup (B σ₀)) (p : W σ₀ × U₀),
          multiProdLinearEquiv B (Function.update (1 : MultiOrthogonalGroup B) σ₀ h')⁻¹ (split p) =
            split (prodOrthLinearEquiv (B σ₀) U₀ h'⁻¹ p) := by
      intro h' p
      ext σ
      by_cases hσ : σ = σ₀
      · subst hσ
        have hp2 : p.2.1 σ = 0 := p.2.2
        change (((Function.update (1 : MultiOrthogonalGroup B) σ h')⁻¹ σ : W σ ≃ₗ[K] W σ)
          (Pi.single σ p.1 σ + p.2.1 σ)) =
          Pi.single σ (((h'⁻¹ : OrthogonalSubgroup (B σ)) : W σ ≃ₗ[K] W σ) p.1) σ + p.2.1 σ
        have hUpdInv :
            (Function.update (1 : MultiOrthogonalGroup B) σ h')⁻¹ σ = h'⁻¹ := by
          change ((Function.update (1 : MultiOrthogonalGroup B) σ h') σ)⁻¹ = h'⁻¹
          simp
        rw [hUpdInv]
        simp [hp2]
      · have hUpdInv :
            (Function.update (1 : MultiOrthogonalGroup B) σ₀ h')⁻¹ σ = 1 := by
          change ((Function.update (1 : MultiOrthogonalGroup B) σ₀ h') σ)⁻¹ = 1
          simp [Function.update_of_ne hσ]
        change (((Function.update (1 : MultiOrthogonalGroup B) σ₀ h')⁻¹ σ : W σ ≃ₗ[K] W σ)
          (Pi.single σ₀ p.1 σ + p.2.1 σ)) =
          Pi.single σ₀ (((h'⁻¹ : OrthogonalSubgroup (B σ₀)) : W σ₀ ≃ₗ[K] W σ₀) p.1) σ + p.2.1 σ
        rw [hUpdInv]
        simp [Pi.single_eq_of_ne hσ]
    have hPullSO :
        Ψpull ∈ soFixedSubmodule (B σ₀) (gottscheDirectSumOrthAction (B σ₀) U₀ N) := by
      intro h' hh'SO
      ext w
      let gSO : MultiSpecialOrthogonalGroup B :=
        Function.update (1 : MultiSpecialOrthogonalGroup B) σ₀ ⟨h'.1, hh'SO⟩
      have hUpdEq :
          multiSOToMultiOHom B gSO = Function.update (1 : MultiOrthogonalGroup B) σ₀ h' := by
        ext σ
        by_cases hσ : σ = σ₀
        · subst hσ; simp [multiSOToMultiOHom, gSO]
        · simp [multiSOToMultiOHom, gSO, Function.update_of_ne hσ]
      have hFixed := MultilinearMap.congr_fun (hSO gSO) (fun i => split (w i))
      rw [hUpdEq] at hFixed
      change Ψ (fun i => split (prodOrthLinearEquiv (B σ₀) U₀ h'⁻¹ (w i))) =
        Ψ (fun i => split (w i))
      simp_rw [← hIntertwine h']
      exact hFixed
    have hDetBot :
        blockSymmetricSubmodule (K := K) (V := W σ₀ × U₀) blockOf ⊓
          oDetEigenSubmodule (B σ₀) (gottscheDirectSumOrthAction (B σ₀) U₀ N) = ⊥ := by
      rw [eq_bot_iff]
      intro Θ ⟨hΘSym, hΘDet⟩
      rw [Submodule.mem_bot]
      by_contra hΘNe
      obtain ⟨_, eslots, Φpure, hΦSym, hΦDet, hΦNe⟩ :=
        gottscheDirectSum_detEigen_projects_to_pureV (B σ₀) blockOf hΘSym hΘDet hΘNe
      have hGe :=
        card_active_blocks_ge_finrank_of_blockSymmetric_detEigen_ne_zero
          (B σ₀) (hSymm σ₀) (hNondegen σ₀) (fun s => blockOf (eslots s).1) hΦSym hΦDet hΦNe
      have hSubImg :
          Finset.univ.image (fun s => blockOf (eslots s).1) ⊆ Finset.univ.image blockOf := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨s, _, rfl⟩
        exact Finset.mem_image_of_mem blockOf (Finset.mem_univ _)
      have hLe := Finset.card_le_card hSubImg
      have hLt := hCardLt σ₀
      omega
    have hPullO :
        Ψpull ∈ oFixedSubmodule (B σ₀) (gottscheDirectSumOrthAction (B σ₀) U₀ N) :=
      mem_oFixed_of_mem_soFixed_and_inter_oDetEigen_eq_bot
        (B σ₀) (hSymm σ₀) (hNondegen σ₀)
        (gottscheDirectSumOrthAction (B σ₀) U₀ N)
        (blockSymmetricSubmodule (K := K) (V := W σ₀ × U₀) blockOf)
        (fun g {_} hz => gottscheDirectSumOrthAction_mem_blockSymmetric (B σ₀) U₀ blockOf g hz)
        hDetBot hPullSym hPullSO
    have hPullFixed : gottscheDirectSumOrthAction (B σ₀) U₀ N h Ψpull = Ψpull := hPullO h
    ext v
    have hvEq : v = fun i => split (split.symm (v i)) := by
      ext i σ; exact (split.apply_symm_apply (v i) |> congrFun <| σ).symm
    rw [hvEq]
    change Ψ (fun i =>
      multiProdLinearEquiv B (Function.update (1 : MultiOrthogonalGroup B) σ₀ h)⁻¹
        (split (split.symm (v i)))) = Ψ (fun i => split (split.symm (v i)))
    simp_rw [hIntertwine h]
    exact MultilinearMap.congr_fun hPullFixed (fun i => split.symm (v i))
  intro g
  let pref : ℕ → MultiOrthogonalGroup B := fun k σ => if σ.val < k then g σ else 1
  have hPref : ∀ k : ℕ, k ≤ e → multiOrthMultilinearAction B N (pref k) Ψ = Ψ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hZero : pref 0 = 1 := by funext σ; simp [pref]
      rw [hZero, map_one]; rfl
    | succ k ih =>
      intro hkSucc
      let σk : Fin e := ⟨k, hkSucc⟩
      have hStep :
          pref (k + 1) = pref k * Function.update (1 : MultiOrthogonalGroup B) σk (g σk) := by
        funext σ
        by_cases hEq : σ = σk
        · rw [hEq]
          change (if k < k + 1 then g σk else 1) =
            (if k < k then g σk else 1) *
              (Function.update (1 : MultiOrthogonalGroup B) σk (g σk) σk)
          simp
        · have hValNe : σ.val ≠ k := fun hv => hEq (Fin.ext hv)
          have hIff : (σ.val < k + 1) ↔ (σ.val < k) := by omega
          change (if σ.val < k + 1 then g σ else 1) =
            (if σ.val < k then g σ else 1) *
              (Function.update (1 : MultiOrthogonalGroup B) σk (g σk) σ)
          simp [hIff, Function.update_of_ne hEq]
      rw [hStep, map_mul, LinearEquiv.mul_apply, hSingleCoord σk (g σk), ih (by omega)]
  have hFull : pref e = g := by
    funext σ
    have hLt : σ.val < e := σ.isLt
    change (if σ.val < e then g σ else 1) = g σ
    simp [hLt]
  rw [← hFull]
  exact hPref e le_rfl

/-- Below `capacityConstrainedOnset nVec d` (`∀ σ, finrank K (W σ) = d`), every factorwise Hard
Lefschetz reduced Floccari–Fu summand at Künneth tuple `pVec` (`∑ pVec = p`, `pVec f ≤ 2 * nVec f`)
satisfies `(Finset.univ.image S.blockOf).card < d`, so every block-symmetric
`∏_σ SO(W_σ, B_σ)`-invariant is automatically `∏_σ O(W_σ, B_σ)`-invariant. -/
theorem multiOrthogonal_factorwiseFloccariFu_soFixed_eq_oFixed_of_lt_onset
    {e m p N d : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    [∀ σ, FiniteDimensional K (W σ)] [∀ σ, Nontrivial (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ))
    (hSymm : ∀ σ : Fin e, (B σ).IsSymm)
    (hNondegen : ∀ σ : Fin e, (B σ).Nondegenerate)
    (hRank : ∀ σ : Fin e, Module.finrank K (W σ) = d)
    {nVec pVec : Fin m → ℕ}
    (hSumP : (∑ f : Fin m, pVec f) = p)
    (hLeTwo : ∀ f : Fin m, pVec f ≤ 2 * nVec f)
    (hDegLt :
      ((min p (2 * (∑ f : Fin m, nVec f) - p) : ℕ) : WithTop ℕ) <
        capacityConstrainedOnset nVec d)
    (S : FactorwiseFloccariFuSummand nVec
      (fun f => min (pVec f) (2 * nVec f - pVec f)) N)
    {Ψ : MultilinearMap K (fun _ : Fin N => ∀ σ : Fin e, W σ) K}
    (hSym : Ψ ∈ blockSymmetricSubmodule (K := K) (V := ∀ σ : Fin e, W σ) S.blockOf)
    (hSO : ∀ g : MultiSpecialOrthogonalGroup B,
      multiOrthMultilinearAction B N (multiSOToMultiOHom B g) Ψ = Ψ) :
    ∀ g : MultiOrthogonalGroup B, multiOrthMultilinearAction B N g Ψ = Ψ := by
  have hCardLtD : (Finset.univ.image S.blockOf).card < d := by
    by_contra hNotLt
    have hGeD : d ≤ (Finset.univ.image S.blockOf).card := Nat.le_of_not_lt hNotLt
    obtain ⟨hqLeN, hSumQLe⟩ := factorwise_min_halfDeg_bounds nVec pVec hSumP hLeTwo
    have hImgSub :
        Finset.univ.image S.blockOf ⊆
          Finset.univ.biUnion (fun f : Fin m => (S.activeLevels f).image (fun j => (f, j))) := by
      intro pair hp
      rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨S.factorOf s, Finset.mem_univ _, Finset.mem_image.mpr ⟨S.levelOf s, ?_, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩, rfl⟩
    have hSumGe : d ≤ ∑ f : Fin m, (S.activeLevels f).card := by
      calc
        d ≤ (Finset.univ.image S.blockOf).card := hGeD
        _ ≤ (Finset.univ.biUnion (fun f : Fin m => (S.activeLevels f).image (fun j => (f, j)))).card :=
          Finset.card_le_card hImgSub
        _ ≤ ∑ f : Fin m, ((S.activeLevels f).image (fun j => (f, j))).card := Finset.card_biUnion_le
        _ ≤ ∑ f : Fin m, (S.activeLevels f).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hPred : ∀ f : Fin m, (S.activeLevels f).card ≤ nVec f - 1 := by
      intro f
      have hSubIcc : S.activeLevels f ⊆ Finset.Icc 1 (nVec f - 1) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
        have hf : S.factorOf s = f := (Finset.mem_filter.mp hs).2
        rw [Finset.mem_Icc]
        refine ⟨S.level_pos s, ?_⟩
        have hLP := S.level_le_pred s
        rwa [hf] at hLP
      calc
        (S.activeLevels f).card ≤ (Finset.Icc 1 (nVec f - 1)).card := Finset.card_le_card hSubIcc
        _ = nVec f - 1 := by simp
    have hTriLeQ :
        ∀ f : Fin m,
          triangularNum (S.activeLevels f).card ≤ min (pVec f) (2 * nVec f - pVec f) := by
      intro f
      have hPos : ∀ j ∈ S.activeLevels f, 1 ≤ j := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨s, _, rfl⟩
        exact S.level_pos s
      calc
        triangularNum (S.activeLevels f).card ≤ ∑ j ∈ S.activeLevels f, j :=
          (triangularNum_le_sum_pos_and_eq_iff _ _ rfl hPos).1
        _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin N => S.factorOf s = f), S.levelOf s :=
          sum_image_le_sum_of_nonneg _ S.levelOf
        _ ≤ min (pVec f) (2 * nVec f - pVec f) := S.factor_weight_le f
    have hOnsetLe :
        capacityConstrainedOnset nVec d ≤
          (((∑ f : Fin m, min (pVec f) (2 * nVec f - pVec f) : ℕ)) : WithTop ℕ) := by
      calc
        capacityConstrainedOnset nVec d ≤
            (((∑ f : Fin m, triangularNum (S.activeLevels f).card : ℕ)) : WithTop ℕ) :=
          capacityConstrainedOnset_le_sum_of_feasible nVec (fun f => (S.activeLevels f).card)
            hSumGe hPred (fun f => le_trans (hTriLeQ f) (hqLeN f))
        _ ≤ (((∑ f : Fin m, min (pVec f) (2 * nVec f - pVec f) : ℕ)) : WithTop ℕ) :=
          WithTop.coe_le_coe.mpr (Finset.sum_le_sum fun f _ => hTriLeQ f)
    exact not_le_of_gt hDegLt (le_trans hOnsetLe (WithTop.coe_le_coe.mpr hSumQLe))
  exact multiOrthogonal_blockSymmetric_soFixed_eq_oFixed_of_card_lt
    B hSymm hNondegen S.blockOf (fun σ => (hRank σ).symm ▸ hCardLtD) hSym hSO

/-- Real-multiplication factorwise Hard Lefschetz motivic product system (`∏_{σ : Fin e} SO(W_σ, B_σ)`
acting on `Hdeg p`, modeling Paper 227 §3 Theorem 1 upgraded with factorwise algebraic Hard
Lefschetz on each Künneth factor). -/
structure RealMultiplicationProductSystem
    {e : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ))
    {m : ℕ} (nVec : Fin m → ℕ) where
  Hdeg : ℕ → Type*
  [addCommGroupH : ∀ p, AddCommGroup (Hdeg p)]
  [moduleH : ∀ p, Module K (Hdeg p)]
  ρSO : ∀ p : ℕ, MultiSpecialOrthogonalGroup B →* (Hdeg p ≃ₗ[K] Hdeg p)
  Alg : ∀ p : ℕ, Submodule K (Hdeg p)
  alg_le_hodge : ∀ p : ℕ, Alg p ≤ multiSOOnlyFixedSubmodule B (ρSO p)
  SummandIdx : ∀ (p : ℕ), KunnethTuple nVec p → Type*
  [fintypeIdx : ∀ (p : ℕ) (pv : KunnethTuple nVec p), Fintype (SummandIdx p pv)]
  slots : ∀ (p : ℕ) (pv : KunnethTuple nVec p), SummandIdx p pv → ℕ
  summand :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv),
      FactorwiseFloccariFuSummand nVec
        (fun f => min ((pv.1 f : ℕ)) (2 * nVec f - (pv.1 f : ℕ)))
        (slots p pv a)
  sec :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv),
      Hdeg p →ₗ[K] MultilinearMap K (fun _ : Fin (slots p pv a) => ∀ σ : Fin e, W σ) K
  sec_mem_blockSymmetric :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv) (y : Hdeg p),
      sec p pv a y ∈
        blockSymmetricSubmodule (K := K) (V := ∀ σ : Fin e, W σ) (summand p pv a).blockOf
  proj :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv),
      MultilinearMap K (fun _ : Fin (slots p pv a) => ∀ σ : Fin e, W σ) K →ₗ[K] Hdeg p
  sec_soEquiv :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv)
      (g : MultiSpecialOrthogonalGroup B) (y : Hdeg p),
      sec p pv a (ρSO p g y) =
        multiOrthMultilinearAction B (slots p pv a) (multiSOToMultiOHom B g) (sec p pv a y)
  retract_hodge :
    ∀ {p : ℕ}, p ≤ 2 * (∑ f : Fin m, nVec f) →
      ∀ y ∈ multiSOOnlyFixedSubmodule B (ρSO p),
        (∑ pv : KunnethTuple nVec p, ∑ a : SummandIdx p pv,
          proj p pv a (sec p pv a y)) = y
  proj_multiOFixed_mem_alg :
    ∀ (p : ℕ) (pv : KunnethTuple nVec p) (a : SummandIdx p pv)
      {x : MultilinearMap K (fun _ : Fin (slots p pv a) => ∀ σ : Fin e, W σ) K},
      x ∈ blockSymmetricSubmodule (K := K) (V := ∀ σ : Fin e, W σ) (summand p pv a).blockOf →
      (∀ g : MultiOrthogonalGroup B, multiOrthMultilinearAction B (slots p pv a) g x = x) →
      proj p pv a x ∈ Alg p

attribute [instance] RealMultiplicationProductSystem.addCommGroupH
attribute [instance] RealMultiplicationProductSystem.moduleH
attribute [instance] RealMultiplicationProductSystem.fintypeIdx

/-- **Real-Multiplication Factorwise Hard Lefschetz Künneth Hodge-Algebraicity Theorem
(Sharpening Paper 227 Theorem 1 and Corollary 3)**:
For any `RealMultiplicationProductSystem B nVec` where each factor `(W_σ, B_σ)` (`σ : Fin e`) has
dimension `d`:
1. **Bounded-degree criterion**: In every half-degree `p ≤ 2 * ∑_f nVec f` with
   `↑(min p (2 * ∑_f nVec f - p)) < capacityConstrainedOnset nVec d`,
   `sys.Alg p = multiSOOnlyFixedSubmodule B (sys.ρSO p)`;
2. **All-degrees heterogeneous criterion**: Whenever `∀ f, 2 ≤ nVec f` and
   `(∑ f : Fin m, maxStaircaseParts (nVec f)) < d`,
   `sys.Alg p = multiSOOnlyFixedSubmodule B (sys.ρSO p)` holds for **every** `p ≤ 2 * ∑_f nVec f`. -/
theorem realMultiplication_factorwise_hardLefschetz_product_hodge_eq_algebraic
    {e m d : ℕ} {W : Fin e → Type*}
    [∀ σ, AddCommGroup (W σ)] [∀ σ, Module K (W σ)]
    [∀ σ, FiniteDimensional K (W σ)] [∀ σ, Nontrivial (W σ)]
    (B : ∀ σ : Fin e, LinearMap.BilinForm K (W σ))
    (hSymm : ∀ σ : Fin e, (B σ).IsSymm)
    (hNondegen : ∀ σ : Fin e, (B σ).Nondegenerate)
    (hRank : ∀ σ : Fin e, Module.finrank K (W σ) = d)
    {nVec : Fin m → ℕ}
    (sys : RealMultiplicationProductSystem B nVec) :
    (∀ {p : ℕ}, p ≤ 2 * (∑ f : Fin m, nVec f) →
      ((min p (2 * (∑ f : Fin m, nVec f) - p) : ℕ) : WithTop ℕ) <
        capacityConstrainedOnset nVec d →
      sys.Alg p = multiSOOnlyFixedSubmodule B (sys.ρSO p)) ∧
    ((∀ f : Fin m, 2 ≤ nVec f) →
      (∑ f : Fin m, maxStaircaseParts (nVec f)) < d →
      ∀ p ≤ 2 * (∑ f : Fin m, nVec f),
        sys.Alg p = multiSOOnlyFixedSubmodule B (sys.ρSO p)) := by
  have hBounded :
      ∀ {p : ℕ}, p ≤ 2 * (∑ f : Fin m, nVec f) →
        ((min p (2 * (∑ f : Fin m, nVec f) - p) : ℕ) : WithTop ℕ) <
          capacityConstrainedOnset nVec d →
        sys.Alg p = multiSOOnlyFixedSubmodule B (sys.ρSO p) := by
    intro p hpLe hDegLt
    apply le_antisymm (sys.alg_le_hodge p)
    intro y hySO
    rw [← sys.retract_hodge hpLe y hySO]
    refine Submodule.sum_mem (sys.Alg p) fun pv _ => ?_
    refine Submodule.sum_mem (sys.Alg p) fun a _ => ?_
    have hSecSym := sys.sec_mem_blockSymmetric p pv a y
    have hSecSO :
        ∀ g : MultiSpecialOrthogonalGroup B,
          multiOrthMultilinearAction B (sys.slots p pv a) (multiSOToMultiOHom B g)
            (sys.sec p pv a y) = sys.sec p pv a y := by
      intro g
      rw [← sys.sec_soEquiv p pv a g y, hySO g]
    have hSecO :=
      multiOrthogonal_factorwiseFloccariFu_soFixed_eq_oFixed_of_lt_onset
        B hSymm hNondegen hRank pv.2 (fun f => Nat.le_of_lt_succ (pv.1 f).isLt) hDegLt
        (sys.summand p pv a) hSecSym hSecSO
    exact sys.proj_multiOFixed_mem_alg p pv a hSecSym hSecO
  refine ⟨hBounded, fun hn hCapLt p hpLe => ?_⟩
  have hTop : capacityConstrainedOnset nVec d = ⊤ :=
    (capacityConstrainedOnset_eq_top_iff hn).mpr hCapLt
  refine hBounded hpLe ?_
  rw [hTop]
  exact WithTop.coe_lt_top _

/-- Concrete arithmetic separations certifying strict improvements of Factorwise Hard Lefschetz
over Paper 226 Theorem C (`paper226MultisetCost`) and Paper 227 Theorem 1:
1. Self-powers at `r = 22` (`E(X) = ℚ`, `ρ(X) = 1`): `m = 3` (`31 ≤ n ≤ 35`), `m = 4`
   (`18 ≤ n ≤ 20`), `m = 5` (`12 ≤ n ≤ 14`) satisfy `capacityConstrainedOnset = ⊤` while
   `paper226MultisetCost ≤ ↑(n * m)`;
2. Real-multiplication square at `d = 5` (`E(X) = ℚ(√2)`, `r = 10`, `ρ(X) = 13`, Paper 227 Cor. 3):
   `n = 5, m = 2` satisfies `capacityConstrainedOnset ![5, 5] 5 = ⊤` while
   `paper226MultisetCost 5 2 5 = ↑9 ≤ ↑10`;
3. Heterogeneous BBF-discriminant-compatible products at `r = 22`:
   `nVec = ![145, 10, 2]` (`145 - 1 = 12^2`, `10 - 1 = 3^2`, `2 - 1 = 1^2`) satisfies
   `capacityConstrainedOnset ![145, 10, 2] 22 = ⊤`, and `nVec = ![170, 17]` (`170 - 1 = 13^2`,
   `17 - 1 = 4^2`) satisfies `capacityConstrainedOnset ![170, 17] 22 = ↑168 > ↑132`. -/
theorem concrete_factorwiseHardLefschetz_improvements_over_paper226_and_227 :
    (∀ n ∈ Finset.Icc 31 35,
      capacityConstrainedOnset (fun _ : Fin 3 => n) 22 = ⊤ ∧
      paper226MultisetCost n 3 22 ≤ ((n * 3 : ℕ) : WithTop ℕ)) ∧
    (∀ n ∈ Finset.Icc 18 20,
      capacityConstrainedOnset (fun _ : Fin 4 => n) 22 = ⊤ ∧
      paper226MultisetCost n 4 22 ≤ ((n * 4 : ℕ) : WithTop ℕ)) ∧
    (∀ n ∈ Finset.Icc 12 14,
      capacityConstrainedOnset (fun _ : Fin 5 => n) 22 = ⊤ ∧
      paper226MultisetCost n 5 22 ≤ ((n * 5 : ℕ) : WithTop ℕ)) ∧
    (capacityConstrainedOnset (fun _ : Fin 2 => 5) 5 = ⊤ ∧
      paper226MultisetCost 5 2 5 = ((9 : ℕ) : WithTop ℕ) ∧
      paper226MultisetCost 5 2 5 ≤ ((10 : ℕ) : WithTop ℕ)) ∧
    (capacityConstrainedOnset ![145, 10, 2] 22 = ⊤ ∧
      capacityConstrainedOnset ![170, 17] 22 = ((168 : ℕ) : WithTop ℕ)) := by
  have hChar : ∀ {k n : ℕ}, triangularNum k ≤ n → n < triangularNum (k + 1) →
      maxStaircaseParts n = k := by
    intro k n hLe hLt
    apply le_antisymm
    · by_contra hGt
      have hTriLe :=
        (triangularNum_le_iff_le_maxStaircaseParts (k + 1) n).mpr
          (Nat.lt_iff_add_one_le.mp (Nat.lt_of_not_ge hGt))
      omega
    · exact (triangularNum_le_iff_le_maxStaircaseParts k n).mp hLe
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    have hPair := capacityConstrainedOnset_const_eq_and_ge_paper226
      (n := n) (m := 3) (r := 22) (by decide) (by decide) (by omega)
    rw [hPair.1]
    have hSpec := concrete_veryGeneral_and_realMultiplication_improvements.1 n hn
    refine ⟨(partitionOnsetHalfDegree_eq_top_iff n 3 22).mpr hSpec.1, ?_⟩
    by_contra hGt
    exact hSpec.2 ((paper226_allDegrees_criterion_iff_freePolynomialDeterminantFree n 3 22).mp
      (lt_of_not_ge hGt))
  · intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    have hPair := capacityConstrainedOnset_const_eq_and_ge_paper226
      (n := n) (m := 4) (r := 22) (by decide) (by decide) (by omega)
    rw [hPair.1]
    have hSpec := concrete_veryGeneral_and_realMultiplication_improvements.2.1 n hn
    refine ⟨(partitionOnsetHalfDegree_eq_top_iff n 4 22).mpr hSpec.1, ?_⟩
    by_contra hGt
    exact hSpec.2 ((paper226_allDegrees_criterion_iff_freePolynomialDeterminantFree n 4 22).mp
      (lt_of_not_ge hGt))
  · intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    have hPair := capacityConstrainedOnset_const_eq_and_ge_paper226
      (n := n) (m := 5) (r := 22) (by decide) (by decide) (by omega)
    rw [hPair.1]
    have hSpec := concrete_veryGeneral_and_realMultiplication_improvements.2.2.1 n hn
    refine ⟨(partitionOnsetHalfDegree_eq_top_iff n 5 22).mpr hSpec.1, ?_⟩
    by_contra hGt
    exact hSpec.2 ((paper226_allDegrees_criterion_iff_freePolynomialDeterminantFree n 5 22).mp
      (lt_of_not_ge hGt))
  · have hPair := capacityConstrainedOnset_const_eq_and_ge_paper226
      (n := 5) (m := 2) (r := 5) (by decide) (by decide) (by decide)
    rw [hPair.1]
    have hSpec := concrete_veryGeneral_and_realMultiplication_improvements.2.2.2.2.2
    refine ⟨(partitionOnsetHalfDegree_eq_top_iff 5 2 5).mpr hSpec.1, ?_, ?_⟩
    · have h9 : paper226MultisetCost 5 2 5 = ((9 : ℕ) : WithTop ℕ) := by
        unfold paper226MultisetCost
        simp [balancedPartitionCost, triangularNum]
      exact h9
    · have h9 : paper226MultisetCost 5 2 5 = ((9 : ℕ) : WithTop ℕ) := by
        unfold paper226MultisetCost
        simp [balancedPartitionCost, triangularNum]
      rw [h9]
      exact WithTop.coe_le_coe.mpr (by decide)
  · refine ⟨?_, ?_⟩
    · rw [capacityConstrainedOnset_eq_top_iff (by intro f; fin_cases f <;> decide)]
      have h145 : maxStaircaseParts 145 = 16 := hChar (by decide) (by decide)
      have h10 : maxStaircaseParts 10 = 4 := hChar (by decide) (by decide)
      have h2 : maxStaircaseParts 2 = 1 := hChar (by decide) (by decide)
      simp [Fin.sum_univ_three, h145, h10, h2]
    · apply le_antisymm
      · have hLe := capacityConstrainedOnset_le_sum_of_feasible (r := 22) ![170, 17] ![17, 5]
          (by decide) (by intro f; fin_cases f <;> decide) (by intro f; fin_cases f <;> decide)
        have hSumEq : (∑ f : Fin 2, triangularNum (![17, 5] f)) = 168 := by decide
        have hCastEq :
            (((∑ f : Fin 2, triangularNum (![17, 5] f) : ℕ)) : WithTop ℕ) =
              ((168 : ℕ) : WithTop ℕ) := congrArg Nat.cast hSumEq
        exact hCastEq ▸ hLe
      · have h170 : maxStaircaseParts 170 = 17 := hChar (by decide) (by decide)
        have h17 : maxStaircaseParts 17 = 5 := hChar (by decide) (by decide)
        dsimp [capacityConstrainedOnset]
        split_ifs with hNe
        · refine WithTop.coe_le_coe.mpr ?_
          obtain ⟨a, hSumGe, hBounds, hEqMin⟩ :=
            mem_feasibleCapacityCosts_iff.mp
              (Finset.min'_mem (feasibleCapacityCosts ![170, 17] 22) hNe)
          rw [← hEqMin]
          have hSum2 : 22 ≤ a 0 + a 1 := by simpa [Fin.sum_univ_two] using hSumGe
          have ha0Le : a 0 ≤ 17 := by
            have h0 := (triangularNum_le_iff_le_maxStaircaseParts (a 0) (![170, 17] 0)).mp (hBounds 0).2
            simpa [h170] using h0
          have ha1Le : a 1 ≤ 5 := by
            have h1 := (triangularNum_le_iff_le_maxStaircaseParts (a 1) (![170, 17] 1)).mp (hBounds 1).2
            simpa [h17] using h1
          have ha0Eq : a 0 = 17 := by omega
          have ha1Eq : a 1 = 5 := by omega
          simp [Fin.sum_univ_two, ha0Eq, ha1Eq, triangularNum]
        · exact le_top

end RealMultiplicationMultiOrthogonalUpgrade

end TruthMines.HodgeConjecture
