/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.WritheNormalizedZGradedKhovanov

/-!
# Pillar XXII-A1 — Disjoint-Union Hypercube Projections, Koszul Edge Signs & Block Saddle Splitting

Establishes the hypercube block projections (`leftCubeVertex`, `rightCubeVertex`), degree weight
additivity (`cubeWeight_eq_left_add_right`), graded Koszul edge-sign factorization
(`koszulEdgeSign_appendVertex_castAdd` and `koszulEdgeSign_appendVertex_natAdd` producing the
`(-1)^p` factor), and left/right block Frobenius saddle factorization (`blockStateMul_saddle_left`,
`blockStateMul_saddle_right`) across `D₁.disjointUnion D₂`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

section DisjointUnionAllDegreeKunneth

/-- Left block projection `Fin n₁ → Bool` of a `(n₁ + n₂)`-crossing cube vertex. -/
def leftCubeVertex {n₁ n₂ : ℕ} (w : CubeVertex (n₁ + n₂)) : CubeVertex n₁ :=
  fun i => w (Fin.castAdd n₂ i)

/-- Right block projection `Fin n₂ → Bool` of a `(n₁ + n₂)`-crossing cube vertex. -/
def rightCubeVertex {n₁ n₂ : ℕ} (w : CubeVertex (n₁ + n₂)) : CubeVertex n₂ :=
  fun j => w (Fin.natAdd n₁ j)

@[simp]
theorem appendVertex_left_right {n₁ n₂ : ℕ} (w : CubeVertex (n₁ + n₂)) :
    appendVertex (leftCubeVertex w) (rightCubeVertex w) = w := by
  funext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  rcases s with i | j <;> simp [leftCubeVertex, rightCubeVertex]

@[simp]
theorem leftCubeVertex_append {n₁ n₂ : ℕ} (v₁ : CubeVertex n₁) (v₂ : CubeVertex n₂) :
    leftCubeVertex (appendVertex v₁ v₂) = v₁ := by
  funext i; simp [leftCubeVertex]

@[simp]
theorem rightCubeVertex_append {n₁ n₂ : ℕ} (v₁ : CubeVertex n₁) (v₂ : CubeVertex n₂) :
    rightCubeVertex (appendVertex v₁ v₂) = v₂ := by
  funext j; simp [rightCubeVertex]

@[simp]
theorem leftCubeVertex_update_castAdd {n₁ n₂ : ℕ}
    (w : CubeVertex (n₁ + n₂)) (i : Fin n₁) (b : Bool) :
    leftCubeVertex (Function.update w (Fin.castAdd n₂ i) b) =
      Function.update (leftCubeVertex w) i b := by
  funext i'
  by_cases h : i' = i
  · subst h; simp [leftCubeVertex]
  · dsimp only [leftCubeVertex]
    rw [Function.update_of_ne (fun e => h ((Fin.castAdd_injective n₁ n₂) e)),
        Function.update_of_ne h]
    rfl

@[simp]
theorem rightCubeVertex_update_castAdd {n₁ n₂ : ℕ}
    (w : CubeVertex (n₁ + n₂)) (i : Fin n₁) (b : Bool) :
    rightCubeVertex (Function.update w (Fin.castAdd n₂ i) b) = rightCubeVertex w := by
  funext j
  dsimp only [rightCubeVertex]
  have hne : Fin.natAdd n₁ j ≠ Fin.castAdd n₂ i := by
    intro e; have hv := congrArg Fin.val e; simp at hv; omega
  rw [Function.update_of_ne hne]

@[simp]
theorem leftCubeVertex_update_natAdd {n₁ n₂ : ℕ}
    (w : CubeVertex (n₁ + n₂)) (j : Fin n₂) (b : Bool) :
    leftCubeVertex (Function.update w (Fin.natAdd n₁ j) b) = leftCubeVertex w := by
  funext i
  dsimp only [leftCubeVertex]
  have hne : Fin.castAdd n₂ i ≠ Fin.natAdd n₁ j := by
    intro e; have hv := congrArg Fin.val e; simp at hv; omega
  rw [Function.update_of_ne hne]

@[simp]
theorem rightCubeVertex_update_natAdd {n₁ n₂ : ℕ}
    (w : CubeVertex (n₁ + n₂)) (j : Fin n₂) (b : Bool) :
    rightCubeVertex (Function.update w (Fin.natAdd n₁ j) b) =
      Function.update (rightCubeVertex w) j b := by
  funext j'
  by_cases h : j' = j
  · subst h; simp [rightCubeVertex]
  · dsimp only [rightCubeVertex]
    rw [Function.update_of_ne (fun e => h ((Fin.natAdd_injective n₂ n₁) e)),
        Function.update_of_ne h]
    rfl

/-- Exact Hamming-weight additivity `cubeWeight w = cubeWeight (leftCubeVertex w) + cubeWeight (rightCubeVertex w)`. -/
theorem cubeWeight_eq_left_add_right {n₁ n₂ : ℕ} (w : CubeVertex (n₁ + n₂)) :
    cubeWeight w = cubeWeight (leftCubeVertex w) + cubeWeight (rightCubeVertex w) := by
  dsimp only [cubeWeight]
  let eL : Fin n₁ ↪ Fin (n₁ + n₂) := ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩
  let eR : Fin n₂ ↪ Fin (n₁ + n₂) := ⟨Fin.natAdd n₁, Fin.natAdd_injective n₂ n₁⟩
  let SL := (Finset.univ.filter (fun i : Fin n₁ => leftCubeVertex w i = true)).map eL
  let SR := (Finset.univ.filter (fun j : Fin n₂ => rightCubeVertex w j = true)).map eR
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro k hkL hkR
    rw [Finset.mem_map] at hkL hkR
    rcases hkL with ⟨i, _, rfl⟩
    rcases hkR with ⟨j, _, heq⟩
    have hv := congrArg Fin.val heq
    dsimp [eL, eR] at hv
    omega
  have hunion : Finset.univ.filter (fun k : Fin (n₁ + n₂) => w k = true) = SL ∪ SR := by
    ext k
    constructor
    · intro hwk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwk
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
      rcases s with i | j
      · simp only [finSumFinEquiv_inl_eq] at hwk
        exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk⟩, rfl⟩)
      · simp only [finSumFinEquiv_inr_eq] at hwk
        exact Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk⟩, rfl⟩)
    · intro hk
      rcases Finset.mem_union.mp hk with hkL | hkR
      · rcases Finset.mem_map.mp hkL with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · rcases Finset.mem_map.mp hkR with ⟨j, hj, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Koszul edge sign on the left block `Fin.castAdd n₂ i` of `appendVertex v₁ v₂`. -/
theorem koszulEdgeSign_appendVertex_castAdd {n₁ n₂ : ℕ} (R : Type*) [CommRing R]
    (v₁ : CubeVertex n₁) (v₂ : CubeVertex n₂) (i : Fin n₁) :
    koszulEdgeSign R (appendVertex v₁ v₂) (Fin.castAdd n₂ i) = koszulEdgeSign R v₁ i := by
  dsimp only [koszulEdgeSign]
  let eL : Fin n₁ ↪ Fin (n₁ + n₂) := ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩
  have hset :
      koszulPrefixSet (appendVertex v₁ v₂) (Fin.castAdd n₂ i) =
        (koszulPrefixSet v₁ i).map eL := by
    ext k
    simp only [koszulPrefixSet, eL, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hlt, hwk⟩
      have hk_lt : k.1 < n₁ := Nat.lt_trans (Fin.lt_def.mp hlt) i.2
      refine ⟨⟨k.1, hk_lt⟩, ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt), ?_⟩, Fin.ext rfl⟩
      have hkeq : Fin.castAdd n₂ ⟨k.1, hk_lt⟩ = k := Fin.ext rfl
      rw [← appendVertex_castAdd v₁ v₂ ⟨k.1, hk_lt⟩, hkeq, hwk]
    · rintro ⟨i', ⟨hlt, hvi⟩, rfl⟩
      exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt), by rw [appendVertex_castAdd, hvi]⟩
  rw [hset, Finset.card_map]

/-- Koszul edge sign on the right block `Fin.natAdd n₁ j` of `appendVertex v₁ v₂`: picks up the
exact graded Koszul sign `(-1) ^ cubeWeight v₁`. -/
theorem koszulEdgeSign_appendVertex_natAdd {n₁ n₂ : ℕ} (R : Type*) [CommRing R]
    (v₁ : CubeVertex n₁) (v₂ : CubeVertex n₂) (j : Fin n₂) :
    koszulEdgeSign R (appendVertex v₁ v₂) (Fin.natAdd n₁ j) =
      (-1 : R) ^ cubeWeight v₁ * koszulEdgeSign R v₂ j := by
  dsimp only [koszulEdgeSign, cubeWeight]
  let eL : Fin n₁ ↪ Fin (n₁ + n₂) := ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩
  let eR : Fin n₂ ↪ Fin (n₁ + n₂) := ⟨Fin.natAdd n₁, Fin.natAdd_injective n₂ n₁⟩
  let SL := (Finset.univ.filter (fun i : Fin n₁ => v₁ i = true)).map eL
  let SR := (koszulPrefixSet v₂ j).map eR
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro k hkL hkR
    rw [Finset.mem_map] at hkL hkR
    rcases hkL with ⟨i, _, rfl⟩
    rcases hkR with ⟨j', _, heq⟩
    have hv := congrArg Fin.val heq
    dsimp [eL, eR] at hv; omega
  have hset : koszulPrefixSet (appendVertex v₁ v₂) (Fin.natAdd n₁ j) = SL ∪ SR := by
    ext k
    simp only [koszulPrefixSet, SL, SR, eL, eR, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hlt, hwk⟩
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
      rcases s with i | j'
      · simp only [finSumFinEquiv_inl_eq, appendVertex_castAdd] at hwk
        exact Or.inl ⟨i, hwk, rfl⟩
      · simp only [finSumFinEquiv_inr_eq, appendVertex_natAdd] at hlt hwk
        have hjlt : j' < j := Fin.lt_def.mpr (by
          have hv := Fin.lt_def.mp hlt; simp at hv; omega)
        exact Or.inr ⟨j', ⟨hjlt, hwk⟩, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j', ⟨hjlt, hj'⟩, rfl⟩)
      · refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
        rw [appendVertex_castAdd, hi]
      · refine ⟨Fin.lt_def.mpr (by have hv := Fin.lt_def.mp hjlt; dsimp; omega), ?_⟩
        rw [appendVertex_natAdd, hj']
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, pow_add]

theorem blockStateMul_saddle_left {R : Type u} [CommRing R] (h t : R)
    {m₁ m₂ : ℕ} (p₁ p₁' : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂))
    (a b : Fin m₁) (hab : a ≠ b) (hp₁ : p₁' = p₁ * Equiv.swap a b)
    (f₁ : MultiCircleState R (CycleRep p₁)) (f₂ : MultiCircleState R (CycleRep p₂)) :
    let P := blockPerm p₁ p₂
    let P' := blockPerm p₁' p₂
    let hAB : Fin.castAdd m₂ a ≠ Fin.castAdd m₂ b :=
      fun e => hab ((Fin.castAdd_injective m₁ m₂) e)
    let hP : P' = P * Equiv.swap (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) := by
      dsimp only [P, P']
      rw [hp₁, ← blockPerm_swap_left (m₂ := m₂) a b, ← blockPerm_mul, mul_one]
    (permSwapValidSaddle P P' (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) hAB hP).toPlanarSaddleEdge.eval
        h t (blockCircleStateMul f₁ f₂) =
      blockCircleStateMul
        ((permSwapValidSaddle p₁ p₁' a b hab hp₁).toPlanarSaddleEdge.eval h t f₁) f₂ := by
  intro P P' hAB hP
  have hrep_inl : ∀ (q : Equiv.Perm (Fin m₁)) (x : Fin m₁),
      cycleRepOf (blockPerm q p₂) (Fin.castAdd m₂ x) =
        cycleRepBlockEquiv q p₂ (Sum.inl (cycleRepOf q x)) := by
    intro q x; apply Subtype.ext; exact cycleMin_blockPerm_castAdd q p₂ x
  have hfwd_inl : ∀ c₁ : CycleRep p₁,
      cycleFwd P P' (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
        cycleRepBlockEquiv p₁' p₂ (Sum.inl (cycleFwd p₁ p₁' c₁)) := by
    intro c₁; apply Subtype.ext; exact cycleMin_blockPerm_castAdd p₁' p₂ c₁.1
  have hfwd_inr : ∀ c₂ : CycleRep p₂,
      cycleFwd P P' (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
        cycleRepBlockEquiv p₁' p₂ (Sum.inr c₂) := by
    intro c₂; apply Subtype.ext
    change cycleMin P' (Fin.natAdd m₁ c₂.1) = Fin.natAdd m₁ c₂.1
    rw [cycleMin_blockPerm_natAdd, c₂.2]
  have hinr_ne_inl : ∀ (q : Equiv.Perm (Fin m₁)) (c₂ : CycleRep p₂) (c₁ : CycleRep q),
      cycleRepBlockEquiv q p₂ (Sum.inr c₂) ≠ cycleRepBlockEquiv q p₂ (Sum.inl c₁) :=
    fun q c₂ c₁ h => by cases (cycleRepBlockEquiv q p₂).injective h
  by_cases hsame : cycleRepOf p₁ a = cycleRepOf p₁ b
  · have hPsame : cycleRepOf P (Fin.castAdd m₂ a) = cycleRepOf P (Fin.castAdd m₂ b) := by
      dsimp only [P]; rw [hrep_inl, hrep_inl, hsame]
    rw [(permSwapEdge_sameSaddle_split P P' (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) hAB hP hPsame
          _ _ _ rfl (Or.inl ⟨rfl, rfl⟩)).eval_eq h t,
        (permSwapEdge_sameSaddle_split p₁ p₁' a b hab hp₁ hsame
          _ _ _ rfl (Or.inl ⟨rfl, rfl⟩)).eval_eq h t]
    funext σ
    dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply, blockCircleStateMul, boolSum]
    have hl_inl : ∀ (b_in : Bool) (c₁ : CycleRep p₁),
        liftSplitState (cycleFwd P P') (cycleRepOf P (Fin.castAdd m₂ a)) σ b_in
            (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
          liftSplitState (cycleFwd p₁ p₁') (cycleRepOf p₁ a)
            (fun c => σ (cycleRepBlockEquiv p₁' p₂ (Sum.inl c))) b_in c₁ := by
      intro b_in c₁; unfold liftSplitState; dsimp only [P]; rw [hrep_inl p₁ a]
      by_cases hc : c₁ = cycleRepOf p₁ a
      · subst hc; simp only [↓reduceIte]
      · have hne : cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁) ≠
            cycleRepBlockEquiv p₁ p₂ (Sum.inl (cycleRepOf p₁ a)) :=
          fun h => hc (Sum.inl.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
        simp only [hc, hne, ↓reduceIte]; exact congrArg σ (hfwd_inl c₁)
    have hl_inr : ∀ (b_in : Bool) (c₂ : CycleRep p₂),
        liftSplitState (cycleFwd P P') (cycleRepOf P (Fin.castAdd m₂ a)) σ b_in
            (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
          σ (cycleRepBlockEquiv p₁' p₂ (Sum.inr c₂)) := by
      intro b_in c₂; unfold liftSplitState; dsimp only [P]; rw [hrep_inl p₁ a]
      simp only [hinr_ne_inl p₁ c₂ (cycleRepOf p₁ a), ↓reduceIte]; exact congrArg σ (hfwd_inr c₂)
    simp_rw [hl_inl, hl_inr]; dsimp only [P']; simp_rw [hrep_inl p₁' a, hrep_inl p₁' b]; ring
  · have hPdiff : cycleRepOf P (Fin.castAdd m₂ a) ≠ cycleRepOf P (Fin.castAdd m₂ b) := by
      dsimp only [P]; rw [hrep_inl, hrep_inl]
      exact fun h => hsame (Sum.inl.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
    rw [(permSwapEdge_sameSaddle_merge P P' (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) hAB hP hPdiff
          _ _ _ (Or.inl ⟨rfl, rfl⟩) rfl).eval_eq h t,
        (permSwapEdge_sameSaddle_merge p₁ p₁' a b hab hp₁ hsame
          _ _ _ (Or.inl ⟨rfl, rfl⟩) rfl).eval_eq h t]
    funext σ
    dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, blockCircleStateMul, boolSum]
    have hl_inl : ∀ (b₁ b₂ : Bool) (c₁ : CycleRep p₁),
        liftMergeState (cycleFwd P P')
            (cycleRepOf P (Fin.castAdd m₂ a)) (cycleRepOf P (Fin.castAdd m₂ b)) σ b₁ b₂
            (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
          liftMergeState (cycleFwd p₁ p₁') (cycleRepOf p₁ a) (cycleRepOf p₁ b)
            (fun c => σ (cycleRepBlockEquiv p₁' p₂ (Sum.inl c))) b₁ b₂ c₁ := by
      intro b₁ b₂ c₁; unfold liftMergeState; dsimp only [P]; rw [hrep_inl p₁ a, hrep_inl p₁ b]
      by_cases hca : c₁ = cycleRepOf p₁ a
      · subst hca; simp only [↓reduceIte]
      · have hnea : cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁) ≠
            cycleRepBlockEquiv p₁ p₂ (Sum.inl (cycleRepOf p₁ a)) :=
          fun h => hca (Sum.inl.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
        by_cases hcb : c₁ = cycleRepOf p₁ b
        · subst hcb; simp only [hca, hnea, ↓reduceIte]
        · have hneb : cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁) ≠
              cycleRepBlockEquiv p₁ p₂ (Sum.inl (cycleRepOf p₁ b)) :=
            fun h => hcb (Sum.inl.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
          simp only [hca, hcb, hnea, hneb, ↓reduceIte]; exact congrArg σ (hfwd_inl c₁)
    have hl_inr : ∀ (b₁ b₂ : Bool) (c₂ : CycleRep p₂),
        liftMergeState (cycleFwd P P')
            (cycleRepOf P (Fin.castAdd m₂ a)) (cycleRepOf P (Fin.castAdd m₂ b)) σ b₁ b₂
            (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
          σ (cycleRepBlockEquiv p₁' p₂ (Sum.inr c₂)) := by
      intro b₁ b₂ c₂; unfold liftMergeState; dsimp only [P]; rw [hrep_inl p₁ a, hrep_inl p₁ b]
      simp only [hinr_ne_inl p₁ c₂ (cycleRepOf p₁ a),
        hinr_ne_inl p₁ c₂ (cycleRepOf p₁ b), ↓reduceIte]; exact congrArg σ (hfwd_inr c₂)
    simp_rw [hl_inl, hl_inr]; dsimp only [P']; simp_rw [hrep_inl p₁' a]; ring

theorem blockStateMul_saddle_right {R : Type u} [CommRing R] (h t : R)
    {m₁ m₂ : ℕ} (p₁ : Equiv.Perm (Fin m₁)) (p₂ p₂' : Equiv.Perm (Fin m₂))
    (c d : Fin m₂) (hcd : c ≠ d) (hp₂ : p₂' = p₂ * Equiv.swap c d)
    (f₁ : MultiCircleState R (CycleRep p₁)) (f₂ : MultiCircleState R (CycleRep p₂)) :
    let P := blockPerm p₁ p₂
    let P' := blockPerm p₁ p₂'
    let hCD : Fin.natAdd m₁ c ≠ Fin.natAdd m₁ d :=
      fun e => hcd ((Fin.natAdd_injective m₂ m₁) e)
    let hP : P' = P * Equiv.swap (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) := by
      dsimp only [P, P']
      rw [hp₂, ← blockPerm_swap_right (m₁ := m₁) c d, ← blockPerm_mul, mul_one]
    (permSwapValidSaddle P P' (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) hCD hP).toPlanarSaddleEdge.eval
        h t (blockCircleStateMul f₁ f₂) =
      blockCircleStateMul f₁
        ((permSwapValidSaddle p₂ p₂' c d hcd hp₂).toPlanarSaddleEdge.eval h t f₂) := by
  intro P P' hCD hP
  have hrep_inr : ∀ (q : Equiv.Perm (Fin m₂)) (y : Fin m₂),
      cycleRepOf (blockPerm p₁ q) (Fin.natAdd m₁ y) =
        cycleRepBlockEquiv p₁ q (Sum.inr (cycleRepOf q y)) := by
    intro q y; apply Subtype.ext; exact cycleMin_blockPerm_natAdd p₁ q y
  have hfwd_inl : ∀ c₁ : CycleRep p₁,
      cycleFwd P P' (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
        cycleRepBlockEquiv p₁ p₂' (Sum.inl c₁) := by
    intro c₁; apply Subtype.ext
    change cycleMin P' (Fin.castAdd m₂ c₁.1) = Fin.castAdd m₂ c₁.1
    rw [cycleMin_blockPerm_castAdd, c₁.2]
  have hfwd_inr : ∀ c₂ : CycleRep p₂,
      cycleFwd P P' (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
        cycleRepBlockEquiv p₁ p₂' (Sum.inr (cycleFwd p₂ p₂' c₂)) := by
    intro c₂; apply Subtype.ext; exact cycleMin_blockPerm_natAdd p₁ p₂' c₂.1
  have hinl_ne_inr : ∀ (q : Equiv.Perm (Fin m₂)) (c₁ : CycleRep p₁) (c₂ : CycleRep q),
      cycleRepBlockEquiv p₁ q (Sum.inl c₁) ≠ cycleRepBlockEquiv p₁ q (Sum.inr c₂) :=
    fun q c₁ c₂ h => by cases (cycleRepBlockEquiv p₁ q).injective h
  by_cases hsame : cycleRepOf p₂ c = cycleRepOf p₂ d
  · have hPsame : cycleRepOf P (Fin.natAdd m₁ c) = cycleRepOf P (Fin.natAdd m₁ d) := by
      dsimp only [P]; rw [hrep_inr, hrep_inr, hsame]
    rw [(permSwapEdge_sameSaddle_split P P' (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) hCD hP hPsame
          _ _ _ rfl (Or.inl ⟨rfl, rfl⟩)).eval_eq h t,
        (permSwapEdge_sameSaddle_split p₂ p₂' c d hcd hp₂ hsame
          _ _ _ rfl (Or.inl ⟨rfl, rfl⟩)).eval_eq h t]
    funext σ
    dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply, blockCircleStateMul, boolSum]
    have hl_inl : ∀ (b_in : Bool) (c₁ : CycleRep p₁),
        liftSplitState (cycleFwd P P') (cycleRepOf P (Fin.natAdd m₁ c)) σ b_in
            (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
          σ (cycleRepBlockEquiv p₁ p₂' (Sum.inl c₁)) := by
      intro b_in c₁; unfold liftSplitState; dsimp only [P]; rw [hrep_inr p₂ c]
      simp only [hinl_ne_inr p₂ c₁ (cycleRepOf p₂ c), ↓reduceIte]; exact congrArg σ (hfwd_inl c₁)
    have hl_inr : ∀ (b_in : Bool) (c₂ : CycleRep p₂),
        liftSplitState (cycleFwd P P') (cycleRepOf P (Fin.natAdd m₁ c)) σ b_in
            (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
          liftSplitState (cycleFwd p₂ p₂') (cycleRepOf p₂ c)
            (fun c' => σ (cycleRepBlockEquiv p₁ p₂' (Sum.inr c'))) b_in c₂ := by
      intro b_in c₂; unfold liftSplitState; dsimp only [P]; rw [hrep_inr p₂ c]
      by_cases hc : c₂ = cycleRepOf p₂ c
      · subst hc; simp only [↓reduceIte]
      · have hne : cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂) ≠
            cycleRepBlockEquiv p₁ p₂ (Sum.inr (cycleRepOf p₂ c)) :=
          fun h => hc (Sum.inr.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
        simp only [hc, hne, ↓reduceIte]; exact congrArg σ (hfwd_inr c₂)
    simp_rw [hl_inl, hl_inr]; dsimp only [P']; simp_rw [hrep_inr p₂' c, hrep_inr p₂' d]; ring
  · have hPdiff : cycleRepOf P (Fin.natAdd m₁ c) ≠ cycleRepOf P (Fin.natAdd m₁ d) := by
      dsimp only [P]; rw [hrep_inr, hrep_inr]
      exact fun h => hsame (Sum.inr.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
    rw [(permSwapEdge_sameSaddle_merge P P' (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) hCD hP hPdiff
          _ _ _ (Or.inl ⟨rfl, rfl⟩) rfl).eval_eq h t,
        (permSwapEdge_sameSaddle_merge p₂ p₂' c d hcd hp₂ hsame
          _ _ _ (Or.inl ⟨rfl, rfl⟩) rfl).eval_eq h t]
    funext σ
    dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, blockCircleStateMul, boolSum]
    have hl_inl : ∀ (b₁ b₂ : Bool) (c₁ : CycleRep p₁),
        liftMergeState (cycleFwd P P')
            (cycleRepOf P (Fin.natAdd m₁ c)) (cycleRepOf P (Fin.natAdd m₁ d)) σ b₁ b₂
            (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
          σ (cycleRepBlockEquiv p₁ p₂' (Sum.inl c₁)) := by
      intro b₁ b₂ c₁; unfold liftMergeState; dsimp only [P]; rw [hrep_inr p₂ c, hrep_inr p₂ d]
      simp only [hinl_ne_inr p₂ c₁ (cycleRepOf p₂ c),
        hinl_ne_inr p₂ c₁ (cycleRepOf p₂ d), ↓reduceIte]; exact congrArg σ (hfwd_inl c₁)
    have hl_inr : ∀ (b₁ b₂ : Bool) (c₂ : CycleRep p₂),
        liftMergeState (cycleFwd P P')
            (cycleRepOf P (Fin.natAdd m₁ c)) (cycleRepOf P (Fin.natAdd m₁ d)) σ b₁ b₂
            (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
          liftMergeState (cycleFwd p₂ p₂') (cycleRepOf p₂ c) (cycleRepOf p₂ d)
            (fun c' => σ (cycleRepBlockEquiv p₁ p₂' (Sum.inr c'))) b₁ b₂ c₂ := by
      intro b₁ b₂ c₂; unfold liftMergeState; dsimp only [P]; rw [hrep_inr p₂ c, hrep_inr p₂ d]
      by_cases hcc : c₂ = cycleRepOf p₂ c
      · subst hcc; simp only [↓reduceIte]
      · have hnec : cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂) ≠
            cycleRepBlockEquiv p₁ p₂ (Sum.inr (cycleRepOf p₂ c)) :=
          fun h => hcc (Sum.inr.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
        by_cases hcd' : c₂ = cycleRepOf p₂ d
        · subst hcd'; simp only [hcc, hnec, ↓reduceIte]
        · have hned : cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂) ≠
              cycleRepBlockEquiv p₁ p₂ (Sum.inr (cycleRepOf p₂ d)) :=
            fun h => hcd' (Sum.inr.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
          simp only [hcc, hcd', hnec, hned, ↓reduceIte]; exact congrArg σ (hfwd_inr c₂)
    simp_rw [hl_inl, hl_inr]; dsimp only [P']; simp_rw [hrep_inr p₂' c]; ring

end DisjointUnionAllDegreeKunneth

end TruthMines.SmoothPoincare4D
