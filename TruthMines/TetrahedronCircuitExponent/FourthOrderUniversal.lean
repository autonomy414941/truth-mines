import TruthMines.TetrahedronCircuitExponent.TetrahedronCrossing

/-!
# Universal Worst-Format Fourth-Order Division-Free Arithmetic Circuit Exponent

Over **every** field `K`, for **every** 4-element leg set `S` (`Fintype.card S = 4`), finite leg
alphabets `A : S → Type*` of cardinalities `Fintype.card (A i) ≤ n` (`n ≥ 1`), and **every**
fourth-order tensor `T : (∀ i : S, A i) → K`, this module proves that the asymptotic division-free
arithmetic circuit size `asymptoticCircuitSize T` satisfies
`asymptoticCircuitSize T ≤ n ^ (3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2))`,
and hence for every base `n ≥ 2` its base-`n` asymptotic circuit exponent satisfies
`Real.logb n (asymptoticCircuitSize T) ≤ 3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2) ≈ 1.9779592423`.

This improves Huanyi Zhou's December 7, 2026 upper bound `γ₄(K) ≤ 2 - 23 / 240000 ≈ 1.99990417`
(`arXiv:2611.38525v3`, Abstract, §1.6, eq. (39), & Table 5), enlarging the saving below
Khoruzhii's fourth-order asymptotic tensor rank barrier `σ₄(K) = 2` from
`23 / 240000 ≈ 0.00009583` to `≈ 0.02204076` (nearly `230×`, `≈ 229.99×`).
-/

set_option autoImplicit false

namespace TruthMines.TetrahedronCircuitExponent

open scoped BigOperators Classical
open Filter Topology

/-! ## Closed-form universal fourth-order circuit exponent bound -/

/-- Exact closed-form upper bound
`3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2) ≈ 1.9779592423`
on the universal worst-format fourth-order division-free arithmetic circuit exponent `γ₄(K)`. -/
noncomputable def fourthOrderExponentBound : ℝ :=
  3 / 4 - Real.sqrt 2 / 2 + 3 / 4 * Real.sqrt (1 + 4 * Real.sqrt 2)

lemma fourthOrderExponentBound_eq_half :
    fourthOrderExponentBound = tetrahedronExponentBound / 2 := by
  unfold fourthOrderExponentBound tetrahedronExponentBound
  ring

lemma fourthOrderExponentBound_gt_seven_fourths :
    (7 / 4 : ℝ) < fourthOrderExponentBound := by
  unfold fourthOrderExponentBound
  have hsq2_hi : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq2_lo : (5 / 4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hS_lo : (7 / 3 : ℝ) < Real.sqrt (1 + 4 * Real.sqrt 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

lemma fourthOrderExponentBound_pos : 0 < fourthOrderExponentBound :=
  lt_trans (by norm_num) fourthOrderExponentBound_gt_seven_fourths

/-! ## Step 1: Zero-padding arbitrary leg alphabets `A s ↪ Fin n` and reindexing `S ≃ Fin 4` -/

/-- Zero-pad each leg alphabet `A s` along an injection `emb s : A s ↪ Fin n` into a uniform fiber
`(S → Fin n) → K`. -/
noncomputable def padAlphabets {K S : Type*} [Zero K] {A : S → Type*} {n : ℕ}
    (emb : ∀ s : S, A s ↪ Fin n) (T : (∀ s : S, A s) → K) : (S → Fin n) → K :=
  fun b =>
    if h : ∀ s : S, ∃ a : A s, emb s a = b s then
      T (fun s => Classical.choose (h s))
    else 0

@[simp]
lemma padAlphabets_emb {K S : Type*} [Zero K] {A : S → Type*} {n : ℕ}
    (emb : ∀ s : S, A s ↪ Fin n) (T : (∀ s : S, A s) → K) (a : ∀ s : S, A s) :
    padAlphabets emb T (fun s => emb s (a s)) = T a := by
  unfold padAlphabets
  have hex : ∀ s : S, ∃ x : A s, emb s x = emb s (a s) := fun s => ⟨a s, rfl⟩
  split
  · rename_i h
    congr 1
    funext s
    exact (emb s).injective (Classical.choose_spec (h s))
  · rename_i h
    exact (h hex).elim

/-- Zero-gate leaf specialization shows `circuitSize (kroneckerPower T N) ≤
circuitSize (kroneckerPower (padAlphabets emb T) N)` for every `N` (even if some `A s` is empty). -/
lemma circuitSize_kroneckerPower_le_padAlphabets {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ s, Fintype (A s)] {n : ℕ}
    (emb : ∀ s : S, A s ↪ Fin n) (T : (∀ s : S, A s) → K) (N : ℕ) :
    circuitSize (kroneckerPower T N) ≤
      circuitSize (kroneckerPower (padAlphabets emb T) N) := by
  let σ : (Σ _ : S, (Fin N → Fin n)) → (Σ s : S, (Fin N → A s)) ⊕ K :=
    fun ⟨s, w⟩ =>
      if h : ∀ l : Fin N, ∃ a : A s, emb s a = w l then
        .inl ⟨s, fun l => Classical.choose (h l)⟩
      else
        .inr 0
  suffices hpoly :
      MvPolynomial.bind₁ (fun u => Sum.elim MvPolynomial.X MvPolynomial.C (σ u))
        (coeffPoly (kroneckerPower (padAlphabets emb T) N)) =
      coeffPoly (kroneckerPower T N) by
    unfold circuitSize
    rw [← hpoly]
    exact polyCircuitSize_bind₁_leaves σ _
  unfold coeffPoly
  simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, map_prod, MvPolynomial.bind₁_X_right]
  let embTuple : (∀ s : S, Fin N → A s) → (S → Fin N → Fin n) :=
    fun a s l => emb s (a s l)
  have hemb_inj : Function.Injective embTuple := by
    intro a₁ a₂ h
    funext s l
    exact (emb s).injective (congrFun (congrFun h s) l)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embTuple))]
  · rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hkron : kroneckerPower (padAlphabets emb T) N (embTuple a) = kroneckerPower T N a := by
      unfold kroneckerPower
      refine Finset.prod_congr rfl fun l _ => ?_
      exact padAlphabets_emb emb T (fun s => a s l)
    rw [hkron]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    have hs : ∀ l : Fin N, ∃ x : A s, emb s x = embTuple a s l := fun l => ⟨a s l, rfl⟩
    dsimp only [σ]
    split
    · rename_i h
      dsimp only [Sum.elim_inl]
      congr 1
      apply congrArg (Sigma.mk s)
      funext l
      exact (emb s).injective (Classical.choose_spec (h l))
    · rename_i h
      exact (h hs).elim
  · intro b _ hb
    have hnot : ¬ ∀ (s : S) (l : Fin N), ∃ a : A s, emb s a = b s l := by
      intro hall
      apply hb
      refine Finset.mem_image.mpr ⟨fun s l => Classical.choose (hall s l), Finset.mem_univ _, ?_⟩
      funext s l
      exact Classical.choose_spec (hall s l)
    push Not at hnot
    obtain ⟨s₀, l₀, hnone⟩ := hnot
    have hσ0 : Sum.elim MvPolynomial.X MvPolynomial.C (σ ⟨s₀, b s₀⟩) = 0 := by
      dsimp only [σ]
      split
      · rename_i h
        obtain ⟨a, ha⟩ := h l₀
        exact (hnone a ha).elim
      · simp
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hσ0, mul_zero]

/-- Reindex a uniform-fiber tensor `(S → α) → K` along `eS : Fin 4 ≃ S` without changing
`circuitSize` of any Kronecker power. -/
lemma circuitSize_kroneckerPower_reindexLegs {K S α : Type*} [CommRing K] [Fintype S] [Fintype α]
    (eS : Fin 4 ≃ S) (T₁ : (S → α) → K) (N : ℕ) :
    circuitSize (kroneckerPower T₁ N) =
      circuitSize (kroneckerPower (fun b : Fin 4 → α => T₁ (fun s => b (eS.symm s))) N) := by
  let T₀ : (Fin 4 → α) → K := fun b => T₁ (fun s => b (eS.symm s))
  let eVar : (Σ _ : S, (Fin N → α)) ≃ (Σ _ : Fin 4, (Fin N → α)) :=
    { toFun := fun ⟨s, w⟩ => ⟨eS.symm s, w⟩
      invFun := fun ⟨i, w⟩ => ⟨eS i, w⟩
      left_inv := fun ⟨s, w⟩ => by simp
      right_inv := fun ⟨i, w⟩ => by simp }
  let eTup : (S → Fin N → α) ≃ (Fin 4 → Fin N → α) :=
    { toFun := fun a i => a (eS i)
      invFun := fun b s => b (eS.symm s)
      left_inv := fun a => by funext s l; simp
      right_inv := fun b => by funext i l; simp }
  unfold circuitSize
  rw [← polyCircuitSize_renameEquiv eVar]
  congr 1
  unfold coeffPoly
  simp only [map_sum, map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X]
  rw [congrArg (@Finset.univ (Fin 4 → Fin N → α)) (Subsingleton.elim _ _)]
  apply Fintype.sum_equiv eTup
  intro a
  have hkron : kroneckerPower T₁ N a = kroneckerPower T₀ N (eTup a) := by
    unfold kroneckerPower
    refine Finset.prod_congr rfl fun l _ => ?_
    dsimp [T₀, eTup]
    congr 1
    funext s
    simp
  rw [hkron]
  congr 1
  exact Fintype.prod_equiv eS.symm _ _ fun s => by dsimp [eVar, eTup]; simp

/-- Every fourth-order tensor `T : (∀ s : S, A s) → K` with `Fintype.card S = 4` and
`∀ s, Fintype.card (A s) ≤ n` embeds into a uniform tensor `T₀ : (Fin 4 → Fin n) → K` with
`asymptoticCircuitSize T ≤ asymptoticCircuitSize T₀`. -/
lemma exists_uniform_fourthOrder_bound {K S : Type*} [CommRing K] [Fintype S]
    (hS : Fintype.card S = 4) {A : S → Type*} [∀ s, Fintype (A s)] {n : ℕ}
    (hA : ∀ s : S, Fintype.card (A s) ≤ n) (T : (∀ s : S, A s) → K) :
    ∃ T₀ : (Fin 4 → Fin n) → K, asymptoticCircuitSize T ≤ asymptoticCircuitSize T₀ := by
  let emb : ∀ s : S, A s ↪ Fin n := fun s =>
    (Fintype.equivFin (A s)).toEmbedding.trans (Fin.castLEEmb (hA s))
  let eS : Fin 4 ≃ S := (Fintype.equivFinOfCardEq hS).symm
  let T₁ : (S → Fin n) → K := padAlphabets emb T
  let T₀ : (Fin 4 → Fin n) → K := fun b => T₁ (fun s => b (eS.symm s))
  refine ⟨T₀, ?_⟩
  refine Filter.limsup_le_limsup ?_ (isCoboundedUnder_circuitRoot T) (isBoundedUnder_circuitRoot T₀)
  filter_upwards [Filter.eventually_gt_atTop 0] with N _
  unfold circuitRoot
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
  have h1 := circuitSize_kroneckerPower_le_padAlphabets emb T N
  have h2 := circuitSize_kroneckerPower_reindexLegs eS T₁ N
  exact Nat.cast_le.mpr (h1.trans_eq h2)

/-! ## Step 2: 4-star complete-graph substitution `U^{⊗ 4}` into `tetrahedronTensor K (Q * Q)` -/

/-- First directed color `B i j` extracted by vertex `i` from an undirected edge color
`col : Fin (Q * Q)` on `{i, j}`. -/
def rowSlot {Q : ℕ} (i j : Fin 4) (col : Fin (Q * Q)) : Fin Q :=
  if i < j then (finProdFinEquiv.symm col).1 else (finProdFinEquiv.symm col).2

/-- Opposite directed color `B j i` extracted by vertex `i` from an undirected edge color
`col : Fin (Q * Q)` on `{i, j}`. -/
def colSlot {Q : ℕ} (i j : Fin 4) (col : Fin (Q * Q)) : Fin Q :=
  if i < j then (finProdFinEquiv.symm col).2 else (finProdFinEquiv.symm col).1

/-- Symmetric undirected edge coloring on `K₄` packing off-diagonal pairs `(B i j, B j i)`. -/
def edgeOfMat {Q : ℕ} (B : Fin 4 → Fin 4 → Fin Q) (i : Fin 4) : TetLeg (Q * Q) i :=
  fun ⟨j, _⟩ => if i < j then finProdFinEquiv (B i j, B j i) else finProdFinEquiv (B j i, B i j)

lemma edgeOfMat_consistent {Q : ℕ} (B : Fin 4 → Fin 4 → Fin Q) :
    ∀ (i j : Fin 4) (h : j ≠ i), edgeOfMat B i ⟨j, h⟩ = edgeOfMat B j ⟨i, h.symm⟩ := by
  intro i j h
  unfold edgeOfMat
  by_cases hij : i < j
  · have hji : ¬ (j < i) := Nat.not_lt.mpr hij.le
    simp [hij, hji]
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) h
    simp [hij, hji]

@[simp]
lemma rowSlot_edgeOfMat {Q : ℕ} (B : Fin 4 → Fin 4 → Fin Q) (i j : Fin 4) (h : j ≠ i) :
    rowSlot i j (edgeOfMat B i ⟨j, h⟩) = B i j := by
  unfold rowSlot edgeOfMat
  by_cases hij : i < j <;> simp [hij]

@[simp]
lemma colSlot_edgeOfMat {Q : ℕ} (B : Fin 4 → Fin 4 → Fin Q) (i j : Fin 4) (h : j ≠ i) :
    colSlot i j (edgeOfMat B i ⟨j, h⟩) = B j i := by
  unfold colSlot edgeOfMat
  by_cases hij : i < j <;> simp [hij]

lemma rowSlot_swap {Q : ℕ} {i j : Fin 4} (h : j ≠ i) (col : Fin (Q * Q)) :
    rowSlot j i col = colSlot i j col := by
  unfold rowSlot colSlot
  by_cases hij : i < j
  · have hji : ¬ (j < i) := not_lt.mpr hij.le
    simp [hij, hji]
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) h
    simp [hij, hji]

/-- Reconstruct a `4 × 4` matrix of `Fin Q` indices from a `K₄` leg assignment and 4 diagonal
entries. -/
def matOfEdgeDiag {Q : ℕ} (a : ∀ i : Fin 4, TetLeg (Q * Q) i) (diag : Fin 4 → Fin Q) :
    Fin 4 → Fin 4 → Fin Q :=
  fun i c => if h : c = i then diag i else rowSlot i c (a i ⟨c, h⟩)

lemma matOfEdgeDiag_edgeOfMat {Q : ℕ} (B : Fin 4 → Fin 4 → Fin Q) :
    matOfEdgeDiag (edgeOfMat B) (fun i => B i i) = B := by
  funext i c
  unfold matOfEdgeDiag
  by_cases h : c = i
  · subst h; simp
  · simp [h]

lemma edgeOfMat_matOfEdgeDiag {Q : ℕ} {a : ∀ i : Fin 4, TetLeg (Q * Q) i}
    (ha : ∀ (i j : Fin 4) (h : j ≠ i), a i ⟨j, h⟩ = a j ⟨i, h.symm⟩) (diag : Fin 4 → Fin Q) :
    edgeOfMat (matOfEdgeDiag a diag) = a := by
  funext i ⟨j, h⟩
  unfold edgeOfMat matOfEdgeDiag
  dsimp only
  have hji : i ≠ j := h.symm
  have h1 : (if h' : j = i then diag i else rowSlot i j (a i ⟨j, h'⟩)) =
      rowSlot i j (a i ⟨j, h⟩) := by simp [h]
  have h2 : (if h' : i = j then diag j else rowSlot j i (a j ⟨i, h'⟩)) =
      colSlot i j (a i ⟨j, h⟩) := by
    simp only [hji, ↓reduceDIte]
    rw [ha j i hji, rowSlot_swap h]
  rw [h1, h2]
  unfold rowSlot colSlot
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  · simp only [hij, ↓reduceIte, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

/-- Local linear form substituted for variable `⟨i, e⟩` of `coeffPoly (tetrahedronTensor K (Q * Q))`
to produce `coeffPoly (kroneckerPower U 4)`. -/
noncomputable def tetFourStarSub {K : Type} [CommRing K] {Q : ℕ}
    (U : (Fin 4 → Fin Q) → K) :
    (Σ i : Fin 4, TetLeg (Q * Q) i) → MvPolynomial (Σ _ : Fin 4, (Fin 4 → Fin Q)) K :=
  fun ⟨i, e⟩ =>
    ∑ d : Fin Q,
      MvPolynomial.C (U (fun j => if h : j = i then d else colSlot i j (e ⟨j, h⟩))) *
        MvPolynomial.X ⟨i, fun c => if h : c = i then d else rowSlot i c (e ⟨c, h⟩)⟩

/-- **Complete-Graph 4-Star Substitution Identity**:
Substituting `tetFourStarSub U` into `coeffPoly (tetrahedronTensor K (Q * Q))` evaluates
identically to `coeffPoly (kroneckerPower U 4)`. -/
theorem coeffPoly_kroneckerPower_four_eq_bind₁_tetrahedron {K : Type} [CommRing K] {Q : ℕ}
    (U : (Fin 4 → Fin Q) → K) :
    MvPolynomial.bind₁ (tetFourStarSub U) (coeffPoly (tetrahedronTensor K (Q * Q))) =
      coeffPoly (kroneckerPower U 4) := by
  unfold coeffPoly
  simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, map_prod, MvPolynomial.bind₁_X_right]
  let Consist : Finset (∀ i : Fin 4, TetLeg (Q * Q) i) :=
    Finset.univ.filter fun a => ∀ (i j : Fin 4) (h : j ≠ i), a i ⟨j, h⟩ = a j ⟨i, h.symm⟩
  have hfilter :
      ∑ a : (∀ i : Fin 4, TetLeg (Q * Q) i),
          MvPolynomial.C (tetrahedronTensor K (Q * Q) a) * ∏ i : Fin 4, tetFourStarSub U ⟨i, a i⟩ =
        ∑ a ∈ Consist, ∏ i : Fin 4, tetFourStarSub U ⟨i, a i⟩ := by
    rw [← Finset.sum_subset (Finset.subset_univ Consist)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hc : ∀ (i j : Fin 4) (h : j ≠ i), a i ⟨j, h⟩ = a j ⟨i, h.symm⟩ :=
        (Finset.mem_filter.mp ha).2
      have htet : tetrahedronTensor K (Q * Q) a = 1 := by
        unfold tetrahedronTensor
        exact ite_eq_left_iff.mpr fun h => (h hc).elim
      rw [htet, map_one, one_mul]
    · intro a _ ha
      have hnc : ¬ ∀ (i j : Fin 4) (h : j ≠ i), a i ⟨j, h⟩ = a j ⟨i, h.symm⟩ := by
        intro hc
        exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      have htet : tetrahedronTensor K (Q * Q) a = 0 := by
        unfold tetrahedronTensor
        exact ite_eq_right_iff.mpr fun hc => (hnc hc).elim
      rw [htet, map_zero, zero_mul]
  rw [congrArg (@Finset.univ (∀ i : Fin 4, TetLeg (Q * Q) i)) (Subsingleton.elim _ _), hfilter]
  have hexpand :
      ∑ a ∈ Consist, ∏ i : Fin 4, tetFourStarSub U ⟨i, a i⟩ =
        ∑ p ∈ Consist.sigma (fun _ => (Finset.univ : Finset (Fin 4 → Fin Q))),
          ∏ i : Fin 4,
            (MvPolynomial.C (U (fun j => if h : j = i then p.2 i else colSlot i j (p.1 i ⟨j, h⟩))) *
              MvPolynomial.X ⟨i, fun c => if h : c = i then p.2 i else rowSlot i c (p.1 i ⟨c, h⟩)⟩) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [tetFourStarSub]
    rw [Fintype.prod_sum]
  rw [hexpand, congrArg (@Finset.univ (Fin 4 → Fin 4 → Fin Q)) (Subsingleton.elim _ _)]
  symm
  refine Finset.sum_bij (fun (B : Fin 4 → Fin 4 → Fin Q) _ => ⟨edgeOfMat B, fun i => B i i⟩)
    (fun B _ => Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, edgeOfMat_consistent B⟩, Finset.mem_univ _⟩)
    (fun B₁ _ B₂ _ h => by
      have h1 : edgeOfMat B₁ = edgeOfMat B₂ := congrArg Sigma.fst h
      have h2 : (fun i => B₁ i i) = (fun i => B₂ i i) := eq_of_heq (Sigma.ext_iff.mp h).2
      rw [← matOfEdgeDiag_edgeOfMat B₁, ← matOfEdgeDiag_edgeOfMat B₂, h1, h2])
    (fun p hp => by
      have ha : ∀ (i j : Fin 4) (h : j ≠ i), p.1 i ⟨j, h⟩ = p.1 j ⟨i, h.symm⟩ :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
      refine ⟨matOfEdgeDiag p.1 p.2, Finset.mem_univ _, ?_⟩
      apply Sigma.ext (edgeOfMat_matOfEdgeDiag ha p.2)
      rw [heq_eq_eq]
      funext i
      simp [matOfEdgeDiag])
    (fun B _ => ?_)
  rw [Finset.prod_mul_distrib, ← map_prod]
  congr 2
  · unfold kroneckerPower
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  · funext i
    congr 1
    apply congrArg (Sigma.mk i)
    funext c
    by_cases h : c = i
    · subst h; simp
    · simp [h]

/-! ## Step 3: Yates layer-by-layer Kronecker circuit for `T₀^{⊗ (4 * M)}` -/

/-- Equivalence `(α × (Fin M → α)) ≃ (Fin (M + 1) → α)` splitting off index `0` via `Fin.cons`. -/
def consFunEquiv (α : Type*) (M : ℕ) : (α × (Fin M → α)) ≃ (Fin (M + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun l => f l.succ)
  left_inv := fun ⟨_, _⟩ => by ext <;> rfl
  right_inv f := funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- Inductive Yates `MultiCircuit` computing all `|Ω|^M` Kronecker inner-product linear forms
`u ↦ ∑ d : Fin M → Fin n, C (∏ l : Fin M, W (u l) (d l)) * X d` simultaneously. -/
noncomputable def kroneckerVecCircuit {K Ω : Type*} [CommRing K] [Fintype Ω] {n : ℕ}
    (W : Ω → Fin n → K) : (M : ℕ) → MultiCircuit K (Fin M → Fin n) (Fin M → Ω)
  | 0 => MultiCircuit.ofLeaves (fun _ => .inl (fun x => Fin.elim0 x))
  | M + 1 =>
      let prev := kroneckerVecCircuit W M
      let stage1 : MultiCircuit K (Fin (M + 1) → Fin n) (Fin n × (Fin M → Ω)) :=
        MultiCircuit.piConst fun d₀ : Fin n =>
          (MultiCircuit.ofLeaves (fun d' : Fin M → Fin n =>
            (Sum.inl (Fin.cons d₀ d') : (Fin (M + 1) → Fin n) ⊕ K))).splice prev
      let stage2 : MultiCircuit K (Fin n × (Fin M → Ω)) (Fin (M + 1) → Ω) :=
        (MultiCircuit.piConst fun u : Fin (M + 1) → Ω =>
          (linearVarsCircuit n (fun d₀ => W (u 0) d₀)
            (fun d₀ => (d₀, fun l => u l.succ))).toMulti).reindexOut (fun u => (u, ()))
      stage1.splice stage2

lemma size_kroneckerVecCircuit_le {K Ω : Type*} [CommRing K] [Fintype Ω] {n : ℕ}
    (hnΩ : n ≤ Fintype.card Ω) (W : Ω → Fin n → K) :
    ∀ M : ℕ, (kroneckerVecCircuit W M).size ≤ 2 * M * (Fintype.card Ω) ^ M * n
  | 0 => by simp [kroneckerVecCircuit]
  | M + 1 => by
      dsimp only [kroneckerVecCircuit]
      rw [MultiCircuit.size_splice, MultiCircuit.size_piConst, MultiCircuit.size_reindexOut,
        MultiCircuit.size_piConst]
      simp only [MultiCircuit.size_splice, MultiCircuit.size_ofLeaves, zero_add,
        ArithmeticCircuit.size_toMulti, size_linearVarsCircuit, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_pi, Finset.prod_const, smul_eq_mul]
      have ih := size_kroneckerVecCircuit_le hnΩ W M
      have h1 : n * (kroneckerVecCircuit W M).size ≤ n * (2 * M * (Fintype.card Ω) ^ M * n) :=
        Nat.mul_le_mul_left n ih
      have h2 : n * (2 * M * (Fintype.card Ω) ^ M * n) ≤
          2 * M * (Fintype.card Ω) ^ (M + 1) * n := by
        calc
          n * (2 * M * (Fintype.card Ω) ^ M * n)
              = 2 * M * (Fintype.card Ω) ^ M * n * n := by ring
          _ ≤ 2 * M * (Fintype.card Ω) ^ M * n * Fintype.card Ω :=
                Nat.mul_le_mul_left _ hnΩ
          _ = 2 * M * (Fintype.card Ω) ^ (M + 1) * n := by rw [pow_succ]; ring
      calc
        n * (kroneckerVecCircuit W M).size + (Fintype.card Ω) ^ (M + 1) * (2 * n)
            ≤ 2 * M * (Fintype.card Ω) ^ (M + 1) * n + 2 * (Fintype.card Ω) ^ (M + 1) * n := by
              have hEq : (Fintype.card Ω) ^ (M + 1) * (2 * n) =
                  2 * (Fintype.card Ω) ^ (M + 1) * n := by ring
              rw [hEq]
              exact Nat.add_le_add_right (h1.trans h2) _
        _ = 2 * (M + 1) * (Fintype.card Ω) ^ (M + 1) * n := by ring

lemma eval_kroneckerVecCircuit {K Ω : Type*} [CommRing K] [Fintype Ω] {n : ℕ}
    (W : Ω → Fin n → K) :
    ∀ (M : ℕ) (u : Fin M → Ω),
      (kroneckerVecCircuit W M).eval u =
        ∑ d : (Fin M → Fin n), MvPolynomial.C (∏ l : Fin M, W (u l) (d l)) * MvPolynomial.X d
  | 0, u => by
      dsimp only [kroneckerVecCircuit]
      rw [MultiCircuit.eval_ofLeaves, Sum.elim_inl]
      have huniq : (Finset.univ : Finset (Fin 0 → Fin n)) = {fun x => Fin.elim0 x} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext x
        exact Fin.elim0 x
      rw [huniq, Finset.sum_singleton]
      simp
  | M + 1, u => by
      dsimp only [kroneckerVecCircuit]
      rw [MultiCircuit.eval_splice, MultiCircuit.eval_reindexOut, MultiCircuit.eval_piConst,
        ArithmeticCircuit.eval_toMulti, eval_linearVarsCircuit]
      simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      have hstep :
          ∀ d₀ : Fin n,
            (MultiCircuit.piConst fun d₀ : Fin n =>
              (MultiCircuit.ofLeaves fun d' : Fin M → Fin n =>
                (Sum.inl (Fin.cons d₀ d') : (Fin (M + 1) → Fin n) ⊕ K)).splice
                (kroneckerVecCircuit W M)).eval (d₀, fun l => u l.succ) =
            ∑ d' : (Fin M → Fin n),
              MvPolynomial.C (∏ l : Fin M, W (u l.succ) (d' l)) *
                MvPolynomial.X (Fin.cons d₀ d') := by
        intro d₀
        rw [MultiCircuit.eval_piConst, MultiCircuit.eval_splice,
          eval_kroneckerVecCircuit W M (fun l => u l.succ)]
        simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
          MultiCircuit.eval_ofLeaves, Sum.elim_inl]
      simp_rw [hstep, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (consFunEquiv (Fin n) M)
      intro ⟨d₀, d'⟩
      rw [Fin.prod_univ_succ]
      dsimp only [consFunEquiv, Equiv.coe_fn_mk]
      simp only [Fin.cons_zero, Fin.cons_succ, map_mul, mul_assoc]

/-- Regroup `kroneckerPower T₀ (4 * M)` as the 4-fold Kronecker power of the `M`-fold block tensor
compressed onto `Fin (n ^ M)`. -/
lemma circuitSize_kroneckerPower_four_mul_eq {K : Type} [CommRing K] {n : ℕ}
    (T₀ : (Fin 4 → Fin n) → K) (M : ℕ)
    (φ : (Fin M → Fin n) ≃ Fin (n ^ M)) :
    circuitSize (kroneckerPower T₀ (4 * M)) =
      circuitSize (kroneckerPower (fun q : Fin 4 → Fin (n ^ M) =>
        ∏ l : Fin M, T₀ (fun i => φ.symm (q i) l)) 4) := by
  let U : (Fin 4 → Fin (n ^ M)) → K :=
    fun q => ∏ l : Fin M, T₀ (fun i => φ.symm (q i) l)
  let eLeg : (Fin (4 * M) → Fin n) ≃ (Fin 4 → Fin (n ^ M)) :=
    { toFun := fun w c => φ (fun l => w (finProdFinEquiv (c, l)))
      invFun := fun g idx =>
        φ.symm (g (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
      left_inv := fun w => by
        funext idx
        dsimp only
        rw [φ.symm_apply_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
      right_inv := fun g => by
        funext c
        apply φ.symm.injective
        funext l
        dsimp only
        rw [φ.symm_apply_apply, finProdFinEquiv.symm_apply_apply] }
  let eVar : (Σ _ : Fin 4, (Fin (4 * M) → Fin n)) ≃ (Σ _ : Fin 4, (Fin 4 → Fin (n ^ M))) :=
    Equiv.sigmaCongrRight fun _ => eLeg
  let eTup : (Fin 4 → Fin (4 * M) → Fin n) ≃ (Fin 4 → Fin 4 → Fin (n ^ M)) :=
    Equiv.piCongrRight fun _ => eLeg
  unfold circuitSize
  rw [← polyCircuitSize_renameEquiv eVar]
  congr 1
  unfold coeffPoly
  simp only [map_sum, map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X]
  rw [congrArg (@Finset.univ (Fin 4 → Fin (4 * M) → Fin n)) (Subsingleton.elim _ _),
    congrArg (@Finset.univ (Fin 4 → Fin 4 → Fin (n ^ M))) (Subsingleton.elim _ _)]
  apply Fintype.sum_equiv eTup
  intro a
  have hkron : kroneckerPower T₀ (4 * M) a = kroneckerPower U 4 (eTup a) := by
    unfold kroneckerPower U
    rw [← Fintype.prod_equiv finProdFinEquiv
      (fun p : Fin 4 × Fin M => T₀ (fun i => a i (finProdFinEquiv p)))
      (fun idx : Fin (4 * M) => T₀ (fun i => a i idx)) (fun _ => rfl),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun l _ => ?_
    congr 1
    funext i
    simp [eTup, eLeg]
  rw [hkron]
  rfl

/-- Simultaneous circuit for `tetFourStarSub U` + optimal circuit for
`tetrahedronTensor K ((n ^ 2) ^ M)` bounds `circuitSize (kroneckerPower T₀ (4 * M))`. -/
theorem circuitSize_kroneckerPower_four_mul_le {K : Type} [CommRing K] {n : ℕ} (hn : 1 ≤ n)
    (T₀ : (Fin 4 → Fin n) → K) (M : ℕ) :
    circuitSize (kroneckerPower T₀ (4 * M)) ≤
      8 * M * n ^ (6 * M + 1) + circuitSize (tetrahedronTensor K ((n ^ 2) ^ M)) := by
  let Q : ℕ := n ^ M
  let φ : (Fin M → Fin n) ≃ Fin Q :=
    Fintype.equivFinOfCardEq (by simp [Q, Fintype.card_pi])
  let U : (Fin 4 → Fin Q) → K :=
    fun q => ∏ l : Fin M, T₀ (fun i => φ.symm (q i) l)
  rw [circuitSize_kroneckerPower_four_mul_eq T₀ M φ]
  let Ω (i : Fin 4) : Type := {j : Fin 4 // j ≠ i} → Fin n
  have hcard_sub : ∀ i : Fin 4, Fintype.card {j : Fin 4 // j ≠ i} = 3 := by
    intro i
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_Ω : ∀ i : Fin 4, Fintype.card (Ω i) = n ^ 3 := by
    intro i
    dsimp [Ω]
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, hcard_sub i, Fintype.card_fin]
  have hnΩ : ∀ i : Fin 4, n ≤ Fintype.card (Ω i) := by
    intro i
    rw [hcard_Ω i]
    calc
      n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by omega)
  let W (i : Fin 4) (u₀ : Ω i) (d₀ : Fin n) : K :=
    T₀ (fun j => if h : j = i then d₀ else u₀ ⟨j, h⟩)
  let perVertex (i : Fin 4) :
      MultiCircuit K (Σ _ : Fin 4, (Fin 4 → Fin Q)) (TetLeg (Q * Q) i) :=
    (MultiCircuit.piConst fun r : ({c : Fin 4 // c ≠ i} → Fin Q) =>
      (MultiCircuit.ofLeaves fun d' : Fin M → Fin n =>
        (Sum.inl ⟨i, fun c => if h : c = i then φ d' else r ⟨c, h⟩⟩ :
          (Σ _ : Fin 4, (Fin 4 → Fin Q)) ⊕ K)).splice
        (kroneckerVecCircuit (W i) M)).reindexOut
      (fun e : TetLeg (Q * Q) i =>
        (fun ⟨c, h⟩ => rowSlot i c (e ⟨c, h⟩),
         fun l ⟨j, h⟩ => φ.symm (colSlot i j (e ⟨j, h⟩)) l))
  let allSub :
      MultiCircuit K (Σ _ : Fin 4, (Fin 4 → Fin Q)) (Σ i : Fin 4, TetLeg (Q * Q) i) :=
    MultiCircuit.finPi perVertex
  have hall_eval : allSub.eval = tetFourStarSub U := by
    funext ⟨i, e⟩
    dsimp only [allSub]
    rw [MultiCircuit.eval_finPi]
    dsimp only [perVertex]
    rw [MultiCircuit.eval_reindexOut, MultiCircuit.eval_piConst, MultiCircuit.eval_splice,
      eval_kroneckerVecCircuit]
    simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
      MultiCircuit.eval_ofLeaves, Sum.elim_inl]
    dsimp only [tetFourStarSub]
    apply Fintype.sum_equiv φ
    intro d'
    congr 2
    dsimp only [U, W]
    refine Finset.prod_congr rfl fun l _ => ?_
    congr 1
    funext j
    by_cases h : j = i
    · subst h
      simp [φ.symm_apply_apply]
    · simp [h]
  have hall_size : allSub.size ≤ 8 * M * n ^ (6 * M + 1) := by
    dsimp only [allSub]
    rw [MultiCircuit.size_finPi]
    have hper : ∀ i : Fin 4, (perVertex i).size ≤ 2 * M * n ^ (6 * M + 1) := by
      intro i
      dsimp only [perVertex]
      rw [MultiCircuit.size_reindexOut, MultiCircuit.size_piConst]
      simp only [MultiCircuit.size_splice, MultiCircuit.size_ofLeaves, zero_add,
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard_r : Fintype.card ({c : Fin 4 // c ≠ i} → Fin Q) = n ^ (3 * M) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, hcard_sub i, Fintype.card_fin]
        dsimp [Q]
        ring
      rw [hcard_r]
      have hk := size_kroneckerVecCircuit_le (hnΩ i) (W i) M
      rw [hcard_Ω i] at hk
      calc
        n ^ (3 * M) * (kroneckerVecCircuit (W i) M).size
            ≤ n ^ (3 * M) * (2 * M * (n ^ 3) ^ M * n) := Nat.mul_le_mul_left _ hk
        _ = 2 * M * n ^ (6 * M + 1) := by
              have h3 : (n ^ 3) ^ M = n ^ (3 * M) := (pow_mul n 3 M).symm
              rw [h3]
              calc
                n ^ (3 * M) * (2 * M * n ^ (3 * M) * n)
                    = 2 * M * (n ^ (3 * M) * n ^ (3 * M) * n) := by ring
                _ = 2 * M * n ^ (6 * M + 1) := by
                      rw [← pow_add, ← pow_succ]
                      congr 2
                      omega
    calc
      ∑ i : Fin 4, (perVertex i).size
          ≤ ∑ _i : Fin 4, (2 * M * n ^ (6 * M + 1)) := Finset.sum_le_sum fun i _ => hper i
      _ = 8 * M * n ^ (6 * M + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
  obtain ⟨Ctet, hCtet_size, hCtet_eval⟩ :=
    exists_optimal_circuit (coeffPoly (tetrahedronTensor K (Q * Q)))
  let total := allSub.splice Ctet.toMulti
  have hQQ : Q * Q = (n ^ 2) ^ M := by dsimp [Q]; ring
  have htet_eq :
      polyCircuitSize (coeffPoly (tetrahedronTensor K (Q * Q))) =
        polyCircuitSize (coeffPoly (tetrahedronTensor K ((n ^ 2) ^ M))) :=
    congrArg (fun k => polyCircuitSize (coeffPoly (tetrahedronTensor K k))) hQQ
  unfold circuitSize at *
  refine (polyCircuitSize_le_of_circuit (total.toSingle ()) ?_).trans ?_
  · rw [MultiCircuit.eval_toSingle, MultiCircuit.eval_splice, ArithmeticCircuit.eval_toMulti,
      hCtet_eval, hall_eval, coeffPoly_kroneckerPower_four_eq_bind₁_tetrahedron]
  · dsimp [total, MultiCircuit.toSingle]
    rw [MultiCircuit.size_splice, ArithmeticCircuit.size_toMulti, hCtet_size, htet_eq]
    exact Nat.add_le_add_right hall_size _

/-! ## Step 4: Monotone Kronecker projection and the universal fourth-order exponent theorem -/

/-- Projecting one Kronecker factor at a nonzero entry `T₀ b₀ ≠ 0` and rescaling by `(T₀ b₀)⁻¹`
costs at most 1 gate. -/
lemma circuitSize_kroneckerPower_le_succ {K : Type} [Field K] {n : ℕ}
    {T₀ : (Fin 4 → Fin n) → K} {b₀ : Fin 4 → Fin n} (hb₀ : T₀ b₀ ≠ 0) (N : ℕ) :
    circuitSize (kroneckerPower T₀ N) ≤ circuitSize (kroneckerPower T₀ (N + 1)) + 1 := by
  let σ : (Σ _ : Fin 4, (Fin (N + 1) → Fin n)) → (Σ _ : Fin 4, (Fin N → Fin n)) ⊕ K :=
    fun ⟨i, f⟩ => if f 0 = b₀ i then .inl ⟨i, fun l => f l.succ⟩ else .inr 0
  have hproj :
      MvPolynomial.bind₁ (fun u => Sum.elim MvPolynomial.X MvPolynomial.C (σ u))
        (coeffPoly (kroneckerPower T₀ (N + 1))) =
      MvPolynomial.C (T₀ b₀) * coeffPoly (kroneckerPower T₀ N) := by
    unfold coeffPoly
    simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, map_prod, MvPolynomial.bind₁_X_right,
      Finset.mul_sum]
    let liftB : (Fin 4 → Fin N → Fin n) → (Fin 4 → Fin (N + 1) → Fin n) :=
      fun g i => Fin.cons (b₀ i) (g i)
    have hlift_inj : Function.Injective liftB := by
      intro g₁ g₂ h
      funext i l
      exact congrFun (congrFun h i) l.succ
    rw [congrArg (@Finset.univ (Fin 4 → Fin (N + 1) → Fin n)) (Subsingleton.elim _ _),
      congrArg (@Finset.univ (Fin 4 → Fin N → Fin n)) (Subsingleton.elim _ _)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftB))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hkron : kroneckerPower T₀ (N + 1) (liftB g) = T₀ b₀ * kroneckerPower T₀ N g := by
        unfold kroneckerPower
        rw [Fin.prod_univ_succ]
        rfl
      have hvars :
          ∏ i : Fin 4, Sum.elim MvPolynomial.X MvPolynomial.C (σ ⟨i, liftB g i⟩) =
            ∏ i : Fin 4, MvPolynomial.X ⟨i, g i⟩ := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have h0 : liftB g i 0 = b₀ i := rfl
        have hs : (fun l : Fin N => liftB g i l.succ) = g i := rfl
        dsimp only [σ]
        rw [ite_eq_left_iff.mpr fun h => (h h0).elim]
        dsimp only [Sum.elim_inl]
        rw [hs]
      rw [hkron, map_mul, hvars, mul_assoc]
    · intro f _ hf
      have hnot : ¬ ∀ i : Fin 4, f i 0 = b₀ i := by
        intro hall
        apply hf
        refine Finset.mem_image.mpr ⟨fun i l => f i l.succ, Finset.mem_univ _, ?_⟩
        funext i j
        refine Fin.cases ?_ (fun _ => rfl) j
        exact (hall i).symm
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hσ0 : Sum.elim MvPolynomial.X MvPolynomial.C (σ ⟨i₀, f i₀⟩) = 0 := by
        dsimp only [σ]
        rw [ite_eq_right_iff.mpr fun h => (hi₀ h).elim]
        simp
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hσ0, mul_zero]
  have hinv :
      coeffPoly (kroneckerPower T₀ N) =
        MvPolynomial.C (T₀ b₀)⁻¹ *
          MvPolynomial.bind₁ (fun u => Sum.elim MvPolynomial.X MvPolynomial.C (σ u))
            (coeffPoly (kroneckerPower T₀ (N + 1))) := by
    rw [hproj, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb₀, map_one, one_mul]
  unfold circuitSize
  rw [hinv]
  exact (polyCircuitSize_C_mul_le _ _).trans
    (Nat.add_le_add_right (polyCircuitSize_bind₁_leaves σ _) 1)

lemma circuitSize_kroneckerPower_le_add {K : Type} [Field K] {n : ℕ}
    {T₀ : (Fin 4 → Fin n) → K} {b₀ : Fin 4 → Fin n} (hb₀ : T₀ b₀ ≠ 0) (N : ℕ) :
    ∀ s : ℕ, circuitSize (kroneckerPower T₀ N) ≤ circuitSize (kroneckerPower T₀ (N + s)) + s
  | 0 => by simp
  | s + 1 =>
      (circuitSize_kroneckerPower_le_add hb₀ N s).trans
        (by
          rw [show N + (s + 1) = (N + s) + 1 by omega]
          have h1 := circuitSize_kroneckerPower_le_succ hb₀ (N + s)
          omega)

/-- Elementary Bernoulli-inequality domination `C * (N + 1) * base ^ (a * N) ≤ base ^ (b * N)`
eventually for `1 < base` and `a < b`. -/
private lemma eventually_linear_mul_rpow_le {base C a b : ℝ}
    (hbase : 1 < base) (hC : 0 ≤ C) (hab : a < b) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * ((N : ℝ) + 1) * base ^ (a * (N : ℝ)) ≤ base ^ (b * (N : ℝ)) := by
  have hbase_pos : 0 < base := lt_trans zero_lt_one hbase
  let q : ℝ := base ^ (b - a)
  have hq_gt1 : 1 < q := Real.one_lt_rpow hbase (by linarith)
  let δ : ℝ := q - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hq_gt1
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  let k : ℕ := ⌈2 * (C + 1) / δ ^ 2⌉₊ + 1
  filter_upwards [Filter.eventually_ge_atTop (2 * k + 2)] with N hN
  have hq_eq : 1 + δ = q := by dsimp [δ]; ring
  have hk_le_N : k ≤ N := by omega
  have hsplit_N : k + (N - k) = N := Nat.add_sub_of_le hk_le_N
  have hbern1 : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have hbern2 : 1 + ((N - k : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (N - k) :=
    one_add_mul_le_pow (by linarith) (N - k)
  have hkδ_nn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
  have hNkδ_nn : 0 ≤ ((N - k : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
  have hk_bound : 2 * (C + 1) ≤ (k : ℝ) * δ ^ 2 := by
    have hceil : 2 * (C + 1) / δ ^ 2 ≤ (k : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      dsimp [k]
      exact_mod_cast Nat.le_succ _
    exact (div_le_iff₀ hδ2_pos).mp hceil
  have hNk_bound : ((N : ℝ) + 1) / 2 ≤ ((N - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_le_N]
    have hN_r : (2 * (k : ℝ)) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hCq : C * ((N : ℝ) + 1) ≤ q ^ N := by
    calc
      C * ((N : ℝ) + 1)
          ≤ (C + 1) * ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 * (C + 1)) * (((N : ℝ) + 1) / 2) := by ring
      _ ≤ ((k : ℝ) * δ ^ 2) * ((N - k : ℕ) : ℝ) :=
            mul_le_mul hk_bound hNk_bound (by positivity) (by linarith)
      _ = ((k : ℝ) * δ) * (((N - k : ℕ) : ℝ) * δ) := by ring
      _ ≤ (1 + (k : ℝ) * δ) * (1 + ((N - k : ℕ) : ℝ) * δ) :=
            mul_le_mul (by linarith) (by linarith) hNkδ_nn (by linarith)
      _ ≤ (1 + δ) ^ k * (1 + δ) ^ (N - k) :=
            mul_le_mul hbern1 hbern2 (by linarith) (by positivity)
      _ = q ^ N := by rw [← pow_add, hsplit_N, hq_eq]
  calc
    C * ((N : ℝ) + 1) * base ^ (a * (N : ℝ))
        ≤ q ^ N * base ^ (a * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hCq (by positivity)
    _ = base ^ (b * (N : ℝ)) := by
          dsimp [q]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le, ← Real.rpow_add hbase_pos]
          congr 1
          ring

/-- Uniform-format fourth-order asymptotic division-free circuit size bound. -/
theorem uniformFourthOrder_asymptoticCircuitSize_le (K : Type) [Field K]
    {n : ℕ} (hn : 1 ≤ n) (T₀ : (Fin 4 → Fin n) → K) :
    asymptoticCircuitSize T₀ ≤ (n : ℝ) ^ fourthOrderExponentBound := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine asymptoticCircuitSize_le_of_eventually_pow T₀ (by positivity) fun B' hB' => ?_
  by_cases hT0 : T₀ = 0
  · subst hT0
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have hkron0 : kroneckerPower (0 : (Fin 4 → Fin n) → K) N = 0 := by
      funext a
      unfold kroneckerPower
      have h0mem : (⟨0, hN⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      exact Finset.prod_eq_zero h0mem rfl
    rw [hkron0, circuitSize_zero, Nat.cast_zero]
    have hB'_pos : 0 < B' := lt_of_le_of_lt (by positivity) hB'
    exact pow_nonneg hB'_pos.le N
  · have hex_b : ∃ b₀ : Fin 4 → Fin n, T₀ b₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hT0 (funext hall)
    obtain ⟨b₀, hb₀⟩ := hex_b
    rcases eq_or_lt_of_le hn with rfl | hn2
    · -- `n = 1`: `Fin 4 → Fin N → Fin 1` is `Unique`, so naive circuit size is at most `5`.
      rw [Nat.cast_one, Real.one_rpow] at hB'
      have hev1 := eventually_linear_mul_rpow_le hB' (C := 5) (a := 0) (b := 1)
        (by norm_num) (by norm_num)
      filter_upwards [hev1] with N hN_le
      have hnaive := circuitSize_le_naive (kroneckerPower T₀ N)
      simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        one_pow, mul_one] at hnaive
      have h5 : (circuitSize (kroneckerPower T₀ N) : ℝ) ≤
          5 * ((N : ℝ) + 1) * B' ^ (0 * (N : ℝ)) := by
        rw [zero_mul, Real.rpow_zero, mul_one]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 :=
          le_add_of_nonneg_of_le (Nat.cast_nonneg N) le_rfl
        have hc5 : (circuitSize (kroneckerPower T₀ N) : ℝ) ≤ 5 := by exact_mod_cast hnaive
        nlinarith
      refine h5.trans (hN_le.trans_eq ?_)
      rw [one_mul, Real.rpow_natCast]
    · -- `n ≥ 2`: reduce `N` to `4 * M` (`M = N / 4 + 1`) and apply `tetrahedron_asymptoticCircuitSize_le`.
      have hn1_r : (1 : ℝ) < n := by exact_mod_cast hn2
      have hB'_pos : 0 < B' := lt_of_le_of_lt (by positivity) hB'
      let β' : ℝ := Real.logb n B'
      have hn_β' : (n : ℝ) ^ β' = B' := Real.rpow_logb hn_pos hn1_r.ne' hB'_pos
      have hβ_lt : fourthOrderExponentBound < β' := by
        have h1 : Real.logb n ((n : ℝ) ^ fourthOrderExponentBound) < Real.logb n B' :=
          Real.logb_lt_logb hn1_r (by positivity) hB'
        rwa [Real.logb_rpow hn_pos hn1_r.ne'] at h1
      let η : ℝ := (β' - fourthOrderExponentBound) / 2
      have hη_pos : 0 < η := by dsimp [η]; linarith
      have hn2_ge1 : 1 ≤ n ^ 2 := by nlinarith
      have hn2_gt1 : (1 : ℝ) < (n ^ 2 : ℕ) := by
        have : 2 ≤ n ^ 2 := by nlinarith
        exact_mod_cast this
      have htet_lim := tetrahedron_asymptoticCircuitSize_le K hn2_ge1
      have htet_strict :
          asymptoticCircuitSize (tetrahedronTensor K (n ^ 2)) <
            ((n ^ 2 : ℕ) : ℝ) ^ (tetrahedronExponentBound + 2 * η) :=
        htet_lim.trans_lt
          (Real.rpow_lt_rpow_of_exponent_lt hn2_gt1 (by linarith))
      have hev_tet := Filter.eventually_lt_of_limsup_lt htet_strict
        (isBoundedUnder_circuitRoot (tetrahedronTensor K (n ^ 2)))
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_tet
      let C_lin : ℝ := ((8 * n + 5 : ℕ) : ℝ) * (n : ℝ) ^ (4 * (fourthOrderExponentBound + η))
      have hev_dom := eventually_linear_mul_rpow_le hn1_r (C := C_lin)
        (a := fourthOrderExponentBound + η) (b := β') (by positivity) (by dsimp [η]; linarith)
      filter_upwards [Filter.eventually_ge_atTop (4 * M₀ + 4), hev_dom] with N hN_min hdom
      let M : ℕ := N / 4 + 1
      have hM_ge : M₀ ≤ M := by dsimp [M]; omega
      have hM_pos : 0 < M := by dsimp [M]; omega
      have hNM_lo : N ≤ 4 * M := by dsimp [M]; omega
      have hNM_hi : 4 * M ≤ N + 4 := by dsimp [M]; omega
      let s : ℕ := 4 * M - N
      have hs_eq : N + s = 4 * M := Nat.add_sub_of_le hNM_lo
      have hs_le4 : s ≤ 4 := by dsimp [s]; omega
      have hstep1 : circuitSize (kroneckerPower T₀ N) ≤
          circuitSize (kroneckerPower T₀ (4 * M)) + 4 := by
        have h := circuitSize_kroneckerPower_le_add hb₀ N s
        rw [hs_eq] at h
        omega
      have hstep2 := circuitSize_kroneckerPower_four_mul_le hn T₀ M
      have htet_M :
          (circuitSize (tetrahedronTensor K ((n ^ 2) ^ M)) : ℝ) ≤
            (n : ℝ) ^ (4 * (fourthOrderExponentBound + η) * (M : ℝ)) := by
        have hroot := (hM₀ M hM_ge).le
        unfold circuitRoot at hroot
        rw [circuitSize_kroneckerPower_tetrahedronTensor] at hroot
        have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
        have hpow := Real.rpow_le_rpow (by positivity) hroot hM_r.le
        rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hM_r.ne', Real.rpow_one] at hpow
        refine hpow.trans_eq ?_
        rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
        congr 1
        rw [fourthOrderExponentBound_eq_half]
        push_cast
        ring
      have hyates_M :
          ((8 * M * n ^ (6 * M + 1) + 4 : ℕ) : ℝ) ≤
            ((8 * n + 4 : ℕ) : ℝ) * ((N : ℝ) + 1) *
              (n : ℝ) ^ (4 * (fourthOrderExponentBound + η) * (M : ℝ)) := by
        have h6_lt : (6 : ℝ) * (M : ℝ) ≤ 4 * (fourthOrderExponentBound + η) * (M : ℝ) := by
          have h74 := fourthOrderExponentBound_gt_seven_fourths
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
        have hn6 : ((n ^ (6 * M) : ℕ) : ℝ) ≤
            (n : ℝ) ^ (4 * (fourthOrderExponentBound + η) * (M : ℝ)) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le hn1_r.le ?_
          push_cast
          exact h6_lt
        have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (4 * (fourthOrderExponentBound + η) * (M : ℝ)) :=
          Real.one_le_rpow hn1_r.le
            (mul_nonneg
              (mul_nonneg (by norm_num) (add_nonneg fourthOrderExponentBound_pos.le hη_pos.le))
              (Nat.cast_nonneg M))
        have hM_le_N1 : (M : ℝ) ≤ (N : ℝ) + 1 := by
          have : M ≤ N + 1 := by dsimp [M]; omega
          exact_mod_cast this
        have h1_le_N1 : (1 : ℝ) ≤ (N : ℝ) + 1 :=
          le_add_of_nonneg_of_le (Nat.cast_nonneg N) le_rfl
        have hlhs_eq :
            ((8 * M * n ^ (6 * M + 1) + 4 : ℕ) : ℝ) =
              (8 * (n : ℝ)) * (M : ℝ) * ((n ^ (6 * M) : ℕ) : ℝ) + 4 := by
          rw [pow_succ]
          push_cast
          ring
        rw [hlhs_eq]
        have ht1 :
            (8 * (n : ℝ)) * (M : ℝ) * ((n ^ (6 * M) : ℕ) : ℝ) ≤
              (8 * (n : ℝ)) * ((N : ℝ) + 1) *
                (n : ℝ) ^ (4 * (fourthOrderExponentBound + η) * (M : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_le_N1 (by positivity)) hn6
            (Nat.cast_nonneg _) (by positivity)
        have ht2 :
            (4 : ℝ) ≤ 4 * ((N : ℝ) + 1) *
              (n : ℝ) ^ (4 * (fourthOrderExponentBound + η) * (M : ℝ)) := by
          have h11 := mul_le_mul h1_le_N1 h1_le_pow (by norm_num) (by positivity)
          linarith
        have hrhs_cast : ((8 * n + 4 : ℕ) : ℝ) = 8 * (n : ℝ) + 4 := by push_cast; ring
        rw [hrhs_cast]
        linarith only [ht1, ht2]
      have htot_M :
          (circuitSize (kroneckerPower T₀ N) : ℝ) ≤
            ((8 * n + 5 : ℕ) : ℝ) * ((N : ℝ) + 1) *
              (n : ℝ) ^ (4 * (fourthOrderExponentBound + η) * (M : ℝ)) := by
        have hnat : circuitSize (kroneckerPower T₀ N) ≤
            (8 * M * n ^ (6 * M + 1) + 4) +
              circuitSize (tetrahedronTensor K ((n ^ 2) ^ M)) := by omega
        have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
        rw [Nat.cast_add] at hcast
        have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 :=
          le_add_of_nonneg_of_le (Nat.cast_nonneg N) le_rfl
        have htet_N1 :
            (circuitSize (tetrahedronTensor K ((n ^ 2) ^ M)) : ℝ) ≤
              1 * ((N : ℝ) + 1) *
                (n : ℝ) ^ (4 * (fourthOrderExponentBound + η) * (M : ℝ)) := by
          rw [one_mul]
          exact htet_M.trans
            (le_mul_of_one_le_left (by positivity) hN1_ge1)
        refine hcast.trans ?_
        have hsum := add_le_add hyates_M htet_N1
        refine hsum.trans_eq ?_
        push_cast
        ring
      have hexp_N :
          (n : ℝ) ^ (4 * (fourthOrderExponentBound + η) * (M : ℝ)) ≤
            (n : ℝ) ^ (4 * (fourthOrderExponentBound + η)) *
              (n : ℝ) ^ ((fourthOrderExponentBound + η) * (N : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        refine Real.rpow_le_rpow_of_exponent_le hn1_r.le ?_
        have h4M_r : 4 * (M : ℝ) ≤ (N : ℝ) + 4 := by exact_mod_cast hNM_hi
        have hpos_f : 0 ≤ fourthOrderExponentBound + η :=
          add_nonneg fourthOrderExponentBound_pos.le hη_pos.le
        have hmul := mul_le_mul_of_nonneg_left h4M_r hpos_f
        linarith
      have hfinal1 :
          (circuitSize (kroneckerPower T₀ N) : ℝ) ≤
            C_lin * ((N : ℝ) + 1) * (n : ℝ) ^ ((fourthOrderExponentBound + η) * (N : ℝ)) := by
        refine htot_M.trans ?_
        have hcoeff_nn : 0 ≤ ((8 * n + 5 : ℕ) : ℝ) * ((N : ℝ) + 1) :=
          mul_nonneg (Nat.cast_nonneg (8 * n + 5))
            (add_nonneg (Nat.cast_nonneg N) zero_le_one)
        have hmul := mul_le_mul_of_nonneg_left hexp_N hcoeff_nn
        refine hmul.trans_eq ?_
        dsimp [C_lin]
        ring
      refine (hfinal1.trans hdom).trans_eq ?_
      calc
        (n : ℝ) ^ (β' * (N : ℝ))
            = ((n : ℝ) ^ β') ^ N := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        _ = B' ^ N := by rw [hn_β']

end TruthMines.TetrahedronCircuitExponent
