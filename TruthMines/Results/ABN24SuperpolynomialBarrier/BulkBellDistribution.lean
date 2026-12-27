module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.BlockCircuitAndState

/-!
# Bulk Bell-Error Distribution and Section 8 `H^low` Exponential Tail Bounds

Establishes:
1. Closure rules for output-diagonal operators (`IsOutDiag`) and exact equality of expectations
   between `abnFlipState` and `abnGroundState` on `abnRegionBellProj` and `abnHLow`;
2. The global Bell-configuration expansion of the `R`-block tensor-product state `abnGroundState`;
3. Exact labelled bulk Bell distribution
   `expVal (abnRegionBellProj A P₀) Ψ = (δ^2)^{|P₀|} / (1 + 3 δ^2)^{|A|}` on both `abnGroundState`
   and `abnFlipState` for every region `A ⊆ Fin D × Fin (2^D)`; and
4. Generating-function / Cramér–Chernoff exponential tail bounds for both `abnHLow` in the
   `ABN24` Section 8 regime (`6 δ^2 |A| ≤ τ` ⟹ `expVal (abnHLow regions τ) Ψ ≤ (8/9)^τ`) and
   high-fault single-block Bell weights.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ABN24SuperpolynomialBarrier

noncomputable section

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

/-! ## 1. Output-Diagonal Operators (`IsOutDiag`) and Expectation Linearity -/

/-- An operator on `ABNSystem n D` is output-diagonal if it acts trivially on `ABNOut n`. -/
def IsOutDiag {n D : ℕ} (M : ABNMat n D) : Prop :=
  ∀ x y : ABNSystem n D, x.2 ≠ y.2 → M x y = 0

theorem isOutDiag_zero {n D : ℕ} : IsOutDiag (0 : ABNMat n D) :=
  fun _ _ _ => rfl

theorem isOutDiag_one {n D : ℕ} : IsOutDiag (1 : ABNMat n D) := by
  intro x y hne
  have hxy : x ≠ y := fun h => hne (congrArg Prod.snd h)
  simp [hxy]

theorem isOutDiag_diagonal {n D : ℕ} (d : ABNSystem n D → ℂ) :
    IsOutDiag (Matrix.diagonal d) := by
  intro x y hne
  have hxy : x ≠ y := fun h => hne (congrArg Prod.snd h)
  simp [hxy]

theorem isOutDiag_add {n D : ℕ} {A B : ABNMat n D}
    (hA : IsOutDiag A) (hB : IsOutDiag B) : IsOutDiag (A + B) := by
  intro x y hne
  simp [hA x y hne, hB x y hne]

theorem isOutDiag_sub {n D : ℕ} {A B : ABNMat n D}
    (hA : IsOutDiag A) (hB : IsOutDiag B) : IsOutDiag (A - B) := by
  intro x y hne
  simp [hA x y hne, hB x y hne]

theorem isOutDiag_smul {n D : ℕ} (c : ℂ) {A : ABNMat n D}
    (hA : IsOutDiag A) : IsOutDiag (c • A) := by
  intro x y hne
  simp [hA x y hne]

theorem isOutDiag_mul {n D : ℕ} {A B : ABNMat n D}
    (hA : IsOutDiag A) (hB : IsOutDiag B) : IsOutDiag (A * B) := by
  intro x z hne
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hxy : x.2 = y.2
  · have hyz : y.2 ≠ z.2 := by rw [← hxy]; exact hne
    rw [hB y z hyz, mul_zero]
  · rw [hA x y hxy, zero_mul]

theorem isOutDiag_sum {n D : ℕ} {ι : Type*} (S : Finset ι) (f : ι → ABNMat n D)
    (hf : ∀ i ∈ S, IsOutDiag (f i)) : IsOutDiag (∑ i ∈ S, f i) := by
  intro x y hne
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi x y hne

theorem isOutDiag_list_sum {n D : ℕ} (L : List (ABNMat n D))
    (hL : ∀ M ∈ L, IsOutDiag M) : IsOutDiag L.sum := by
  induction L with
  | nil => exact isOutDiag_zero
  | cons M Ms ih =>
      rw [List.sum_cons]
      exact isOutDiag_add (hL M List.mem_cons_self)
        (ih fun N hN => hL N (List.mem_cons_of_mem M hN))

theorem isOutDiag_abnBellProj {n D : ℕ} (ℓ : Fin D) (j : Fin n) (p : ABNBellLabel) :
    IsOutDiag (abnBellProj ℓ j p) := by
  intro x y hne
  simp [abnBellProj, hne]

theorem isOutDiag_abnLambda {n D : ℕ} (ℓ : Fin D) (j : Fin n) (δ : ℝ) :
    IsOutDiag (abnLambda ℓ j δ) := by
  unfold abnLambda
  exact isOutDiag_add (isOutDiag_smul _ (isOutDiag_abnBellProj ℓ j .bI))
    (isOutDiag_add (isOutDiag_add (isOutDiag_abnBellProj ℓ j .bX) (isOutDiag_abnBellProj ℓ j .bXZ))
      (isOutDiag_abnBellProj ℓ j .bZ))

theorem isOutDiag_abnHIn {n D : ℕ} (hD : 0 < D) (a : ℕ) (δ : ℝ) :
    IsOutDiag (abnHIn hD a δ : ABNMat n D) := by
  unfold abnHIn
  refine isOutDiag_sum _ _ fun j _ => ?_
  split_ifs
  · exact isOutDiag_mul
      (isOutDiag_mul (isOutDiag_abnLambda _ j δ) (isOutDiag_diagonal _))
      (isOutDiag_abnLambda _ j δ)
  · exact isOutDiag_zero

theorem isOutDiag_abnGatePropTerm_of_lt {n D : ℕ} (ℓ : Fin D) (h : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) (δ : ℝ) :
    IsOutDiag (abnGatePropTerm ℓ g δ) := by
  unfold abnGatePropTerm
  simp only [h, ↓reduceDIte]
  have hP : IsOutDiag (Matrix.of fun x y : ABNSystem n D =>
      if x.2 = y.2 ∧
         (∀ (l : Fin D) (w : Fin n) (hb : Fin 2),
           (l, w, hb) ≠ (ℓ, g.j₁, 1) → (l, w, hb) ≠ (ℓ, g.j₂, 1) →
           (l, w, hb) ≠ (⟨ℓ.1 + 1, h⟩, g.j₁, 0) → (l, w, hb) ≠ (⟨ℓ.1 + 1, h⟩, g.j₂, 0) →
           x.1 (l, w, hb) = y.1 (l, w, hb))
      then (4⁻¹ : ℂ) *
           g.U (x.1 (⟨ℓ.1 + 1, h⟩, g.j₁, 0), x.1 (⟨ℓ.1 + 1, h⟩, g.j₂, 0))
               (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
           star (g.U (y.1 (⟨ℓ.1 + 1, h⟩, g.j₁, 0), y.1 (⟨ℓ.1 + 1, h⟩, g.j₂, 0))
                     (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))
      else 0) := by
    intro x y hne
    simp [hne]
  have hΛ : IsOutDiag
      (abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ *
        abnLambda ⟨ℓ.1 + 1, h⟩ g.j₁ δ * abnLambda ⟨ℓ.1 + 1, h⟩ g.j₂ δ) :=
    isOutDiag_mul
      (isOutDiag_mul
        (isOutDiag_mul (isOutDiag_abnLambda ℓ g.j₁ δ) (isOutDiag_abnLambda ℓ g.j₂ δ))
        (isOutDiag_abnLambda ⟨ℓ.1 + 1, h⟩ g.j₁ δ))
      (isOutDiag_abnLambda ⟨ℓ.1 + 1, h⟩ g.j₂ δ)
  exact isOutDiag_mul (isOutDiag_mul hΛ (isOutDiag_sub isOutDiag_one hP)) hΛ

theorem isOutDiag_abnRegionBellProj {n D : ℕ} (A : Finset (Fin D × Fin n))
    (P : A → ABNBellLabel) : IsOutDiag (abnRegionBellProj A P) := by
  intro x y hne
  simp [abnRegionBellProj, hne]

theorem isOutDiag_abnRegionHighWeightProj {n D : ℕ} (A : Finset (Fin D × Fin n)) (τ : ℕ) :
    IsOutDiag (abnRegionHighWeightProj A τ) := by
  unfold abnRegionHighWeightProj
  refine isOutDiag_sum _ _ fun P _ => ?_
  split_ifs
  · exact isOutDiag_abnRegionBellProj A P
  · exact isOutDiag_zero

theorem isOutDiag_abnHLow {n D : ℕ} (regions : List (Finset (Fin D × Fin n))) (τ : ℕ) :
    IsOutDiag (abnHLow regions τ) := by
  unfold abnHLow
  split_ifs
  · exact isOutDiag_zero
  · refine isOutDiag_smul _ (isOutDiag_list_sum _ ?_)
    intro M hM
    rw [List.mem_map] at hM
    rcases hM with ⟨A, _, rfl⟩
    exact isOutDiag_abnRegionHighWeightProj A τ

theorem expVal_abnFlipState_eq_of_isOutDiag {D k B : ℕ} (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    {M : ABNMat (2 ^ D) D} (hM : IsOutDiag M) :
    expVal M (abnFlipState D k B hk1 hkD δ) = expVal M (abnGroundState D k hk1 hkD δ) :=
  expVal_mul_outSign M hM (abnOutCutSign D k B hkD) (abnOutCutSign_sq D k B hkD) _

theorem expVal_blockFlipState_eq_of_isOutDiag {D k B : ℕ} (hk1 : 1 ≤ k) (δ : ℝ)
    {M : ABNMat (2 ^ k) D} (hM : IsOutDiag M) :
    expVal M (blockFlipState D k B hk1 δ) = expVal M (blockGroundState D k hk1 δ) :=
  expVal_mul_outSign M hM (treeCutSign B) (treeCutSign_sq B) _

theorem expVal_abnHLow_abnFlipState_eq (D k B : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ) :
    expVal (abnHLow regions τ) (abnFlipState D k B hk1 hkD δ) =
      expVal (abnHLow regions τ) (abnGroundState D k hk1 hkD δ) :=
  expVal_abnFlipState_eq_of_isOutDiag hk1 hkD δ (isOutDiag_abnHLow regions τ)

@[simp] theorem expVal_zero {ι : Type} [Fintype ι] (ψ : ι → ℂ) :
    expVal (0 : Matrix ι ι ℂ) ψ = 0 := by
  simp [expVal]

theorem expVal_add {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    expVal (A + B) ψ = expVal A ψ + expVal B ψ := by
  simp [expVal, Matrix.add_mulVec, dotProduct_add]

theorem expVal_real_smul {ι : Type} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    expVal ((c : ℂ) • A) ψ = c * expVal A ψ := by
  unfold expVal
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem expVal_sum {ι α : Type} [Fintype ι] (S : Finset α) (f : α → Matrix ι ι ℂ) (ψ : ι → ℂ) :
    expVal (∑ a ∈ S, f a) ψ = ∑ a ∈ S, expVal (f a) ψ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, expVal_add, ih, Finset.sum_insert ha]

theorem expVal_list_sum {ι : Type} [Fintype ι] (L : List (Matrix ι ι ℂ)) (ψ : ι → ℂ) :
    expVal L.sum ψ = (L.map fun M => expVal M ψ).sum := by
  induction L with
  | nil => simp
  | cons M Ms ih => simp [expVal_add, ih]

/-! ## 2. Global Bell-Basis Expansion of `abnGroundState` -/

/-- Slice a global Bell assignment `P : Fin D × Fin (2^D) → ABNBellLabel` onto block `r`. -/
def bellBlockSlice {k D : ℕ} (hkD : k ≤ D)
    (P : Fin D × Fin (2 ^ D) → ABNBellLabel) (r : Fin (2 ^ (D - k))) :
    Fin D × Fin (2 ^ k) → ABNBellLabel :=
  fun loc => P (loc.1, mkWire hkD r loc.2)

/-- Equivalence between global Bell assignments on `Fin D × Fin (2^D)` and block-tuples of
single-block Bell assignments on `Fin D × Fin (2^k)`. -/
def bellBlockEquiv {k D : ℕ} (hkD : k ≤ D) :
    (Fin D × Fin (2 ^ D) → ABNBellLabel) ≃
      (Fin (2 ^ (D - k)) → (Fin D × Fin (2 ^ k) → ABNBellLabel)) where
  toFun P := bellBlockSlice hkD P
  invFun f loc := f (wireBlock hkD loc.2) (loc.1, wireLocal k loc.2)
  left_inv P := by funext ⟨ℓ, w⟩; simp [bellBlockSlice]
  right_inv f := by funext r ⟨ℓ, u⟩; simp [bellBlockSlice]

/-- Location equivalence `(Fin (2^(D - k)) × (Fin D × Fin (2^k))) ≃ (Fin D × Fin (2^D))`. -/
def locBlockEquiv {k D : ℕ} (hkD : k ≤ D) :
    (Fin (2 ^ (D - k)) × (Fin D × Fin (2 ^ k))) ≃ (Fin D × Fin (2 ^ D)) where
  toFun p := (p.2.1, mkWire hkD p.1 p.2.2)
  invFun loc := (wireBlock hkD loc.2, (loc.1, wireLocal k loc.2))
  left_inv p := by
    rcases p with ⟨r, ⟨ℓ, u⟩⟩
    simp
  right_inv loc := by
    rcases loc with ⟨ℓ, w⟩
    simp

theorem prod_blockBulkBellVec_slices {k D : ℕ} (hkD : k ≤ D)
    (P : Fin D × Fin (2 ^ D) → ABNBellLabel) (b : ABNBulk (2 ^ D) D) :
    (∏ r : Fin (2 ^ (D - k)),
      blockBulkBellVec (bellBlockSlice hkD P r) (blockBulkSlice hkD b r)) =
      blockBulkBellVec P b := by
  unfold blockBulkBellVec bellBlockSlice blockBulkSlice
  dsimp only
  rw [← Fintype.prod_prod_type (fun p : Fin (2 ^ (D - k)) × (Fin D × Fin (2 ^ k)) =>
    (P (p.2.1, mkWire hkD p.1 p.2.2)).vec
      (b (p.2.1, mkWire hkD p.1 p.2.2, 0), b (p.2.1, mkWire hkD p.1 p.2.2, 1)))]
  exact Equiv.prod_comp (locBlockEquiv hkD)
    (fun loc : Fin D × Fin (2 ^ D) => (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1)))

theorem prod_blockBellWeight_slices {k D : ℕ} (hkD : k ≤ D) (δ : ℝ)
    (P : Fin D × Fin (2 ^ D) → ABNBellLabel) :
    (∏ r : Fin (2 ^ (D - k)), blockBellWeight δ (bellBlockSlice hkD P r)) =
      blockBellWeight δ P := by
  have hwt_ite : ∀ {m : ℕ} (Q : Fin D × Fin m → ABNBellLabel),
      δ ^ (Finset.univ.filter fun loc : Fin D × Fin m => Q loc ≠ .bI).card =
        ∏ loc : Fin D × Fin m, (if Q loc = .bI then (1 : ℝ) else δ) := by
    intro m Q
    have h1 : (Finset.univ.filter fun loc : Fin D × Fin m => Q loc ≠ .bI) =
        (Finset.univ.filter fun loc : Fin D × Fin m => ¬ (Q loc = .bI)) := rfl
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, h1]
  unfold blockBellWeight
  simp_rw [hwt_ite]
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    have hpow := pow_sub_mul_pow hkD
    nlinarith
  · unfold bellBlockSlice
    rw [← Fintype.prod_prod_type (fun p : Fin (2 ^ (D - k)) × (Fin D × Fin (2 ^ k)) =>
      if P (p.2.1, mkWire hkD p.1 p.2.2) = .bI then (1 : ℝ) else δ)]
    exact Equiv.prod_comp (locBlockEquiv hkD)
      (fun loc : Fin D × Fin (2 ^ D) => if P loc = .bI then (1 : ℝ) else δ)

/-- Global `n = 2^D`-wire propagated circuit output ket for a global Bell configuration `P`. -/
def abnCircuitOutVec (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D)
    (P : Fin D × Fin (2 ^ D) → ABNBellLabel) (y : ABNOut (2 ^ D)) : ℂ :=
  ∏ r : Fin (2 ^ (D - k)),
    blockBellCircuitVec k hk1 D (bellBlockSlice hkD P r) (blockSlice hkD y r)

theorem isUnitVec_abnCircuitOutVec (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D)
    (P : Fin D × Fin (2 ^ D) → ABNBellLabel) :
    IsUnitVec (abnCircuitOutVec D k hk1 hkD P) := by
  unfold IsUnitVec
  rw [← Equiv.sum_comp (outBlockEquiv hkD).symm]
  have hpt : ∀ fy : Fin (2 ^ (D - k)) → TreeBits k,
      ‖abnCircuitOutVec D k hk1 hkD P ((outBlockEquiv hkD).symm fy)‖ ^ 2 =
        ∏ r : Fin (2 ^ (D - k)),
          ‖blockBellCircuitVec k hk1 D (bellBlockSlice hkD P r) (fy r)‖ ^ 2 := by
    intro fy
    unfold abnCircuitOutVec
    have hy : blockSlice hkD ((outBlockEquiv hkD).symm fy) = fy :=
      (outBlockEquiv hkD).apply_symm_apply fy
    rw [hy, norm_prod, ← Finset.prod_pow]
  simp_rw [hpt]
  rw [← Fintype.prod_sum
    (fun r yr => ‖blockBellCircuitVec k hk1 D (bellBlockSlice hkD P r) yr‖ ^ 2)]
  have h1 : ∀ r : Fin (2 ^ (D - k)),
      (∑ yr : TreeBits k,
        ‖blockBellCircuitVec k hk1 D (bellBlockSlice hkD P r) yr‖ ^ 2) = 1 :=
    fun r => isUnitVec_blockBellCircuitVec k hk1 D (bellBlockSlice hkD P r)
  simp_rw [h1]
  simp

theorem abnGroundState_eq_globalBellSum (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    (b : ABNBulk (2 ^ D) D) (y : ABNOut (2 ^ D)) :
    abnGroundState D k hk1 hkD δ (b, y) =
      ∑ P : Fin D × Fin (2 ^ D) → ABNBellLabel,
        ((blockBellWeight δ P : ℝ) : ℂ) * blockBulkBellVec P b *
          abnCircuitOutVec D k hk1 hkD P y := by
  unfold abnGroundState blockGroundState
  dsimp only
  rw [Fintype.prod_sum]
  rw [← Equiv.sum_comp (bellBlockEquiv hkD)]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hsplit :
      (∏ r : Fin (2 ^ (D - k)),
        ((blockBellWeight δ (bellBlockEquiv hkD P r) : ℝ) : ℂ) *
          blockBulkBellVec (bellBlockEquiv hkD P r) (blockBulkSlice hkD b r) *
          blockBellCircuitVec k hk1 D (bellBlockEquiv hkD P r) (blockSlice hkD y r)) =
      (∏ r : Fin (2 ^ (D - k)), ((blockBellWeight δ (bellBlockSlice hkD P r) : ℝ) : ℂ)) *
        (∏ r : Fin (2 ^ (D - k)),
          blockBulkBellVec (bellBlockSlice hkD P r) (blockBulkSlice hkD b r)) *
        abnCircuitOutVec D k hk1 hkD P y := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rfl
  rw [hsplit, ← Complex.ofReal_prod, prod_blockBellWeight_slices hkD δ P,
    prod_blockBulkBellVec_slices hkD P b]

/-! ## 3. Exact Labelled Bulk Bell Distribution (`abnRegionBellProj`) -/

theorem prod_dite_mem_eq_attach {α β : Type*} [Fintype α] [DecidableEq α] [CommMonoid β]
    (A : Finset α) (e : ∀ x ∈ A, β) :
    (∏ x : α, if hx : x ∈ A then e x hx else 1) =
      ∏ x : A, e x.1 x.2 := by
  have hsub : (∏ x : α, if hx : x ∈ A then e x hx else 1) =
      ∏ x ∈ A, if hx : x ∈ A then e x hx else 1 := by
    symm
    refine Finset.prod_subset (Finset.subset_univ A) fun x _ hx => ?_
    simp [hx]
  rw [hsub]
  have huniv : (Finset.univ : Finset A) = A.attach := Finset.univ_eq_attach A
  rw [huniv]
  symm
  refine Finset.prod_bij (fun (x : {x // x ∈ A}) _ => x.1)
    (fun x _ => x.2)
    (fun x₁ _ x₂ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, hx⟩, Finset.mem_attach A ⟨x, hx⟩, rfl⟩)
    (fun x _ => ?_)
  simp [x.2]

theorem abnRegionBellProj_mulVec_bulkTerm {n D : ℕ}
    (A : Finset (Fin D × Fin n)) (P₀ : A → ABNBellLabel)
    (Q : Fin D × Fin n → ABNBellLabel) (f : ABNOut n → ℂ)
    (x : ABNSystem n D) :
    (abnRegionBellProj A P₀ *ᵥ (fun z : ABNSystem n D => blockBulkBellVec Q z.1 * f z.2)) x =
      if (∀ loc : A, Q loc.1 = P₀ loc) then
        blockBulkBellVec Q x.1 * f x.2
      else 0 := by
  rcases x with ⟨b, y⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  have hy_collapse : ∀ b' : ABNBulk n D,
      (∑ y' : ABNOut n,
        abnRegionBellProj A P₀ (b, y) (b', y') * (blockBulkBellVec Q b' * f y')) =
      abnRegionBellProj A P₀ (b, y) (b', y) * blockBulkBellVec Q b' * f y := by
    intro b'
    rw [Finset.sum_eq_single y]
    · ring
    · intro y' _ hy'
      have hne : y ≠ y' := Ne.symm hy'
      simp [abnRegionBellProj, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hy_collapse, ← Finset.sum_mul]
  suffices hbulk :
      (∑ b' : ABNBulk n D,
        abnRegionBellProj A P₀ (b, y) (b', y) * blockBulkBellVec Q b') =
      if (∀ loc : A, Q loc.1 = P₀ loc) then blockBulkBellVec Q b else 0 by
    rw [hbulk]
    split_ifs <;> ring
  rw [← Equiv.sum_comp (bulkPairEquiv n D).symm]
  set g₀ := bulkPairEquiv n D b
  have hfactor : ∀ g : Fin D × Fin n → Fin 2 × Fin 2,
      abnRegionBellProj A P₀ (b, y) ((bulkPairEquiv n D).symm g, y) *
        blockBulkBellVec Q ((bulkPairEquiv n D).symm g) =
      ∏ loc : Fin D × Fin n,
        if hloc : loc ∈ A then
          (P₀ ⟨loc, hloc⟩).vec (g₀ loc) * star ((P₀ ⟨loc, hloc⟩).vec (g loc)) *
            (Q loc).vec (g loc)
        else
          if g₀ loc = g loc then (Q loc).vec (g loc) else 0 := by
    intro g
    unfold abnRegionBellProj blockBulkBellVec
    simp only [Matrix.of_apply, true_and]
    have hcond_iff :
        (∀ (ℓ : Fin D) (j : Fin n) (h : Fin 2),
          (ℓ, j) ∉ A → b (ℓ, j, h) = (bulkPairEquiv n D).symm g (ℓ, j, h)) ↔
        (∀ loc : Fin D × Fin n, loc ∉ A → g₀ loc = g loc) := by
      constructor
      · intro h ⟨ℓ, j⟩ hnot
        have h0 := h ℓ j 0 hnot
        have h1 := h ℓ j 1 hnot
        exact Prod.ext h0 h1
      · intro h ℓ j hb hnot
        have hloc := h (ℓ, j) hnot
        fin_cases hb
        · exact congrArg Prod.fst hloc
        · exact congrArg Prod.snd hloc
    have hpair_b : ∀ loc : Fin D × Fin n,
        (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1)) = g₀ loc := fun _ => rfl
    have hpair_g : ∀ loc : Fin D × Fin n,
        ((bulkPairEquiv n D).symm g (loc.1, loc.2, 0),
         (bulkPairEquiv n D).symm g (loc.1, loc.2, 1)) = g loc := fun _ => rfl
    split_ifs with hc'
    · have hc : ∀ loc : Fin D × Fin n, loc ∉ A → g₀ loc = g loc := hcond_iff.mp hc'
      have hA : (∏ loc : A,
          (P₀ loc).vec (b (loc.1.1, loc.1.2, 0), b (loc.1.1, loc.1.2, 1)) *
            star ((P₀ loc).vec ((bulkPairEquiv n D).symm g (loc.1.1, loc.1.2, 0),
              (bulkPairEquiv n D).symm g (loc.1.1, loc.1.2, 1)))) =
          ∏ loc : Fin D × Fin n,
            if hloc : loc ∈ A then
              (P₀ ⟨loc, hloc⟩).vec (g₀ loc) * star ((P₀ ⟨loc, hloc⟩).vec (g loc))
            else 1 := by
        symm
        exact prod_dite_mem_eq_attach A
          (fun loc hloc => (P₀ ⟨loc, hloc⟩).vec (g₀ loc) * star ((P₀ ⟨loc, hloc⟩).vec (g loc)))
      rw [hA, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun loc _ => ?_
      rw [hpair_g loc]
      by_cases hloc : loc ∈ A
      · simp [hloc]
      · simp [hloc, hc loc hloc]
    · have hc : ¬ (∀ loc : Fin D × Fin n, loc ∉ A → g₀ loc = g loc) :=
        fun h => hc' (hcond_iff.mpr h)
      rw [zero_mul]
      have hex : ∃ loc : Fin D × Fin n, loc ∉ A ∧ g₀ loc ≠ g loc := by
        by_contra hall
        apply hc
        intro loc hnot
        by_contra hne
        exact hall ⟨loc, hnot, hne⟩
      rcases hex with ⟨loc₀, hnot₀, hne₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ loc₀) (by simp [hnot₀, hne₀])
  simp_rw [hfactor]
  have hps := (Fintype.prod_sum (fun (loc : Fin D × Fin n) (ab : Fin 2 × Fin 2) =>
    if hloc : loc ∈ A then
      (P₀ ⟨loc, hloc⟩).vec (g₀ loc) * star ((P₀ ⟨loc, hloc⟩).vec ab) * (Q loc).vec ab
    else
      if g₀ loc = ab then (Q loc).vec ab else 0)).symm
  rw [hps]
  have hloc_sum : ∀ loc : Fin D × Fin n,
      (∑ ab : Fin 2 × Fin 2,
        if hloc : loc ∈ A then
          (P₀ ⟨loc, hloc⟩).vec (g₀ loc) * star ((P₀ ⟨loc, hloc⟩).vec ab) * (Q loc).vec ab
        else
          if g₀ loc = ab then (Q loc).vec ab else 0) =
      if hloc : loc ∈ A then
        if Q loc = P₀ ⟨loc, hloc⟩ then (Q loc).vec (g₀ loc) else 0
      else (Q loc).vec (g₀ loc) := by
    intro loc
    by_cases hloc : loc ∈ A
    · simp only [hloc, ↓reduceDIte]
      have hmul : (∑ ab : Fin 2 × Fin 2,
          (P₀ ⟨loc, hloc⟩).vec (g₀ loc) * star ((P₀ ⟨loc, hloc⟩).vec ab) * (Q loc).vec ab) =
          (P₀ ⟨loc, hloc⟩).vec (g₀ loc) *
            ∑ ab : Fin 2 × Fin 2, star ((P₀ ⟨loc, hloc⟩).vec ab) * (Q loc).vec ab := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ab _ => by ring
      rw [hmul, ABNBellLabel.sum_star_vec_mul_vec]
      by_cases hQP : Q loc = P₀ ⟨loc, hloc⟩
      · simp [hQP]
      · simp [Ne.symm hQP, hQP]
    · simp only [hloc, ↓reduceDIte]
      rw [Finset.sum_eq_single (g₀ loc)]
      · simp
      · intro ab _ hab; simp [Ne.symm hab]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hloc_sum]
  split_ifs with hall
  · unfold blockBulkBellVec
    refine Finset.prod_congr rfl fun loc _ => ?_
    by_cases hloc : loc ∈ A
    · simp [hloc, hall ⟨loc, hloc⟩, g₀, bulkPairEquiv]
    · simp [hloc, g₀, bulkPairEquiv]
  · have hex : ∃ loc : A, Q loc.1 ≠ P₀ loc := by
      by_contra hnone
      apply hall
      intro loc
      by_contra hne
      exact hnone ⟨loc, hne⟩
    rcases hex with ⟨⟨loc₀, hloc₀⟩, hne₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ loc₀) (by simp [hloc₀, hne₀])

theorem sum_blockBellWeight_sq_region {n D : ℕ}
    (A : Finset (Fin D × Fin n)) (P₀ : A → ABNBellLabel) (δ : ℝ) :
    (∑ Q : Fin D × Fin n → ABNBellLabel,
      if (∀ loc : A, Q loc.1 = P₀ loc) then (blockBellWeight δ Q) ^ 2 else 0) =
      ((δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card) /
        (1 + 3 * δ ^ 2) ^ A.card := by
  have hpos : 0 < 1 + 3 * δ ^ 2 := by positivity
  have hterm : ∀ Q : Fin D × Fin n → ABNBellLabel,
      (if (∀ loc : A, Q loc.1 = P₀ loc) then (blockBellWeight δ Q) ^ 2 else 0) =
      ∏ loc : Fin D × Fin n,
        ((1 + 3 * δ ^ 2)⁻¹ *
          if hloc : loc ∈ A then
            if Q loc = P₀ ⟨loc, hloc⟩ then (if Q loc = .bI then (1 : ℝ) else δ ^ 2) else 0
          else
            if Q loc = .bI then (1 : ℝ) else δ ^ 2) := by
    intro Q
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    unfold blockBellWeight
    have hsq :
        (((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * n) *
          δ ^ (Finset.univ.filter fun loc : Fin D × Fin n => Q loc ≠ .bI).card) ^ 2 =
        ((1 + 3 * δ ^ 2)⁻¹) ^ (D * n) *
          ∏ loc : Fin D × Fin n, (if Q loc = .bI then (1 : ℝ) else δ ^ 2) := by
      rw [mul_pow, ← pow_mul, mul_comm (D * n) 2, pow_mul, inv_pow, Real.sq_sqrt hpos.le]
      congr 1
      rw [← pow_mul, mul_comm _ 2, pow_mul, Finset.prod_ite, Finset.prod_const_one,
        one_mul, Finset.prod_const]
    split_ifs with hall
    · rw [hsq]
      congr 1
      refine Finset.prod_congr rfl fun loc _ => ?_
      by_cases hloc : loc ∈ A
      · simp [hloc, hall ⟨loc, hloc⟩]
      · simp [hloc]
    · have hex : ∃ loc : A, Q loc.1 ≠ P₀ loc := by
        by_contra hnone
        apply hall; intro loc; by_contra hne; exact hnone ⟨loc, hne⟩
      rcases hex with ⟨⟨loc₀, hloc₀⟩, hne₀⟩
      symm
      rw [mul_eq_zero]
      right
      exact Finset.prod_eq_zero (Finset.mem_univ loc₀) (by simp [hloc₀, hne₀])
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (loc : Fin D × Fin n) (q : ABNBellLabel) =>
    (1 + 3 * δ ^ 2)⁻¹ *
      if hloc : loc ∈ A then
        if q = P₀ ⟨loc, hloc⟩ then (if q = .bI then (1 : ℝ) else δ ^ 2) else 0
      else
        if q = .bI then (1 : ℝ) else δ ^ 2)).symm
  rw [hps]
  have hloc_sum : ∀ loc : Fin D × Fin n,
      (∑ q : ABNBellLabel,
        (1 + 3 * δ ^ 2)⁻¹ *
          if hloc : loc ∈ A then
            if q = P₀ ⟨loc, hloc⟩ then (if q = .bI then (1 : ℝ) else δ ^ 2) else 0
          else
            if q = .bI then (1 : ℝ) else δ ^ 2) =
      if hloc : loc ∈ A then
        (1 + 3 * δ ^ 2)⁻¹ * (if P₀ ⟨loc, hloc⟩ = .bI then (1 : ℝ) else δ ^ 2)
      else 1 := by
    intro loc
    by_cases hloc : loc ∈ A
    · simp only [hloc, ↓reduceDIte, ← Finset.mul_sum]
      rw [Finset.sum_eq_single (P₀ ⟨loc, hloc⟩)]
      · simp
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hloc, ↓reduceDIte, ← Finset.mul_sum]
      have h4 : (∑ q : ABNBellLabel, (if q = .bI then (1 : ℝ) else δ ^ 2)) = 1 + 3 * δ ^ 2 := by
        have huniv : (Finset.univ : Finset ABNBellLabel) = {.bI, .bX, .bXZ, .bZ} := rfl
        rw [huniv]; simp; ring
      rw [h4, inv_mul_cancel₀ hpos.ne']
  simp_rw [hloc_sum]
  rw [prod_dite_mem_eq_attach A
    (fun loc hloc => (1 + 3 * δ ^ 2)⁻¹ * (if P₀ ⟨loc, hloc⟩ = .bI then (1 : ℝ) else δ ^ 2))]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have h1 : (Finset.univ.filter fun loc : A => ¬ (P₀ loc = .bI)) =
      (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI) := rfl
  rw [h1, inv_pow, div_eq_inv_mul]

theorem expVal_abnRegionBellProj_abnGroundState (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    (A : Finset (Fin D × Fin (2 ^ D))) (P₀ : A → ABNBellLabel) :
    expVal (abnRegionBellProj A P₀) (abnGroundState D k hk1 hkD δ) =
      ((δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card) /
        (1 + 3 * δ ^ 2) ^ A.card := by
  have hgs_fun : abnGroundState D k hk1 hkD δ =
      ∑ Q : Fin D × Fin (2 ^ D) → ABNBellLabel,
        fun x : ABNSystem (2 ^ D) D =>
          ((blockBellWeight δ Q : ℝ) : ℂ) *
            (blockBulkBellVec Q x.1 * abnCircuitOutVec D k hk1 hkD Q x.2) := by
    funext ⟨b, y⟩
    rw [abnGroundState_eq_globalBellSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun Q _ => by ring
  have hmulVec :
      abnRegionBellProj A P₀ *ᵥ abnGroundState D k hk1 hkD δ =
      ∑ Q : Fin D × Fin (2 ^ D) → ABNBellLabel,
        fun x : ABNSystem (2 ^ D) D =>
          (if (∀ loc : A, Q loc.1 = P₀ loc) then ((blockBellWeight δ Q : ℝ) : ℂ) else 0) *
            (blockBulkBellVec Q x.1 * abnCircuitOutVec D k hk1 hkD Q x.2) := by
    funext x
    rw [hgs_fun]
    have hlin : ∀ (S : Finset (Fin D × Fin (2 ^ D) → ABNBellLabel))
        (g : (Fin D × Fin (2 ^ D) → ABNBellLabel) → ABNVec (2 ^ D) D),
        (abnRegionBellProj A P₀ *ᵥ ∑ Q ∈ S, g Q) x =
          ∑ Q ∈ S, (abnRegionBellProj A P₀ *ᵥ g Q) x := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | @insert Q s hQ ih =>
          rw [Finset.sum_insert hQ, Matrix.mulVec_add, Pi.add_apply, ih, Finset.sum_insert hQ]
    rw [hlin, Finset.sum_apply]
    refine Finset.sum_congr rfl fun Q _ => ?_
    have hsmul : (fun z : ABNSystem (2 ^ D) D =>
        ((blockBellWeight δ Q : ℝ) : ℂ) *
          (blockBulkBellVec Q z.1 * abnCircuitOutVec D k hk1 hkD Q z.2)) =
        ((blockBellWeight δ Q : ℝ) : ℂ) •
          (fun z : ABNSystem (2 ^ D) D =>
            blockBulkBellVec Q z.1 * abnCircuitOutVec D k hk1 hkD Q z.2) := rfl
    rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      abnRegionBellProj_mulVec_bulkTerm]
    split_ifs <;> ring
  unfold expVal
  rw [hmulVec, hgs_fun]
  simp only [dotProduct, Pi.star_apply, Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  have hswap :
      (∑ b : ABNBulk (2 ^ D) D, ∑ y : ABNOut (2 ^ D),
        star (∑ P : Fin D × Fin (2 ^ D) → ABNBellLabel,
          ((blockBellWeight δ P : ℝ) : ℂ) *
            (blockBulkBellVec P b * abnCircuitOutVec D k hk1 hkD P y)) *
        (∑ Q : Fin D × Fin (2 ^ D) → ABNBellLabel,
          (if (∀ loc : A, Q loc.1 = P₀ loc) then ((blockBellWeight δ Q : ℝ) : ℂ) else 0) *
            (blockBulkBellVec Q b * abnCircuitOutVec D k hk1 hkD Q y))) =
      ∑ P : Fin D × Fin (2 ^ D) → ABNBellLabel,
        ∑ Q : Fin D × Fin (2 ^ D) → ABNBellLabel,
          (star ((blockBellWeight δ P : ℝ) : ℂ) *
            (if (∀ loc : A, Q loc.1 = P₀ loc) then ((blockBellWeight δ Q : ℝ) : ℂ) else 0)) *
          (∑ b : ABNBulk (2 ^ D) D, star (blockBulkBellVec P b) * blockBulkBellVec Q b) *
          (∑ y : ABNOut (2 ^ D),
            star (abnCircuitOutVec D k hk1 hkD P y) * abnCircuitOutVec D k hk1 hkD Q y) := by
    calc (∑ b, ∑ y,
            star (∑ P, ((blockBellWeight δ P : ℝ) : ℂ) *
              (blockBulkBellVec P b * abnCircuitOutVec D k hk1 hkD P y)) *
            (∑ Q, (if (∀ loc : A, Q loc.1 = P₀ loc) then ((blockBellWeight δ Q : ℝ) : ℂ) else 0) *
              (blockBulkBellVec Q b * abnCircuitOutVec D k hk1 hkD Q y)))
        = ∑ b, ∑ y, ∑ P, ∑ Q,
            (star ((blockBellWeight δ P : ℝ) : ℂ) *
              (if (∀ loc : A, Q loc.1 = P₀ loc) then ((blockBellWeight δ Q : ℝ) : ℂ) else 0)) *
            (star (blockBulkBellVec P b) * blockBulkBellVec Q b) *
            (star (abnCircuitOutVec D k hk1 hkD P y) * abnCircuitOutVec D k hk1 hkD Q y) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Q _ => ?_
            simp only [star_mul]
            ring
      _ = ∑ P, ∑ Q, ∑ b, ∑ y,
            (star ((blockBellWeight δ P : ℝ) : ℂ) *
              (if (∀ loc : A, Q loc.1 = P₀ loc) then ((blockBellWeight δ Q : ℝ) : ℂ) else 0)) *
            (star (blockBulkBellVec P b) * blockBulkBellVec Q b) *
            (star (abnCircuitOutVec D k hk1 hkD P y) * abnCircuitOutVec D k hk1 hkD Q y) := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = _ := by
            refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
            simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc]
            rw [← Finset.sum_mul]
            ring
  rw [hswap]
  simp_rw [sum_star_blockBulkBellVec_mul]
  have hdiag :
      (∑ P : Fin D × Fin (2 ^ D) → ABNBellLabel,
        ∑ Q : Fin D × Fin (2 ^ D) → ABNBellLabel,
          (star ((blockBellWeight δ P : ℝ) : ℂ) *
            (if (∀ loc : A, Q loc.1 = P₀ loc) then ((blockBellWeight δ Q : ℝ) : ℂ) else 0)) *
          (if P = Q then (1 : ℂ) else 0) *
          (∑ y : ABNOut (2 ^ D),
            star (abnCircuitOutVec D k hk1 hkD P y) * abnCircuitOutVec D k hk1 hkD Q y)) =
      ∑ Q : Fin D × Fin (2 ^ D) → ABNBellLabel,
        ((if (∀ loc : A, Q loc.1 = P₀ loc) then (blockBellWeight δ Q) ^ 2 else 0 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_eq_single Q]
    · have hunit := isUnitVec_abnCircuitOutVec D k hk1 hkD Q
      unfold IsUnitVec at hunit
      have hy : (∑ y : ABNOut (2 ^ D),
          star (abnCircuitOutVec D k hk1 hkD Q y) * abnCircuitOutVec D k hk1 hkD Q y) = 1 := by
        have heq : ∀ y : ABNOut (2 ^ D),
            star (abnCircuitOutVec D k hk1 hkD Q y) * abnCircuitOutVec D k hk1 hkD Q y =
            ((‖abnCircuitOutVec D k hk1 hkD Q y‖ ^ 2 : ℝ) : ℂ) := by
          intro y
          rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
        simp_rw [heq, ← Complex.ofReal_sum, hunit, Complex.ofReal_one]
      rw [hy]
      simp only [ ↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal]
      split_ifs <;> push_cast <;> ring
    · intro Q' _ hQ'; simp [Ne.symm hQ']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiag, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact sum_blockBellWeight_sq_region A P₀ δ

theorem expVal_abnRegionBellProj_abnFlipState (D k B : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    (A : Finset (Fin D × Fin (2 ^ D))) (P₀ : A → ABNBellLabel) :
    expVal (abnRegionBellProj A P₀) (abnFlipState D k B hk1 hkD δ) =
      ((δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card) /
        (1 + 3 * δ ^ 2) ^ A.card := by
  rw [expVal_abnFlipState_eq_of_isOutDiag hk1 hkD δ (isOutDiag_abnRegionBellProj A P₀)]
  exact expVal_abnRegionBellProj_abnGroundState D k hk1 hkD δ A P₀

/-! ## 4. Exponential Tail Bounds for `abnHLow` (Section 8) and High-Fault Block Weights -/

theorem exp_half_le_sixteen_ninths : Real.exp (1 / 2) ≤ 16 / 9 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
    have := Real.add_one_le_exp (-1 / 4 : ℝ)
    linarith
  have hexp_pos : 0 < Real.exp (1 / 4) := Real.exp_pos _
  have hprod : Real.exp (-1 / 4) * Real.exp (1 / 4) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 : (3 / 4 : ℝ) * Real.exp (1 / 4) ≤ 1 := by nlinarith
  have h3 : Real.exp (1 / 4) ≤ 4 / 3 := by linarith
  have h4 : Real.exp (1 / 2) = Real.exp (1 / 4) * Real.exp (1 / 4) := by
    rw [← Real.exp_add]; norm_num
  rw [h4]
  nlinarith

theorem sum_bell_pow_card {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (∑ P : α → ABNBellLabel, c ^ (Finset.univ.filter fun x : α => P x ≠ .bI).card) =
      (1 + 3 * c) ^ Fintype.card α := by
  have hterm : ∀ P : α → ABNBellLabel,
      c ^ (Finset.univ.filter fun x : α => P x ≠ .bI).card =
        ∏ x : α, (if P x = .bI then (1 : ℝ) else c) := by
    intro P
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (_ : α) (p : ABNBellLabel) =>
    if p = .bI then (1 : ℝ) else c)).symm
  rw [hps]
  have hloc : (∑ p : ABNBellLabel, (if p = .bI then (1 : ℝ) else c)) = 1 + 3 * c := by
    have huniv : (Finset.univ : Finset ABNBellLabel) = {.bI, .bX, .bXZ, .bZ} := rfl
    rw [huniv]; simp; ring
  simp_rw [hloc]
  rw [Finset.prod_const, Finset.card_univ]

theorem expVal_abnRegionHighWeightProj_bounds (D k B : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    (A : Finset (Fin D × Fin (2 ^ D))) (τ : ℕ)
    (hA : 6 * δ ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) :
    0 ≤ expVal (abnRegionHighWeightProj A τ) (abnFlipState D k B hk1 hkD δ) ∧
      expVal (abnRegionHighWeightProj A τ) (abnFlipState D k B hk1 hkD δ) ≤ (8 / 9 : ℝ) ^ τ := by
  unfold abnRegionHighWeightProj
  rw [expVal_sum]
  have hpt : ∀ P₀ : A → ABNBellLabel,
      expVal (if τ ≤ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card then
          abnRegionBellProj A P₀ else 0) (abnFlipState D k B hk1 hkD δ) =
      if τ ≤ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card then
        ((δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card) /
          (1 + 3 * δ ^ 2) ^ A.card
      else 0 := by
    intro P₀
    split_ifs
    · exact expVal_abnRegionBellProj_abnFlipState D k B hk1 hkD δ A P₀
    · exact expVal_zero _
  simp_rw [hpt]
  refine ⟨Finset.sum_nonneg fun P₀ _ => by split_ifs <;> positivity, ?_⟩
  have hpos : 0 < (1 + 3 * δ ^ 2) ^ A.card := by positivity
  have hle_tilt : ∀ P₀ : A → ABNBellLabel,
      (if τ ≤ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card then
        ((δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card) /
          (1 + 3 * δ ^ 2) ^ A.card
      else 0) ≤
      ((1 / 2 : ℝ) ^ τ / (1 + 3 * δ ^ 2) ^ A.card) *
        (2 * δ ^ 2) ^ (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card := by
    intro P₀
    set w := (Finset.univ.filter fun loc : A => P₀ loc ≠ .bI).card
    split_ifs with hτ
    · rw [mul_pow]
      have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ w := by
        have hpow : (2 : ℝ) ^ τ ≤ (2 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hτ
        have hinv : (1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ τ = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 : ℝ) = (1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ τ := hinv.symm
          _ ≤ (1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ w := by gcongr
      have hbase : 0 ≤ (δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ A.card := by positivity
      calc (δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ A.card
          = 1 * ((δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ A.card) := (one_mul _).symm
        _ ≤ ((1 / 2 : ℝ) ^ τ * (2 : ℝ) ^ w) * ((δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ A.card) :=
            mul_le_mul_of_nonneg_right h2 hbase
        _ = ((1 / 2 : ℝ) ^ τ / (1 + 3 * δ ^ 2) ^ A.card) * (2 ^ w * (δ ^ 2) ^ w) := by ring
    · positivity
  refine (Finset.sum_le_sum fun P₀ _ => hle_tilt P₀).trans ?_
  rw [← Finset.mul_sum, sum_bell_pow_card (2 * δ ^ 2), Fintype.card_coe]
  have h16 : 1 + 3 * (2 * δ ^ 2) = 1 + 6 * δ ^ 2 := by ring
  rw [h16]
  have hratio_le : (1 + 6 * δ ^ 2) / (1 + 3 * δ ^ 2) ≤ Real.exp (3 * δ ^ 2) := by
    have hden : 0 < 1 + 3 * δ ^ 2 := by positivity
    have h1 : (1 + 6 * δ ^ 2) / (1 + 3 * δ ^ 2) ≤ 1 + 3 * δ ^ 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (δ ^ 2)]
    have h2 : 1 + 3 * δ ^ 2 ≤ Real.exp (3 * δ ^ 2) := by
      have := Real.add_one_le_exp (3 * δ ^ 2)
      linarith
    exact h1.trans h2
  have hpow_le : ((1 + 6 * δ ^ 2) ^ A.card) / ((1 + 3 * δ ^ 2) ^ A.card) ≤
      (16 / 9 : ℝ) ^ τ := by
    rw [← div_pow]
    have hnn : 0 ≤ (1 + 6 * δ ^ 2) / (1 + 3 * δ ^ 2) := by positivity
    calc ((1 + 6 * δ ^ 2) / (1 + 3 * δ ^ 2)) ^ A.card
        ≤ (Real.exp (3 * δ ^ 2)) ^ A.card := pow_le_pow_left₀ hnn hratio_le A.card
      _ = Real.exp ((A.card : ℝ) * (3 * δ ^ 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((τ : ℝ) * (1 / 2)) := by
          apply Real.exp_le_exp.mpr
          linarith
      _ = (Real.exp (1 / 2)) ^ τ := by rw [Real.exp_nat_mul]
      _ ≤ (16 / 9 : ℝ) ^ τ :=
          pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_sixteen_ninths τ
  calc ((1 / 2 : ℝ) ^ τ / (1 + 3 * δ ^ 2) ^ A.card) * (1 + 6 * δ ^ 2) ^ A.card
      = (1 / 2 : ℝ) ^ τ * (((1 + 6 * δ ^ 2) ^ A.card) / ((1 + 3 * δ ^ 2) ^ A.card)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ τ * (16 / 9 : ℝ) ^ τ := by gcongr
    _ = (8 / 9 : ℝ) ^ τ := by rw [← mul_pow]; norm_num

theorem expVal_abnHLow_bounds (D k B : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ)
    (hreg : ∀ A ∈ regions, 6 * δ ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) :
    0 ≤ expVal (abnHLow regions τ) (abnFlipState D k B hk1 hkD δ) ∧
      expVal (abnHLow regions τ) (abnFlipState D k B hk1 hkD δ) ≤ (8 / 9 : ℝ) ^ τ := by
  have hlist_gen : ∀ (L : List (Finset (Fin D × Fin (2 ^ D)))),
      (∀ A ∈ L, 6 * δ ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) →
      0 ≤ (L.map (fun A =>
            expVal (abnRegionHighWeightProj A τ) (abnFlipState D k B hk1 hkD δ))).sum ∧
      (L.map (fun A =>
        expVal (abnRegionHighWeightProj A τ) (abnFlipState D k B hk1 hkD δ))).sum ≤
        (L.length : ℝ) * (8 / 9 : ℝ) ^ τ := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons A As ih =>
        intro hL
        have hA := expVal_abnRegionHighWeightProj_bounds D k B hk1 hkD δ A τ
          (hL A List.mem_cons_self)
        have ih' := ih (fun C hC => hL C (List.mem_cons_of_mem A hC))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        refine ⟨by linarith [hA.1, ih'.1], by linarith [hA.2, ih'.2]⟩
  unfold abnHLow
  split_ifs with hlen
  · rw [expVal_zero]
    exact ⟨le_refl 0, by positivity⟩
  · rw [expVal_real_smul, expVal_list_sum, List.map_map]
    have hpos_len : (0 : ℝ) < (regions.length : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hlen
    have hlist := hlist_gen regions hreg
    refine ⟨mul_nonneg (by positivity) hlist.1, ?_⟩
    calc (1 / (regions.length : ℝ)) *
          (regions.map (fun A =>
            expVal (abnRegionHighWeightProj A τ) (abnFlipState D k B hk1 hkD δ))).sum
        ≤ (1 / (regions.length : ℝ)) * ((regions.length : ℝ) * (8 / 9 : ℝ) ^ τ) :=
          mul_le_mul_of_nonneg_left hlist.2 (by positivity)
      _ = (8 / 9 : ℝ) ^ τ := by field_simp [hpos_len.ne']

/-- Small-`δ` generating-function tail bound for single-block Bell weights:
whenever `0 < δ`, `1 ≤ D * m`, and `6 * (D * m) * δ^2 ≤ 1`, the total probability weight on
configurations `P : Fin D × Fin m → ABNBellLabel` with `M ≤ |P|` is at most
`2 * (6 * (D * m) * δ^2)^M`. -/
theorem sum_blockBellWeight_sq_filter_le {m D : ℕ} (M : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hDm : 1 ≤ D * m) (hsmall : 6 * ((D * m : ℝ)) * δ ^ 2 ≤ 1) :
    (∑ P : Fin D × Fin m → ABNBellLabel,
      if M ≤ (Finset.univ.filter fun loc : Fin D × Fin m => P loc ≠ .bI).card then
        (blockBellWeight δ P) ^ 2
      else 0) ≤
      2 * (6 * ((D * m : ℝ)) * δ ^ 2) ^ M := by
  set η : ℝ := 6 * ((D * m : ℝ)) * δ ^ 2
  have hDm_pos : (0 : ℝ) < ((D * m : ℝ)) := by exact_mod_cast hDm
  have hη_pos : 0 < η := by positivity
  set z : ℝ := η⁻¹
  have hz_ge : 1 ≤ z := by
    dsimp [z]
    rw [le_inv_comm₀ zero_lt_one hη_pos, inv_one]
    exact hsmall
  have hden_pos : 0 < 1 + 3 * δ ^ 2 := by positivity
  have hwt_sq : ∀ P : Fin D × Fin m → ABNBellLabel,
      (blockBellWeight δ P) ^ 2 =
        ((δ ^ 2) ^ (Finset.univ.filter fun loc : Fin D × Fin m => P loc ≠ .bI).card) /
          (1 + 3 * δ ^ 2) ^ (D * m) := by
    intro P
    unfold blockBellWeight
    set N := D * m
    set w := (Finset.univ.filter fun loc : Fin D × Fin m => P loc ≠ .bI).card
    have h1 : (((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ N) ^ 2 = ((1 + 3 * δ ^ 2) ^ N)⁻¹ := by
      rw [← pow_mul, mul_comm N 2, pow_mul, inv_pow, Real.sq_sqrt hden_pos.le, inv_pow]
    have h2 : (δ ^ w) ^ 2 = (δ ^ 2) ^ w := by
      rw [← pow_mul, mul_comm w 2, pow_mul]
    rw [mul_pow, h1, h2, div_eq_inv_mul]
  have hle_tilt : ∀ P : Fin D × Fin m → ABNBellLabel,
      (if M ≤ (Finset.univ.filter fun loc : Fin D × Fin m => P loc ≠ .bI).card then
        (blockBellWeight δ P) ^ 2
      else 0) ≤
      (η ^ M / (1 + 3 * δ ^ 2) ^ (D * m)) *
        (z * δ ^ 2) ^ (Finset.univ.filter fun loc : Fin D × Fin m => P loc ≠ .bI).card := by
    intro P
    set w := (Finset.univ.filter fun loc : Fin D × Fin m => P loc ≠ .bI).card
    split_ifs with hM
    · rw [hwt_sq P, mul_pow z (δ ^ 2) w]
      have hz_pow : (1 : ℝ) ≤ η ^ M * z ^ w := by
        have hp : z ^ M ≤ z ^ w := pow_le_pow_right₀ hz_ge hM
        have hinv : η ^ M * z ^ M = 1 := by
          dsimp [z]; rw [← mul_pow, mul_inv_cancel₀ hη_pos.ne', one_pow]
        calc (1 : ℝ) = η ^ M * z ^ M := hinv.symm
          _ ≤ η ^ M * z ^ w := by gcongr
      have hbase : 0 ≤ (δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ (D * m) := by positivity
      calc (δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ (D * m)
          = 1 * ((δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ (D * m)) := (one_mul _).symm
        _ ≤ (η ^ M * z ^ w) * ((δ ^ 2) ^ w / (1 + 3 * δ ^ 2) ^ (D * m)) :=
            mul_le_mul_of_nonneg_right hz_pow hbase
        _ = (η ^ M / (1 + 3 * δ ^ 2) ^ (D * m)) * (z ^ w * (δ ^ 2) ^ w) := by ring
    · positivity
  refine (Finset.sum_le_sum fun P _ => hle_tilt P).trans ?_
  rw [← Finset.mul_sum, sum_bell_pow_card (z * δ ^ 2), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  have h3z : 3 * (z * δ ^ 2) = (2 * ((D * m : ℝ)))⁻¹ := by
    dsimp [z, η]
    have hδ_ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
    field_simp [hDm_pos.ne', hδ_ne]
    ring
  rw [h3z]
  have hden_ge_one : (1 : ℝ) ≤ (1 + 3 * δ ^ 2) ^ (D * m) :=
    one_le_pow₀ (by linarith [sq_nonneg δ])
  have h1 : (1 + (2 * ((D * m : ℝ)))⁻¹) ^ (D * m) ≤ 2 := by
    have hexp : 1 + (2 * ((D * m : ℝ)))⁻¹ ≤ Real.exp ((2 * ((D * m : ℝ)))⁻¹) := by
      have := Real.add_one_le_exp ((2 * ((D * m : ℝ)))⁻¹)
      linarith
    have hcast : (((D * m : ℕ) : ℝ)) = ((D * m : ℝ)) := by push_cast; rfl
    calc (1 + (2 * ((D * m : ℝ)))⁻¹) ^ (D * m)
        ≤ (Real.exp ((2 * ((D * m : ℝ)))⁻¹)) ^ (D * m) :=
          pow_le_pow_left₀ (by positivity) hexp (D * m)
      _ = Real.exp ((((D * m : ℕ) : ℝ)) * (2 * ((D * m : ℝ)))⁻¹) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (1 / 2) := by
          rw [hcast]
          congr 1
          have hne : ((D * m : ℝ)) ≠ 0 := hDm_pos.ne'
          field_simp [hne]
          exact div_self hne
      _ ≤ 16 / 9 := exp_half_le_sixteen_ninths
      _ ≤ 2 := by norm_num
  have hdiv : ((1 + (2 * ((D * m : ℝ)))⁻¹) ^ (D * m)) / (1 + 3 * δ ^ 2) ^ (D * m) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 + (2 * ((D * m : ℝ)))⁻¹) ^ (D * m)
        ≤ 2 := h1
      _ = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * (1 + 3 * δ ^ 2) ^ (D * m) := by gcongr
  calc (η ^ M / (1 + 3 * δ ^ 2) ^ (D * m)) * (1 + (2 * ((D * m : ℝ)))⁻¹) ^ (D * m)
      = (((1 + (2 * ((D * m : ℝ)))⁻¹) ^ (D * m)) / (1 + 3 * δ ^ 2) ^ (D * m)) * η ^ M := by ring
    _ ≤ 2 * η ^ M := by gcongr

end

end TruthMines.Results.ABN24SuperpolynomialBarrier
