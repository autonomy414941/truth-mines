module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory.Pushforward

@[expose] public section

/-!
# Graded Kasparov Bimodules and the Abelian Group `KK(A, B)`

This file defines $\mathbb{Z}/2$-graded Hilbert $C^*$-modules (encoded via a self-adjoint unitary
grading operator $\gamma$), Kasparov $(A, B)$-bimodules $(E, \gamma, \phi, F)$ over a non-unital
$C^*$-algebra $A$ and a $\sigma$-unital $C^*$-algebra $B$, direct sums, grading reversal,
degenerate bimodules, unitary equivalence, and Kasparov homotopy equivalence via $C([0,1], B)$
(Kasparov 1980; Blackadar §§17–18; Jensen–Thomsen Ch. 2).

Main results:
- `homotopic_refl`, `homotopic_symm`, `homotopic_trans`: Kasparov homotopy is an equivalence
  relation (using `PathMod`, time reversal, and `Glue`).
- `homotopic_zero_of_isDegenerate`: degenerate bimodules are homotopic to $0$ (using
  `HalfOpenPathMod`).
- `homotopic_add_neg_zero`: $E \oplus (-E) \sim_h 0$ via the rotation path
  $\cos(\frac{\pi t}{2})(F \oplus -F) + \sin(\frac{\pi t}{2})\begin{pmatrix}0&1\\1&0\end{pmatrix}$.
- `instAddCommGroupKK`: the abelian group `KK A B` (`AddCommGroup`).
- `KK.pushforward`, `KK.pushforward_id`, `KK.pushforward_comp`,
  `KK.pushforward_eq_of_homotopic`: covariant functoriality and homotopy invariance in $B$.
- `KK.pullback`, `KK.pullback_id`, `KK.pullback_comp`,
  `KK.pullback_eq_of_homotopic`: contravariant functoriality and homotopy invariance in $A$.
- `KK.pushforward_pullback`: compatibility of pushforward and pullback.
-/

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory

universe u u' v

/-! ### Auxiliary Hilbert module constructions -/

section Aux

/-- The zero Hilbert `B`-module in universe `v`. -/
structure ZeroMod (B : Type v) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] : Type v where
  mk ::

namespace ZeroMod

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

instance : Subsingleton (ZeroMod B) := ⟨fun ⟨⟩ ⟨⟩ => rfl⟩

instance : NormedAddCommGroup (ZeroMod B) where
  add _ _ := ⟨⟩
  zero := ⟨⟩
  neg _ := ⟨⟩
  sub _ _ := ⟨⟩
  nsmul _ _ := ⟨⟩
  zsmul _ _ := ⟨⟩
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl
  dist _ _ := 0
  dist_self _ := rfl
  dist_comm _ _ := rfl
  dist_triangle _ _ _ := by norm_num
  eq_of_dist_eq_zero _ := Subsingleton.elim _ _
  norm _ := 0
  dist_eq _ _ := by norm_num

instance : NormedSpace ℂ (ZeroMod B) where
  smul _ _ := ⟨⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl
  norm_smul_le _ _ := by change (0 : ℝ) ≤ _ * 0; simp

instance : CompleteSpace (ZeroMod B) :=
  ⟨fun {f} _ => ⟨⟨⟩, Metric.tendsto_nhds.mpr fun ε hε =>
    Filter.Eventually.of_forall fun _ => by simpa [dist_eq_norm] using hε⟩⟩

instance : SMul Bᵐᵒᵖ (ZeroMod B) where
  smul _ _ := ⟨⟩

instance : Inner Bᵐᵒᵖ (ZeroMod B) where
  inner _ _ := 0

instance : CStarModule Bᵐᵒᵖ (ZeroMod B) where
  inner_add_right := by simp [inner]
  inner_self_nonneg := by simp [inner]
  inner_self := ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  inner_op_smul_right := by simp [inner]
  inner_smul_right_complex := by simp [inner]
  star_inner := by simp [inner]
  norm_eq_sqrt_norm_inner_self _ := by change (0 : ℝ) = √‖(0 : Bᵐᵒᵖ)‖; simp

lemma countablyGenerated : CountablyGenerated B (ZeroMod B) :=
  ⟨fun _ => ⟨⟩, fun x => by
    have : x = ⟨⟩ := Subsingleton.elim _ _
    rw [this]; exact subset_closure (Submodule.subset_span ⟨0, 0, rfl⟩)⟩

end ZeroMod

section DirectSumHelpers

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {E₁ E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]

/-- The flip operator `[[0, 1], [1, 0]]` on `E ⊕ E`. -/
def swapOp {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] :
    Adjointable B (DirectSumMod B E E) (DirectSumMod B E E) where
  toFun p := (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).symm
    ((WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2, (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1)
  adjointFun p := (WithCStarModule.equiv Bᵐᵒᵖ (E × E)).symm
    ((WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2, (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1)
  inner_map_left p q := by
    simp only [innerR, WithCStarModule.prod_inner]
    rw [add_comm]; rfl

@[simp]
lemma swapOp_adj {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] :
    (swapOp (B := B) (E := E)).adj = swapOp (B := B) (E := E) :=
  Adjointable.ext fun _ => rfl

@[simp]
lemma swapOp_comp_self {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] :
    (swapOp (B := B) (E := E)).comp (swapOp (B := B) (E := E)) =
      Adjointable.id B (DirectSumMod B E E) :=
  Adjointable.ext fun _ => rfl

@[simp]
lemma diagOp_fst (S : Adjointable B E₁ E₁) (T : Adjointable B E₂ E₂)
    (p : DirectSumMod B E₁ E₂) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) (diagOp S T p)).1 =
      S (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).1 := by
  simp [diagOp, blockOp]

@[simp]
lemma diagOp_snd (S : Adjointable B E₁ E₁) (T : Adjointable B E₂ E₂)
    (p : DirectSumMod B E₁ E₂) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) (diagOp S T p)).2 =
      T (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂) p).2 := by
  simp [diagOp, blockOp]

@[simp]
lemma swapOp_fst {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] (p : DirectSumMod B E E) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E × E) (swapOp (B := B) (E := E) p)).1 =
      (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).2 := rfl

@[simp]
lemma swapOp_snd {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] (p : DirectSumMod B E E) :
    (WithCStarModule.equiv Bᵐᵒᵖ (E × E) (swapOp (B := B) (E := E) p)).2 =
      (WithCStarModule.equiv Bᵐᵒᵖ (E × E) p).1 := rfl

lemma swapOp_comp_diagOp {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    (S T : Adjointable B E E) :
    (swapOp (B := B) (E := E)).comp (diagOp S T) =
      (diagOp T S).comp (swapOp (B := B) (E := E)) :=
  Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
    ((diagOp_snd S T p).trans (diagOp_fst T S (swapOp p)).symm)
    ((diagOp_fst S T p).trans (diagOp_snd T S (swapOp p)).symm))

/-- Compactness of `diagOp K₁ K₂` from compactness of `K₁` and `K₂`. -/
lemma diagOp_mem_compact [CompleteSpace E₁] [CompleteSpace E₂]
    {K₁ : Adjointable B E₁ E₁} {K₂ : Adjointable B E₂ E₂}
    (h₁ : K₁ ∈ compactClosedStarIdeal B E₁)
    (h₂ : K₂ ∈ compactClosedStarIdeal B E₂) :
    diagOp K₁ K₂ ∈ compactClosedStarIdeal B (DirectSumMod B E₁ E₂) := by
  have heq : diagOp K₁ K₂ =
      ((inlOp B E₁ E₂).comp K₁).comp (inlOp B E₁ E₂).adj +
      ((inrOp B E₁ E₂).comp K₂).comp (inrOp B E₁ E₂).adj :=
    Adjointable.ext fun p => by
      apply (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).injective
      ext <;> simp [diagOp, blockOp, inlOp, inrOp]
  rw [heq]
  exact (compactClosedStarIdeal B (DirectSumMod B E₁ E₂)).add_mem
    (comp_compact_comp_mem (inlOp B E₁ E₂) h₁ (inlOp B E₁ E₂).adj)
    (comp_compact_comp_mem (inrOp B E₁ E₂) h₂ (inrOp B E₁ E₂).adj)

lemma diagOp_adj (S : Adjointable B E₁ E₁) (T : Adjointable B E₂ E₂) :
    (diagOp S T).adj = diagOp S.adj T.adj :=
  Adjointable.ext fun _ => rfl

lemma diagOp_comp (S₁ S₂ : Adjointable B E₁ E₁) (T₁ T₂ : Adjointable B E₂ E₂) :
    (diagOp S₁ T₁).comp (diagOp S₂ T₂) = diagOp (S₁.comp S₂) (T₁.comp T₂) :=
  Adjointable.ext fun _ => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by simp [diagOp, blockOp]) (by simp [diagOp, blockOp]))

lemma diagOp_add (S₁ S₂ : Adjointable B E₁ E₁) (T₁ T₂ : Adjointable B E₂ E₂) :
    diagOp (S₁ + S₂) (T₁ + T₂) = diagOp S₁ T₁ + diagOp S₂ T₂ :=
  Adjointable.ext fun _ => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by simp [diagOp, blockOp]) (by simp [diagOp, blockOp]))

lemma diagOp_sub (S₁ S₂ : Adjointable B E₁ E₁) (T₁ T₂ : Adjointable B E₂ E₂) :
    diagOp (S₁ - S₂) (T₁ - T₂) = diagOp S₁ T₁ - diagOp S₂ T₂ :=
  Adjointable.ext fun _ => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by simp [diagOp, blockOp]) (by simp [diagOp, blockOp]))

lemma diagOp_id :
    diagOp (Adjointable.id B E₁) (Adjointable.id B E₂) =
      Adjointable.id B (DirectSumMod B E₁ E₂) :=
  Adjointable.ext fun _ => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by simp [diagOp, blockOp]) (by simp [diagOp, blockOp]))

lemma diagOp_neg (S : Adjointable B E₁ E₁) (T : Adjointable B E₂ E₂) :
    diagOp (-S) (-T) = -diagOp S T :=
  Adjointable.ext fun _ => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by simp [diagOp, blockOp]) (by simp [diagOp, blockOp]))

lemma diagOp_zero :
    diagOp (0 : Adjointable B E₁ E₁) (0 : Adjointable B E₂ E₂) = 0 :=
  Adjointable.ext fun _ => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by simp [diagOp, blockOp]) (by simp [diagOp, blockOp]))

lemma diagOp_smul (c : ℂ) (S : Adjointable B E₁ E₁) (T : Adjointable B E₂ E₂) :
    diagOp (c • S) (c • T) = c • diagOp S T :=
  Adjointable.ext fun _ => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by simp [diagOp, blockOp]) (by simp [diagOp, blockOp]))

/-- Symmetry unitary `E₁ ⊕ E₂ ≃ E₂ ⊕ E₁`. -/
def directSumCommEquiv :
    AdjointableEquiv B (DirectSumMod B E₁ E₂) (DirectSumMod B E₂ E₁) where
  toAdjointable :=
    { toFun := fun p => (WithCStarModule.equiv Bᵐᵒᵖ (E₂ × E₁)).symm (p.snd, p.fst)
      adjointFun := fun p => (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).symm (p.snd, p.fst)
      inner_map_left := fun p q => by
        simp only [innerR, WithCStarModule.prod_inner]
        rw [add_comm]; rfl }
  adj_comp_self := Adjointable.ext fun _ => rfl
  self_comp_adj := Adjointable.ext fun _ => rfl

/-- Associativity unitary `(E₁ ⊕ E₂) ⊕ E₃ ≃ E₁ ⊕ (E₂ ⊕ E₃)`. -/
def directSumAssocEquiv {E₃ : Type v}
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [SMul Bᵐᵒᵖ E₃] [CStarModule Bᵐᵒᵖ E₃] :
    AdjointableEquiv B (DirectSumMod B (DirectSumMod B E₁ E₂) E₃)
      (DirectSumMod B E₁ (DirectSumMod B E₂ E₃)) where
  toAdjointable :=
    { toFun := fun p => (WithCStarModule.equiv Bᵐᵒᵖ _).symm
        (p.fst.fst, (WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.fst.snd, p.snd))
      adjointFun := fun p => (WithCStarModule.equiv Bᵐᵒᵖ _).symm
        ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (p.fst, p.snd.fst), p.snd.snd)
      inner_map_left := fun p q => by
        simp only [innerR, WithCStarModule.prod_inner]
        rw [add_assoc]; rfl }
  adj_comp_self := Adjointable.ext fun _ => rfl
  self_comp_adj := Adjointable.ext fun _ => rfl

/-- Unitary `E ⊕ 0 ≃ E`. -/
def directSumZeroRightEquiv (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] :
    AdjointableEquiv B (DirectSumMod B E (ZeroMod B)) E where
  toAdjointable :=
    { toFun := fun p => p.fst
      adjointFun := fun x => (WithCStarModule.equiv Bᵐᵒᵖ (E × ZeroMod B)).symm (x, ⟨⟩)
      inner_map_left := fun p x => by
        simp only [innerR, WithCStarModule.prod_inner]
        change (inner Bᵐᵒᵖ p.fst x).unop = (inner Bᵐᵒᵖ p.fst x + (0 : Bᵐᵒᵖ)).unop
        rw [add_zero] }
  adj_comp_self := Adjointable.ext fun p => by
    apply (WithCStarModule.equiv Bᵐᵒᵖ (E × ZeroMod B)).injective
    ext
    · rfl
    · exact Subsingleton.elim _ _
  self_comp_adj := Adjointable.ext fun _ => rfl

/-- Unitary `0 ⊕ E ≃ E`. -/
noncomputable def directSumZeroLeftEquiv (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] :
    AdjointableEquiv B (DirectSumMod B (ZeroMod B) E) E :=
  (directSumCommEquiv (B := B) (E₁ := ZeroMod B) (E₂ := E)).trans (directSumZeroRightEquiv E)

/-- Functorial unitary `E₁ ⊕ E₂ ≃ F₁ ⊕ F₂` from unitaries `E₁ ≃ F₁`, `E₂ ≃ F₂`. -/
def directSumMapEquiv {F₁ F₂ : Type v}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
    (U₁ : AdjointableEquiv B E₁ F₁) (U₂ : AdjointableEquiv B E₂ F₂) :
    AdjointableEquiv B (DirectSumMod B E₁ E₂) (DirectSumMod B F₁ F₂) where
  toAdjointable :=
    { toFun := fun p => (WithCStarModule.equiv Bᵐᵒᵖ (F₁ × F₂)).symm (U₁ p.fst, U₂ p.snd)
      adjointFun := fun p => (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).symm (U₁.symm p.fst, U₂.symm p.snd)
      inner_map_left := fun p q => by
        simp only [innerR, WithCStarModule.prod_inner, MulOpposite.unop_add]
        exact congrArg₂ (· + ·) (U₁.toAdjointable.inner_map_left p.fst q.fst)
          (U₂.toAdjointable.inner_map_left p.snd q.snd) }
  adj_comp_self := Adjointable.ext fun p => by
    apply (WithCStarModule.equiv Bᵐᵒᵖ (E₁ × E₂)).injective
    ext <;> simp [U₁.left_inv, U₂.left_inv]
  self_comp_adj := Adjointable.ext fun p => by
    apply (WithCStarModule.equiv Bᵐᵒᵖ (F₁ × F₂)).injective
    ext <;> simp [U₁.right_inv, U₂.right_inv]

end DirectSumHelpers

/-! ### Path maps and pointwise path operators -/

section PathHelpers

variable {B B' : Type v}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']

/-- Time-reversal `*-`homomorphism on `C([0,1], B)`, sending `f ↦ (t ↦ f (1 - t))`. -/
def reverseHom (B : Type v) [NonUnitalCStarAlgebra B] :
    C(unitInterval, B) →⋆ₙₐ[ℂ] C(unitInterval, B) where
  toFun f := ⟨fun t => f (unitInterval.symm t), f.continuous.comp unitInterval.continuous_symm⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder B'] [StarOrderedRing B'] in
lemma evalHom_comp_reverseHom_zero :
    (evalHom B 0).comp (reverseHom B) = evalHom B 1 := by
  ext f; change f (unitInterval.symm 0) = f 1; rw [unitInterval.symm_zero]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder B'] [StarOrderedRing B'] in
lemma evalHom_comp_reverseHom_one :
    (evalHom B 1).comp (reverseHom B) = evalHom B 0 := by
  ext f; change f (unitInterval.symm 1) = f 0; rw [unitInterval.symm_one]

/-- Post-composition `C([0,1], B) →⋆ₙₐ[ℂ] C([0,1], B')` induced by `ψ : B →⋆ₙₐ[ℂ] B'`. -/
def mapContinuousHom (ψ : B →⋆ₙₐ[ℂ] B') :
    C(unitInterval, B) →⋆ₙₐ[ℂ] C(unitInterval, B') where
  toFun f := ⟨fun t => ψ (f t),
    (AddMonoidHomClass.continuous_of_bound ψ.toNonUnitalAlgHom.toAddMonoidHom 1
      (fun b => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le ψ b)).comp f.continuous⟩
  map_smul' c f := ContinuousMap.ext fun t => map_smul ψ c (f t)
  map_zero' := ContinuousMap.ext fun _ => map_zero ψ
  map_add' f g := ContinuousMap.ext fun t => map_add ψ (f t) (g t)
  map_mul' f g := ContinuousMap.ext fun t => map_mul ψ (f t) (g t)
  map_star' f := ContinuousMap.ext fun t => map_star ψ (f t)

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder B'] [StarOrderedRing B'] in
lemma evalHom_comp_mapContinuousHom (ψ : B →⋆ₙₐ[ℂ] B') (t : unitInterval) :
    (evalHom B' t).comp (mapContinuousHom ψ) = ψ.comp (evalHom B t) := by
  ext f; rfl

lemma pathOp_sub' {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E]
    (f g : C(unitInterval, Adjointable B E E)) :
    PathMod.pathOp (f - g) = PathMod.pathOp f - PathMod.pathOp g :=
  Adjointable.ext fun p => PathMod.ext fun t => by
    change ((f t - g t) (p.toCM t)) = (f t) (p.toCM t) - (g t) (p.toCM t); rfl

lemma pathOp_comp' {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E]
    (f g : C(unitInterval, Adjointable B E E)) :
    PathMod.pathOp (f * g) = (PathMod.pathOp f).comp (PathMod.pathOp g) :=
  Adjointable.ext fun p => PathMod.ext fun t => by simp [PathMod.pathOp_apply]

lemma pathOp_adj' {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E]
    (f : C(unitInterval, Adjointable B E E)) :
    PathMod.pathOp (star f) = (PathMod.pathOp f).adj :=
  Adjointable.ext fun p => PathMod.ext fun t => by simp [PathMod.pathOp_apply]; rfl

lemma pushforward_pathMod_evalEquiv_pathOp {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E]
    (t : unitInterval) (f : C(unitInterval, Adjointable B E E)) :
    (pushforward_pathMod_evalEquiv (B := B) (E := E) t).toAdjointable.comp
        (pushforwardOp (evalHom B t) (PathMod.pathOp f)) =
      (f t).comp (pushforward_pathMod_evalEquiv (B := B) (E := E) t).toAdjointable :=
  adjointable_ext_pushforward (evalHom B t) fun p b => by
    change pushforward_pathMod_evalEquiv (B := B) (E := E) t
        (pushforwardOp (evalHom B t) (PathMod.pathOp f) (pushTmul (evalHom B t) p b)) =
      (f t) (pushforward_pathMod_evalEquiv (B := B) (E := E) t (pushTmul (evalHom B t) p b))
    rw [pushforwardOp_tmul, pushforward_pathMod_evalEquiv_tmul, pushforward_pathMod_evalEquiv_tmul,
      PathMod.pathOp_apply, (f t).map_rsmul]

noncomputable def pushforward_glue_eval0EquivAux
    {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
    (U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 0))) :
    { W : AdjointableEquiv B
        (Pushforward C(unitInterval, B) B (Glue U) (evalHom B 0))
        (Pushforward C(unitInterval, B) B E₁ (evalHom B 0)) //
      ∀ (p : Glue U) (b : B), W (pushTmul (evalHom B 0) p b) = rsmul (fiberMap (B := B) 0 p.fst) b } := by
  let L : Glue U →ₗ[ℂ] B →ₗ[ℂ] Pushforward C(unitInterval, B) B E₁ (evalHom B 0) :=
    { toFun := fun p =>
        { toFun := fun b => rsmul (fiberMap (B := B) 0 p.fst) b
          map_add' := fun _ _ => rsmul_add_right _ _ _
          map_smul' := fun c _ => rsmul_smul_right c _ _ }
      map_add' := fun p q => LinearMap.ext fun b => by
        change rsmul (fiberMap (B := B) 0 (p.fst + q.fst)) b =
          rsmul (fiberMap (B := B) 0 p.fst) b + rsmul (fiberMap (B := B) 0 q.fst) b
        rw [map_add, rsmul_add_left]
      map_smul' := fun c p => LinearMap.ext fun b => by
        change rsmul (fiberMap (B := B) 0 (c • p.fst)) b = _
        rw [map_smul, rsmul_smul_left]; rfl }
  obtain ⟨f, hf_tmul, hf_inner, hf_rsmul⟩ := pushforwardLift (evalHom B 0) L fun p₁ p₂ b₁ b₂ => by
    have hpq : innerR C(unitInterval, B) p₁.fst p₂.fst 1 = innerR C(unitInterval, B) p₁.snd p₂.snd 0 := by
      rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, p₁.compat, p₂.compat]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, innerR_rsmul_left, innerR_rsmul_right,
      innerR_fiberMap, mul_assoc]
    congr 2
    change innerR C(unitInterval, B) p₁.fst p₂.fst 0 =
      Glue.glueCM (innerR C(unitInterval, B) p₁.fst p₂.fst)
        (innerR C(unitInterval, B) p₁.snd p₂.snd) hpq 0
    rw [Glue.glueCM_apply, ite_eq_left (by change (0 : ℝ) ≤ 1 / 2; norm_num)]
    congr 1; exact Subtype.ext (by rw [Glue.clampLeft_val_of_le (by change (0 : ℝ) ≤ 1 / 2; norm_num)]; norm_num)
  refine ⟨equivOfIsometryDenseRange f hf_inner hf_rsmul ?_, hf_tmul⟩
  have hdense : Dense (Submodule.span ℂ { y | ∃ (x : E₁) (b : B), y = pushTmul (evalHom B 0) x b } :
      Set (Pushforward C(unitInterval, B) B E₁ (evalHom B 0))) :=
    dense_span_pushTmul (evalHom B 0)
  have hsub : Submodule.span ℂ { y | ∃ (x : E₁) (b : B), y = pushTmul (evalHom B 0) x b } ≤
      LinearMap.range f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x₁, b, rfl⟩
    obtain ⟨x₂, hx₂⟩ := fiberMap_surjective (B := B) (E := E₂) 0 (U (fiberMap (B := B) 1 x₁))
    let p : Glue U := ⟨x₁, x₂, hx₂.symm⟩
    refine ⟨pushTmul (evalHom B 0) p b, ?_⟩
    rw [hf_tmul]
    change rsmul (fiberMap (B := B) 0 x₁) b = pushTmul (evalHom B 0) x₁ b
    exact (pushTmul_eval_eq_rsmul_fiberMap 0 x₁ b).symm
  exact fun y => closure_mono (fun _ h => hsub h) (hdense y)

/-- Left-endpoint fiber of a glued module `Glue U` is unitarily equivalent to the left-endpoint
fiber of `E₁`. -/
noncomputable def pushforward_glue_eval0Equiv
    {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
    (U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 0))) :
    AdjointableEquiv B
      (Pushforward C(unitInterval, B) B (Glue U) (evalHom B 0))
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 0)) :=
  (pushforward_glue_eval0EquivAux U).1

lemma pushforward_glue_eval0Equiv_tmul
    {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
    (U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 0)))
    (p : Glue U) (b : B) :
    pushforward_glue_eval0Equiv U (pushTmul (evalHom B 0) p b) =
      rsmul (fiberMap (B := B) 0 p.fst) b :=
  (pushforward_glue_eval0EquivAux U).2 p b

noncomputable def pushforward_glue_eval1EquivAux
    {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
    (U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 0))) :
    { W : AdjointableEquiv B
        (Pushforward C(unitInterval, B) B (Glue U) (evalHom B 1))
        (Pushforward C(unitInterval, B) B E₂ (evalHom B 1)) //
      ∀ (p : Glue U) (b : B), W (pushTmul (evalHom B 1) p b) = rsmul (fiberMap (B := B) 1 p.snd) b } := by
  let L : Glue U →ₗ[ℂ] B →ₗ[ℂ] Pushforward C(unitInterval, B) B E₂ (evalHom B 1) :=
    { toFun := fun p =>
        { toFun := fun b => rsmul (fiberMap (B := B) 1 p.snd) b
          map_add' := fun _ _ => rsmul_add_right _ _ _
          map_smul' := fun c _ => rsmul_smul_right c _ _ }
      map_add' := fun p q => LinearMap.ext fun b => by
        change rsmul (fiberMap (B := B) 1 (p.snd + q.snd)) b =
          rsmul (fiberMap (B := B) 1 p.snd) b + rsmul (fiberMap (B := B) 1 q.snd) b
        rw [map_add, rsmul_add_left]
      map_smul' := fun c p => LinearMap.ext fun b => by
        change rsmul (fiberMap (B := B) 1 (c • p.snd)) b = _
        rw [map_smul, rsmul_smul_left]; rfl }
  obtain ⟨f, hf_tmul, hf_inner, hf_rsmul⟩ := pushforwardLift (evalHom B 1) L fun p₁ p₂ b₁ b₂ => by
    have hpq : innerR C(unitInterval, B) p₁.fst p₂.fst 1 = innerR C(unitInterval, B) p₁.snd p₂.snd 0 := by
      rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, p₁.compat, p₂.compat]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, innerR_rsmul_left, innerR_rsmul_right,
      innerR_fiberMap, mul_assoc]
    congr 2
    change innerR C(unitInterval, B) p₁.snd p₂.snd 1 =
      Glue.glueCM (innerR C(unitInterval, B) p₁.fst p₂.fst)
        (innerR C(unitInterval, B) p₁.snd p₂.snd) hpq 1
    rw [Glue.glueCM_apply, ite_eq_right (by change ¬(1 : ℝ) ≤ 1 / 2; norm_num)]
    congr 1; exact Subtype.ext (by rw [Glue.clampRight_val_of_ge (by change 1 / 2 ≤ (1 : ℝ); norm_num)]; norm_num)
  refine ⟨equivOfIsometryDenseRange f hf_inner hf_rsmul ?_, hf_tmul⟩
  have hdense : Dense (Submodule.span ℂ { y | ∃ (x : E₂) (b : B), y = pushTmul (evalHom B 1) x b } :
      Set (Pushforward C(unitInterval, B) B E₂ (evalHom B 1))) :=
    dense_span_pushTmul (evalHom B 1)
  have hsub : Submodule.span ℂ { y | ∃ (x : E₂) (b : B), y = pushTmul (evalHom B 1) x b } ≤
      LinearMap.range f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x₂, b, rfl⟩
    obtain ⟨x₁, hx₁⟩ := fiberMap_surjective (B := B) (E := E₁) 1 (U.symm (fiberMap (B := B) 0 x₂))
    let p : Glue U := ⟨x₁, x₂, by rw [hx₁, U.right_inv]⟩
    refine ⟨pushTmul (evalHom B 1) p b, ?_⟩
    rw [hf_tmul]
    change rsmul (fiberMap (B := B) 1 x₂) b = pushTmul (evalHom B 1) x₂ b
    exact (pushTmul_eval_eq_rsmul_fiberMap 1 x₂ b).symm
  exact fun y => closure_mono (fun _ h => hsub h) (hdense y)

/-- Right-endpoint fiber of a glued module `Glue U` is unitarily equivalent to the right-endpoint
fiber of `E₂`. -/
noncomputable def pushforward_glue_eval1Equiv
    {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
    (U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 0))) :
    AdjointableEquiv B
      (Pushforward C(unitInterval, B) B (Glue U) (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 1)) :=
  (pushforward_glue_eval1EquivAux U).1

lemma pushforward_glue_eval1Equiv_tmul
    {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
    (U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 0)))
    (p : Glue U) (b : B) :
    pushforward_glue_eval1Equiv U (pushTmul (evalHom B 1) p b) =
      rsmul (fiberMap (B := B) 1 p.snd) b :=
  (pushforward_glue_eval1EquivAux U).2 p b

lemma pushforward_glue_eval0Equiv_op
    {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
    (U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 0)))
    (T₁ : Adjointable C(unitInterval, B) E₁ E₁)
    (T₂ : Adjointable C(unitInterval, B) E₂ E₂)
    (hc : ∀ u, U (pushforwardOp (evalHom B 1) T₁ u) = pushforwardOp (evalHom B 0) T₂ (U u)) :
    (pushforward_glue_eval0Equiv U).toAdjointable.comp
        (pushforwardOp (evalHom B 0) (Glue.glueOp T₁ T₂ hc)) =
      (pushforwardOp (evalHom B 0) T₁).comp (pushforward_glue_eval0Equiv U).toAdjointable :=
  adjointable_ext_pushforward (evalHom B 0) fun p b => by
    change pushforward_glue_eval0Equiv U
        (pushforwardOp (evalHom B 0) (Glue.glueOp T₁ T₂ hc) (pushTmul (evalHom B 0) p b)) =
      pushforwardOp (evalHom B 0) T₁ (pushforward_glue_eval0Equiv U (pushTmul (evalHom B 0) p b))
    rw [pushforwardOp_tmul, pushforward_glue_eval0Equiv_tmul, pushforward_glue_eval0Equiv_tmul,
      Glue.glueOp_fst, fiberMap_op, (pushforwardOp (evalHom B 0) T₁).map_rsmul]

lemma pushforward_glue_eval1Equiv_op
    {E₁ E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
    (U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 0)))
    (T₁ : Adjointable C(unitInterval, B) E₁ E₁)
    (T₂ : Adjointable C(unitInterval, B) E₂ E₂)
    (hc : ∀ u, U (pushforwardOp (evalHom B 1) T₁ u) = pushforwardOp (evalHom B 0) T₂ (U u)) :
    (pushforward_glue_eval1Equiv U).toAdjointable.comp
        (pushforwardOp (evalHom B 1) (Glue.glueOp T₁ T₂ hc)) =
      (pushforwardOp (evalHom B 1) T₂).comp (pushforward_glue_eval1Equiv U).toAdjointable :=
  adjointable_ext_pushforward (evalHom B 1) fun p b => by
    change pushforward_glue_eval1Equiv U
        (pushforwardOp (evalHom B 1) (Glue.glueOp T₁ T₂ hc) (pushTmul (evalHom B 1) p b)) =
      pushforwardOp (evalHom B 1) T₂ (pushforward_glue_eval1Equiv U (pushTmul (evalHom B 1) p b))
    rw [pushforwardOp_tmul, pushforward_glue_eval1Equiv_tmul, pushforward_glue_eval1Equiv_tmul,
      Glue.glueOp_snd, fiberMap_op, (pushforwardOp (evalHom B 1) T₂).map_rsmul]

end PathHelpers

end Aux

/-! ### Graded Kasparov bimodules -/

/-- A countably generated $\mathbb{Z}/2$-graded Kasparov $(A, B)$-bimodule $(E, \gamma, \phi, F)$,
with the grading encoded as a self-adjoint unitary adjointable operator $\gamma \in \mathcal{L}_B(E)$. -/
structure KasparovBimodule (A : Type u) (B : Type v)
    [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] where
  carrier : Type v
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [normedSpace : NormedSpace ℂ carrier]
  [smulOp : SMul Bᵐᵒᵖ carrier]
  [cstarModule : CStarModule Bᵐᵒᵖ carrier]
  [completeSpace : CompleteSpace carrier]
  countablyGenerated : CountablyGenerated B carrier
  grading : Adjointable B carrier carrier
  grading_adj : grading.adj = grading
  grading_sq : grading.comp grading = Adjointable.id B carrier
  leftAct : A →⋆ₙₐ[ℂ] Adjointable B carrier carrier
  leftAct_even : ∀ a : A, (leftAct a).comp grading = grading.comp (leftAct a)
  op : Adjointable B carrier carrier
  op_odd : op.comp grading = -(grading.comp op)
  selfAdj_compact : ∀ a : A,
    (leftAct a).comp (op - op.adj) ∈ compactClosedStarIdeal B carrier
  sq_sub_one_compact : ∀ a : A,
    (leftAct a).comp (op.comp op - Adjointable.id B carrier) ∈ compactClosedStarIdeal B carrier
  comm_compact : ∀ a : A,
    op.comp (leftAct a) - (leftAct a).comp op ∈ compactClosedStarIdeal B carrier

attribute [instance] KasparovBimodule.normedAddCommGroup
  KasparovBimodule.normedSpace
  KasparovBimodule.smulOp
  KasparovBimodule.cstarModule
  KasparovBimodule.completeSpace

namespace KasparovBimodule

variable {A : Type u} {A' : Type u'} {B B' B'' : Type v}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NonUnitalCStarAlgebra B''] [PartialOrder B''] [StarOrderedRing B'']

/-- A Kasparov bimodule is degenerate if all three Kasparov defect operators vanish identically. -/
def IsDegenerate (E : KasparovBimodule A B) : Prop :=
  ∀ a : A,
    (E.leftAct a).comp (E.op - E.op.adj) = 0 ∧
    (E.leftAct a).comp (E.op.comp E.op - Adjointable.id B E.carrier) = 0 ∧
    E.op.comp (E.leftAct a) - (E.leftAct a).comp E.op = 0

/-- The zero Kasparov `(A, B)`-bimodule. -/
def zero (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] : KasparovBimodule A B where
  carrier := ZeroMod B
  countablyGenerated := ZeroMod.countablyGenerated
  grading := Adjointable.id B (ZeroMod B)
  grading_adj := Adjointable.ext fun _ => Subsingleton.elim _ _
  grading_sq := Adjointable.ext fun _ => Subsingleton.elim _ _
  leftAct := 0
  leftAct_even _ := Adjointable.ext fun _ => Subsingleton.elim _ _
  op := 0
  op_odd := Adjointable.ext fun _ => Subsingleton.elim _ _
  selfAdj_compact _ := by
    convert (compactClosedStarIdeal B (ZeroMod B)).zero_mem using 1
  sq_sub_one_compact _ := by
    convert (compactClosedStarIdeal B (ZeroMod B)).zero_mem using 1
  comm_compact _ := by
    convert (compactClosedStarIdeal B (ZeroMod B)).zero_mem using 1

lemma isDegenerate_zero : (zero A B).IsDegenerate := fun _ => by
  have : Subsingleton (zero A B).carrier := inferInstanceAs (Subsingleton (ZeroMod B))
  exact ⟨Adjointable.ext fun _ => Subsingleton.elim _ _,
   Adjointable.ext fun _ => Subsingleton.elim _ _,
   Adjointable.ext fun _ => Subsingleton.elim _ _⟩

/-- Grading reversal `-E = (E, -γ, φ, -F)`. -/
def neg (E : KasparovBimodule A B) : KasparovBimodule A B where
  carrier := E.carrier
  countablyGenerated := E.countablyGenerated
  grading := -E.grading
  grading_adj := Adjointable.ext fun x => by
    change -E.grading.adj x = -E.grading x; rw [E.grading_adj]
  grading_sq := Adjointable.ext fun x => by
    change (-E.grading) ((-E.grading) x) = x
    change -(E.grading (-(E.grading x))) = x
    rw [E.grading.map_neg, neg_neg]
    exact congrArg (fun T : Adjointable B E.carrier E.carrier => T x) E.grading_sq
  leftAct := E.leftAct
  leftAct_even a := Adjointable.ext fun x => by
    change (E.leftAct a) (-(E.grading x)) = -(E.grading ((E.leftAct a) x))
    rw [(E.leftAct a).map_neg]
    exact congrArg Neg.neg (congrArg (fun T : Adjointable B E.carrier E.carrier => T x) (E.leftAct_even a))
  op := -E.op
  op_odd := Adjointable.ext fun x => by
    change -(E.op (-(E.grading x))) = -(-(E.grading (-(E.op x))))
    rw [E.grading.map_neg, neg_neg]
    rw [E.op.map_neg, neg_neg]
    have h := congrArg (fun T : Adjointable B E.carrier E.carrier => T x) E.op_odd
    change E.op (E.grading x) = -(E.grading (E.op x)) at h
    rw [h]
  selfAdj_compact a := by
    have : (E.leftAct a).comp (-E.op - (-E.op).adj) = -((E.leftAct a).comp (E.op - E.op.adj)) :=
      Adjointable.ext fun x => by
        change (E.leftAct a) (-E.op x - -E.op.adj x) = -((E.leftAct a) (E.op x - E.op.adj x))
        rw [← (E.leftAct a).map_neg]; congr 1; abel
    rw [this]; exact (compactClosedStarIdeal _ _).neg_mem (E.selfAdj_compact a)
  sq_sub_one_compact a := by
    have : (-E.op).comp (-E.op) = E.op.comp E.op :=
      Adjointable.ext fun x => by
        change -(E.op (-(E.op x))) = E.op (E.op x); rw [E.op.map_neg, neg_neg]
    rw [this]; exact E.sq_sub_one_compact a
  comm_compact a := by
    have : (-E.op).comp (E.leftAct a) - (E.leftAct a).comp (-E.op) =
        -(E.op.comp (E.leftAct a) - (E.leftAct a).comp E.op) :=
      Adjointable.ext fun x => by
        change -E.op ((E.leftAct a) x) - (E.leftAct a) (-E.op x) =
          -(E.op ((E.leftAct a) x) - (E.leftAct a) (E.op x))
        rw [(E.leftAct a).map_neg]; abel
    rw [this]; exact (compactClosedStarIdeal _ _).neg_mem (E.comm_compact a)

/-- Direct sum `E₁ ⊕ E₂` of Kasparov `(A, B)`-bimodules. -/
noncomputable def directSum (E₁ E₂ : KasparovBimodule A B) : KasparovBimodule A B where
  carrier := DirectSumMod B E₁.carrier E₂.carrier
  countablyGenerated := countablyGenerated_directSum B E₁.carrier E₁.countablyGenerated E₂.countablyGenerated
  grading := diagOp E₁.grading E₂.grading
  grading_adj := by rw [diagOp_adj, E₁.grading_adj, E₂.grading_adj]
  grading_sq := by rw [diagOp_comp, E₁.grading_sq, E₂.grading_sq, diagOp_id]
  leftAct :=
    { toFun := fun a => diagOp (E₁.leftAct a) (E₂.leftAct a)
      map_smul' := fun c a => by
        change diagOp (E₁.leftAct (c • a)) (E₂.leftAct (c • a)) =
          c • diagOp (E₁.leftAct a) (E₂.leftAct a)
        rw [map_smul, map_smul, diagOp_smul]
      map_zero' := by
        change diagOp (E₁.leftAct 0) (E₂.leftAct 0) = 0
        rw [map_zero, map_zero, diagOp_zero]
      map_add' := fun a b => by
        change diagOp (E₁.leftAct (a + b)) (E₂.leftAct (a + b)) =
          diagOp (E₁.leftAct a) (E₂.leftAct a) + diagOp (E₁.leftAct b) (E₂.leftAct b)
        rw [map_add, map_add, diagOp_add]
      map_mul' := fun a b => by
        change diagOp (E₁.leftAct (a * b)) (E₂.leftAct (a * b)) =
          (diagOp (E₁.leftAct a) (E₂.leftAct a)).comp (diagOp (E₁.leftAct b) (E₂.leftAct b))
        rw [map_mul, map_mul, diagOp_comp]; rfl
      map_star' := fun a => by
        change diagOp (E₁.leftAct (star a)) (E₂.leftAct (star a)) =
          (diagOp (E₁.leftAct a) (E₂.leftAct a)).adj
        rw [map_star, map_star, diagOp_adj]; rfl }
  leftAct_even a := by
    change (diagOp (E₁.leftAct a) (E₂.leftAct a)).comp (diagOp E₁.grading E₂.grading) =
      (diagOp E₁.grading E₂.grading).comp (diagOp (E₁.leftAct a) (E₂.leftAct a))
    rw [diagOp_comp, diagOp_comp, E₁.leftAct_even a, E₂.leftAct_even a]
  op := diagOp E₁.op E₂.op
  op_odd := by rw [diagOp_comp, diagOp_comp, E₁.op_odd, E₂.op_odd, diagOp_neg]
  selfAdj_compact a := by
    change (diagOp (E₁.leftAct a) (E₂.leftAct a)).comp
      (diagOp E₁.op E₂.op - (diagOp E₁.op E₂.op).adj) ∈
      compactClosedStarIdeal B (DirectSumMod B E₁.carrier E₂.carrier)
    rw [diagOp_adj, ← diagOp_sub, diagOp_comp]
    exact diagOp_mem_compact (B := B) (E₁.selfAdj_compact a) (E₂.selfAdj_compact a)
  sq_sub_one_compact a := by
    change (diagOp (E₁.leftAct a) (E₂.leftAct a)).comp
      ((diagOp E₁.op E₂.op).comp (diagOp E₁.op E₂.op) - Adjointable.id B (DirectSumMod B E₁.carrier E₂.carrier)) ∈
      compactClosedStarIdeal B (DirectSumMod B E₁.carrier E₂.carrier)
    rw [diagOp_comp, ← diagOp_id, ← diagOp_sub, diagOp_comp]
    exact diagOp_mem_compact (B := B) (E₁.sq_sub_one_compact a) (E₂.sq_sub_one_compact a)
  comm_compact a := by
    change (diagOp E₁.op E₂.op).comp (diagOp (E₁.leftAct a) (E₂.leftAct a)) -
      (diagOp (E₁.leftAct a) (E₂.leftAct a)).comp (diagOp E₁.op E₂.op) ∈
      compactClosedStarIdeal B (DirectSumMod B E₁.carrier E₂.carrier)
    rw [diagOp_comp, diagOp_comp, ← diagOp_sub]
    exact diagOp_mem_compact (B := B) (E₁.comm_compact a) (E₂.comm_compact a)

/-- Grading-preserving unitary equivalence of Kasparov `(A, B)`-bimodules. -/
def UnitaryEquiv (E₁ E₂ : KasparovBimodule A B) : Prop :=
  ∃ U : AdjointableEquiv B E₁.carrier E₂.carrier,
    U.toAdjointable.comp E₁.grading = E₂.grading.comp U.toAdjointable ∧
    (∀ a : A, U.toAdjointable.comp (E₁.leftAct a) = (E₂.leftAct a).comp U.toAdjointable) ∧
    U.toAdjointable.comp E₁.op = E₂.op.comp U.toAdjointable

lemma unitaryEquiv_refl (E : KasparovBimodule A B) : UnitaryEquiv E E :=
  ⟨AdjointableEquiv.refl B E.carrier, rfl, fun _ => rfl, rfl⟩

lemma unitaryEquiv_symm {E₁ E₂ : KasparovBimodule A B} (h : UnitaryEquiv E₁ E₂) :
    UnitaryEquiv E₂ E₁ := by
  obtain ⟨U, hγ, hφ, hF⟩ := h
  refine ⟨U.symm, ?_, fun a => ?_, ?_⟩
  · exact Adjointable.ext fun y => by
      have := congrArg (fun T : Adjointable B E₁.carrier E₂.carrier => T (U.symm y)) hγ
      have := congrArg U.symm this
      simpa [U.left_inv, U.right_inv] using this.symm
  · exact Adjointable.ext fun y => by
      have := congrArg (fun T : Adjointable B E₁.carrier E₂.carrier => T (U.symm y)) (hφ a)
      have := congrArg U.symm this
      simpa [U.left_inv, U.right_inv] using this.symm
  · exact Adjointable.ext fun y => by
      have := congrArg (fun T : Adjointable B E₁.carrier E₂.carrier => T (U.symm y)) hF
      have := congrArg U.symm this
      simpa [U.left_inv, U.right_inv] using this.symm

lemma unitaryEquiv_trans {E₁ E₂ E₃ : KasparovBimodule A B}
    (h₁ : UnitaryEquiv E₁ E₂) (h₂ : UnitaryEquiv E₂ E₃) :
    UnitaryEquiv E₁ E₃ := by
  obtain ⟨U, hγ₁, hφ₁, hF₁⟩ := h₁
  obtain ⟨V, hγ₂, hφ₂, hF₂⟩ := h₂
  refine ⟨U.trans V, ?_, fun a => ?_, ?_⟩
  · exact Adjointable.ext fun x => by
      change V (U (E₁.grading x)) = E₃.grading (V (U x))
      have h1 : U (E₁.grading x) = E₂.grading (U x) := congrArg (fun T : Adjointable B E₁.carrier E₂.carrier => T x) hγ₁
      have h2 : V (E₂.grading (U x)) = E₃.grading (V (U x)) := congrArg (fun T : Adjointable B E₂.carrier E₃.carrier => T (U x)) hγ₂
      rw [h1, h2]
  · exact Adjointable.ext fun x => by
      change V (U ((E₁.leftAct a) x)) = (E₃.leftAct a) (V (U x))
      have h1 : U ((E₁.leftAct a) x) = (E₂.leftAct a) (U x) := congrArg (fun T : Adjointable B E₁.carrier E₂.carrier => T x) (hφ₁ a)
      have h2 : V ((E₂.leftAct a) (U x)) = (E₃.leftAct a) (V (U x)) := congrArg (fun T : Adjointable B E₂.carrier E₃.carrier => T (U x)) (hφ₂ a)
      rw [h1, h2]
  · exact Adjointable.ext fun x => by
      change V (U (E₁.op x)) = E₃.op (V (U x))
      have h1 : U (E₁.op x) = E₂.op (U x) := congrArg (fun T : Adjointable B E₁.carrier E₂.carrier => T x) hF₁
      have h2 : V (E₂.op (U x)) = E₃.op (V (U x)) := congrArg (fun T : Adjointable B E₂.carrier E₃.carrier => T (U x)) hF₂
      rw [h1, h2]

lemma unitaryEquiv_directSum {E₁ E₂ F₁ F₂ : KasparovBimodule A B}
    (h₁ : UnitaryEquiv E₁ F₁) (h₂ : UnitaryEquiv E₂ F₂) :
    UnitaryEquiv (E₁.directSum E₂) (F₁.directSum F₂) := by
  obtain ⟨U₁, hγ₁, hφ₁, hF₁⟩ := h₁
  obtain ⟨U₂, hγ₂, hφ₂, hF₂⟩ := h₂
  have hdiag : ∀ (f₁ : Adjointable B E₁.carrier E₁.carrier)
      (f₂ : Adjointable B E₂.carrier E₂.carrier)
      (g₁ : Adjointable B F₁.carrier F₁.carrier)
      (g₂ : Adjointable B F₂.carrier F₂.carrier),
      U₁.toAdjointable.comp f₁ = g₁.comp U₁.toAdjointable →
      U₂.toAdjointable.comp f₂ = g₂.comp U₂.toAdjointable →
      (directSumMapEquiv U₁ U₂).toAdjointable.comp (diagOp f₁ f₂) =
        (diagOp g₁ g₂).comp (directSumMapEquiv U₁ U₂).toAdjointable :=
    fun f₁ f₂ g₁ g₂ h1 h2 => Adjointable.ext fun p =>
      (WithCStarModule.equiv Bᵐᵒᵖ (F₁.carrier × F₂.carrier)).injective (Prod.ext
        ((congrArg (fun x => U₁ x) (diagOp_fst f₁ f₂ p)).trans
          ((congrArg (fun T : Adjointable B E₁.carrier F₁.carrier =>
              T (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) p).1) h1).trans
            (diagOp_fst g₁ g₂ (directSumMapEquiv U₁ U₂ p)).symm))
        ((congrArg (fun x => U₂ x) (diagOp_snd f₁ f₂ p)).trans
          ((congrArg (fun T : Adjointable B E₂.carrier F₂.carrier =>
              T (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) p).2) h2).trans
            (diagOp_snd g₁ g₂ (directSumMapEquiv U₁ U₂ p)).symm)))
  exact ⟨directSumMapEquiv U₁ U₂,
    hdiag _ _ _ _ hγ₁ hγ₂,
    fun a => hdiag _ _ _ _ (hφ₁ a) (hφ₂ a),
    hdiag _ _ _ _ hF₁ hF₂⟩

/-- Pushforward of a Kasparov `(A, B)`-bimodule along `ψ : B →⋆ₙₐ[ℂ] B'` (for σ-unital `B'`). -/
noncomputable def pushforward [IsSigmaUnital B'] (ψ : B →⋆ₙₐ[ℂ] B')
    (E : KasparovBimodule A B) : KasparovBimodule A B' where
  carrier := Pushforward B B' E.carrier ψ
  countablyGenerated := countablyGenerated_pushforward ψ E.countablyGenerated
  grading := pushforwardOp ψ E.grading
  grading_adj := by rw [← pushforwardOp_adj, E.grading_adj]
  grading_sq := by rw [← pushforwardOp_comp, E.grading_sq, pushforwardOp_id]
  leftAct := (pushforwardAdjointableHom (E := E.carrier) ψ).toNonUnitalStarAlgHom.comp E.leftAct
  leftAct_even a := by
    change (pushforwardOp ψ (E.leftAct a)).comp (pushforwardOp ψ E.grading) =
      (pushforwardOp ψ E.grading).comp (pushforwardOp ψ (E.leftAct a))
    rw [← pushforwardOp_comp, ← pushforwardOp_comp, E.leftAct_even a]
  op := pushforwardOp ψ E.op
  op_odd := by
    rw [← pushforwardOp_comp, E.op_odd,
      show -E.grading.comp E.op = (-1 : ℂ) • (E.grading.comp E.op) by simp,
      pushforwardOp_smul, pushforwardOp_comp]; simp
  selfAdj_compact a := by
    change (pushforwardOp ψ (E.leftAct a)).comp
      (pushforwardOp ψ E.op - (pushforwardOp ψ E.op).adj) ∈ _
    rw [← pushforwardOp_adj, ← pushforwardOp_sub, ← pushforwardOp_comp]
    exact pushforwardOp_mem_compact ψ (E.selfAdj_compact a)
  sq_sub_one_compact a := by
    change (pushforwardOp ψ (E.leftAct a)).comp
      ((pushforwardOp ψ E.op).comp (pushforwardOp ψ E.op) - Adjointable.id _ _) ∈ _
    rw [← pushforwardOp_comp, ← pushforwardOp_id, ← pushforwardOp_sub, ← pushforwardOp_comp]
    exact pushforwardOp_mem_compact ψ (E.sq_sub_one_compact a)
  comm_compact a := by
    change (pushforwardOp ψ E.op).comp (pushforwardOp ψ (E.leftAct a)) -
      (pushforwardOp ψ (E.leftAct a)).comp (pushforwardOp ψ E.op) ∈ _
    rw [← pushforwardOp_comp, ← pushforwardOp_comp, ← pushforwardOp_sub]
    exact pushforwardOp_mem_compact ψ (E.comm_compact a)

/-- Pullback of a Kasparov `(A, B)`-bimodule along `α : A' →⋆ₙₐ[ℂ] A`. -/
def pullback (α : A' →⋆ₙₐ[ℂ] A) (E : KasparovBimodule A B) : KasparovBimodule A' B where
  carrier := E.carrier
  countablyGenerated := E.countablyGenerated
  grading := E.grading
  grading_adj := E.grading_adj
  grading_sq := E.grading_sq
  leftAct := E.leftAct.comp α
  leftAct_even a' := E.leftAct_even (α a')
  op := E.op
  op_odd := E.op_odd
  selfAdj_compact a' := E.selfAdj_compact (α a')
  sq_sub_one_compact a' := E.sq_sub_one_compact (α a')
  comm_compact a' := E.comm_compact (α a')

lemma unitaryEquiv_pushforward_of_unitaryEquiv [IsSigmaUnital B'] (ψ : B →⋆ₙₐ[ℂ] B')
    {E₁ E₂ : KasparovBimodule A B} (h : UnitaryEquiv E₁ E₂) :
    UnitaryEquiv (E₁.pushforward ψ) (E₂.pushforward ψ) := by
  obtain ⟨U, hγ, hφ, hF⟩ := h
  refine ⟨pushforwardOfEquiv (ψ := ψ) U, ?_, fun a => ?_, ?_⟩
  · exact pushforwardOp_ext ψ fun x b' => by
      change pushforwardOp ψ U.toAdjointable (pushforwardOp ψ E₁.grading (pushTmul ψ x b')) =
        pushforwardOp ψ E₂.grading (pushforwardOp ψ U.toAdjointable (pushTmul ψ x b'))
      simp only [pushforwardOp_tmul]
      exact congrArg (fun y => pushTmul ψ y b') (congrArg (fun T => T x) hγ)
  · exact pushforwardOp_ext ψ fun x b' => by
      change pushforwardOp ψ U.toAdjointable (pushforwardOp ψ (E₁.leftAct a) (pushTmul ψ x b')) =
        pushforwardOp ψ (E₂.leftAct a) (pushforwardOp ψ U.toAdjointable (pushTmul ψ x b'))
      simp only [pushforwardOp_tmul]
      exact congrArg (fun y => pushTmul ψ y b') (congrArg (fun T => T x) (hφ a))
  · exact pushforwardOp_ext ψ fun x b' => by
      change pushforwardOp ψ U.toAdjointable (pushforwardOp ψ E₁.op (pushTmul ψ x b')) =
        pushforwardOp ψ E₂.op (pushforwardOp ψ U.toAdjointable (pushTmul ψ x b'))
      simp only [pushforwardOp_tmul]
      exact congrArg (fun y => pushTmul ψ y b') (congrArg (fun T => T x) hF)

lemma unitaryEquiv_pushforward_id [IsSigmaUnital B] (E : KasparovBimodule A B) :
    UnitaryEquiv (E.pushforward (NonUnitalStarAlgHom.id ℂ B)) E :=
  ⟨pushforwardIdEquiv (B := B) (E := E.carrier),
    adjointable_ext_pushforward _ fun x b => by
      change pushforwardIdEquiv (pushforwardOp _ E.grading (pushTmul _ x b)) =
        E.grading (pushforwardIdEquiv (pushTmul _ x b))
      rw [pushforwardOp_tmul, pushforwardIdEquiv_tmul, pushforwardIdEquiv_tmul, E.grading.map_rsmul],
    fun a => adjointable_ext_pushforward _ fun x b => by
      change pushforwardIdEquiv (pushforwardOp _ (E.leftAct a) (pushTmul _ x b)) =
        (E.leftAct a) (pushforwardIdEquiv (pushTmul _ x b))
      rw [pushforwardOp_tmul, pushforwardIdEquiv_tmul, pushforwardIdEquiv_tmul, (E.leftAct a).map_rsmul],
    adjointable_ext_pushforward _ fun x b => by
      change pushforwardIdEquiv (pushforwardOp _ E.op (pushTmul _ x b)) =
        E.op (pushforwardIdEquiv (pushTmul _ x b))
      rw [pushforwardOp_tmul, pushforwardIdEquiv_tmul, pushforwardIdEquiv_tmul, E.op.map_rsmul]⟩

private lemma pushforwardCompEquiv_op
    {B₀ B₁ B₂ : Type v}
    [NonUnitalCStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    [NonUnitalCStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
    [NonUnitalCStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul B₀ᵐᵒᵖ E] [CStarModule B₀ᵐᵒᵖ E] [CompleteSpace E]
    (ψ : B₀ →⋆ₙₐ[ℂ] B₁) (φ : B₁ →⋆ₙₐ[ℂ] B₂) (T : Adjointable B₀ E E) :
    (pushforwardCompEquiv (ψ := ψ) (E := E) φ).toAdjointable.comp (pushforwardOp φ (pushforwardOp ψ T)) =
      (pushforwardOp (φ.comp ψ) T).comp (pushforwardCompEquiv (ψ := ψ) (E := E) φ).toAdjointable :=
  adjointable_ext_pushforward φ fun z b'' =>
    pushforward_induction (P := fun z =>
      (pushforwardCompEquiv (ψ := ψ) (E := E) φ).toAdjointable
        (pushforwardOp φ (pushforwardOp ψ T) (pushTmul φ z b'')) =
      pushforwardOp (φ.comp ψ) T
        ((pushforwardCompEquiv (ψ := ψ) (E := E) φ).toAdjointable (pushTmul φ z b''))) ψ
      (by
        let C := (pushforwardCompEquiv (ψ := ψ) (E := E) φ).toAdjointable
        let P1 := pushforwardOp φ (pushforwardOp ψ T)
        let P2 := pushforwardOp (φ.comp ψ) T
        have hC := AddMonoidHomClass.continuous_of_bound C.toLinearMap.toAddMonoidHom ‖C‖ (Adjointable.opNorm_apply_le C)
        have hP1 := AddMonoidHomClass.continuous_of_bound P1.toLinearMap.toAddMonoidHom ‖P1‖ (Adjointable.opNorm_apply_le P1)
        have hP2 := AddMonoidHomClass.continuous_of_bound P2.toLinearMap.toAddMonoidHom ‖P2‖ (Adjointable.opNorm_apply_le P2)
        have hT : Continuous fun z : Pushforward B₀ B₁ E ψ => pushTmul φ z b'' :=
          AddMonoidHomClass.continuous_of_bound
            ({ toFun := fun z => pushTmul φ z b''
               map_zero' := pushTmul_zero_left φ b''
               map_add' := fun z₁ z₂ => pushTmul_add_left φ z₁ z₂ b'' } :
              Pushforward B₀ B₁ E ψ →+ Pushforward B₁ B₂ (Pushforward B₀ B₁ E ψ) φ)
            ‖b''‖ (fun z => by simpa [mul_comm] using norm_pushTmul_le φ z b'')
        exact isClosed_eq (hC.comp (hP1.comp hT)) (hP2.comp (hC.comp hT)))
      (fun q => by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        induction w using TensorProduct.inductionOn with
        | add a₁ a₂ ih₁ ih₂ =>
          simp only [Submodule.Quotient.mk_add, pushCoe_add, pushTmul_add_left,
            Adjointable.map_add, ih₁, ih₂]
        | tmul x b' =>
          change pushforwardCompEquiv (ψ := ψ) (E := E) φ
              (pushforwardOp φ (pushforwardOp ψ T) (pushTmul φ (pushTmul ψ x b') b'')) =
            pushforwardOp (φ.comp ψ) T
              (pushforwardCompEquiv (ψ := ψ) (E := E) φ (pushTmul φ (pushTmul ψ x b') b''))
          rw [pushforwardOp_tmul, pushforwardOp_tmul,
            pushforwardCompEquiv_tmul, pushforwardCompEquiv_tmul, pushforwardOp_tmul]) z

lemma unitaryEquiv_pushforward_comp [IsSigmaUnital B'] [IsSigmaUnital B'']
    (ψ : B →⋆ₙₐ[ℂ] B') (φ : B' →⋆ₙₐ[ℂ] B'') (E : KasparovBimodule A B) :
    UnitaryEquiv ((E.pushforward ψ).pushforward φ) (E.pushforward (φ.comp ψ)) :=
  ⟨pushforwardCompEquiv (ψ := ψ) (E := E.carrier) φ,
    pushforwardCompEquiv_op ψ φ E.grading,
    fun a => pushforwardCompEquiv_op ψ φ (E.leftAct a),
    pushforwardCompEquiv_op ψ φ E.op⟩

lemma unitaryEquiv_pushforward_congr [IsSigmaUnital B']
    {ψ₁ ψ₂ : B →⋆ₙₐ[ℂ] B'} (h : ψ₁ = ψ₂) (E : KasparovBimodule A B) :
    UnitaryEquiv (E.pushforward ψ₁) (E.pushforward ψ₂) := by
  subst h; exact unitaryEquiv_refl _

lemma unitaryEquiv_pushforward_directSum [IsSigmaUnital B'] (ψ : B →⋆ₙₐ[ℂ] B')
    (E₁ E₂ : KasparovBimodule A B) :
    UnitaryEquiv ((E₁.directSum E₂).pushforward ψ)
      ((E₁.pushforward ψ).directSum (E₂.pushforward ψ)) :=
  ⟨pushforwardDirectSumEquiv (ψ := ψ) (E₁ := E₁.carrier) (E₂ := E₂.carrier),
    adjointable_ext_pushforward ψ fun (p : DirectSumMod B E₁.carrier E₂.carrier) b' => by
      change pushforwardDirectSumEquiv (ψ := ψ) (pushforwardOp ψ (diagOp E₁.grading E₂.grading) (pushTmul ψ p b')) =
        diagOp (pushforwardOp ψ E₁.grading) (pushforwardOp ψ E₂.grading)
          (pushforwardDirectSumEquiv (ψ := ψ) (pushTmul ψ p b'))
      rw [pushforwardOp_tmul, pushforwardDirectSumEquiv_tmul, pushforwardDirectSumEquiv_tmul]
      exact (WithCStarModule.equiv B'ᵐᵒᵖ _).injective (Prod.ext
        (by simp [diagOp, blockOp, pushforwardOp_tmul])
        (by simp [diagOp, blockOp, pushforwardOp_tmul])),
    fun a => adjointable_ext_pushforward ψ fun (p : DirectSumMod B E₁.carrier E₂.carrier) b' => by
      change pushforwardDirectSumEquiv (ψ := ψ) (pushforwardOp ψ (diagOp (E₁.leftAct a) (E₂.leftAct a)) (pushTmul ψ p b')) =
        diagOp (pushforwardOp ψ (E₁.leftAct a)) (pushforwardOp ψ (E₂.leftAct a))
          (pushforwardDirectSumEquiv (ψ := ψ) (pushTmul ψ p b'))
      rw [pushforwardOp_tmul, pushforwardDirectSumEquiv_tmul, pushforwardDirectSumEquiv_tmul]
      exact (WithCStarModule.equiv B'ᵐᵒᵖ _).injective (Prod.ext
        (by simp [diagOp, blockOp, pushforwardOp_tmul])
        (by simp [diagOp, blockOp, pushforwardOp_tmul])),
    adjointable_ext_pushforward ψ fun (p : DirectSumMod B E₁.carrier E₂.carrier) b' => by
      change pushforwardDirectSumEquiv (ψ := ψ) (pushforwardOp ψ (diagOp E₁.op E₂.op) (pushTmul ψ p b')) =
        diagOp (pushforwardOp ψ E₁.op) (pushforwardOp ψ E₂.op)
          (pushforwardDirectSumEquiv (ψ := ψ) (pushTmul ψ p b'))
      rw [pushforwardOp_tmul, pushforwardDirectSumEquiv_tmul, pushforwardDirectSumEquiv_tmul]
      exact (WithCStarModule.equiv B'ᵐᵒᵖ _).injective (Prod.ext
        (by simp [diagOp, blockOp, pushforwardOp_tmul])
        (by simp [diagOp, blockOp, pushforwardOp_tmul]))⟩

lemma unitaryEquiv_of_subsingleton {E₁ E₂ : KasparovBimodule A B}
    [Subsingleton E₁.carrier] [Subsingleton E₂.carrier] :
    UnitaryEquiv E₁ E₂ :=
  ⟨{ toAdjointable :=
       { toFun := fun _ => 0
         adjointFun := fun _ => 0
         inner_map_left := fun x y => by
           rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp }
     adj_comp_self := Adjointable.ext fun _ => Subsingleton.elim _ _
     self_comp_adj := Adjointable.ext fun _ => Subsingleton.elim _ _ },
   Adjointable.ext fun _ => Subsingleton.elim _ _,
   fun _ => Adjointable.ext fun _ => Subsingleton.elim _ _,
   Adjointable.ext fun _ => Subsingleton.elim _ _⟩

/-- Constant path bimodule `PathMod B E` over `C([0,1], B)`. -/
noncomputable def pathMod (E : KasparovBimodule A B) :
    KasparovBimodule A C(unitInterval, B) where
  carrier := PathMod B E.carrier
  countablyGenerated := PathMod.countablyGenerated_pathMod E.countablyGenerated
  grading := PathMod.pathOp (ContinuousMap.const unitInterval E.grading)
  grading_adj := Adjointable.ext fun p => PathMod.ext fun t =>
    congrArg (fun T => T (p.toCM t)) E.grading_adj
  grading_sq := Adjointable.ext fun p => PathMod.ext fun t =>
    congrArg (fun T => T (p.toCM t)) E.grading_sq
  leftAct :=
    { toFun := fun a => PathMod.pathOp (ContinuousMap.const unitInterval (E.leftAct a))
      map_smul' := fun c a => Adjointable.ext fun p => PathMod.ext fun t => by
        change (E.leftAct (c • a)) (p.toCM t) = c • (E.leftAct a) (p.toCM t); rw [map_smul]; rfl
      map_zero' := Adjointable.ext fun p => PathMod.ext fun t => by
        change (E.leftAct 0) (p.toCM t) = 0; simp
      map_add' := fun a b => Adjointable.ext fun p => PathMod.ext fun t => by
        change (E.leftAct (a + b)) (p.toCM t) = (E.leftAct a) (p.toCM t) + (E.leftAct b) (p.toCM t)
        rw [map_add]; rfl
      map_mul' := fun a b => Adjointable.ext fun p => PathMod.ext fun t => by
        change (E.leftAct (a * b)) (p.toCM t) = (E.leftAct a) ((E.leftAct b) (p.toCM t))
        rw [map_mul]; rfl
      map_star' := fun a => Adjointable.ext fun p => PathMod.ext fun t => by
        change (E.leftAct (star a)) (p.toCM t) = (E.leftAct a).adj (p.toCM t)
        rw [map_star]; rfl }
  leftAct_even a := Adjointable.ext fun p => PathMod.ext fun t =>
    congrArg (fun T => T (p.toCM t)) (E.leftAct_even a)
  op := PathMod.pathOp (ContinuousMap.const unitInterval E.op)
  op_odd := Adjointable.ext fun p => PathMod.ext fun t =>
    congrArg (fun T => T (p.toCM t)) E.op_odd
  selfAdj_compact a := by
    change (PathMod.pathOp (ContinuousMap.const unitInterval (E.leftAct a))).comp
        (PathMod.pathOp (ContinuousMap.const unitInterval E.op) -
          (PathMod.pathOp (ContinuousMap.const unitInterval E.op)).adj) ∈ _
    have : (PathMod.pathOp (ContinuousMap.const unitInterval (E.leftAct a))).comp
          (PathMod.pathOp (ContinuousMap.const unitInterval E.op) -
            (PathMod.pathOp (ContinuousMap.const unitInterval E.op)).adj) =
        PathMod.pathOp (ContinuousMap.const unitInterval ((E.leftAct a).comp (E.op - E.op.adj))) :=
      Adjointable.ext fun p => PathMod.ext fun t => by simp [PathMod.pathOp_apply]; rfl
    rw [this]; exact PathMod.pathOp_mem_compact (ContinuousMap.const unitInterval _) (fun _ => E.selfAdj_compact a)
  sq_sub_one_compact a := by
    change (PathMod.pathOp (ContinuousMap.const unitInterval (E.leftAct a))).comp
        ((PathMod.pathOp (ContinuousMap.const unitInterval E.op)).comp
          (PathMod.pathOp (ContinuousMap.const unitInterval E.op)) - Adjointable.id _ _) ∈ _
    have : (PathMod.pathOp (ContinuousMap.const unitInterval (E.leftAct a))).comp
          ((PathMod.pathOp (ContinuousMap.const unitInterval E.op)).comp
            (PathMod.pathOp (ContinuousMap.const unitInterval E.op)) - Adjointable.id _ _) =
        PathMod.pathOp (ContinuousMap.const unitInterval
          ((E.leftAct a).comp (E.op.comp E.op - Adjointable.id _ _))) :=
      Adjointable.ext fun p => PathMod.ext fun t => by simp [PathMod.pathOp_apply]; rfl
    rw [this]; exact PathMod.pathOp_mem_compact (ContinuousMap.const unitInterval _) (fun _ => E.sq_sub_one_compact a)
  comm_compact a := by
    change (PathMod.pathOp (ContinuousMap.const unitInterval E.op)).comp
        (PathMod.pathOp (ContinuousMap.const unitInterval (E.leftAct a))) -
      (PathMod.pathOp (ContinuousMap.const unitInterval (E.leftAct a))).comp
        (PathMod.pathOp (ContinuousMap.const unitInterval E.op)) ∈ _
    have : (PathMod.pathOp (ContinuousMap.const unitInterval E.op)).comp
          (PathMod.pathOp (ContinuousMap.const unitInterval (E.leftAct a))) -
        (PathMod.pathOp (ContinuousMap.const unitInterval (E.leftAct a))).comp
          (PathMod.pathOp (ContinuousMap.const unitInterval E.op)) =
        PathMod.pathOp (ContinuousMap.const unitInterval
          (E.op.comp (E.leftAct a) - (E.leftAct a).comp E.op)) :=
      Adjointable.ext fun p => PathMod.ext fun t => by simp [PathMod.pathOp_apply]; rfl
    rw [this]; exact PathMod.pathOp_mem_compact (ContinuousMap.const unitInterval _) (fun _ => E.comm_compact a)

lemma unitaryEquiv_pathMod_eval [IsSigmaUnital B] (E : KasparovBimodule A B) (t : unitInterval) :
    UnitaryEquiv (E.pathMod.pushforward (evalHom B t)) E :=
  ⟨pushforward_pathMod_evalEquiv (B := B) (E := E.carrier) t,
    pushforward_pathMod_evalEquiv_pathOp t (ContinuousMap.const unitInterval E.grading),
    fun a => pushforward_pathMod_evalEquiv_pathOp t (ContinuousMap.const unitInterval (E.leftAct a)),
    pushforward_pathMod_evalEquiv_pathOp t (ContinuousMap.const unitInterval E.op)⟩

/-- Pointwise operator/action homotopy bimodule on `PathMod B E.carrier`. -/
noncomputable def homotopyPath (E : KasparovBimodule A B)
    (φ : A →⋆ₙₐ[ℂ] C(unitInterval, Adjointable B E.carrier E.carrier))
    (F : C(unitInterval, Adjointable B E.carrier E.carrier))
    (hφ_even : ∀ a t, (φ a t).comp E.grading = E.grading.comp (φ a t))
    (hF_odd : ∀ t, (F t).comp E.grading = -(E.grading.comp (F t)))
    (hsa : ∀ a t, (φ a t).comp (F t - (F t).adj) ∈ compactClosedStarIdeal B E.carrier)
    (hsq : ∀ a t, (φ a t).comp ((F t).comp (F t) - Adjointable.id B E.carrier) ∈
      compactClosedStarIdeal B E.carrier)
    (hcomm : ∀ a t, (F t).comp (φ a t) - (φ a t).comp (F t) ∈
      compactClosedStarIdeal B E.carrier) :
    KasparovBimodule A C(unitInterval, B) where
  carrier := PathMod B E.carrier
  countablyGenerated := PathMod.countablyGenerated_pathMod E.countablyGenerated
  grading := PathMod.pathOp (ContinuousMap.const unitInterval E.grading)
  grading_adj := Adjointable.ext fun p => PathMod.ext fun t =>
    congrArg (fun T => T (p.toCM t)) E.grading_adj
  grading_sq := Adjointable.ext fun p => PathMod.ext fun t =>
    congrArg (fun T => T (p.toCM t)) E.grading_sq
  leftAct :=
    { toFun := fun a => PathMod.pathOp (φ a)
      map_smul' := fun c a => Adjointable.ext fun p => PathMod.ext fun t => by
        change (φ (c • a) t) (p.toCM t) = c • (φ a t) (p.toCM t)
        rw [map_smul]; rfl
      map_zero' := Adjointable.ext fun p => PathMod.ext fun t => by
        change (φ 0 t) (p.toCM t) = 0; simp
      map_add' := fun a b => Adjointable.ext fun p => PathMod.ext fun t => by
        change (φ (a + b) t) (p.toCM t) = (φ a t) (p.toCM t) + (φ b t) (p.toCM t)
        rw [map_add]; rfl
      map_mul' := fun a b => Adjointable.ext fun p => PathMod.ext fun t => by
        change (φ (a * b) t) (p.toCM t) = (φ a t) ((φ b t) (p.toCM t))
        rw [map_mul]; rfl
      map_star' := fun a => Adjointable.ext fun p => PathMod.ext fun t => by
        change (φ (star a) t) (p.toCM t) = (φ a t).adj (p.toCM t)
        rw [map_star]; rfl }
  leftAct_even a := Adjointable.ext fun p => PathMod.ext fun t =>
    congrArg (fun T => T (p.toCM t)) (hφ_even a t)
  op := PathMod.pathOp F
  op_odd := Adjointable.ext fun p => PathMod.ext fun t =>
    congrArg (fun T => T (p.toCM t)) (hF_odd t)
  selfAdj_compact a := by
    change (PathMod.pathOp (φ a)).comp (PathMod.pathOp F - (PathMod.pathOp F).adj) ∈ _
    rw [← pathOp_adj', ← pathOp_sub', ← pathOp_comp']
    exact PathMod.pathOp_mem_compact _ (hsa a)
  sq_sub_one_compact a := by
    change (PathMod.pathOp (φ a)).comp
      ((PathMod.pathOp F).comp (PathMod.pathOp F) - Adjointable.id _ _) ∈ _
    have : (PathMod.pathOp F).comp (PathMod.pathOp F) - Adjointable.id C(unitInterval, B) (PathMod B E.carrier) =
        PathMod.pathOp (F * F - 1) :=
      Adjointable.ext fun p => PathMod.ext fun t => rfl
    rw [this, ← pathOp_comp']
    exact PathMod.pathOp_mem_compact _ (hsq a)
  comm_compact a := by
    change (PathMod.pathOp F).comp (PathMod.pathOp (φ a)) -
      (PathMod.pathOp (φ a)).comp (PathMod.pathOp F) ∈ _
    rw [← pathOp_comp', ← pathOp_comp', ← pathOp_sub']
    exact PathMod.pathOp_mem_compact _ (hcomm a)

/-- Kasparov homotopy equivalence between `(A, B)`-bimodules via a `(A, C([0,1], B))`-bimodule. -/
def Homotopic [IsSigmaUnital B] (E₀ E₁ : KasparovBimodule A B) : Prop :=
  ∃ H : KasparovBimodule A C(unitInterval, B),
    UnitaryEquiv (H.pushforward (evalHom B 0)) E₀ ∧
    UnitaryEquiv (H.pushforward (evalHom B 1)) E₁

lemma homotopic_of_unitaryEquiv [IsSigmaUnital B] {E₀ E₁ : KasparovBimodule A B}
    (h : UnitaryEquiv E₀ E₁) : Homotopic E₀ E₁ :=
  ⟨E₀.pathMod, unitaryEquiv_pathMod_eval E₀ 0,
    unitaryEquiv_trans (unitaryEquiv_pathMod_eval E₀ 1) h⟩

lemma homotopic_refl [IsSigmaUnital B] (E : KasparovBimodule A B) : Homotopic E E :=
  homotopic_of_unitaryEquiv (unitaryEquiv_refl E)

lemma homotopic_symm [IsSigmaUnital B] {E₀ E₁ : KasparovBimodule A B}
    (h : Homotopic E₀ E₁) : Homotopic E₁ E₀ := by
  obtain ⟨H, h₀, h₁⟩ := h
  refine ⟨H.pushforward (reverseHom B), ?_, ?_⟩
  · exact unitaryEquiv_trans (unitaryEquiv_pushforward_comp _ _ H)
      (unitaryEquiv_trans (unitaryEquiv_pushforward_congr evalHom_comp_reverseHom_zero H) h₁)
  · exact unitaryEquiv_trans (unitaryEquiv_pushforward_comp _ _ H)
      (unitaryEquiv_trans (unitaryEquiv_pushforward_congr evalHom_comp_reverseHom_one H) h₀)

lemma homotopic_trans [IsSigmaUnital B] {E₀ E₁ E₂ : KasparovBimodule A B}
    (h₁ : Homotopic E₀ E₁) (h₂ : Homotopic E₁ E₂) : Homotopic E₀ E₂ := by
  obtain ⟨H₁, h₁₀, h₁₁⟩ := h₁
  obtain ⟨H₂, h₂₀, h₂₁⟩ := h₂
  obtain ⟨U0, hγ, hφ, hF⟩ := unitaryEquiv_trans h₁₁ (unitaryEquiv_symm h₂₀)
  let U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B H₁.carrier (evalHom B 1))
      (Pushforward C(unitInterval, B) B H₂.carrier (evalHom B 0)) := U0
  have hγ' : ∀ u, U (pushforwardOp (evalHom B 1) H₁.grading u) =
      pushforwardOp (evalHom B 0) H₂.grading (U u) :=
    fun u => congrArg (fun T => T u) hγ
  have hφ' : ∀ a u, U (pushforwardOp (evalHom B 1) (H₁.leftAct a) u) =
      pushforwardOp (evalHom B 0) (H₂.leftAct a) (U u) :=
    fun a u => congrArg (fun T => T u) (hφ a)
  have hF' : ∀ u, U (pushforwardOp (evalHom B 1) H₁.op u) =
      pushforwardOp (evalHom B 0) H₂.op (U u) :=
    fun u => congrArg (fun T => T u) hF
  let G : KasparovBimodule A C(unitInterval, B) :=
    { carrier := Glue U
      countablyGenerated := Glue.countablyGenerated_glue H₁.countablyGenerated H₂.countablyGenerated
      grading := Glue.glueOp H₁.grading H₂.grading hγ'
      grading_adj := Adjointable.ext fun p => Glue.ext
        (congrArg (fun T => T p.fst) H₁.grading_adj)
        (congrArg (fun T => T p.snd) H₂.grading_adj)
      grading_sq := Adjointable.ext fun p => Glue.ext
        (congrArg (fun T => T p.fst) H₁.grading_sq)
        (congrArg (fun T => T p.snd) H₂.grading_sq)
      leftAct :=
        { toFun := fun a => Glue.glueOp (H₁.leftAct a) (H₂.leftAct a) (hφ' a)
          map_smul' := fun c a => Adjointable.ext fun p => Glue.ext
            (by change (H₁.leftAct (c • a)) p.fst = c • (H₁.leftAct a) p.fst; rw [map_smul]; rfl)
            (by change (H₂.leftAct (c • a)) p.snd = c • (H₂.leftAct a) p.snd; rw [map_smul]; rfl)
          map_zero' := Adjointable.ext fun p => Glue.ext
            (by change (H₁.leftAct 0) p.fst = 0; simp)
            (by change (H₂.leftAct 0) p.snd = 0; simp)
          map_add' := fun a b => Adjointable.ext fun p => Glue.ext
            (by change (H₁.leftAct (a + b)) p.fst = (H₁.leftAct a) p.fst + (H₁.leftAct b) p.fst
                rw [map_add]; rfl)
            (by change (H₂.leftAct (a + b)) p.snd = (H₂.leftAct a) p.snd + (H₂.leftAct b) p.snd
                rw [map_add]; rfl)
          map_mul' := fun a b => Adjointable.ext fun p => Glue.ext
            (by change (H₁.leftAct (a * b)) p.fst = (H₁.leftAct a) ((H₁.leftAct b) p.fst)
                rw [map_mul]; rfl)
            (by change (H₂.leftAct (a * b)) p.snd = (H₂.leftAct a) ((H₂.leftAct b) p.snd)
                rw [map_mul]; rfl)
          map_star' := fun a => Adjointable.ext fun p => Glue.ext
            (by change (H₁.leftAct (star a)) p.fst = (H₁.leftAct a).adj p.fst
                rw [map_star]; rfl)
            (by change (H₂.leftAct (star a)) p.snd = (H₂.leftAct a).adj p.snd
                rw [map_star]; rfl) }
      leftAct_even := fun a => Adjointable.ext fun p => Glue.ext
        (congrArg (fun T => T p.fst) (H₁.leftAct_even a))
        (congrArg (fun T => T p.snd) (H₂.leftAct_even a))
      op := Glue.glueOp H₁.op H₂.op hF'
      op_odd := Adjointable.ext fun p => Glue.ext
        (congrArg (fun T => T p.fst) H₁.op_odd)
        (congrArg (fun T => T p.snd) H₂.op_odd)
      selfAdj_compact := fun a => by
        have hcomp : ∀ u, U (pushforwardOp (evalHom B 1) ((H₁.leftAct a).comp (H₁.op - H₁.op.adj)) u) =
            pushforwardOp (evalHom B 0) ((H₂.leftAct a).comp (H₂.op - H₂.op.adj)) (U u) := fun u => by
          rw [pushforwardOp_comp, pushforwardOp_comp, pushforwardOp_sub, pushforwardOp_sub,
            pushforwardOp_adj, pushforwardOp_adj]
          have hFadj' : ∀ v, U ((pushforwardOp (evalHom B 1) H₁.op).adj v) =
              (pushforwardOp (evalHom B 0) H₂.op).adj (U v) := fun v => by
            apply eq_of_forall_innerR_eq (B := B)
            intro w
            calc innerR B (U ((pushforwardOp (evalHom B 1) H₁.op).adj v)) w
                = innerR B ((pushforwardOp (evalHom B 1) H₁.op).adj v) (U.symm w) := by
                  rw [← U.inner_map_map, U.right_inv]
              _ = innerR B v (pushforwardOp (evalHom B 1) H₁.op (U.symm w)) :=
                  Adjointable.inner_map_left (pushforwardOp (evalHom B 1) H₁.op).adj v (U.symm w)
              _ = innerR B (U v) (U (pushforwardOp (evalHom B 1) H₁.op (U.symm w))) :=
                  (U.inner_map_map _ _).symm
              _ = innerR B (U v) (pushforwardOp (evalHom B 0) H₂.op w) := by
                  rw [hF', U.right_inv]
              _ = innerR B ((pushforwardOp (evalHom B 0) H₂.op).adj (U v)) w :=
                  Adjointable.inner_map_right _ _ _
          change U (pushforwardOp (evalHom B 1) (H₁.leftAct a)
              (pushforwardOp (evalHom B 1) H₁.op u - (pushforwardOp (evalHom B 1) H₁.op).adj u)) =
            pushforwardOp (evalHom B 0) (H₂.leftAct a)
              (pushforwardOp (evalHom B 0) H₂.op (U u) - (pushforwardOp (evalHom B 0) H₂.op).adj (U u))
          rw [hφ' a, U.toAdjointable.map_sub, hF' u, hFadj' u]
        have heq : (Glue.glueOp (H₁.leftAct a) (H₂.leftAct a) (hφ' a)).comp
            (Glue.glueOp H₁.op H₂.op hF' - (Glue.glueOp H₁.op H₂.op hF').adj) =
            Glue.glueOp ((H₁.leftAct a).comp (H₁.op - H₁.op.adj))
              ((H₂.leftAct a).comp (H₂.op - H₂.op.adj)) hcomp :=
          Adjointable.ext fun p => Glue.ext rfl rfl
        change (Glue.glueOp (H₁.leftAct a) (H₂.leftAct a) (hφ' a)).comp
            (Glue.glueOp H₁.op H₂.op hF' - (Glue.glueOp H₁.op H₂.op hF').adj) ∈
            compactClosedStarIdeal C(unitInterval, B) (Glue U)
        rw [heq]
        exact Glue.glueOp_mem_compact _ _ hcomp (H₁.selfAdj_compact a) (H₂.selfAdj_compact a)
      sq_sub_one_compact := fun a => by
        have hcomp : ∀ u, U (pushforwardOp (evalHom B 1)
              ((H₁.leftAct a).comp (H₁.op.comp H₁.op - Adjointable.id _ _)) u) =
            pushforwardOp (evalHom B 0)
              ((H₂.leftAct a).comp (H₂.op.comp H₂.op - Adjointable.id _ _)) (U u) := fun u => by
          rw [pushforwardOp_comp, pushforwardOp_comp, pushforwardOp_sub, pushforwardOp_sub,
            pushforwardOp_comp, pushforwardOp_comp, pushforwardOp_id, pushforwardOp_id]
          change U (pushforwardOp (evalHom B 1) (H₁.leftAct a)
              (pushforwardOp (evalHom B 1) H₁.op (pushforwardOp (evalHom B 1) H₁.op u) - u)) =
            pushforwardOp (evalHom B 0) (H₂.leftAct a)
              (pushforwardOp (evalHom B 0) H₂.op (pushforwardOp (evalHom B 0) H₂.op (U u)) - U u)
          rw [hφ' a, U.toAdjointable.map_sub, hF', hF']
        have heq : (Glue.glueOp (H₁.leftAct a) (H₂.leftAct a) (hφ' a)).comp
            ((Glue.glueOp H₁.op H₂.op hF').comp (Glue.glueOp H₁.op H₂.op hF') - Adjointable.id _ _) =
            Glue.glueOp ((H₁.leftAct a).comp (H₁.op.comp H₁.op - Adjointable.id _ _))
              ((H₂.leftAct a).comp (H₂.op.comp H₂.op - Adjointable.id _ _)) hcomp :=
          Adjointable.ext fun p => Glue.ext rfl rfl
        change (Glue.glueOp (H₁.leftAct a) (H₂.leftAct a) (hφ' a)).comp
            ((Glue.glueOp H₁.op H₂.op hF').comp (Glue.glueOp H₁.op H₂.op hF') - Adjointable.id _ _) ∈
            compactClosedStarIdeal C(unitInterval, B) (Glue U)
        rw [heq]
        exact Glue.glueOp_mem_compact _ _ hcomp (H₁.sq_sub_one_compact a) (H₂.sq_sub_one_compact a)
      comm_compact := fun a => by
        have hcomp : ∀ u, U (pushforwardOp (evalHom B 1)
              (H₁.op.comp (H₁.leftAct a) - (H₁.leftAct a).comp H₁.op) u) =
            pushforwardOp (evalHom B 0)
              (H₂.op.comp (H₂.leftAct a) - (H₂.leftAct a).comp H₂.op) (U u) := fun u => by
          rw [pushforwardOp_sub, pushforwardOp_sub, pushforwardOp_comp, pushforwardOp_comp,
            pushforwardOp_comp, pushforwardOp_comp]
          change U (pushforwardOp (evalHom B 1) H₁.op (pushforwardOp (evalHom B 1) (H₁.leftAct a) u) -
              pushforwardOp (evalHom B 1) (H₁.leftAct a) (pushforwardOp (evalHom B 1) H₁.op u)) =
            pushforwardOp (evalHom B 0) H₂.op (pushforwardOp (evalHom B 0) (H₂.leftAct a) (U u)) -
              pushforwardOp (evalHom B 0) (H₂.leftAct a) (pushforwardOp (evalHom B 0) H₂.op (U u))
          rw [U.toAdjointable.map_sub, hF', hφ' a, hφ' a, hF']
        have heq : (Glue.glueOp H₁.op H₂.op hF').comp (Glue.glueOp (H₁.leftAct a) (H₂.leftAct a) (hφ' a)) -
            (Glue.glueOp (H₁.leftAct a) (H₂.leftAct a) (hφ' a)).comp (Glue.glueOp H₁.op H₂.op hF') =
            Glue.glueOp (H₁.op.comp (H₁.leftAct a) - (H₁.leftAct a).comp H₁.op)
              (H₂.op.comp (H₂.leftAct a) - (H₂.leftAct a).comp H₂.op) hcomp :=
          Adjointable.ext fun p => Glue.ext rfl rfl
        change (Glue.glueOp H₁.op H₂.op hF').comp (Glue.glueOp (H₁.leftAct a) (H₂.leftAct a) (hφ' a)) -
            (Glue.glueOp (H₁.leftAct a) (H₂.leftAct a) (hφ' a)).comp (Glue.glueOp H₁.op H₂.op hF') ∈
            compactClosedStarIdeal C(unitInterval, B) (Glue U)
        rw [heq]
        exact Glue.glueOp_mem_compact _ _ hcomp (H₁.comm_compact a) (H₂.comm_compact a) }
  refine ⟨G, ?_, ?_⟩
  · exact unitaryEquiv_trans (E₂ := pushforward (evalHom B 0) H₁)
      ⟨pushforward_glue_eval0Equiv U,
        pushforward_glue_eval0Equiv_op U H₁.grading H₂.grading hγ',
        fun a => pushforward_glue_eval0Equiv_op U (H₁.leftAct a) (H₂.leftAct a) (hφ' a),
        pushforward_glue_eval0Equiv_op U H₁.op H₂.op hF'⟩ h₁₀
  · exact unitaryEquiv_trans (E₂ := pushforward (evalHom B 1) H₂)
      ⟨pushforward_glue_eval1Equiv U,
        pushforward_glue_eval1Equiv_op U H₁.grading H₂.grading hγ',
        fun a => pushforward_glue_eval1Equiv_op U (H₁.leftAct a) (H₂.leftAct a) (hφ' a),
        pushforward_glue_eval1Equiv_op U H₁.op H₂.op hF'⟩ h₂₁

lemma homotopic_directSum [IsSigmaUnital B] {E₁ E₂ F₁ F₂ : KasparovBimodule A B}
    (h₁ : Homotopic E₁ F₁) (h₂ : Homotopic E₂ F₂) :
    Homotopic (E₁.directSum E₂) (F₁.directSum F₂) := by
  obtain ⟨H₁, h₁₀, h₁₁⟩ := h₁
  obtain ⟨H₂, h₂₀, h₂₁⟩ := h₂
  exact ⟨H₁.directSum H₂,
    unitaryEquiv_trans (unitaryEquiv_pushforward_directSum (evalHom B 0) H₁ H₂)
      (unitaryEquiv_directSum h₁₀ h₂₀),
    unitaryEquiv_trans (unitaryEquiv_pushforward_directSum (evalHom B 1) H₁ H₂)
      (unitaryEquiv_directSum h₁₁ h₂₁)⟩

/-- Every degenerate Kasparov bimodule is homotopic to `0` via `HalfOpenPathMod`. -/
lemma homotopic_zero_of_isDegenerate [IsSigmaUnital B]
    {E : KasparovBimodule A B} (hdeg : E.IsDegenerate) :
    Homotopic E (zero A B) := by
  let H : KasparovBimodule A C(unitInterval, B) :=
    { carrier := HalfOpenPathMod B E.carrier
      countablyGenerated := HalfOpenPathMod.countablyGenerated_halfOpenPathMod E.countablyGenerated
      grading := HalfOpenPathMod.constOp E.grading
      grading_adj := Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t =>
        congrArg (fun T => T (p.toPath.toCM t)) E.grading_adj)
      grading_sq := Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t =>
        congrArg (fun T => T (p.toPath.toCM t)) E.grading_sq)
      leftAct :=
        { toFun := fun a => HalfOpenPathMod.constOp (E.leftAct a)
          map_smul' := fun c a => Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t => by
            change (E.leftAct (c • a)) _ = c • (E.leftAct a) _; rw [map_smul]; rfl)
          map_zero' := Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t => by
            change (E.leftAct 0) _ = 0; simp)
          map_add' := fun a b => Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t => by
            change (E.leftAct (a + b)) _ = (E.leftAct a) _ + (E.leftAct b) _; rw [map_add]; rfl)
          map_mul' := fun a b => Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t => by
            change (E.leftAct (a * b)) _ = (E.leftAct a) ((E.leftAct b) _); rw [map_mul]; rfl)
          map_star' := fun a => Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t => by
            change (E.leftAct (star a)) _ = (E.leftAct a).adj _; rw [map_star]; rfl) }
      leftAct_even := fun a => Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t =>
        congrArg (fun T => T (p.toPath.toCM t)) (E.leftAct_even a))
      op := HalfOpenPathMod.constOp E.op
      op_odd := Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t =>
        congrArg (fun T => T (p.toPath.toCM t)) E.op_odd)
      selfAdj_compact := fun a => by
        convert (compactClosedStarIdeal C(unitInterval, B) (HalfOpenPathMod B E.carrier)).zero_mem using 1
        exact Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t =>
          congrArg (fun T => T (p.toPath.toCM t)) (hdeg a).1)
      sq_sub_one_compact := fun a => by
        convert (compactClosedStarIdeal C(unitInterval, B) (HalfOpenPathMod B E.carrier)).zero_mem using 1
        exact Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t =>
          congrArg (fun T => T (p.toPath.toCM t)) (hdeg a).2.1)
      comm_compact := fun a => by
        convert (compactClosedStarIdeal C(unitInterval, B) (HalfOpenPathMod B E.carrier)).zero_mem using 1
        exact Adjointable.ext fun p => HalfOpenPathMod.ext (PathMod.ext fun t =>
          congrArg (fun T => T (p.toPath.toCM t)) (hdeg a).2.2) }
  refine ⟨H, ?_, ?_⟩
  · exact ⟨pushforward_halfOpenPathMod_eval0Equiv (B := B) (E := E.carrier),
      adjointable_ext_pushforward (evalHom B 0) fun (p : HalfOpenPathMod B E.carrier) b => by
        change pushforward_halfOpenPathMod_eval0Equiv
            (pushforwardOp (evalHom B 0) (HalfOpenPathMod.constOp E.grading) (pushTmul (evalHom B 0) p b)) =
          E.grading (pushforward_halfOpenPathMod_eval0Equiv (pushTmul (evalHom B 0) p b))
        rw [pushforwardOp_tmul, pushforward_halfOpenPathMod_eval0Equiv_tmul,
          pushforward_halfOpenPathMod_eval0Equiv_tmul, E.grading.map_rsmul]; rfl,
      fun a => adjointable_ext_pushforward (evalHom B 0) fun (p : HalfOpenPathMod B E.carrier) b => by
        change pushforward_halfOpenPathMod_eval0Equiv
            (pushforwardOp (evalHom B 0) (HalfOpenPathMod.constOp (E.leftAct a)) (pushTmul (evalHom B 0) p b)) =
          (E.leftAct a) (pushforward_halfOpenPathMod_eval0Equiv (pushTmul (evalHom B 0) p b))
        rw [pushforwardOp_tmul, pushforward_halfOpenPathMod_eval0Equiv_tmul,
          pushforward_halfOpenPathMod_eval0Equiv_tmul, (E.leftAct a).map_rsmul]; rfl,
      adjointable_ext_pushforward (evalHom B 0) fun (p : HalfOpenPathMod B E.carrier) b => by
        change pushforward_halfOpenPathMod_eval0Equiv
            (pushforwardOp (evalHom B 0) (HalfOpenPathMod.constOp E.op) (pushTmul (evalHom B 0) p b)) =
          E.op (pushforward_halfOpenPathMod_eval0Equiv (pushTmul (evalHom B 0) p b))
        rw [pushforwardOp_tmul, pushforward_halfOpenPathMod_eval0Equiv_tmul,
          pushforward_halfOpenPathMod_eval0Equiv_tmul, E.op.map_rsmul]; rfl⟩
  · have h1 : Subsingleton (pushforward (evalHom B 1) H).carrier :=
      subsingleton_pushforward_halfOpenPathMod_eval1
    have h2 : Subsingleton (zero A B).carrier := inferInstanceAs (Subsingleton (ZeroMod B))
    exact @unitaryEquiv_of_subsingleton _ _ _ _ _ _ _ _ h1 h2

/-- Operator homotopy: a norm-continuous path of odd operators with fixed grading and left action
connecting `F₀` to `F₁` yields `Homotopic (E, F₀) (E, F₁)`. -/
lemma homotopic_of_operatorHomotopy [IsSigmaUnital B] (E : KasparovBimodule A B)
    (F : C(unitInterval, Adjointable B E.carrier E.carrier))
    (hF_odd : ∀ t, (F t).comp E.grading = -(E.grading.comp (F t)))
    (hsa : ∀ a t, (E.leftAct a).comp (F t - (F t).adj) ∈ compactClosedStarIdeal B E.carrier)
    (hsq : ∀ a t, (E.leftAct a).comp ((F t).comp (F t) - Adjointable.id B E.carrier) ∈
      compactClosedStarIdeal B E.carrier)
    (hcomm : ∀ a t, (F t).comp (E.leftAct a) - (E.leftAct a).comp (F t) ∈
      compactClosedStarIdeal B E.carrier)
    (E₀ E₁ : KasparovBimodule A B)
    (h0 : UnitaryEquiv
      { E with op := F 0, op_odd := hF_odd 0, selfAdj_compact := fun a => hsa a 0,
               sq_sub_one_compact := fun a => hsq a 0, comm_compact := fun a => hcomm a 0 } E₀)
    (h1 : UnitaryEquiv
      { E with op := F 1, op_odd := hF_odd 1, selfAdj_compact := fun a => hsa a 1,
               sq_sub_one_compact := fun a => hsq a 1, comm_compact := fun a => hcomm a 1 } E₁) :
    Homotopic E₀ E₁ := by
  let φ : A →⋆ₙₐ[ℂ] C(unitInterval, Adjointable B E.carrier E.carrier) :=
    { toFun := fun a => ContinuousMap.const unitInterval (E.leftAct a)
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => map_smul E.leftAct _ _
      map_zero' := ContinuousMap.ext fun _ => map_zero E.leftAct
      map_add' := fun _ _ => ContinuousMap.ext fun _ => map_add E.leftAct _ _
      map_mul' := fun _ _ => ContinuousMap.ext fun _ => map_mul E.leftAct _ _
      map_star' := fun _ => ContinuousMap.ext fun _ => map_star E.leftAct _ }
  let H := homotopyPath E φ F (fun a _ => E.leftAct_even a) hF_odd hsa hsq hcomm
  let M0 : KasparovBimodule A B :=
    { E with op := F 0, op_odd := hF_odd 0, selfAdj_compact := fun a => hsa a 0,
             sq_sub_one_compact := fun a => hsq a 0, comm_compact := fun a => hcomm a 0 }
  let M1 : KasparovBimodule A B :=
    { E with op := F 1, op_odd := hF_odd 1, selfAdj_compact := fun a => hsa a 1,
             sq_sub_one_compact := fun a => hsq a 1, comm_compact := fun a => hcomm a 1 }
  refine ⟨H, ?_, ?_⟩
  · exact unitaryEquiv_trans (E₂ := M0)
      ⟨pushforward_pathMod_evalEquiv 0,
        pushforward_pathMod_evalEquiv_pathOp 0 (ContinuousMap.const unitInterval E.grading),
        fun a => pushforward_pathMod_evalEquiv_pathOp 0 (ContinuousMap.const unitInterval (E.leftAct a)),
        pushforward_pathMod_evalEquiv_pathOp 0 F⟩ h0
  · exact unitaryEquiv_trans (E₂ := M1)
      ⟨pushforward_pathMod_evalEquiv 1,
        pushforward_pathMod_evalEquiv_pathOp 1 (ContinuousMap.const unitInterval E.grading),
        fun a => pushforward_pathMod_evalEquiv_pathOp 1 (ContinuousMap.const unitInterval (E.leftAct a)),
        pushforward_pathMod_evalEquiv_pathOp 1 F⟩ h1

/-- Exact compact perturbation invariance on a fixed underlying graded module and action. -/
lemma homotopic_replaceOp_of_compact [IsSigmaUnital B] (E : KasparovBimodule A B)
    (F₁ : Adjointable B E.carrier E.carrier)
    (hF₁_odd : F₁.comp E.grading = -(E.grading.comp F₁))
    (hdiff : ∀ a : A, (E.leftAct a).comp (F₁ - E.op) ∈ compactClosedStarIdeal B E.carrier)
    (hdiff_comm : ∀ a : A, (F₁ - E.op).comp (E.leftAct a) ∈ compactClosedStarIdeal B E.carrier) :
    Homotopic E
      { E with
        op := F₁
        op_odd := hF₁_odd
        selfAdj_compact := fun a => by
          have : (E.leftAct a).comp (F₁ - F₁.adj) =
              (E.leftAct a).comp (E.op - E.op.adj) +
              (E.leftAct a).comp (F₁ - E.op) -
              ((F₁ - E.op).comp (E.leftAct (star a))).adj := by
            have hadj : ((F₁ - E.op).comp (E.leftAct (star a))).adj =
                (E.leftAct a).comp (F₁.adj - E.op.adj) := by
              rw [Adjointable.adj_comp, show (E.leftAct (star a)).adj = E.leftAct a by
                change star (E.leftAct (star a)) = E.leftAct a; rw [map_star, star_star],
                Adjointable.adj_sub]
            rw [hadj]
            exact Adjointable.ext fun x => by
              change (E.leftAct a) (F₁ x - F₁.adj x) =
                (E.leftAct a) (E.op x - E.op.adj x) + (E.leftAct a) (F₁ x - E.op x) -
                (E.leftAct a) (F₁.adj x - E.op.adj x)
              simp only [(E.leftAct a).map_sub]; abel
          rw [this]
          exact (compactClosedStarIdeal _ _).sub_mem
            ((compactClosedStarIdeal _ _).add_mem (E.selfAdj_compact a) (hdiff a))
            ((compactClosedStarIdeal _ _).star_mem _ (hdiff_comm (star a)))
        sq_sub_one_compact := fun a => by
          have hsq_eq : (E.leftAct a).comp (F₁.comp F₁ - Adjointable.id _ _) =
              (E.leftAct a).comp (E.op.comp E.op - Adjointable.id _ _) +
              ((E.leftAct a).comp (F₁ - E.op)).comp F₁ +
              ((E.leftAct a).comp E.op - E.op.comp (E.leftAct a)).comp (F₁ - E.op) +
              E.op.comp ((E.leftAct a).comp (F₁ - E.op)) :=
            Adjointable.ext fun x => by
              change (E.leftAct a) (F₁ (F₁ x) - x) =
                (E.leftAct a) (E.op (E.op x) - x) + (E.leftAct a) (F₁ (F₁ x) - E.op (F₁ x)) +
                ((E.leftAct a) (E.op (F₁ x - E.op x)) - E.op ((E.leftAct a) (F₁ x - E.op x))) +
                E.op ((E.leftAct a) (F₁ x - E.op x))
              simp; abel
          rw [hsq_eq]
          exact (compactClosedStarIdeal _ _).add_mem
            ((compactClosedStarIdeal _ _).add_mem
              ((compactClosedStarIdeal _ _).add_mem (E.sq_sub_one_compact a)
                ((compactClosedStarIdeal _ _).mul_mem_right (hdiff a) _))
              ((compactClosedStarIdeal _ _).mul_mem_right
                (by simpa using (compactClosedStarIdeal _ _).neg_mem (E.comm_compact a)) _))
            ((compactClosedStarIdeal _ _).mul_mem_left _ (hdiff a))
        comm_compact := fun a => by
          have heq : F₁.comp (E.leftAct a) - (E.leftAct a).comp F₁ =
              (E.op.comp (E.leftAct a) - (E.leftAct a).comp E.op) +
              (F₁ - E.op).comp (E.leftAct a) - (E.leftAct a).comp (F₁ - E.op) :=
            Adjointable.ext fun x => by
              change F₁ ((E.leftAct a) x) - (E.leftAct a) (F₁ x) =
                (E.op ((E.leftAct a) x) - (E.leftAct a) (E.op x)) +
                (F₁ ((E.leftAct a) x) - E.op ((E.leftAct a) x)) -
                (E.leftAct a) (F₁ x - E.op x)
              rw [(E.leftAct a).map_sub]; abel
          rw [heq]
          exact (compactClosedStarIdeal _ _).sub_mem
            ((compactClosedStarIdeal _ _).add_mem (E.comm_compact a) (hdiff_comm a))
            (hdiff a) } := by
  let F : C(unitInterval, Adjointable B E.carrier E.carrier) :=
    ⟨fun t => ((1 - t.val : ℝ) : ℂ) • E.op + ((t.val : ℝ) : ℂ) • F₁,
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
        continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)⟩
  have hF_diff : ∀ a t, (E.leftAct a).comp (F t - E.op) ∈ compactClosedStarIdeal B E.carrier :=
    fun a t => by
      have : (E.leftAct a).comp (F t - E.op) = ((t.val : ℝ) : ℂ) • (E.leftAct a).comp (F₁ - E.op) :=
        Adjointable.ext fun x => by
          change (E.leftAct a) (((1 - t.val : ℝ) : ℂ) • E.op x + ((t.val : ℝ) : ℂ) • F₁ x - E.op x) =
            ((t.val : ℝ) : ℂ) • (E.leftAct a) (F₁ x - E.op x)
          rw [← (E.leftAct a).map_smul]; congr 1
          push_cast; module
      rw [this]; exact (compactClosedStarIdeal _ _).smul_mem _ (hdiff a)
  have hF_diff_comm : ∀ a t, (F t - E.op).comp (E.leftAct a) ∈ compactClosedStarIdeal B E.carrier :=
    fun a t => by
      have : (F t - E.op).comp (E.leftAct a) = ((t.val : ℝ) : ℂ) • (F₁ - E.op).comp (E.leftAct a) :=
        Adjointable.ext fun x => by
          change ((1 - t.val : ℝ) : ℂ) • E.op ((E.leftAct a) x) +
              ((t.val : ℝ) : ℂ) • F₁ ((E.leftAct a) x) - E.op ((E.leftAct a) x) =
            ((t.val : ℝ) : ℂ) • (F₁ ((E.leftAct a) x) - E.op ((E.leftAct a) x))
          push_cast; module
      rw [this]; exact (compactClosedStarIdeal _ _).smul_mem _ (hdiff_comm a)
  refine homotopic_of_operatorHomotopy E F ?_ ?_ ?_ ?_ E _ ?_ ?_
  · intro t
    exact Adjointable.ext fun x => by
      change ((1 - t.val : ℝ) : ℂ) • E.op (E.grading x) + ((t.val : ℝ) : ℂ) • F₁ (E.grading x) =
        -(E.grading (((1 - t.val : ℝ) : ℂ) • E.op x + ((t.val : ℝ) : ℂ) • F₁ x))
      rw [E.grading.map_add, E.grading.map_smul, E.grading.map_smul, neg_add, ← smul_neg, ← smul_neg]
      have h1 : E.op (E.grading x) = -(E.grading (E.op x)) :=
        congrArg (fun T : Adjointable B E.carrier E.carrier => T x) E.op_odd
      have h2 : F₁ (E.grading x) = -(E.grading (F₁ x)) :=
        congrArg (fun T : Adjointable B E.carrier E.carrier => T x) hF₁_odd
      rw [h1, h2]
  · intro a t
    have : (E.leftAct a).comp (F t - (F t).adj) =
        (E.leftAct a).comp (E.op - E.op.adj) +
        (E.leftAct a).comp (F t - E.op) -
        ((F t - E.op).comp (E.leftAct (star a))).adj := by
      have hadj : ((F t - E.op).comp (E.leftAct (star a))).adj =
          (E.leftAct a).comp ((F t).adj - E.op.adj) := by
        rw [Adjointable.adj_comp, show (E.leftAct (star a)).adj = E.leftAct a by
          change star (E.leftAct (star a)) = E.leftAct a; rw [map_star, star_star],
          Adjointable.adj_sub]
      rw [hadj]
      exact Adjointable.ext fun x => by
        change (E.leftAct a) (F t x - (F t).adj x) =
          (E.leftAct a) (E.op x - E.op.adj x) + (E.leftAct a) (F t x - E.op x) -
          (E.leftAct a) ((F t).adj x - E.op.adj x)
        simp only [(E.leftAct a).map_sub]; abel
    rw [this]
    exact (compactClosedStarIdeal _ _).sub_mem
      ((compactClosedStarIdeal _ _).add_mem (E.selfAdj_compact a) (hF_diff a t))
      ((compactClosedStarIdeal _ _).star_mem _ (hF_diff_comm (star a) t))
  · intro a t
    have : (E.leftAct a).comp ((F t).comp (F t) - Adjointable.id _ _) =
        (E.leftAct a).comp (E.op.comp E.op - Adjointable.id _ _) +
        ((E.leftAct a).comp (F t - E.op)).comp (F t) +
        ((E.leftAct a).comp E.op - E.op.comp (E.leftAct a)).comp (F t - E.op) +
        E.op.comp ((E.leftAct a).comp (F t - E.op)) :=
      Adjointable.ext fun x => by
        change (E.leftAct a) (F t (F t x) - x) =
          (E.leftAct a) (E.op (E.op x) - x) + (E.leftAct a) (F t (F t x) - E.op (F t x)) +
          ((E.leftAct a) (E.op (F t x - E.op x)) - E.op ((E.leftAct a) (F t x - E.op x))) +
          E.op ((E.leftAct a) (F t x - E.op x))
        simp; abel
    rw [this]
    exact (compactClosedStarIdeal _ _).add_mem
      ((compactClosedStarIdeal _ _).add_mem
        ((compactClosedStarIdeal _ _).add_mem (E.sq_sub_one_compact a)
          ((compactClosedStarIdeal _ _).mul_mem_right (hF_diff a t) _))
        ((compactClosedStarIdeal _ _).mul_mem_right
          (by simpa using (compactClosedStarIdeal _ _).neg_mem (E.comm_compact a)) _))
      ((compactClosedStarIdeal _ _).mul_mem_left _ (hF_diff a t))
  · intro a t
    have : (F t).comp (E.leftAct a) - (E.leftAct a).comp (F t) =
        (E.op.comp (E.leftAct a) - (E.leftAct a).comp E.op) +
        (F t - E.op).comp (E.leftAct a) - (E.leftAct a).comp (F t - E.op) :=
      Adjointable.ext fun x => by
        change F t ((E.leftAct a) x) - (E.leftAct a) (F t x) =
          (E.op ((E.leftAct a) x) - (E.leftAct a) (E.op x)) +
          (F t ((E.leftAct a) x) - E.op ((E.leftAct a) x)) -
          (E.leftAct a) (F t x - E.op x)
        rw [(E.leftAct a).map_sub]; abel
    rw [this]
    exact (compactClosedStarIdeal _ _).sub_mem
      ((compactClosedStarIdeal _ _).add_mem (E.comm_compact a) (hF_diff_comm a t))
      (hF_diff a t)
  · refine ⟨AdjointableEquiv.refl B E.carrier, rfl, fun _ => rfl, ?_⟩
    exact Adjointable.ext fun x => by
      change ((1 - (0 : ℝ) : ℝ) : ℂ) • E.op x + (((0 : ℝ) : ℝ) : ℂ) • F₁ x = E.op x
      simp
  · refine ⟨AdjointableEquiv.refl B E.carrier, rfl, fun _ => rfl, ?_⟩
    exact Adjointable.ext fun x => by
      change ((1 - (1 : ℝ) : ℝ) : ℂ) • E.op x + (((1 : ℝ) : ℝ) : ℂ) • F₁ x = F₁ x
      simp

/-- Additive inverse law: `E ⊕ (-E)` is homotopic to `0` via the rotation path
`F_t = cos(π t / 2) • diagOp F (-F) + sin(π t / 2) • swapOp`. -/
lemma homotopic_add_neg_zero [IsSigmaUnital B] (E : KasparovBimodule A B) :
    Homotopic (E.directSum E.neg) (zero A B) := by
  let S := E.directSum E.neg
  let G : Adjointable B S.carrier S.carrier := swapOp (B := B) (E := E.carrier)
  let F : C(unitInterval, Adjointable B S.carrier S.carrier) :=
    ⟨fun t => ((Real.cos (Real.pi * t.val / 2) : ℝ) : ℂ) • S.op +
              ((Real.sin (Real.pi * t.val / 2) : ℝ) : ℂ) • G,
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        ((continuous_const.mul continuous_subtype_val).div_const 2))).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp
        ((continuous_const.mul continuous_subtype_val).div_const 2))).smul continuous_const)⟩
  have hG_odd : G.comp S.grading = -(S.grading.comp G) :=
    Adjointable.ext fun p => by
      apply (WithCStarModule.equiv Bᵐᵒᵖ (E.carrier × E.carrier)).injective
      refine Prod.ext ?_ ?_
      · exact (diagOp_snd E.grading (-E.grading) p).trans
          (by rw [show -E.grading = -E.grading from rfl, Adjointable.neg_apply]
              exact (congrArg Neg.neg (diagOp_fst E.grading (-E.grading) (swapOp p))).symm)
      · exact (diagOp_fst E.grading (-E.grading) p).trans
          (by have h := congrArg Neg.neg (diagOp_snd E.grading (-E.grading) (swapOp p))
              simp only [Adjointable.neg_apply, neg_neg] at h
              exact h.symm)
  have hG_comm_act : ∀ a, G.comp (S.leftAct a) = (S.leftAct a).comp G :=
    fun a => swapOp_comp_diagOp (E.leftAct a) (E.leftAct a)
  have hG_anticomm_op : G.comp S.op + S.op.comp G = 0 :=
    Adjointable.ext fun p => by
      apply (WithCStarModule.equiv Bᵐᵒᵖ (E.carrier × E.carrier)).injective
      refine Prod.ext ?_ ?_
      · have h1 := diagOp_snd E.op (-E.op) p
        have h2 := diagOp_fst E.op (-E.op) (swapOp p)
        exact (congrArg₂ (· + ·) h1 h2).trans (neg_add_cancel _)
      · have h1 := diagOp_fst E.op (-E.op) p
        have h2 := diagOp_snd E.op (-E.op) (swapOp p)
        exact (congrArg₂ (· + ·) h1 h2).trans (add_neg_cancel _)
  let E₁ : KasparovBimodule A B :=
    { S with
      op := G
      op_odd := hG_odd
      selfAdj_compact := fun a => by
        have : (S.leftAct a).comp (G - G.adj) = 0 := by
          rw [show G.adj = G from swapOp_adj, sub_self]
          exact Adjointable.ext fun _ => by change (S.leftAct a) 0 = 0; simp
        rw [this]; exact (compactClosedStarIdeal _ _).zero_mem
      sq_sub_one_compact := fun a => by
        have : (S.leftAct a).comp (G.comp G - Adjointable.id _ _) = 0 := by
          rw [show G.comp G = Adjointable.id _ _ from swapOp_comp_self, sub_self]
          exact Adjointable.ext fun _ => by change (S.leftAct a) 0 = 0; simp
        rw [this]; exact (compactClosedStarIdeal _ _).zero_mem
      comm_compact := fun a => by
        rw [hG_comm_act a, sub_self]; exact (compactClosedStarIdeal _ _).zero_mem }
  have hE₁_deg : E₁.IsDegenerate := fun a =>
    ⟨by rw [show G.adj = G from swapOp_adj, sub_self]
        exact Adjointable.ext fun _ => by change (S.leftAct a) 0 = 0; simp,
     by rw [show G.comp G = Adjointable.id _ _ from swapOp_comp_self, sub_self]
        exact Adjointable.ext fun _ => by change (S.leftAct a) 0 = 0; simp,
     by rw [hG_comm_act a, sub_self]⟩
  have hrot : Homotopic S E₁ := homotopic_of_operatorHomotopy S F
    (fun t => Adjointable.ext fun x => by
      change ((Real.cos _ : ℝ) : ℂ) • S.op (S.grading x) + ((Real.sin _ : ℝ) : ℂ) • G (S.grading x) =
        -(S.grading (((Real.cos _ : ℝ) : ℂ) • S.op x + ((Real.sin _ : ℝ) : ℂ) • G x))
      rw [S.grading.map_add, S.grading.map_smul, S.grading.map_smul, neg_add, ← smul_neg, ← smul_neg]
      have h1 : S.op (S.grading x) = -(S.grading (S.op x)) :=
        congrArg (fun T : Adjointable B S.carrier S.carrier => T x) S.op_odd
      have h2 : G (S.grading x) = -(S.grading (G x)) :=
        congrArg (fun T : Adjointable B S.carrier S.carrier => T x) hG_odd
      rw [h1, h2])
    (fun a t => by
      have : (S.leftAct a).comp (F t - (F t).adj) =
          ((Real.cos (Real.pi * t.val / 2) : ℝ) : ℂ) • (S.leftAct a).comp (S.op - S.op.adj) :=
        Adjointable.ext fun x => by
          have hGadj : G.adj = G := swapOp_adj
          let c : ℂ := ((Real.cos (Real.pi * t.val / 2) : ℝ) : ℂ)
          let s : ℂ := ((Real.sin (Real.pi * t.val / 2) : ℝ) : ℂ)
          have hsub : (F t - (F t).adj) x = c • (S.op x - S.op.adj x) := by
            have hadj : (F t).adj = c • S.op.adj + s • G := by
              change (c • S.op + s • G).adj = c • S.op.adj + s • G
              rw [Adjointable.adj_add, Adjointable.adj_smul, Adjointable.adj_smul, hGadj]
              change star ((Real.cos (Real.pi * t.val / 2) : ℝ) : ℂ) • S.op.adj +
                  star ((Real.sin (Real.pi * t.val / 2) : ℝ) : ℂ) • G =
                ((Real.cos (Real.pi * t.val / 2) : ℝ) : ℂ) • S.op.adj +
                  ((Real.sin (Real.pi * t.val / 2) : ℝ) : ℂ) • G
              simp only [RCLike.star_def, Complex.conj_ofReal]
            rw [Adjointable.sub_apply, hadj, Adjointable.add_apply, Adjointable.smul_apply,
              Adjointable.smul_apply]
            change (c • S.op x + s • G x) - (c • S.op.adj x + s • G x) = c • (S.op x - S.op.adj x)
            rw [smul_sub]; abel
          change (S.leftAct a) ((F t - (F t).adj) x) = c • (S.leftAct a) (S.op x - S.op.adj x)
          rw [hsub, (S.leftAct a).map_smul]
      rw [this]; exact (compactClosedStarIdeal _ _).smul_mem _ (S.selfAdj_compact a))
    (fun a t => by
      let c : ℝ := Real.cos (Real.pi * t.val / 2)
      let s : ℝ := Real.sin (Real.pi * t.val / 2)
      have hsq_eq : (F t).comp (F t) - Adjointable.id _ _ =
          ((c ^ 2 : ℝ) : ℂ) • (S.op.comp S.op - Adjointable.id _ _) :=
        Adjointable.ext fun x => by
          have hanti : G (S.op x) + S.op (G x) = 0 :=
            congrArg (fun T => T x) hG_anticomm_op
          have hGG : G (G x) = x := congrArg (fun T => T x) (swapOp_comp_self (B := B) (E := E.carrier))
          change (c : ℂ) • S.op ((c : ℂ) • S.op x + (s : ℂ) • G x) +
            (s : ℂ) • G ((c : ℂ) • S.op x + (s : ℂ) • G x) - x =
            ((c ^ 2 : ℝ) : ℂ) • (S.op (S.op x) - x)
          rw [S.op.map_add, S.op.map_smul, S.op.map_smul, G.map_add, G.map_smul, G.map_smul,
            hGG, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
            show ((s : ℂ) * (c : ℂ)) = (c : ℂ) * (s : ℂ) by ring]
          have htrig : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
            rw [← sq, ← sq]; exact_mod_cast (Real.cos_sq_add_sin_sq (Real.pi * t.val / 2))
          have hc2 : ((c ^ 2 : ℝ) : ℂ) = (c : ℂ) * (c : ℂ) := by push_cast; ring
          have hcross : ((c : ℂ) * (s : ℂ)) • S.op (G x) + ((c : ℂ) * (s : ℂ)) • G (S.op x) = 0 := by
            rw [← smul_add, add_comm, hanti, smul_zero]
          calc ((c : ℂ) * (c : ℂ)) • S.op (S.op x) + ((c : ℂ) * (s : ℂ)) • S.op (G x) +
                (((c : ℂ) * (s : ℂ)) • G (S.op x) + ((s : ℂ) * (s : ℂ)) • x) - x
              = ((c : ℂ) * (c : ℂ)) • S.op (S.op x) +
                (((c : ℂ) * (s : ℂ)) • S.op (G x) + ((c : ℂ) * (s : ℂ)) • G (S.op x)) +
                ((s : ℂ) * (s : ℂ)) • x - x := by abel
            _ = ((c : ℂ) * (c : ℂ)) • S.op (S.op x) + ((s : ℂ) * (s : ℂ)) • x - x := by
                rw [hcross, add_zero]
            _ = ((c ^ 2 : ℝ) : ℂ) • (S.op (S.op x) - x) := by
                rw [hc2, smul_sub]
                have hs2 : (s : ℂ) * (s : ℂ) - 1 = -((c : ℂ) * (c : ℂ)) := by linear_combination htrig
                calc ((c : ℂ) * (c : ℂ)) • S.op (S.op x) + ((s : ℂ) * (s : ℂ)) • x - x
                    = ((c : ℂ) * (c : ℂ)) • S.op (S.op x) + ((s : ℂ) * (s : ℂ) - 1) • x := by
                      rw [sub_smul, one_smul]; abel
                  _ = ((c : ℂ) * (c : ℂ)) • S.op (S.op x) - ((c : ℂ) * (c : ℂ)) • x := by
                      rw [hs2, neg_smul, sub_eq_add_neg]
      have : (S.leftAct a).comp ((F t).comp (F t) - Adjointable.id _ _) =
          ((c ^ 2 : ℝ) : ℂ) • (S.leftAct a).comp (S.op.comp S.op - Adjointable.id _ _) :=
        Adjointable.ext fun x => by
          change (S.leftAct a) (((F t).comp (F t) - Adjointable.id B S.carrier) x) = _
          rw [hsq_eq]; exact (S.leftAct a).map_smul _ _
      rw [this]; exact (compactClosedStarIdeal _ _).smul_mem _ (S.sq_sub_one_compact a))
    (fun a t => by
      have : (F t).comp (S.leftAct a) - (S.leftAct a).comp (F t) =
          ((Real.cos (Real.pi * t.val / 2) : ℝ) : ℂ) •
            (S.op.comp (S.leftAct a) - (S.leftAct a).comp S.op) :=
        Adjointable.ext fun x => by
          have hc : G ((S.leftAct a) x) = (S.leftAct a) (G x) :=
            congrArg (fun T => T x) (hG_comm_act a)
          change ((Real.cos _ : ℝ) : ℂ) • S.op ((S.leftAct a) x) +
              ((Real.sin _ : ℝ) : ℂ) • G ((S.leftAct a) x) -
            (S.leftAct a) (((Real.cos _ : ℝ) : ℂ) • S.op x + ((Real.sin _ : ℝ) : ℂ) • G x) =
            ((Real.cos _ : ℝ) : ℂ) • (S.op ((S.leftAct a) x) - (S.leftAct a) (S.op x))
          rw [(S.leftAct a).map_add, (S.leftAct a).map_smul, (S.leftAct a).map_smul, hc, smul_sub]
          abel
      rw [this]; exact (compactClosedStarIdeal _ _).smul_mem _ (S.comm_compact a))
    S E₁
    ⟨AdjointableEquiv.refl B S.carrier, rfl, fun _ => rfl,
      Adjointable.ext fun x => by
        change ((Real.cos (Real.pi * 0 / 2) : ℝ) : ℂ) • S.op x +
          ((Real.sin (Real.pi * 0 / 2) : ℝ) : ℂ) • G x = S.op x
        simp⟩
    ⟨AdjointableEquiv.refl B S.carrier, rfl, fun _ => rfl,
      Adjointable.ext fun x => by
        change ((Real.cos (Real.pi * 1 / 2) : ℝ) : ℂ) • S.op x +
          ((Real.sin (Real.pi * 1 / 2) : ℝ) : ℂ) • G x = G x
        simp [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two]⟩
  exact homotopic_trans hrot (homotopic_zero_of_isDegenerate hE₁_deg)

end KasparovBimodule

/-! ### The abelian group `KK(A, B)` and its functoriality -/

/-- The Kasparov homotopy setoid on `KasparovBimodule A B`. -/
def homotopicSetoid (A : Type u) (B : Type v)
    [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [IsSigmaUnital B] :
    Setoid (KasparovBimodule A B) where
  r := KasparovBimodule.Homotopic
  iseqv :=
    ⟨KasparovBimodule.homotopic_refl,
     KasparovBimodule.homotopic_symm,
     KasparovBimodule.homotopic_trans⟩

/-- Kasparov's bivariant `K`-theory group `KK(A, B)`. -/
def KK (A : Type u) (B : Type v)
    [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [IsSigmaUnital B] :
    Type (max u (v + 1)) :=
  Quotient (homotopicSetoid A B)

namespace KK

variable {A : Type u} {A' : Type u'} {B B' B'' : Type v}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [IsSigmaUnital B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B'] [IsSigmaUnital B']
  [NonUnitalCStarAlgebra B''] [PartialOrder B''] [StarOrderedRing B''] [IsSigmaUnital B'']

/-- The class of a Kasparov `(A, B)`-bimodule in `KK(A, B)`. -/
def mk (E : KasparovBimodule A B) : KK A B :=
  Quotient.mk (homotopicSetoid A B) E

lemma mk_eq_mk_iff {E₀ E₁ : KasparovBimodule A B} :
    mk E₀ = mk E₁ ↔ KasparovBimodule.Homotopic E₀ E₁ :=
  Quotient.eq

lemma mk_eq_of_unitaryEquiv {E₀ E₁ : KasparovBimodule A B}
    (h : KasparovBimodule.UnitaryEquiv E₀ E₁) : mk E₀ = mk E₁ :=
  Quotient.sound (KasparovBimodule.homotopic_of_unitaryEquiv h)

noncomputable instance : AddCommGroup (KK A B) :=
  let z : KK A B := mk (KasparovBimodule.zero A B)
  let addFn : KK A B → KK A B → KK A B :=
    Quotient.map₂ KasparovBimodule.directSum fun _ _ h₁ _ _ h₂ =>
      KasparovBimodule.homotopic_directSum h₁ h₂
  let negFn : KK A B → KK A B :=
    Quotient.map KasparovBimodule.neg fun E₀ E₁ h => by
    obtain ⟨H, h₀, h₁⟩ := h
    refine ⟨H.neg, ?_, ?_⟩
    · obtain ⟨U, hγ, hφ, hF⟩ := h₀
      refine ⟨U, ?_, hφ, ?_⟩
      · exact Adjointable.ext fun x => by
          have hx : U (pushforwardOp (evalHom B 0) H.grading x) = E₀.grading (U x) :=
            congrArg (fun T => T x) hγ
          have hneg : pushforwardOp (evalHom B 0) (-H.grading) =
              (-1 : ℂ) • pushforwardOp (evalHom B 0) H.grading := by
            rw [show -H.grading = (-1 : ℂ) • H.grading by simp, pushforwardOp_smul]
          change U (pushforwardOp (evalHom B 0) (-H.grading) x) = -(E₀.grading (U x))
          rw [hneg]
          have hsm := U.toAdjointable.map_smul (-1 : ℂ) (pushforwardOp (evalHom B 0) H.grading x)
          exact hsm.trans (by rw [neg_one_smul, hx])
      · exact Adjointable.ext fun x => by
          have hx : U (pushforwardOp (evalHom B 0) H.op x) = E₀.op (U x) :=
            congrArg (fun T => T x) hF
          have hneg : pushforwardOp (evalHom B 0) (-H.op) =
              (-1 : ℂ) • pushforwardOp (evalHom B 0) H.op := by
            rw [show -H.op = (-1 : ℂ) • H.op by simp, pushforwardOp_smul]
          change U (pushforwardOp (evalHom B 0) (-H.op) x) = -(E₀.op (U x))
          rw [hneg]
          have hsm := U.toAdjointable.map_smul (-1 : ℂ) (pushforwardOp (evalHom B 0) H.op x)
          exact hsm.trans (by rw [neg_one_smul, hx])
    · obtain ⟨U, hγ, hφ, hF⟩ := h₁
      refine ⟨U, ?_, hφ, ?_⟩
      · exact Adjointable.ext fun x => by
          have hx : U (pushforwardOp (evalHom B 1) H.grading x) = E₁.grading (U x) :=
            congrArg (fun T => T x) hγ
          have hneg : pushforwardOp (evalHom B 1) (-H.grading) =
              (-1 : ℂ) • pushforwardOp (evalHom B 1) H.grading := by
            rw [show -H.grading = (-1 : ℂ) • H.grading by simp, pushforwardOp_smul]
          change U (pushforwardOp (evalHom B 1) (-H.grading) x) = -(E₁.grading (U x))
          rw [hneg]
          have hsm := U.toAdjointable.map_smul (-1 : ℂ) (pushforwardOp (evalHom B 1) H.grading x)
          exact hsm.trans (by rw [neg_one_smul, hx])
      · exact Adjointable.ext fun x => by
          have hx : U (pushforwardOp (evalHom B 1) H.op x) = E₁.op (U x) :=
            congrArg (fun T => T x) hF
          have hneg : pushforwardOp (evalHom B 1) (-H.op) =
              (-1 : ℂ) • pushforwardOp (evalHom B 1) H.op := by
            rw [show -H.op = (-1 : ℂ) • H.op by simp, pushforwardOp_smul]
          change U (pushforwardOp (evalHom B 1) (-H.op) x) = -(E₁.op (U x))
          rw [hneg]
          have hsm := U.toAdjointable.map_smul (-1 : ℂ) (pushforwardOp (evalHom B 1) H.op x)
          exact hsm.trans (by rw [neg_one_smul, hx])
  let nsmulFn : ℕ → KK A B → KK A B := fun n x => Nat.rec z (fun _ ih => addFn ih x) n
  let zsmulFn : ℤ → KK A B → KK A B := fun m x =>
    match m with
    | .ofNat n => nsmulFn n x
    | .negSucc n => negFn (nsmulFn (n + 1) x)
  { zero := z
    add := addFn
    neg := negFn
    nsmul := nsmulFn
    zsmul := zsmulFn
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    add_assoc := fun x y z => by
      induction x using Quotient.ind with
      | _ E₁ =>
        induction y using Quotient.ind with
        | _ E₂ =>
          induction z using Quotient.ind with
          | _ E₃ =>
            have hdiag : ∀ (f₁ : Adjointable B E₁.carrier E₁.carrier)
                (f₂ : Adjointable B E₂.carrier E₂.carrier)
                (f₃ : Adjointable B E₃.carrier E₃.carrier),
                (directSumAssocEquiv (B := B)).toAdjointable.comp (diagOp (diagOp f₁ f₂) f₃) =
                  (diagOp f₁ (diagOp f₂ f₃)).comp (directSumAssocEquiv (B := B)).toAdjointable :=
              fun f₁ f₂ f₃ => Adjointable.ext fun p =>
                let p1 := (WithCStarModule.equiv Bᵐᵒᵖ (DirectSumMod B E₁.carrier E₂.carrier × E₃.carrier) p).1
                let p2 := (WithCStarModule.equiv Bᵐᵒᵖ (DirectSumMod B E₁.carrier E₂.carrier × E₃.carrier) p).2
                let p12 := WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) p1
                let r : DirectSumMod B E₁.carrier (DirectSumMod B E₂.carrier E₃.carrier) :=
                  directSumAssocEquiv p
                let r2 : DirectSumMod B E₂.carrier E₃.carrier :=
                  (WithCStarModule.equiv Bᵐᵒᵖ (E₂.carrier × E₃.carrier)).symm (p12.2, p2)
                (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
                  ((congrArg (fun q => (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) q).1)
                      (diagOp_fst (diagOp f₁ f₂) f₃ p)).trans
                    ((diagOp_fst f₁ f₂ p1).trans (diagOp_fst f₁ (diagOp f₂ f₃) r).symm))
                  ((WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
                    ((congrArg (fun q => (WithCStarModule.equiv Bᵐᵒᵖ (E₁.carrier × E₂.carrier) q).2)
                        (diagOp_fst (diagOp f₁ f₂) f₃ p)).trans
                      ((diagOp_snd f₁ f₂ p1).trans
                        ((diagOp_fst f₂ f₃ r2).symm.trans
                          (congrArg (fun q => (WithCStarModule.equiv Bᵐᵒᵖ (E₂.carrier × E₃.carrier) q).1)
                            (diagOp_snd f₁ (diagOp f₂ f₃) r)).symm)))
                    ((diagOp_snd (diagOp f₁ f₂) f₃ p).trans
                      ((diagOp_snd f₂ f₃ r2).symm.trans
                        (congrArg (fun q => (WithCStarModule.equiv Bᵐᵒᵖ (E₂.carrier × E₃.carrier) q).2)
                          (diagOp_snd f₁ (diagOp f₂ f₃) r)).symm)))))
            exact mk_eq_of_unitaryEquiv ⟨directSumAssocEquiv,
              hdiag _ _ _, fun a => hdiag _ _ _, hdiag _ _ _⟩
    zero_add := fun x => by
      induction x using Quotient.ind with
      | _ E =>
        have hdiag : ∀ (f₀ : Adjointable B (ZeroMod B) (ZeroMod B))
            (f : Adjointable B E.carrier E.carrier),
            (directSumZeroLeftEquiv (B := B) E.carrier).toAdjointable.comp (diagOp (B := B) f₀ f) =
              f.comp (directSumZeroLeftEquiv (B := B) E.carrier).toAdjointable :=
          fun f₀ f => Adjointable.ext fun p => diagOp_snd f₀ f p
        exact mk_eq_of_unitaryEquiv ⟨directSumZeroLeftEquiv (B := B) E.carrier,
          hdiag _ _, fun a => hdiag _ _, hdiag _ _⟩
    add_zero := fun x => by
      induction x using Quotient.ind with
      | _ E =>
        have hdiag : ∀ (f : Adjointable B E.carrier E.carrier)
            (f₀ : Adjointable B (ZeroMod B) (ZeroMod B)),
            (directSumZeroRightEquiv (B := B) E.carrier).toAdjointable.comp (diagOp (B := B) f f₀) =
              f.comp (directSumZeroRightEquiv (B := B) E.carrier).toAdjointable :=
          fun f f₀ => Adjointable.ext fun p => diagOp_fst f f₀ p
        exact mk_eq_of_unitaryEquiv ⟨directSumZeroRightEquiv (B := B) E.carrier,
          hdiag _ _, fun a => hdiag _ _, hdiag _ _⟩
    add_comm := fun x y => by
      induction x using Quotient.ind with
      | _ E₁ =>
        induction y using Quotient.ind with
        | _ E₂ =>
          have hdiag : ∀ (f₁ : Adjointable B E₁.carrier E₁.carrier)
              (f₂ : Adjointable B E₂.carrier E₂.carrier),
              (directSumCommEquiv (B := B)).toAdjointable.comp (diagOp f₁ f₂) =
                (diagOp f₂ f₁).comp (directSumCommEquiv (B := B)).toAdjointable :=
            fun f₁ f₂ => Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
              ((diagOp_snd f₁ f₂ p).trans (diagOp_fst f₂ f₁ (directSumCommEquiv p)).symm)
              ((diagOp_fst f₁ f₂ p).trans (diagOp_snd f₂ f₁ (directSumCommEquiv p)).symm))
          exact mk_eq_of_unitaryEquiv ⟨directSumCommEquiv,
            hdiag _ _, fun a => hdiag _ _, hdiag _ _⟩
    neg_add_cancel := fun x => by
      induction x using Quotient.ind with
      | _ E =>
        have hdiag : ∀ (f₁ : Adjointable B E.carrier E.carrier)
            (f₂ : Adjointable B E.carrier E.carrier),
            (directSumCommEquiv (B := B)).toAdjointable.comp (diagOp f₁ f₂) =
              (diagOp f₂ f₁).comp (directSumCommEquiv (B := B)).toAdjointable :=
          fun f₁ f₂ => Adjointable.ext fun p => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext
            ((diagOp_snd f₁ f₂ p).trans (diagOp_fst f₂ f₁ (directSumCommEquiv p)).symm)
            ((diagOp_fst f₁ f₂ p).trans (diagOp_snd f₂ f₁ (directSumCommEquiv p)).symm))
        have hcomm : mk (E.neg.directSum E) = mk (E.directSum E.neg) :=
          mk_eq_of_unitaryEquiv ⟨directSumCommEquiv, hdiag _ _, fun a => hdiag _ _, hdiag _ _⟩
        exact hcomm.trans (mk_eq_mk_iff.mpr (KasparovBimodule.homotopic_add_neg_zero E)) }

lemma mk_zero_of_isDegenerate {E : KasparovBimodule A B} (h : E.IsDegenerate) :
    mk E = 0 :=
  Quotient.sound (KasparovBimodule.homotopic_zero_of_isDegenerate h)

lemma mk_directSum (E₁ E₂ : KasparovBimodule A B) :
    mk (E₁.directSum E₂) = mk E₁ + mk E₂ := rfl

lemma mk_neg (E : KasparovBimodule A B) :
    mk E.neg = -mk E := rfl

/-- Covariant functoriality `KK(A, B) →+ KK(A, B')` induced by `ψ : B →⋆ₙₐ[ℂ] B'`. -/
noncomputable def pushforward (ψ : B →⋆ₙₐ[ℂ] B') : KK A B →+ KK A B' where
  toFun := Quotient.map (KasparovBimodule.pushforward ψ) fun _ _ h => by
    obtain ⟨H, h₀, h₁⟩ := h
    refine ⟨H.pushforward (mapContinuousHom ψ), ?_, ?_⟩
    · exact KasparovBimodule.unitaryEquiv_trans
        (KasparovBimodule.unitaryEquiv_pushforward_comp _ _ H)
        (KasparovBimodule.unitaryEquiv_trans
          (KasparovBimodule.unitaryEquiv_pushforward_congr (evalHom_comp_mapContinuousHom ψ 0) H)
          (KasparovBimodule.unitaryEquiv_trans
            (KasparovBimodule.unitaryEquiv_symm (KasparovBimodule.unitaryEquiv_pushforward_comp _ _ H))
            (KasparovBimodule.unitaryEquiv_pushforward_of_unitaryEquiv ψ h₀)))
    · exact KasparovBimodule.unitaryEquiv_trans
        (KasparovBimodule.unitaryEquiv_pushforward_comp _ _ H)
        (KasparovBimodule.unitaryEquiv_trans
          (KasparovBimodule.unitaryEquiv_pushforward_congr (evalHom_comp_mapContinuousHom ψ 1) H)
          (KasparovBimodule.unitaryEquiv_trans
            (KasparovBimodule.unitaryEquiv_symm (KasparovBimodule.unitaryEquiv_pushforward_comp _ _ H))
            (KasparovBimodule.unitaryEquiv_pushforward_of_unitaryEquiv ψ h₁)))
  map_zero' := by
    have : Subsingleton (KasparovBimodule.zero A B).carrier := inferInstanceAs (Subsingleton (ZeroMod B))
    have : Subsingleton (KasparovBimodule.zero A B').carrier := inferInstanceAs (Subsingleton (ZeroMod B'))
    have : Subsingleton (KasparovBimodule.pushforward ψ (KasparovBimodule.zero A B)).carrier :=
      pushforwardSubsingleton_of_subsingleton ψ
    exact mk_eq_of_unitaryEquiv KasparovBimodule.unitaryEquiv_of_subsingleton
  map_add' x y := by
    induction x using Quotient.ind; induction y using Quotient.ind
    exact mk_eq_of_unitaryEquiv (KasparovBimodule.unitaryEquiv_pushforward_directSum ψ _ _)

@[simp]
lemma pushforward_mk (ψ : B →⋆ₙₐ[ℂ] B') (E : KasparovBimodule A B) :
    pushforward ψ (mk E) = mk (E.pushforward ψ) := rfl

lemma pushforward_id :
    pushforward (A := A) (NonUnitalStarAlgHom.id ℂ B) = AddMonoidHom.id (KK A B) :=
  AddMonoidHom.ext fun x => by
    induction x using Quotient.ind
    exact mk_eq_of_unitaryEquiv (KasparovBimodule.unitaryEquiv_pushforward_id _)

lemma pushforward_comp (ψ : B →⋆ₙₐ[ℂ] B') (φ : B' →⋆ₙₐ[ℂ] B'') :
    pushforward (A := A) (φ.comp ψ) = (pushforward φ).comp (pushforward ψ) :=
  AddMonoidHom.ext fun x => by
    induction x using Quotient.ind
    exact (mk_eq_of_unitaryEquiv (KasparovBimodule.unitaryEquiv_pushforward_comp ψ φ _)).symm

/-- Homotopy invariance in the second variable `B`. -/
theorem pushforward_eq_of_homotopic {ψ₀ ψ₁ : B →⋆ₙₐ[ℂ] B'}
    (Ψ : B →⋆ₙₐ[ℂ] C(unitInterval, B'))
    (h₀ : (evalHom B' 0).comp Ψ = ψ₀)
    (h₁ : (evalHom B' 1).comp Ψ = ψ₁) :
    pushforward (A := A) ψ₀ = pushforward (A := A) ψ₁ :=
  AddMonoidHom.ext fun x => by
    induction x using Quotient.ind with
    | _ E =>
      exact Quotient.sound ⟨E.pushforward Ψ,
        KasparovBimodule.unitaryEquiv_trans
          (KasparovBimodule.unitaryEquiv_pushforward_comp Ψ (evalHom B' 0) E)
          (KasparovBimodule.unitaryEquiv_pushforward_congr h₀ E),
        KasparovBimodule.unitaryEquiv_trans
          (KasparovBimodule.unitaryEquiv_pushforward_comp Ψ (evalHom B' 1) E)
          (KasparovBimodule.unitaryEquiv_pushforward_congr h₁ E)⟩

/-- Contravariant functoriality `KK(A, B) →+ KK(A', B)` induced by `α : A' →⋆ₙₐ[ℂ] A`. -/
def pullback (α : A' →⋆ₙₐ[ℂ] A) : KK A B →+ KK A' B where
  toFun := Quotient.map (KasparovBimodule.pullback α) fun _ _ h => by
    obtain ⟨H, h₀, h₁⟩ := h
    refine ⟨H.pullback α, ?_, ?_⟩
    · obtain ⟨U, hγ, hφ, hF⟩ := h₀; exact ⟨U, hγ, fun a' => hφ (α a'), hF⟩
    · obtain ⟨U, hγ, hφ, hF⟩ := h₁; exact ⟨U, hγ, fun a' => hφ (α a'), hF⟩
  map_zero' := rfl
  map_add' x y := by
    induction x using Quotient.ind; induction y using Quotient.ind; rfl

@[simp]
lemma pullback_mk (α : A' →⋆ₙₐ[ℂ] A) (E : KasparovBimodule A B) :
    pullback α (mk E) = mk (E.pullback α) := rfl

lemma pullback_id :
    pullback (B := B) (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (KK A B) :=
  AddMonoidHom.ext fun x => by
    induction x using Quotient.ind; rfl

lemma pullback_comp (α : A' →⋆ₙₐ[ℂ] A) {A'' : Type*} [NonUnitalCStarAlgebra A'']
    (β : A'' →⋆ₙₐ[ℂ] A') :
    pullback (B := B) (α.comp β) = (pullback β).comp (pullback α) :=
  AddMonoidHom.ext fun x => by
    induction x using Quotient.ind; rfl

/-- Homotopy invariance in the first variable `A`. -/
theorem pullback_eq_of_homotopic {α₀ α₁ : A' →⋆ₙₐ[ℂ] A}
    (Α : A' →⋆ₙₐ[ℂ] C(unitInterval, A))
    (h₀ : (evalHom A 0).comp Α = α₀)
    (h₁ : (evalHom A 1).comp Α = α₁) :
    pullback (B := B) α₀ = pullback (B := B) α₁ :=
  AddMonoidHom.ext fun x => by
    induction x using Quotient.ind with
    | _ E =>
      let φ : A' →⋆ₙₐ[ℂ] C(unitInterval, Adjointable B E.carrier E.carrier) :=
        { toFun := fun a' => ⟨fun t => E.leftAct (Α a' t),
            (AddMonoidHomClass.continuous_of_bound E.leftAct.toNonUnitalAlgHom.toAddMonoidHom 1
              (fun b => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le E.leftAct b)).comp (Α a').continuous⟩
          map_smul' := fun c a' => ContinuousMap.ext fun t => by
            change E.leftAct (Α (c • a') t) = c • E.leftAct (Α a' t); rw [map_smul]; exact map_smul E.leftAct _ _
          map_zero' := ContinuousMap.ext fun t => by
            change E.leftAct (Α 0 t) = 0; simp
          map_add' := fun a' b' => ContinuousMap.ext fun t => by
            change E.leftAct (Α (a' + b') t) = E.leftAct (Α a' t) + E.leftAct (Α b' t)
            rw [map_add]; exact map_add E.leftAct _ _
          map_mul' := fun a' b' => ContinuousMap.ext fun t => by
            change E.leftAct (Α (a' * b') t) = E.leftAct (Α a' t) * E.leftAct (Α b' t)
            rw [map_mul]; exact map_mul E.leftAct _ _
          map_star' := fun a' => ContinuousMap.ext fun t => by
            change E.leftAct (Α (star a') t) = star (E.leftAct (Α a' t))
            rw [map_star]; exact map_star E.leftAct _ }
      let H := KasparovBimodule.homotopyPath (E.pullback α₀) φ (ContinuousMap.const unitInterval E.op)
        (fun a' t => E.leftAct_even (Α a' t))
        (fun _ => E.op_odd)
        (fun a' t => E.selfAdj_compact (Α a' t))
        (fun a' t => E.sq_sub_one_compact (Α a' t))
        (fun a' t => E.comm_compact (Α a' t))
      refine Quotient.sound ⟨H, ?_, ?_⟩
      · refine ⟨pushforward_pathMod_evalEquiv 0,
          pushforward_pathMod_evalEquiv_pathOp 0 (ContinuousMap.const unitInterval E.grading),
          fun a' => ?_,
          pushforward_pathMod_evalEquiv_pathOp 0 (ContinuousMap.const unitInterval E.op)⟩
        have ha : Α a' 0 = α₀ a' := congrFun (congrArg DFunLike.coe h₀) a'
        change (pushforward_pathMod_evalEquiv 0).toAdjointable.comp
            (pushforwardOp (evalHom B 0) (PathMod.pathOp (φ a'))) =
          (E.leftAct (α₀ a')).comp (pushforward_pathMod_evalEquiv 0).toAdjointable
        rw [← ha]; exact pushforward_pathMod_evalEquiv_pathOp 0 (φ a')
      · refine ⟨pushforward_pathMod_evalEquiv 1,
          pushforward_pathMod_evalEquiv_pathOp 1 (ContinuousMap.const unitInterval E.grading),
          fun a' => ?_,
          pushforward_pathMod_evalEquiv_pathOp 1 (ContinuousMap.const unitInterval E.op)⟩
        have ha : Α a' 1 = α₁ a' := congrFun (congrArg DFunLike.coe h₁) a'
        change (pushforward_pathMod_evalEquiv 1).toAdjointable.comp
            (pushforwardOp (evalHom B 1) (PathMod.pathOp (φ a'))) =
          (E.leftAct (α₁ a')).comp (pushforward_pathMod_evalEquiv 1).toAdjointable
        rw [← ha]; exact pushforward_pathMod_evalEquiv_pathOp 1 (φ a')

lemma pushforward_pullback (ψ : B →⋆ₙₐ[ℂ] B') (α : A' →⋆ₙₐ[ℂ] A) (x : KK A B) :
    pushforward ψ (pullback α x) = pullback α (pushforward ψ x) := by
  induction x using Quotient.ind; rfl

end KK

end TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory
